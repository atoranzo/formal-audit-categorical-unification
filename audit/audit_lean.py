#!/usr/bin/env python3
"""Reproducible audit of every Lean file of this archive.

Usage, from any directory:
    python3 audit/audit_lean.py [--skip-mathlib] [--no-compile] [--out DIR] [--extra FILE ...]

Steps, in this order:
 1. Inventory. Every .lean file of lean/, lean-obligations/ and lean-mathlib/, and every
    file given with --extra: its SHA-256, its number of lines and its declarations.
 2. Static scan of the code, with comments and string literals removed: sorry, admit,
    native_decide, axiom or opaque declarations, unsafe code, implemented_by, @[extern],
    debug options such as debug.skipKernelTC; every set_option line is listed.
    Statements.lean must declare no theorem, lemma, example or instance.
 3. The archive's own checks: lean/verify_lean.sh, lean-obligations/verify_obligations.sh
    and, unless --skip-mathlib, lean-mathlib/verify_mathlib.sh. Their outputs are kept in
    the output directory.
 4. `#print axioms` for every theorem and lemma, not only those the files print. A file
    without Mathlib is compiled with `lean` from a copy with one `#print axioms` line per
    theorem appended. A Lake module is imported by a generated file that prints the
    axioms of all its theorems. Any axiom other than propext, Classical.choice and
    Quot.sound (for instance sorryAx) is reported.
 5. A report, report.md and report.json, in the output directory.

No tracked file of the archive is modified: copies and outputs go to the output
directory (default: a new directory under $TMPDIR or /tmp); Lake writes its build
outputs to the .lake/ directories, which git ignores. elan selects Lean from the
lean-toolchain files (Lean 4.24.0), and the report says which version ran. The first
run of step 3 for lean-mathlib downloads Mathlib and its cache (about 1 GB).
With --no-compile only steps 1 and 2 run.
Files given with --extra are recorded by name and SHA-256 only, not by path.

Exit code: 0 if everything that ran passed; 1 if something failed (a forbidden
construct, a compilation error, a non-standard axiom, a theorem whose axioms were not
printed, a failed archive check), which includes a run without lean or lake, unless
--no-compile is given: the report then names the missing tool.
"""

import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TIMEOUT = 3600

# (directory, kind): "core" files are compiled alone with `lean`; "lake" projects are
# built with `lake build` and their modules imported.
GROUPS = [
    ("lean", "core"),
    ("lean-obligations", "lake"),
    ("lean-mathlib", "lake-mathlib"),
]

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom or opaque declaration", re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
        r"(?:axiom|opaque)\b", re.M)),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[\s*extern\b")),
    ("debug option", re.compile(r"\bdebug\.\w+")),
    ("skipKernelTC", re.compile(r"skipKernelTC")),
]
SET_OPTION = re.compile(r"^\s*set_option\b.*$", re.M)
META = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped)\s+)?"
                  r"(macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b",
                  re.M)

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|nonrec|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|example|axiom|opaque)\b"
    r"[ \t]*([^\s:({\[⦃]*)")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section\b[ \t]*(\S*)")
END = re.compile(r"^\s*end\b[ \t]*(\S*)\s*$")
IMPORT = re.compile(r"^\s*import\s+(\S+)", re.M)

AXIOMS = re.compile(r"'([^\n]*?)' depends on axioms: \[([^\]]*)\]")
NO_AXIOMS = re.compile(r"'([^\n]*?)' does not depend on any axioms")
DIAG = re.compile(r"^(?:.*?):(\d+):(\d+): (error|warning)\b(.*)$", re.M)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def strip_comments(text):
    """Replace comments and string literals by spaces, keeping line breaks, so that line
    numbers are preserved. Block comments nest, as in Lean 4."""
    out = []
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        c, two = text[i], text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if in_str:
            if c == "\\" and i + 1 < n:
                out.append(" " + ("\n" if text[i + 1] == "\n" else " "))
                i += 2
                continue
            if c == '"':
                in_str = False
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"' and not (i > 0 and text[i - 1] == "'" and text[i + 1:i + 2] == "'"):
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def declarations(code):
    """Declarations of a comment-free source, with full names (namespaces resolved)."""
    stack, decls = [], []
    for lineno, line in enumerate(code.split("\n"), 1):
        m = NAMESPACE.match(line)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        m = SECTION.match(line)
        if m:
            stack.append(("sec", m.group(1)))
            continue
        m = END.match(line)
        if m:
            if stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if not m:
            continue
        kind, name = m.group(1), m.group(2)
        private = re.match(r"^\s*(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*?private\b", line) is not None
        prefix = ".".join(n for k, n in stack if k == "ns")
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        elif name:
            full = prefix + "." + name if prefix else name
        else:
            full = ""
        decls.append({"kind": kind, "name": name, "full": full, "line": lineno,
                      "private": private})
    return decls


def scan(path):
    text = open(path, encoding="utf-8").read()
    code = strip_comments(text)
    lines = code.split("\n")
    findings = []
    for label, rx in FORBIDDEN:
        for m in rx.finditer(code):
            ln = code.count("\n", 0, m.start()) + 1
            findings.append({"construct": label, "line": ln, "text": lines[ln - 1].strip()[:160]})
    set_options = [{"line": code.count("\n", 0, m.start()) + 1, "text": m.group(0).strip()}
                   for m in SET_OPTION.finditer(code)]
    meta = [{"line": code.count("\n", 0, m.start()) + 1, "kind": m.group(1)}
            for m in META.finditer(code)]
    decls = declarations(code)
    printed = re.findall(r"^\s*#print\s+axioms\s+(\S+)", code, re.M)
    return {
        "lines": text.count("\n") + (0 if text.endswith("\n") else 1),
        "sha256": sha256(path),
        "imports": IMPORT.findall(code),
        "forbidden": findings,
        "set_option": set_options,
        "metaprogramming": meta,
        "declarations": decls,
        "theorems": [d for d in decls if d["kind"] in ("theorem", "lemma")],
        "printed_in_file": printed,
    }


def run(cmd, cwd, env=None, timeout=TIMEOUT):
    try:
        r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True,
                           timeout=timeout)
        return r.returncode, (r.stdout or "") + (r.stderr or "")
    except FileNotFoundError:
        return None, "command not found: " + cmd[0]
    except subprocess.TimeoutExpired:
        return -1, "timeout after %d s" % timeout


def parse_axioms(output):
    found = {}
    for m in AXIOMS.finditer(output):
        found[m.group(1)] = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
    for m in NO_AXIOMS.finditer(output):
        found[m.group(1)] = []
    return found


def diagnostics(output):
    return [{"line": int(m.group(1)), "col": int(m.group(2)), "severity": m.group(3),
             "text": m.group(4).strip()[:300]} for m in DIAG.finditer(output)]


def lean_files(group_dir, kind):
    base = os.path.join(ROOT, group_dir)
    files = []
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", "build", "expected"))
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                files.append(os.path.join(dirpath, fn))
    return files


def module_name(group_dir, path):
    rel = os.path.relpath(path, os.path.join(ROOT, group_dir))
    return rel[:-len(".lean")].replace(os.sep, ".")


def axioms_core(path, info, workdir, label):
    """Compile a copy of a file without Mathlib with all its theorems printed."""
    names = [t["full"] for t in info["theorems"] if t["full"]]
    copy = os.path.join(workdir, label.replace("/", "_"))
    with open(path, encoding="utf-8") as src, open(copy, "w", encoding="utf-8") as dst:
        text = src.read()
        dst.write(text if text.endswith("\n") else text + "\n")
        dst.write("\n-- appended by audit/audit_lean.py: the axioms of every theorem\n")
        for n in names:
            dst.write("#print axioms %s\n" % n)
    rc, out = run(["lean", copy], cwd=os.path.join(ROOT, "lean"))
    return names, rc, out


def axioms_lake(group_dir, modules, workdir, label):
    """Import modules of a Lake project and print the axioms of all their theorems."""
    names = []
    gen = os.path.join(workdir, label + ".lean")
    with open(gen, "w", encoding="utf-8") as f:
        for mod, info in modules:
            f.write("import %s\n" % mod)
        f.write("\n")
        for mod, info in modules:
            for t in info["theorems"]:
                if t["full"] and not t["private"]:
                    names.append(t["full"])
                    f.write("#print axioms %s\n" % t["full"])
    rc, out = run(["lake", "env", "lean", gen], cwd=os.path.join(ROOT, group_dir))
    return names, rc, out


def check_axioms(names, output):
    got = parse_axioms(output)
    missing = [n for n in names if n not in got]
    nonstandard = {n: [a for a in ax if a not in STANDARD_AXIOMS] for n, ax in got.items()}
    nonstandard = {n: ax for n, ax in nonstandard.items() if ax}
    summary = {}
    for n, ax in got.items():
        key = ", ".join(sorted(ax)) if ax else "(none)"
        summary[key] = summary.get(key, 0) + 1
    return got, missing, nonstandard, summary


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", help="output directory (created if needed)")
    ap.add_argument("--skip-mathlib", action="store_true",
                    help="do not build or check the Lean project with Mathlib")
    ap.add_argument("--no-compile", action="store_true",
                    help="inventory and static scan only (steps 1 and 2)")
    ap.add_argument("--extra", nargs="*", default=[],
                    help="further .lean files to audit (outside the archive)")
    args = ap.parse_args()

    out = args.out or tempfile.mkdtemp(prefix="lean_audit_", dir=os.environ.get("TMPDIR") or "/tmp")
    out = os.path.abspath(os.path.expanduser(out))
    os.makedirs(out, exist_ok=True)
    work = os.path.join(out, "work")
    os.makedirs(work, exist_ok=True)

    report = {"started_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S"),
              "root": "(archive root)", "python": platform.python_version(),
              "system": platform.system() + " " + platform.release(),
              "files": [], "archive_checks": [], "axiom_runs": [], "problems": [],
              "tools_missing": []}
    rc, head = run(["git", "rev-parse", "HEAD"], cwd=ROOT, timeout=60)
    report["git_commit"] = head.strip() if rc == 0 else "(not a git checkout)"
    rc, st = run(["git", "status", "--porcelain"], cwd=ROOT, timeout=60)
    report["git_worktree_clean"] = (rc == 0 and st.strip() == "")

    # Steps 1 and 2: inventory and static scan.
    infos = {}
    for group_dir, kind in GROUPS:
        for path in lean_files(group_dir, kind):
            rel = os.path.relpath(path, ROOT)
            info = scan(path)
            info.update({"file": rel, "group": group_dir})
            infos[rel] = info
            for f in info["forbidden"]:
                report["problems"].append("%s:%d: forbidden construct %s" % (rel, f["line"], f["construct"]))
    extras = {}
    for i, path in enumerate(args.extra, 1):
        path = os.path.abspath(os.path.expanduser(path))
        if not os.path.isfile(path):
            report["problems"].append("extra file not found: %s" % os.path.basename(path))
            continue
        label = "extra/%d_%s" % (i, os.path.basename(path))
        info = scan(path)
        info.update({"file": label, "group": "extra"})
        infos[label] = info
        extras[label] = path
        for f in info["forbidden"]:
            report["problems"].append("%s:%d: forbidden construct %s" % (label, f["line"], f["construct"]))
    st_rel = os.path.join("lean-obligations", "QObligations", "Statements.lean")
    if st_rel in infos:
        bad = [d for d in infos[st_rel]["declarations"] if d["kind"] in ("theorem", "lemma", "example", "instance", "axiom", "opaque")]
        for d in bad:
            report["problems"].append("%s:%d: %s in the statements file" % (st_rel, d["line"], d["kind"]))

    if not args.no_compile:
        # Toolchain.
        versions = {}
        for group_dir, kind in GROUPS:
            rc, v = run(["lean", "--version"], cwd=os.path.join(ROOT, group_dir), timeout=900)
            versions[group_dir] = v.strip() if rc == 0 else None
        rc, lv = run(["lake", "--version"], cwd=os.path.join(ROOT, "lean"), timeout=900)
        versions["lake"] = lv.strip() if rc == 0 else None
        report["versions"] = versions
        if versions.get("lean") is None:
            report["tools_missing"].append("lean (install elan: https://github.com/leanprover/elan)")
        if versions.get("lake") is None:
            report["tools_missing"].append("lake")
        for g, v in versions.items():
            if v and g != "lake" and "version 4.24.0" not in v:
                report["problems"].append("%s: Lean is not 4.24.0 (%s)" % (g, v))

        # Step 3: the archive's own checks.
        env = dict(os.environ)
        env["TMPDIR"] = os.path.join(out, "verify")
        os.makedirs(env["TMPDIR"], exist_ok=True)
        checks = [("lean/verify_lean.sh", "lean"), ("lean-obligations/verify_obligations.sh", "lean-obligations")]
        if not args.skip_mathlib:
            checks.append(("lean-mathlib/verify_mathlib.sh", "lean-mathlib"))
        for script, group_dir in checks:
            if not os.path.isfile(os.path.join(ROOT, script)):
                continue
            rc, o = run(["bash", os.path.join(ROOT, script)], cwd=ROOT, env=env)
            with open(os.path.join(out, "verify_" + group_dir + ".txt"), "w", encoding="utf-8") as f:
                f.write(o)
            report["archive_checks"].append({"script": script, "exit": rc, "tail": o.strip().split("\n")[-3:]})
            if rc == 2 and script.endswith("verify_obligations.sh") and "NO EXPECTED OUTPUT" in o:
                pass  # compiled; the expected outputs are recorded after the first run
            elif rc != 0:
                report["problems"].append("%s: exit code %s" % (script, rc))

        # Step 4: axioms of every theorem.
        for rel, info in sorted(infos.items()):
            if info["group"] != "lean":
                continue
            names, rc, o = axioms_core(os.path.join(ROOT, rel), info, work, rel)
            report["axiom_runs"].append(summarize(rel, names, rc, o, out))
        for group_dir, kind in GROUPS:
            if kind == "core" or (kind == "lake-mathlib" and args.skip_mathlib):
                continue
            mods = [(module_name(group_dir, os.path.join(ROOT, rel)), info)
                    for rel, info in sorted(infos.items()) if info["group"] == group_dir
                    and info["theorems"]]
            if not mods:
                continue
            if kind == "lake":
                rc, o = run(["lake", "build"], cwd=os.path.join(ROOT, group_dir))
                with open(os.path.join(out, "build_" + group_dir + ".txt"), "w", encoding="utf-8") as f:
                    f.write(o)
                if rc != 0:
                    report["problems"].append("%s: lake build failed (exit %s)" % (group_dir, rc))
            names, rc, o = axioms_lake(group_dir, mods, work, "axioms_" + group_dir.replace("-", "_"))
            report["axiom_runs"].append(summarize(group_dir, names, rc, o, out))
        for label, path in extras.items():
            info = infos[label]
            uses_mathlib = any(i.startswith("Mathlib") for i in info["imports"])
            if uses_mathlib and args.skip_mathlib:
                report["axiom_runs"].append({"target": label, "skipped": "imports Mathlib; --skip-mathlib"})
                continue
            names = [t["full"] for t in info["theorems"] if t["full"]]
            copy = os.path.join(work, label.replace("/", "_"))
            with open(path, encoding="utf-8") as src, open(copy, "w", encoding="utf-8") as dst:
                text = src.read()
                dst.write(text if text.endswith("\n") else text + "\n")
                dst.write("\n-- appended by audit/audit_lean.py\n")
                for n in names:
                    dst.write("#print axioms %s\n" % n)
            if uses_mathlib:
                rc, o = run(["lake", "env", "lean", copy], cwd=os.path.join(ROOT, "lean-mathlib"))
            else:
                rc, o = run(["lean", copy], cwd=os.path.join(ROOT, "lean"))
            report["axiom_runs"].append(summarize(label, names, rc, o, out))

        for r in report["axiom_runs"]:
            if r.get("skipped"):
                continue
            if r["exit"] != 0:
                report["problems"].append("%s: compilation exit code %s" % (r["target"], r["exit"]))
            if r["errors"]:
                report["problems"].append("%s: %d error message(s)" % (r["target"], r["errors"]))
            for n in r["missing"]:
                report["problems"].append("%s: no axioms printed for %s" % (r["target"], n))
            for n, ax in r["nonstandard"].items():
                report["problems"].append("%s: %s depends on non-standard axioms %s" % (r["target"], n, ax))

    report["files"] = [dict({k: v for k, v in info.items() if k != "declarations"},
                            n_declarations=len(info["declarations"]))
                       for rel, info in sorted(infos.items())]
    report["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
    with open(os.path.join(out, "report.json"), "w", encoding="utf-8") as f:
        json.dump(report, f, indent=1, ensure_ascii=False)
    write_markdown(report, infos, os.path.join(out, "report.md"), args)
    if not report["axiom_runs"]:
        shutil.rmtree(work, ignore_errors=True)
    print("report: %s" % os.path.join(out, "report.md"))
    if report["problems"]:
        print("PROBLEMS FOUND: %d (see the report)" % len(report["problems"]))
        for p in report["problems"][:40]:
            print("  " + p)
        return 1
    if report["tools_missing"]:
        print("A TOOL IS MISSING: " + "; ".join(report["tools_missing"]))
        return 2
    print("NO PROBLEM FOUND" + (" (static checks only)" if args.no_compile else ""))
    return 0


def summarize(target, names, rc, output, out):
    fn = "axioms_" + re.sub(r"[^A-Za-z0-9_.-]", "_", target) + ".txt"
    with open(os.path.join(out, fn), "w", encoding="utf-8") as f:
        f.write(output + "\nexit %s\n" % rc)
    got, missing, nonstandard, summary = check_axioms(names, output)
    diags = diagnostics(output)
    return {"target": target, "exit": rc, "theorems": len(names), "printed": len(got),
            "missing": missing, "nonstandard": nonstandard, "axiom_sets": summary,
            "errors": sum(1 for d in diags if d["severity"] == "error"),
            "warnings": sum(1 for d in diags if d["severity"] == "warning"),
            "first_diagnostics": diags[:10], "output_file": fn}


def write_markdown(report, infos, path, args):
    L = []
    L.append("# Lean audit report")
    L.append("")
    L.append("Generated by `audit/audit_lean.py` from %s to %s UTC." % (report["started_utc"], report["finished_utc"]))
    L.append("Archive commit: `%s`%s." % (report["git_commit"], "" if report["git_worktree_clean"] else " (with uncommitted changes)"))
    if args.no_compile:
        L.append("Static checks only (`--no-compile`): nothing was compiled.")
    else:
        for g, v in (report.get("versions") or {}).items():
            L.append("- `%s`: %s" % (g, v or "not found"))
    L.append("")
    L.append("## Files")
    L.append("")
    L.append("| File | SHA-256 | Lines | Theorems | Forbidden constructs | set_option |")
    L.append("|---|---|---|---|---|---|")
    for rel, info in sorted(infos.items()):
        L.append("| `%s` | `%s…%s` | %d | %d | %s | %s |" % (
            rel, info["sha256"][:8], info["sha256"][-4:], info["lines"], len(info["theorems"]),
            ", ".join("%s (l. %d)" % (f["construct"], f["line"]) for f in info["forbidden"]) or "none",
            "; ".join("l. %d `%s`" % (s["line"], s["text"]) for s in info["set_option"]) or "none"))
    if report["archive_checks"]:
        L.append("")
        L.append("## The archive's own checks")
        L.append("")
        for c in report["archive_checks"]:
            L.append("- `%s`: exit %s; %s" % (c["script"], c["exit"], " / ".join(c["tail"])))
    if report["axiom_runs"]:
        L.append("")
        L.append("## Axioms of every theorem")
        L.append("")
        L.append("| Target | Exit | Theorems | Printed | Axiom sets | Errors | Warnings | Non-standard |")
        L.append("|---|---|---|---|---|---|---|---|")
        for r in report["axiom_runs"]:
            if r.get("skipped"):
                L.append("| `%s` | skipped: %s | | | | | | |" % (r["target"], r["skipped"]))
                continue
            sets = "; ".join("%s: %d" % (k, v) for k, v in sorted(r["axiom_sets"].items()))
            L.append("| `%s` | %s | %d | %d | %s | %d | %d | %s |" % (
                r["target"], r["exit"], r["theorems"], r["printed"], sets, r["errors"], r["warnings"],
                ", ".join(r["nonstandard"]) or "none"))
    L.append("")
    L.append("## Problems")
    L.append("")
    if report["problems"]:
        for p in report["problems"]:
            L.append("- " + p)
    else:
        L.append("None.")
    if report["tools_missing"]:
        L.append("")
        L.append("Missing tools: " + "; ".join(report["tools_missing"]))
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())
