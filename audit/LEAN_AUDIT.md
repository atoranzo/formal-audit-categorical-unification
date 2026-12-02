# Audit of the Lean files of this archive

**Status, 2 December 2026.** An AI assistant (Claude Code) wrote this report at the
author's request; the author has not yet reviewed it. Separate agents of the same
assistant did the reading and verified it, so their agreement is not an independent
validation. **Nothing was compiled for this report**, because no Lean toolchain could be
installed where it was written. Section 2 says how to compile everything with Lean
4.24.0 and what the compilation adds.

The audit has four parts, as the author asked:
1. compile every file from its sources with the pinned version, Lean 4.24.0;
2. print the axioms of every theorem (`#print axioms`);
3. search for `sorry` and every other construct that could make the kernel check less
   than it seems;
4. check that each theorem says what its name and its comment promise.

Parts 3 and 4 are done (sections 3 and 4). Parts 1 and 2 are pending; the script
`audit/audit_lean.py` does them (section 2).

## 1. What is audited

The archive at commit `2560988` of the branch `claude/q-statements-audit` holds
19 Lean files and 379 theorems:
- the seven files of `lean/`, core Lean without Mathlib: 102 theorems;
- the eight modules of `lean-mathlib/` with Mathlib, plus their root file: 257 theorems;
- the new project `lean-obligations/`, without Mathlib: 20 theorems.

Section 5 covers Lean files of the author outside the archive.

## 2. How to compile and print every axiom

From the root of the archive, with elan installed:

```bash
python3 audit/audit_lean.py --out ../lean_audit
```

The script modifies nothing in the archive; it writes its outputs to the output
directory. Its steps:

1. **Inventory and static scan.** Every file, with its SHA-256 and its theorems. The code
   is scanned with comments and strings removed.
2. **The archive's own checks.** `lean/verify_lean.sh`,
   `lean-obligations/verify_obligations.sh` and `lean-mathlib/verify_mathlib.sh`, which
   compile with Lean 4.24.0 and compare the outputs with `expected/`.
3. **The axioms of every theorem.** The files print the axioms of the main theorems only.
   The script also compiles a copy of each file without Mathlib with one
   `#print axioms` line per theorem appended, and imports the Lake modules into a
   generated file that prints the axioms of all their theorems.
4. **The report.** `report.md` and `report.json` in the output directory. Any axiom
   outside `propext`, `Classical.choice` and `Quot.sound` is reported, for instance
   `sorryAx`.

The Mathlib step downloads Mathlib and its cache, about 1 GB. `--skip-mathlib` leaves it
out.

## 3. Static scan

`python3 audit/audit_lean.py --no-compile` ran on 2 December 2026 at commit `2560988`.
It scans the code with comments and string literals removed. It found, in all 19 files:
- no `sorry`, `admit` or `native_decide`;
- no `axiom` or `opaque` declaration;
- no `unsafe`, `implemented_by` or `@[extern]`;
- no debug option such as `debug.skipKernelTC`;
- no `set_option` at all;
- no macro, syntax, elaborator or notation definition.

`Statements.lean` declares no theorem, lemma, example or instance.

## 4. Do the theorems say what their names and comments promise?

In progress, 2 December 2026: the reading of the fifteen files of the archive and of
`lean-obligations/` is under way, and this section will report it.

## 5. Lean files of the author outside the archive

These files are not in the archive, and nothing in this section was compiled for this
report. Each was read in full against the manuscript of Q v5.2.5.

**`ReduccionQ.lean`.** 130 lines, SHA-256 `92191735…9a68`. It is the file of the
author's local commit `c282913` ("v1.3: binary reduction of A9-U to TL"), which is not
on GitHub. The author compiled it with Lean 4.36.0: exit code 0, no `sorry`, only
standard axioms. Its header names Lean 4.24.0.
- **`A9U_iff_Su_and_B`.** Correct: the non-strict implication is S ∧ B, as the
  manuscript says (l. 8761–8763). There the name `A9U` denotes the non-strict form.
- **`A9U_iff_TL_binary`.** Correct, but only part (iii) of Theorem `thm:v400-threshold`,
  for integer values and a 0/1 degree. That binary regime needs N and the absence anchor
  `u_⊥ < u_max`, which the manuscript does not adopt (l. 13248, 13317). With a graded
  degree, the threshold law is not equivalent to A9–U.
- **`no_reversal`.** A corollary of the threshold law, not of Q. It is not the
  manuscript's "reversal" (l. 1651).
- **`countermodel_fails_TL`.** The conclusion holds, but its first conjunct, which the
  comment calls "cumple Adm", is `∀ s t, s = t → Φ₀ s = Φ₀ t`. Every function satisfies
  it. Admissibility proper (Definition `def:v400-adm`) is respect of isomorphism at grain
  γ. `Results.adm_and_oi_do_not_give_Su` states the intended point with an explicit
  isomorphism relation.
- **Values.** Φ and u are integers here; in the manuscript they are real (l. 8755).
  `Results.lean` states these results for arbitrary orders, with the order properties as
  premises.

**`QBridge.lean`.** 247 lines, SHA-256 `0f902d8f…1d2`. It was written for preprint v3.8
of Q. The author's log says it compiled on 22 October 2026 with Lean 4.35.0: exit code 0,
no `sorry`, standard axioms or none.
- **`factors_iff_fiberConstant`** and **`no_entailment_if_insensitive`.** Correct.
  `Results.lean` restates both.
- **`bridge_independent`.** Correct for its four-state model. The comment calls its three
  premises "all those that can be written without mentioning the bridge". That is not
  proved, and B, admissibility, LSS, OI, F and object constancy are missing from them.
  The independence is relative to those three premises.
- **`same_physics`.** It states only that each function equals itself, so it does not
  formalize the observational equivalence its comment describes.
- **`unrestricted_measurement_no_exclusion`, `restricted_channel_equal_law` and
  `refutation_schema`.** Correct and elementary. The comment's claim that the three
  premises of the last one are needed "and none fewer" is not proved. The bound named in
  a comment is that of v3.8; in v5.2.5 the bound is η + L·δ_Φ.
- **Scope.** The file formalizes S_u, not B, which in v5.2.5 is part of A9–U.

**`QBridgePhysicalRoutes.lean`.** 446 lines, SHA-256 `3a5858bf…`. It imports Mathlib, and
its own header says it was not compiled. Nothing since says it was.
- The mathematics read is correct, and agrees with the manuscript (l. 8761–8763; the
  reversal of Proposition `prop:v391-reversal`, l. 1651).
- The physical routes are conditional. That the chains cover the fibres
  (`covers_fibers`) and that each step preserves the lived value
  (`preserves_value`, `local_nondecrease`) enter as hypotheses. The file says so: "A
  proposed route, not a proved physical or phenomenal principle". The name
  `original_unity_bridge_of_route` can be read as a proof of the original bridge, which
  the theorem does not give.

**Lean blocks of a conversation with another AI assistant.** Two of the three blocks
compile with Lean 4.36.0 on the author's machine:
- `fiber_obstruction` uses no axioms;
- `fiber_tautology` uses the standard axioms and gives a deprecation warning;
- the third block fails: `uniqueFamilies` has implicit arguments that cannot be inferred
  at its `#eval`.

**Files cited by the manuscript and not available.** The manuscript of Q v5.2.5 reports
working files of its section on open obligations, and says their archiving "is not
claimed" (l. 12637–12667): `ContenidoSc.lean`, `CorreccionesSc.lean`,
`SqCobertura.lean`, `SqVerificacion.lean`, `STau.lean`, `VerifSTau.lean`,
`PerspectivaSigma.lean`, `VerifSigma.lean`, `ObjetosQ.lean`, `TolPercolacion.lean`,
`VerifObjetosCore.lean`, `VerifTolAdmisible.lean`, `UnidadObligacion.lean` and
`VerifUnidad.lean`. None of them was available for this audit, and none is audited here.

## 6. What this audit does not establish

A compilation checks that each proof proves its statement. Section 4 checks that each
statement is what its name and comment say. Neither checks that a premise holds: Lean
checks logical form, never the physical or phenomenal premises (manuscript, l. 13308 and
l. 12639–12640). No file audited here demonstrates or refutes original Q.
