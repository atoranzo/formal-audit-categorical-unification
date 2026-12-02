# Audit of the Lean files of this archive

**Status, 2 December 2026.** An AI assistant (Claude Code) wrote this report at the
author's request; the author has not yet reviewed it. Separate agents of the same
assistant did the reading and verified it, so their agreement is not an independent
validation. The assistant could not install a Lean toolchain where it worked. The
author therefore ran the compilation on his own machine with Lean 4.24.0, using the
script of section 2, and section 3 reports it.

The audit has four parts, as the author asked:
1. compile every file from its sources with the pinned version, Lean 4.24.0;
2. print the axioms of every theorem (`#print axioms`);
3. search for `sorry` and every other construct that could make the kernel check less
   than it seems;
4. check that each theorem says what its name and its comment promise.

All four are done: parts 1 and 2 in section 3, part 3 in section 4 and part 4 in
section 5. The script `audit/audit_lean.py` reproduces parts 1 to 3 (section 2).

## 1. What is audited

Version 1.3 of the archive holds 19 Lean files and 381 theorems:
- the seven files of `lean/`, core Lean without Mathlib: 102 theorems;
- the eight modules of `lean-mathlib/` with Mathlib, plus their root file: 257 theorems;
- the new project `lean-obligations/`, without Mathlib: 22 theorems.

Section 6 covers Lean files of the author outside the archive.

## 2. How to compile and print every axiom

From the root of the archive, with elan installed:

```bash
python3 audit/audit_lean.py --out ../lean_audit
```

The script modifies no tracked file of the archive: it writes its outputs to the output
directory, and Lake writes its build outputs to `.lake/`, which git ignores. Its steps:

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

## 3. Compilation and axioms

**The run.**
- **When and where.** `python3 audit/audit_lean.py` ran on 2 December 2026, from 11:19
  to 11:25 UTC, on the author's machine (Linux under WSL).
- **What was compiled.** Commit `780b6b1`, an ancestor of the commit tagged `v1.3`. The
  SHA-256 of every audited file matches that commit.
- **The worktree.** The script reported it as not clean. Lake writes
  `lean-obligations/lake-manifest.json`, which is not in the repository, and that is
  the likely cause.
- **Versions.**
  - Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, in all three
    projects;
  - Lake 5.0.0;
  - Mathlib v4.24.0, as pinned by `lean-mathlib/lake-manifest.json`.

This run is of the files as they were before the corrections of version 1.3 (section 5),
which change comments and two theorem names. The author repeated it the same day, from 12:17
to 12:25 UTC, on the candidate of version 1.3 (commit `90d60bf`), with the same versions:
- `sha256sum -c SHA256SUMS` passed;
- the archive's three Lean checks (`lean/verify_lean.sh`,
  `lean-obligations/verify_obligations.sh` and `lean-mathlib/verify_mathlib.sh`) passed;
- all 381 theorems compiled, with the same axioms as in the table below;
- there was no error and no warning, and the worktree was clean.

The Lean files of version 1.3 are those of that commit.

The first compilation of `lean-obligations`, earlier the same day, failed in one theorem,
`conditionO_iff_objectDescent`: Lean could not infer the motive of a quotient induction.
Commit `780b6b1` corrected it.

**The archive's own checks.**
- **`lean/verify_lean.sh`:** all seven files, exit 0, axioms as expected.
- **`lean-mathlib/verify_mathlib.sh`:** all eight modules, exit 0, axioms as expected.
- **`lean-obligations/verify_obligations.sh`:** both files exit 0. Their outputs are
  now in `lean-obligations/expected/`. Only comments of the two files changed afterwards,
  in commit `a1f8302`. The author ran the script again on that commit the same day:
  both files exit 0, with the output as expected.

**The axioms of every theorem.** All 381 theorems compiled, and the axioms of each one
were printed. None depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`, so none depends on `sorryAx`. The runs produced no error and no warning.

| Target | Theorems | No axiom | `propext`, `Classical.choice`, `Quot.sound` | Other subsets of the three |
|---|---|---|---|---|
| `lean/` (7 files) | 102 | 58 | 23 | 21 (`propext` 16; `propext`, `Quot.sound` 3; `Quot.sound` 2) |
| `lean-mathlib/` (8 modules) | 257 | 14 | 238 | 5 (`propext`, `Quot.sound` 3; `propext` 2) |
| `lean-obligations/` (2 files) | 22 | 14 | 7 | 1 (`Quot.sound`) |
| **Total** | **381** | **86** | **268** | **27** |

## 4. Static scan

`python3 audit/audit_lean.py --no-compile` ran on 2 December 2026 at commit `2560988`,
and the full run repeated the scan at commit `780b6b1`. It scans the code with comments
and string literals removed. It found, in all 19 files:
- no `sorry`, `admit` or `native_decide`;
- no `axiom` or `opaque` declaration;
- no `unsafe`, `implemented_by` or `@[extern]`;
- no debug option such as `debug.skipKernelTC`;
- no `set_option` at all;
- no macro, syntax, elaborator or notation definition.

`Statements.lean` declares no theorem, lemma, example or instance.

## 5. Do the theorems say what their names and comments promise?

**Method.** Three agents read every declaration of the fifteen files of the archive, 493
in all: 174 in `lean/` and 319 in `lean-mathlib/`. For each one they compared the name,
the docstring and the file header with the formal statement. They also checked against
the source of the paper every result that a comment cites; the paper's environments
share one counter, which they checked against Appendix A and the README. An adversarial
verifier then rechecked each finding and looked for missed ones. Severities below are
the verified ones:
- **minor:** a name or comment that would mislead a reader about what is proved;
- **nit:** an imprecision.

No finding was rated important.

**Result.**
- **Statements against the paper.** Every paper result that a Lean comment cites matches
  its Lean statement within the scope the paper states. The one qualification is
  `seg_is_Su` (L-01).
- **Hypotheses.** No theorem has hypotheses that cannot hold together.
- **Expected outputs.** In all fifteen files they match the `#print axioms` lines in
  names and order: 196 printed theorems, all with standard axioms or none, as
  Appendix B says.
- **Theorems without a `#print axioms` line.** 163 theorems have none (17 in `lean/`, 146
  in `lean-mathlib/`), so their axioms are not recorded. `audit/audit_lean.py` prints
  them.
- **The defects** are names, docstrings and headers that promise more than, or something
  different from, the statement. Version 1.3 corrects all 36 (`CHANGES.md`, section 1):
  docstrings and headers are rewritten, and two theorems are renamed, `seg_is_Su` (L-01)
  to `fibre_condition_is_Su` and `b_needs_transitivity` (M2-02) to
  `refl_antisymm_not_sufficient_for_b`. With comments removed, every file is token for
  token that of version 1.2, except those two names. The tables below keep the names
  and lines of version 1.2, the version that was audited.

**`lean/`: 5 minor, 10 nits.**

| Id | Where | Finding |
|---|---|---|
| L-01 (minor) | `FiltracionCociente.lean` l. 100, `seg_is_Su` | Proved by `Iff.rfl`: its left side is S_u written out. The name and docstring say "SEG is S_u", which is false for the SEG predicate of the same file (l. 106). Theorem 43(c) of the paper discloses the `Iff.rfl`, but Appendices A and B list the theorem as a compiled check |
| L-02 (minor) | `FiltracionCociente.lean` l. 55, `strong_monoidal_zero` | The docstring names two of its six hypotheses. `hFne` is necessary: on (ℕ, +, 0) with `F 1 = none` every other hypothesis holds and the conclusion fails |
| L-04 (minor) | `UnificacionCat.lean` l. 152, `blind_spot` | The docstring claims non-isomorphism; the statement compares labelled degree lists, which are not isomorphism invariants |
| L-06 (minor) | `IntentoSu.lean` l. 22, header | "Countermodels showing each hypothesis is needed": CM3 shows that `hconn` is needed and CM2 that `hS` is; no countermodel covers `hfac` |
| L-07 (minor) | `ViaFutura.lean` l. 17, header | Calls `equality_on_fibre_steps_collapses`, a one-directional sufficient condition, "the exact frontier", and omits the theorems of Theorem 51 (l. 119–169) |
| L-03 | `CondicionalQ.lean` l. 17, header | Calls `aligned_cover_iff` "Theorem 15"; per component that also needs `coverage_iff`, and Appendix A labels Theorem 15 a paper proof |
| L-05 | `UnificacionCat.lean` l. 175, `blanket_vs_broadcast` | The docstring reads as a characterization; the statement is one instance, as Appendix A says |
| L-08 | `IntentoSu.lean` l. 129, `oi_residual` | The docstring mentions Adm, which is not a hypothesis; the statement is stronger than the comment |
| L-10 | `GaussConexion.lean` l. 2, header | Claims more connections than the file covers; (iii) and (iv) rest on theorems of other files |
| L-11 | `PistasUnificacion.lean` l. 12, header | `n4_count` covers n = 4 only, and the theorems for every n ≥ 4 (l. 100–122) are not mentioned; Rob alone does not provide the pair of Proposition 17(i) |
| L-12 | `CondicionalQ.lean` l. 595, `conditional_discharge_nonvacuous` | Does not record the descent premise `hinv`, so O is witnessed only for a trivial relation |
| L-14 | `UnificacionCat.lean` l. 84–90, `PistasUnificacion.lean` l. 6–8, `FiltracionCociente.lean` l. 5, status comments | Out of date: the paper now labels Lemma 29 and Theorem 36 [A][M] (`UnificacionCat.lean` cites Lemma 29 only) |
| L-V01 | `IntentoSu.lean` l. 152, section heading | "Kernel-checked by decide": one of the eight countermodels uses `decide` |
| L-V02 | `CondicionalQ.lean` l. 141, `Sq_pointed` | Proves only that the bridge gives S_q, with `hAdm` unused; the half of "exactly" that needs Adm is not stated |
| L-V03 | `UnificacionCat.lean` l. 13, header | Calls η "a natural transformation between the projections"; it is a map between their codomains |

Two more findings did not survive as defects:
- **L-09** is informational. With equality as the isomorphism relation, `cm1_OI` and
  `cm1_Adm` hold for every function; the docstring and the paper describe that model.
- **L-13** was refuted.

**`lean-mathlib/`: 1 minor, 20 nits.**

| Id | Where | Finding |
|---|---|---|
| M2-02 (minor) | `FrontierReal.lean` l. 375, `b_needs_transitivity` | The statement exhibits one reflexive, antisymmetric, non-transitive relation for which (b) fails. Read as "transitivity is necessary", the name contradicts `b_holds_succ3` (l. 532) |
| M1-01 | `Scaling.lean` l. 218, `JS` | A factor-2 clash between the docstring's notation and the paper's f |
| M1-02 | `Scaling.lean` l. 626, `Jt_strictMono`; l. 460, `resid_incr` | The docstrings state a range without the convergence premise; on [0, ∞) the claims are false for Lean's `Jt` and `Rt` (`not_monotone_on_Ici`) |
| M1-03, M1-04 | `Scaling.lean` l. 1464, 1470, `wmin_smul`, `wmin_Acoup` | Cite a "remark" of Proposition 52; the claim is the proposition's last sentence |
| M1-05 | `ExamplesScaling.lean` l. 61, `A1` | "Spectral radius 2" is stated in a comment and not proved |
| M1-06 | `Scaling.lean` l. 52, header | Misstates the paper's convention for n ≤ 1 (Remark 30 uses +∞ for n = 1 only) |
| M1-V01 | `Scaling.lean` l. 846, `Qb_mono` | Called "the finite-difference form of eq:S-identity"; the statement, Q(c₂) − Q(c₁) ⪰ (c₂ − c₁)² E, is a finite-difference substitute for its consequence Q′ ≻ 0 |
| M1-V02 | `ExamplesScaling.lean` l. 150, `not_summableAt_A1` | "(0,0) entries ≥ 2": the entry for j = 0 is 1 |
| M2-01 | `Bridge.lean` l. 78, `Jt_pos_of_connected` | The docstring's range "[0, 1/spr(A))" includes t = 0, where the conclusion is false; the statement assumes t > 0 |
| M2-03, M2-04 | `LemmaJ.lean` l. 471, `lemmaJ_stationary`; `Bridge.lean` l. 115, `lemmaJ_spr` | Labelled "Lemma J", but they state only its equivalence clause |
| M2-05 | `LemmaJ.lean` l. 20 and 71, `J` | J = w_min = 0 for n ≤ 1 (an empty infimum) is not mentioned; Remark 30 uses +∞ for n = 1. Every affected theorem assumes n ≥ 2 |
| M2-06 | `LemmaJ.lean` l. 586, `exists_minimizer` | Quotes as the paper's a sentence the paper does not contain; the statement is faithful and more general |
| M2-07, M2-08, M2-09 | `Core.lean` l. 138, `exists_whitening`; `FrontierReal.lean` l. 124, 242 | The docstrings describe a witness that the statement does not specify |
| M2-10 | `FrontierReal.lean` l. 328, `empty_domain_convention` | Stated only for D = Empty and K = Unit |
| M2-11 | `FrontierReal.lean` l. 342, `mono_pos` | "Nonempty paths": the statement covers every chain, including the empty one |
| M2-12 | `FrontierReal.lean` l. 510, `succ3` | The docstring's "b = a + 1" reads with wrap-around in `Fin 3`; the definition has none |
| M2-V01 | `ExamplesLemmaJ.lean` l. 97, an example | The docstring claims both bounds; only the lower one is stated |

**`lean-obligations/`, new in version 1.3.** Two agents reviewed the two files, and the
changes they found necessary are made:
- **`Statements.lean`.** 18 findings, checked by a verifier: 14 confirmed and 4 in part.
  They covered faithfulness to the manuscript, coverage, citations and wording. None
  concerned compilation. As a result:
  - three statements were added: full-invariant sufficiency, the absence anchor, and
    `d_u` as a coordinate of `d_q`;
  - the list of what is not formalized was completed;
  - several docstrings were corrected.
- **`Results.lean`.** 19 findings: 6 minor, 13 nits.
  - **Compilation.** Two constructs had no precedent among the files of the archive that
    compile with Lean 4.24.0: `Quot.inductionOn` and `xor`. The reviewer judged a failure
    unlikely, but both were replaced. The replacement of the first failed at the first
    compilation, and the motive is now passed explicitly to `@Quot.ind` (section 3).
  - **Other changes.** Several cross-references were reworded, three citations corrected,
    and one countermodel made non-vacuous.
  - **Additions.** Two results of the manuscript proved there on paper only were added:
    `threshold_refuting_direction` and `threshold_converse_fails`.

## 6. Lean files of the author outside the archive

These files are not in the archive. Each was read in full against the manuscript of Q
v5.2.5. The run of section 3 also compiled them, with Lean 4.24.0, as extra files
recorded by name and SHA-256 only.

**`ReduccionQ.lean`.** 130 lines, SHA-256 `92191735…9a68`. It is the file of the
author's local commit `c282913` ("v1.3: binary reduction of A9-U to TL"), which is not
on GitHub. The author compiled it with Lean 4.36.0: exit code 0, no `sorry`, only
standard axioms. Its header names Lean 4.24.0, and it also compiles with Lean 4.24.0
(section 3): exit 0, and its four theorems use standard axioms only.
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
no `sorry`, standard axioms or none. It also compiles with Lean 4.24.0 (section 3): exit
0, and of its 15 theorems 10 use no axiom and 5 use standard axioms.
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

**`QBridgePhysicalRoutes.lean`.** 446 lines, SHA-256 `3a5858bf…a97c`. It imports
Mathlib, and its own header says it was not compiled. **It does not compile with Lean
4.24.0 and Mathlib v4.24.0** (section 3). There are 27 errors:
- universe constraints that cannot be solved, in the categorical part (l. 209–240);
- instances that cannot be synthesized and unknown identifiers (l. 240–305);
- induction alternatives with the wrong number of variables (l. 337 and 346).

Lines 1–208, which contain the kernel of version 3.9.1, raise no error.
- The mathematics read is correct, and agrees with the manuscript (l. 8761–8763; the
  reversal of Proposition `prop:v391-reversal`, l. 1651).
- The physical routes are conditional. That the chains cover the fibres
  (`covers_fibers`) and that each step preserves the lived value
  (`preserves_value`, `local_nondecrease`) enter as hypotheses. The file says so: "A
  proposed route, not a proved physical or phenomenal principle". The name
  `original_unity_bridge_of_route` can be read as a proof of the original bridge, which
  the theorem does not give.

**Lean blocks of a conversation of the author with another AI system (Perplexity).** The conversation was held after version 1.2 and was about Q, not about the paper; no file of this archive is taken from it. Two of the three blocks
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

## 7. What this audit does not establish

A compilation checks that each proof proves its statement. Section 5 checks that each
statement is what its name and comment say. Neither checks that a premise holds: Lean
checks logical form, never the physical or phenomenal premises (manuscript, l. 13308 and
l. 12639–12640). No file audited here demonstrates or refutes original Q.
