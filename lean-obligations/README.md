# lean-obligations: the open obligations of original Q as named Lean statements

**Status.** Written on 2 December 2026 by an AI assistant (Claude Code) at the
author's request; the author has not yet reviewed it.
- **Compilation.** The same day both files compiled with Lean 4.24.0 on the author's
  machine, with no error and no warning.
- **Axioms.** Of the 22 theorems, 14 use no axiom, 7 use `propext`, `Classical.choice`
  and `Quot.sound`, and one uses `Quot.sound` only.
- **Expected outputs.** They are recorded in `expected/`.
- **Scope.** This directory is new in version 1.3 of the archive. The paper does not use
  it, and its labels [L] and [M] do not cover it.

`../audit/LEAN_AUDIT.md` reports the compilation.

## What it is

A Lean 4 project, in core Lean 4.24.0 without Mathlib, with two files:

- `QObligations/Statements.lean` states the obligations of original Q as named
  propositions. Their source is the manuscript of Q, version 5.2.5
  (`Q_preprint_v5_2_5.tex`, SHA-256 `a622f56a05fb8badd3af241536ee7563dafcde88d37be934f52a9e1c988ddddf`),
  and each statement cites its lines.
  - The file contains definitions only: nothing in it is proved, assumed or adopted.
  - Writing an obligation down says nothing about whether it holds.
- `QObligations/Results.lean` proves what can be proved about those statements. Every
  premise of every theorem is in its statement.

Keeping the statements apart from the results lets a reader check what is claimed
without reading any proof. It also shows at a glance what is stated and what is proved.

Neither file demonstrates or refutes original Q. The manuscript records every one of
these obligations as open (l. 12632–12635). Lean checks logical form, never the physical
or phenomenal premises (l. 12639–12640).

## The statements

| Name in `Statements.lean` | Obligation or hypothesis | Manuscript |
|---|---|---|
| `S_c`, `S_q`, `S_u`, `S_τ`, `S_σ` | the five component sufficiencies `d_j(s) = d_j(t) ⟹ e_j(s) = e_j(t)` | l. 1548–1550, 8961–8962, 9418–9423 |
| `ConditionP` | all five together (hypotheses P) | l. 9418–9423 |
| `FullInvariantSufficiency` | equal values of the whole input tuple give the same object; implied by P, not equivalent to it | l. 13271, 13302, 1552 |
| `OrderClause`, `B_lt` | the order clause B_<: `Φ(s) < Φ(t) ⟹ u(s) ≤ u(t)` | l. 8758–8759 |
| `A9U`, `A9U_of` | A9–U: S_u with B_< | l. 12493 |
| `A9UNonStrict` | the non-strict implication `Φ(s) ≤ Φ(t) ⟹ u(s) ≤ u(t)` | l. 8761–8763, 12493–12494 |
| `PhysicalEquivalence` | ∼_Δ is an equivalence relation, fixed independently | l. 9401–9402 |
| `ConditionF` | F: equivalent realizations have equal inputs | l. 9427–9431 |
| `ConditionO` | O: equivalent realizations have the same object | l. 8978–8982, 9442–9443 |
| `ObjectDescent` | a unique `Q₀` on the quotient with `Q₀ ∘ π = e` | l. 8985–8987, 9445–9447 |
| `JointAdmissibility`, `JointAdmissibilityBetween`, `CandidateAdmissibility` | the tuples lie in ℰ_adm | l. 4034–4044 |
| `JointSatisfiability` | one structure satisfies all restrictions at once | l. 4047–4057 |
| `PreservesIdentities`, `PreservesComposites` | the process equations for identities and composites | l. 9484–9488 |
| `Admissible`, `LSS`, `OI` | hypotheses of the conditional results, not obligations of Q; LSS and OI are independent of Q and contested | l. 11937–11941, 12581–12582, 13155–13196 |
| `UnityInputInQualityInput` | `d_u = Φ` is a coordinate of `d_q = (Φ, 𝒞)`: fixed data, not an obligation | l. 548–552, 1544 |
| `TwoValued`, `ThresholdLaw`, `MixedFibre` | the two-valued degree of the threshold reduction and the notions of its parts | l. 13242–13244, 13248 |
| `AbsenceAnchor` | every non-conscious realization has a smaller degree than every conscious one; not adopted | l. 13447, 13452 |

The domain D_0 is the type `D`, and every input and component is an arbitrary map. The
author has not taken the decisions of l. 12602–12631, among them D_0, the grain γ, the
instance of Φ_Q, the reading of 𝒞, the specification of W_GW, the types of A and R, ∼_Δ
and ℰ_adm. None is taken here, except that S_u and B_< quantify over the whole domain:
the manuscript's literal reading of one bridge for all bearers (l. 12491–12493), which
decision (7) leaves to the author (l. 12624).

**Not formalized:**
- the relations R_op between parallel physical paths, the presented category and the
  induced functor (l. 9481–9534);
- the junction requirement `ker b ⊆ ≈` and process-level sufficiency, which have a
  precise form but whose maps the manuscript does not supply (l. 9886–9889, 3169–3172,
  10308–10313);
- the adequacy of the quotient and of the original junction states and outputs;
- requirements on how ∼_Δ, ℰ_adm and R_op are chosen, which are not properties of given
  maps;
- the joint admissibility of the process images;
- the nonemptiness of the domain;
- A14–U, whose content is not available;
- the conceptual premises UT, B_ψ^pres, N and CP.

## The results

Each result below is a logical consequence of the premises written in its statement.

| Theorem in `Results.lean` | What it says | Already in |
|---|---|---|
| `sufficient_iff_factors`, `factor_unique_on_image` | sufficiency is factorization through the input, with a factor unique on the image (the fibre tautology) | `CondicionalQ.suff_iff_factor` and `CondicionalQ.factor_unique_on_image` (same statements); `QBridge.factors_iff_fiberConstant` and `UnificacionCat.nat_iff_functional` (equivalent forms) |
| `A9U_iff_nonStrict`, `A9U_of_iff_nonStrict` | S ∧ B_< is the non-strict implication, if `≤` on Φ-values is "`<` or `=`" and `≤` on degrees is reflexive and antisymmetric | the same argument as `CondicionalQ.suff_and_B_iff_nonstrict`, which has other premises on the orders |
| `threshold_i` … `threshold_iv`, `threshold_iv_attained` | the four parts of the threshold reduction, for a two-valued degree, with the order premises explicit | in no other Lean file of this archive |
| `binary_reduction_int` | for integer Φ and a 0/1 degree, the non-strict implication is the threshold law: part (iii) combined with `A9U_iff_nonStrict` | `ReduccionQ.A9U_iff_TL_binary` |
| `threshold_refuting_direction`, `threshold_converse_fails` | with the absence anchor, S ∧ B_< gives the threshold law for any degree; for a degree that is not two-valued the converse fails | in no other Lean file of this archive (Proposition `prop:v410a-anchor`, proved in the manuscript on paper only) |
| `coverage_iff`, `envelope` | premises "x respects R" imply S_d iff ker d ⊆ ⟨R⟩; premises confined to an envelope cannot cover a pair outside it | `coverage_iff`: `CondicionalQ.coverage_iff` (same statement) and `IntentoSu.entails_Su_iff` (a variant over every type of values); `envelope`: in no other Lean file of this archive |
| `no_entailment_if_insensitive` | premises satisfied by an assignment that breaks S_d at one pair do not imply S_d | `QBridge.no_entailment_if_insensitive` |
| `bridge_independent_of_three_premises` | three particular premises neither imply nor refute S_u in a four-state model | `QBridge.bridge_independent` |
| `adm_and_oi_do_not_give_Su` | admissibility and OI hold for an isomorphism relation that relates two of three realizations, and S_u fails at a non-isomorphic pair | `IntentoSu.cm1_not_Su`, with equality as the isomorphism relation, for which admissibility and OI hold for every function |
| `conditionO_of_P_F`, `conditionO_iff_objectDescent` | P and F give O; O is object descent | `CondicionalQ.descent_of_suff`, `CondicionalQ.descent_iff_factor` |
| `jointAdmissibility_of_assignment`, `separate_nonemptiness_insufficient` | two remarks of the manuscript on joint admissibility and joint satisfiability | in no other Lean file of this archive |

`QBridge.lean` and `ReduccionQ.lean` are files of the author outside this archive. The
first was compiled with Lean 4.35.0, the second with Lean 4.36.0. `../audit/LEAN_AUDIT.md`
records what each of them states.

Parts (i)–(iv) of the threshold reduction need a two-valued degree, that is, N together
with u_⊥ < u_max (l. 13248, 13317). The manuscript adopts neither N (l. 13234, 13315)
nor the absence anchor (l. 13248, 13452). With the anchor, S ∧ B_< gives the threshold
law for any degree; without two values, the converse fails.

## How to check it

```bash
bash verify_obligations.sh
```

The script needs `lake`, installed with elan; `lean-toolchain` selects Lean 4.24.0. It
runs three checks:
- it scans both files for forbidden constructs, and checks that `Statements.lean`
  contains definitions only;
- it runs `lake build`;
- it compares the output of each file with `expected/`.

The expected outputs in `expected/` are those of the first successful compilation with Lean
4.24.0, at commit `780b6b1` on 2 December 2026; an earlier compilation failed in one theorem
(`../audit/LEAN_AUDIT.md`, section 3). If they are missing, the script ends with exit code 2
and says so.

`python3 ../audit/audit_lean.py` runs this check together with the checks of the rest
of the archive, and prints the axioms of every theorem.
