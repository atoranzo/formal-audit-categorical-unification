# lean-obligations: the open obligations of original Q as named Lean statements

**Status, 2 December 2026.** Written by an AI assistant (Claude Code) at the author's
request. The author has not yet reviewed it, and it has **not yet been compiled**,
because no Lean toolchain could be installed where it was written. Until it is compiled,
nothing below is machine-checked. Version 1.2 of the archive does not include this
directory, and its labels [L] and [M] do not cover it.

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
| `OrderClause`, `B_lt` | the order clause B_<: `Φ(s) < Φ(t) ⟹ u(s) ≤ u(t)` | l. 8758–8759 |
| `A9U`, `A9U_of` | A9–U: S_u with B_< | l. 12493 |
| `A9UNonStrict` | the non-strict implication `Φ(s) ≤ Φ(t) ⟹ u(s) ≤ u(t)` | l. 8761–8763, 12493–12494 |
| `PhysicalEquivalence` | ∼_Δ is an equivalence relation, fixed independently | l. 9401–9402 |
| `ConditionF` | F: equivalent realizations have equal inputs | l. 9427–9431 |
| `ConditionO` | O: equivalent realizations have the same object | l. 8978–8982, 9442–9443 |
| `ObjectDescent` | a unique `Q₀` on the quotient with `Q₀ ∘ π = e` | l. 8985–8987, 9444–9446 |
| `JointAdmissibility`, `JointAdmissibilityBetween`, `CandidateAdmissibility` | the tuples lie in ℰ_adm | l. 4034–4044 |
| `JointSatisfiability` | one structure satisfies all restrictions at once | l. 4047–4057 |
| `PreservesIdentities`, `PreservesComposites` | the process equations for identities and composites | l. 9484–9488 |
| `Admissible`, `LSS`, `OI` | hypotheses of the conditional results, independent of Q and contested; not obligations of Q | l. 11937–11941, 13155–13196 |
| `TwoValued`, `ThresholdLaw`, `MixedFibre` | the setting and the conclusion of the threshold reduction | l. 13242–13244 |

The domain D_0 is the type `D`, and every input and component is an arbitrary map. The
author has not chosen D_0, the grain γ, the instance of Φ_Q, the reading of 𝒞, the types
of A and R, ∼_Δ or ℰ_adm (l. 12602–12631), and none of them is chosen here.

**Not formalized:**
- the relations R_op between parallel physical paths, the presented category and the
  induced functor (l. 9481–9518);
- the adequacy of the quotient and of the junction;
- process sufficiency;
- the conceptual premises UT, B_ψ^pres and N.

## The results

Each result below is a logical consequence of the premises written in its statement.

| Theorem in `Results.lean` | What it says | Already in |
|---|---|---|
| `sufficient_iff_factors`, `factor_unique_on_image` | sufficiency is factorization through the input, with a factor unique on the image (the fibre tautology) | `CondicionalQ.suff_iff_factor`; `QBridge.factors_iff_fiberConstant` |
| `A9U_iff_nonStrict`, `A9U_of_iff_nonStrict` | S ∧ B_< is the non-strict implication, if `≤` on Φ-values is "`<` or `=`" and `≤` on degrees is reflexive and antisymmetric | `CondicionalQ.suff_and_B_iff_nonstrict` |
| `threshold_i` … `threshold_iv`, `threshold_iv_attained` | the four parts of the threshold reduction, for a two-valued degree, with the order premises explicit | (iii) for integers: `ReduccionQ.A9U_iff_TL_binary`; (i), (ii) and (iv): in no other Lean file of this archive |
| `binary_reduction_int` | for integer Φ and a 0/1 degree, the non-strict implication is the threshold law | `ReduccionQ.A9U_iff_TL_binary` |
| `coverage_iff`, `envelope` | premises "x respects R" imply S_d iff ker d ⊆ ⟨R⟩; premises confined to an envelope cannot cover a pair outside it | `CondicionalQ.coverage_iff`; `IntentoSu.entails_Su_iff` |
| `no_entailment_if_insensitive` | a premise base that tolerates a change at one state of a fibre does not imply S_d | `QBridge.no_entailment_if_insensitive` |
| `bridge_independent_of_three_premises` | three particular premises neither imply nor refute S_u in a four-state model | `QBridge.bridge_independent` |
| `adm_and_oi_do_not_give_Su` | admissibility and OI hold and S_u fails | `IntentoSu.cm1_not_Su` |
| `conditionO_of_P_F`, `conditionO_iff_objectDescent` | P and F give O; O is object descent | `CondicionalQ.descent_of_suff`, `CondicionalQ.descent_iff_factor` |
| `jointAdmissibility_of_assignment`, `separate_nonemptiness_insufficient` | two remarks of the manuscript on joint admissibility and joint satisfiability | in no other Lean file of this archive |

`QBridge.lean` and `ReduccionQ.lean` are files of the author outside this archive. The
first was compiled with Lean 4.35.0, the second with Lean 4.36.0. `../audit/LEAN_AUDIT.md`
records what each of them states.

The threshold results need a two-valued degree, that is, the premise N and the absence
anchor u_⊥ < u_max, and the manuscript adopts neither (l. 13248, 13317). With a graded
degree, the threshold law is not equivalent to A9–U.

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

The expected outputs are recorded after the first compilation. Until then the script
ends with exit code 2 and the message that no expected output is recorded yet.

`python3 ../audit/audit_lean.py` runs this check together with the checks of the rest
of the archive, and prints the axioms of every theorem.
