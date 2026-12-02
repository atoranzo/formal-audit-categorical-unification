import QObligations.Statements

/-!
# Results.lean — what is proved about the statements of `Statements.lean`, with every
# premise in the statement

Status: written on 2 December 2026 by an AI assistant (Claude Code) at the author's
request, and not yet reviewed by the author. Compiled the same day with Lean 4.24.0 on
the author's machine (`audit/LEAN_AUDIT.md` of this archive).

Lean 4 core (4.24.0), no Mathlib. Every theorem here is a logical consequence of the
premises written in its statement. No physical or phenomenal premise is justified here,
and no result here demonstrates or refutes original Q, whose obligations the manuscript
of Q, version 5.2.5, records as open (l. 12632–12635). "l. N" is a line of that
manuscript (see `Statements.lean`).

Where the same result, or an equivalent form of it, already exists, the docstring names
it: in this archive (`lean/CondicionalQ.lean`, `lean/IntentoSu.lean` and
`lean/UnificacionCat.lean`, compiled with Lean 4.24.0) or in two files of the author
outside it (`QBridge.lean`, compiled with Lean 4.35.0 according to the author's log of
22 October 2026, and `ReduccionQ.lean`, compiled with Lean 4.36.0 according to the
author's check report, although its header names Lean 4.24.0). The proofs of
`sufficient_iff_factors`, `factor_unique_on_image`, `respects_eqv` and `coverage_iff`
repeat those of `CondicionalQ.lean` and `IntentoSu.lean`, and those of
`A9U_iff_nonStrict`, `conditionO_of_P_F` and the converse half of
`conditionO_iff_objectDescent` follow their pattern. The other proofs are new, and some
use constructs that no file of this archive compiled with Lean 4.24.0 uses.

Contents
1. Factorization (the "fibre tautology"): sufficiency is factorization through the input.
2. A9–U: S_u ∧ B_< is the non-strict implication, under order premises on the values.
3. The threshold reduction (Theorem `thm:v400-threshold`), parts (i)–(iv), for a
   two-valued degree; the binary integer case of `ReduccionQ.lean`; and the refuting
   direction for any degree under the absence anchor (Proposition `prop:v410a-anchor`).
4. Coverage and envelopes (Lemma `v525-obl-cover`), and independence relative to a
   premise base (`QBridge.lean`, `IntentoSu.lean`).
5. Objects: P and F give O (Theorem `thm:v522-full-O`); O is object descent
   (Proposition `prop:v521-object`).
6. Two remarks of the manuscript on joint admissibility and joint satisfiability.
Nothing is proved here about the process obligations.
-/

namespace QObligations

open Classical

/-! ## 1. Factorization -/

/-- `v` is a value of `d`: it lies in the image `d(D)`. -/
def InImage {D I : Type} (d : D → I) (v : I) : Prop :=
  ∃ s : D, d s = v

/-- **Factorization (the fibre tautology).** For values in a type with an element `x₀`,
`d` is sufficient for `x` (`Sufficient d x`: equal values of `d` give equal values of
`x`) iff `x = h ∘ d` for some `h`. Up to names it is `CondicionalQ.suff_iff_factor`;
`QBridge.factors_iff_fiberConstant` and `UnificacionCat.nat_iff_functional` are
equivalent forms, with the sides of the iff swapped and `[Inhabited _]` in place of
`x₀`. The factor built in the proof is the one the manuscript uses for the component
factors `f_j : d_j(D) → E_j` (l. 9465–9470), extended by `x₀` outside the image of `d`.
It says nothing about which factor is adequate, nor about monotonicity or calibration. -/
theorem sufficient_iff_factors {D I X : Type} (x₀ : X) (d : D → I) (x : D → X) :
    Sufficient d x ↔ ∃ h : I → X, ∀ s : D, x s = h (d s) := by
  constructor
  · intro hS
    refine ⟨fun v => if hv : InImage d v then x (Classical.choose hv) else x₀, ?_⟩
    intro s
    have hv : InImage d (d s) := ⟨s, rfl⟩
    show x s = (if hv : InImage d (d s) then x (Classical.choose hv) else x₀)
    rw [dif_pos hv]
    exact hS _ _ (Classical.choose_spec hv).symm
  · intro hfac s t hst
    obtain ⟨h, hf⟩ := hfac
    rw [hf s, hf t, hst]

/-- The factor is unique on the image of `d` ("any factor must have that value",
l. 9467–9468); off the image it is arbitrary. The same statement is
`CondicionalQ.factor_unique_on_image`. -/
theorem factor_unique_on_image {D I X : Type} (d : D → I) (x : D → X) (h h' : I → X)
    (hf : ∀ s : D, x s = h (d s)) (hf' : ∀ s : D, x s = h' (d s)) :
    ∀ v : I, InImage d v → h v = h' v := by
  intro v hv
  obtain ⟨s, hs⟩ := hv
  rw [← hs, ← hf s, ← hf' s]

/-! ## 2. A9–U and the non-strict implication -/

/-- **A9–U is the non-strict implication**, under three order premises: on descriptor
values `a ≤ b` means `a < b ∨ a = b`, and on degrees `≤` is reflexive and antisymmetric.
Then S ∧ B_< holds iff `Φ(s) ≤ Φ(t) ⟹ u(s) ≤ u(t)` (l. 8761–8763, 12493–12494). The
premises hold for the integers (proved inside `binary_reduction_int`) and for the real
numbers (not proved here: that needs Mathlib). Without antisymmetry on degrees the
direction to S can fail; that countermodel is not formalized here. The same argument is
`CondicionalQ.suff_and_B_iff_nonstrict`, stated there for degrees in a `Scale` (a
partial order with two strictly ordered elements) and with `≤` on descriptor values
written as "`lt` or `=`". `ReduccionQ.A9U_iff_Su_and_B` is the integer case; there the
name `A9U` denotes the non-strict form. -/
theorem A9U_iff_nonStrict {D V U : Type} [LT V] [LE V] [LE U]
    (hV : ∀ a b : V, a ≤ b ↔ (a < b ∨ a = b))
    (hUrefl : ∀ x : U, x ≤ x) (hUanti : ∀ x y : U, x ≤ y → y ≤ x → x = y)
    (Φ : D → V) (u : D → U) :
    A9U Φ u ↔ A9UNonStrict Φ u := by
  constructor
  · intro h
    obtain ⟨hS, hB⟩ := h
    intro s t hle
    cases (hV (Φ s) (Φ t)).mp hle with
    | inl hlt => exact hB s t hlt
    | inr heq =>
      rw [hS s t heq]
      exact hUrefl (u t)
  · intro h
    show Sufficient Φ u ∧ OrderClause Φ u
    refine ⟨?_, ?_⟩
    · intro s t heq
      exact hUanti _ _ (h s t ((hV _ _).mpr (Or.inr heq)))
        (h t s ((hV _ _).mpr (Or.inr heq.symm)))
    · intro s t hlt
      exact h s t ((hV _ _).mpr (Or.inl hlt))

/-- The same equivalence for the data of Q: A9–U (S_u with B_<) is the non-strict
implication for `d_u = Φ_Q` and `u`, under the same order premises. -/
theorem A9U_of_iff_nonStrict {D : Type} (Q : Data D) [LT Q.InU] [LE Q.InU] [LE Q.OutU]
    (hV : ∀ a b : Q.InU, a ≤ b ↔ (a < b ∨ a = b))
    (hUrefl : ∀ x : Q.OutU, x ≤ x) (hUanti : ∀ x y : Q.OutU, x ≤ y → y ≤ x → x = y) :
    A9U_of Q ↔ A9UNonStrict Q.dU Q.u :=
  A9U_iff_nonStrict hV hUrefl hUanti Q.dU Q.u

/-! ## 3. The threshold reduction (Theorem `thm:v400-threshold`, l. 13242–13244)

The degree is two-valued: `u_max` on conscious realizations, `u_⊥` on the others. The
manuscript adds that this reading needs N together with `u_⊥ < u_max` (l. 13248,
13317); it adopts neither N (l. 13234, 13315) nor the absence anchor (l. 13248, 13452). Here the premises on the orders are explicit:
descriptor values carry a strict total order (irreflexive, transitive, trichotomous),
and on degrees `≤` is reflexive with `u_⊥ ≤ u_max` and not `u_max ≤ u_⊥`. -/

/-- **Threshold reduction (i).** For a two-valued degree with `u_⊥ ≠ u_max`, S holds iff
no descriptor fibre contains both a conscious and a non-conscious realization. -/
theorem threshold_i {D V U : Type} (Φ : D → V) (u : D → U) (cons : D → Prop)
    (uMax uBot : U) (h2 : TwoValued u cons uMax uBot) (hne : uBot ≠ uMax) :
    Sufficient Φ u ↔ ∀ s t : D, cons s → ¬ cons t → Φ s ≠ Φ t := by
  constructor
  · intro hS s t hs ht heq
    have h3 : u s = u t := hS s t heq
    rw [(h2 s).1 hs, (h2 t).2 ht] at h3
    exact hne h3.symm
  · intro hsep s t heq
    by_cases hs : cons s
    · by_cases ht : cons t
      · rw [(h2 s).1 hs, (h2 t).1 ht]
      · exact absurd heq (hsep s t hs ht)
    · by_cases ht : cons t
      · exact absurd heq.symm (hsep t s ht hs)
      · rw [(h2 s).2 hs, (h2 t).2 ht]

/-- **Threshold reduction (ii).** B_< holds iff `Φ(t) ≤ Φ(s)`, written
`Φ t < Φ s ∨ Φ t = Φ s`, for every conscious `s` and non-conscious `t`. -/
theorem threshold_ii {D V U : Type} [LT V] [LE U] (Φ : D → V) (u : D → U)
    (cons : D → Prop) (uMax uBot : U) (h2 : TwoValued u cons uMax uBot)
    (hirr : ∀ a : V, ¬ a < a) (htrans : ∀ a b c : V, a < b → b < c → a < c)
    (htri : ∀ a b : V, a < b ∨ a = b ∨ b < a)
    (hrefl : ∀ x : U, x ≤ x) (hle : uBot ≤ uMax) (hnle : ¬ uMax ≤ uBot) :
    OrderClause Φ u ↔ ∀ s t : D, cons s → ¬ cons t → (Φ t < Φ s ∨ Φ t = Φ s) := by
  constructor
  · intro hB s t hs ht
    rcases htri (Φ s) (Φ t) with hlt | heq | hgt
    · exfalso
      have h3 : u s ≤ u t := hB s t hlt
      rw [(h2 s).1 hs, (h2 t).2 ht] at h3
      exact hnle h3
    · exact Or.inr heq.symm
    · exact Or.inl hgt
  · intro hsep s t hlt
    by_cases hs : cons s
    · by_cases ht : cons t
      · rw [(h2 s).1 hs, (h2 t).1 ht]
        exact hrefl uMax
      · exfalso
        rcases hsep s t hs ht with hlt' | heq
        · exact hirr (Φ s) (htrans _ _ _ hlt hlt')
        · rw [heq] at hlt
          exact hirr (Φ s) hlt
    · by_cases ht : cons t
      · rw [(h2 s).2 hs, (h2 t).1 ht]
        exact hle
      · rw [(h2 s).2 hs, (h2 t).2 ht]
        exact hrefl uBot

/-- **Threshold reduction (iii).** S ∧ B_< (that is, A9–U) holds iff the threshold law
TL holds: every conscious realization has a larger descriptor value than every
non-conscious one. `ReduccionQ.A9U_iff_TL_binary`, whose `A9U` is the non-strict
implication, is the case of integer values and a 0/1 degree of this result combined with
`A9U_iff_nonStrict`; that combination is `binary_reduction_int` below. -/
theorem threshold_iii {D V U : Type} [LT V] [LE U] (Φ : D → V) (u : D → U)
    (cons : D → Prop) (uMax uBot : U) (h2 : TwoValued u cons uMax uBot)
    (hirr : ∀ a : V, ¬ a < a) (htrans : ∀ a b c : V, a < b → b < c → a < c)
    (htri : ∀ a b : V, a < b ∨ a = b ∨ b < a)
    (hrefl : ∀ x : U, x ≤ x) (hle : uBot ≤ uMax) (hnle : ¬ uMax ≤ uBot) :
    A9U Φ u ↔ ThresholdLaw Φ cons := by
  have hne : uBot ≠ uMax := by
    intro h
    apply hnle
    rw [h]
    exact hrefl uMax
  have hi := threshold_i Φ u cons uMax uBot h2 hne
  have hii := threshold_ii Φ u cons uMax uBot h2 hirr htrans htri hrefl hle hnle
  constructor
  · intro hA s t hs ht
    obtain ⟨hS, hB⟩ := hA
    rcases (hii.mp hB) s t hs ht with hlt | heq
    · exact hlt
    · exact absurd heq.symm ((hi.mp hS) s t hs ht)
  · intro hTL
    show Sufficient Φ u ∧ OrderClause Φ u
    refine ⟨hi.mpr ?_, hii.mpr ?_⟩
    · intro s t hs ht heq
      have hlt : Φ t < Φ s := hTL s t hs ht
      rw [heq] at hlt
      exact hirr (Φ t) hlt
    · intro s t hs ht
      exact Or.inl (hTL s t hs ht)

/-- **Threshold reduction (iv).** B_< alone leaves at most one mixed fibre: two
descriptor values that are each taken by a conscious and by a non-conscious realization
are equal. -/
theorem threshold_iv {D V U : Type} [LT V] [LE U] (Φ : D → V) (u : D → U)
    (cons : D → Prop) (uMax uBot : U) (h2 : TwoValued u cons uMax uBot)
    (htri : ∀ a b : V, a < b ∨ a = b ∨ b < a) (hnle : ¬ uMax ≤ uBot)
    (hB : OrderClause Φ u) :
    ∀ a b : V, MixedFibre Φ cons a → MixedFibre Φ cons b → a = b := by
  intro a b ha hb
  obtain ⟨⟨s, hs, hsa⟩, ⟨t, ht, hta⟩⟩ := ha
  obtain ⟨⟨s', hs', hsb⟩, ⟨t', ht', htb⟩⟩ := hb
  rcases htri a b with hlt | heq | hgt
  · exfalso
    have hst : Φ s < Φ t' := by
      rw [hsa, htb]
      exact hlt
    have h3 : u s ≤ u t' := hB s t' hst
    rw [(h2 s).1 hs, (h2 t').2 ht'] at h3
    exact hnle h3
  · exact heq
  · exfalso
    have hst : Φ s' < Φ t := by
      rw [hsb, hta]
      exact hgt
    have h3 : u s' ≤ u t := hB s' t hst
    rw [(h2 s').1 hs', (h2 t).2 ht] at h3
    exact hnle h3

/-- The bound of (iv) is attained (non-vacuity): with integer values, a constant
descriptor and the degree 1 on `true` and 0 on `false`, the degree is two-valued, B_<
holds, and the one descriptor value is a mixed fibre. -/
theorem threshold_iv_attained :
    TwoValued (fun s : Bool => cond s (1 : Int) 0) (fun s : Bool => s = true) 1 0 ∧
      OrderClause (fun _ : Bool => (0 : Int)) (fun s : Bool => cond s (1 : Int) 0) ∧
      MixedFibre (fun _ : Bool => (0 : Int)) (fun s : Bool => s = true) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    cases s with
    | false => exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    | true => exact ⟨fun _ => rfl, fun h => (h rfl).elim⟩
  · intro s t h
    have h' : (0 : Int) < 0 := h
    exact absurd h' (by decide)
  · exact ⟨⟨true, rfl, rfl⟩, ⟨false, by decide, rfl⟩⟩

/-- **The binary integer case** (`ReduccionQ.A9U_iff_TL_binary`): for integer descriptor
values and a degree equal to 1 on conscious and 0 on non-conscious realizations, the
non-strict implication holds iff TL holds. The order premises of `A9U_iff_nonStrict`
and of `threshold_iii` are proved here for the integers, so the only premises left are
`hc` and `hn`, which make the degree two-valued with the values 1 and 0. The manuscript
says that this reading needs N together with `u_⊥ < u_max` (l. 13248, 13317); here
`u_⊥ < u_max` is the fact `0 < 1`, fixed by the choice of the values, not a premise. The
manuscript adopts neither N (l. 13234, 13315) nor the anchor (l. 13248, 13452). For a
degree that is not two-valued, TL does not give S ∧ B_< (`threshold_converse_fails`). -/
theorem binary_reduction_int {D : Type} (Φ : D → Int) (u : D → Int) (cons : D → Prop)
    (hc : ∀ s : D, cons s → u s = 1) (hn : ∀ s : D, ¬ cons s → u s = 0) :
    A9UNonStrict Φ u ↔ ThresholdLaw Φ cons := by
  have hV : ∀ a b : Int, a ≤ b ↔ (a < b ∨ a = b) := by
    intro a b
    constructor
    · intro h
      by_cases hab : a = b
      · exact Or.inr hab
      · exact Or.inl (by omega)
    · intro h
      cases h with
      | inl h => omega
      | inr h => omega
  have hrefl : ∀ x : Int, x ≤ x := by
    intro x
    omega
  have hanti : ∀ x y : Int, x ≤ y → y ≤ x → x = y := by
    intro x y h1 h2
    omega
  have hirr : ∀ a : Int, ¬ a < a := by
    intro a h
    omega
  have htrans : ∀ a b c : Int, a < b → b < c → a < c := by
    intro a b c h1 h2
    omega
  have htri : ∀ a b : Int, a < b ∨ a = b ∨ b < a := by
    intro a b
    by_cases h1 : a < b
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by omega))
  have h2 : TwoValued u cons 1 0 := by
    intro s
    exact ⟨hc s, hn s⟩
  have hle : (0 : Int) ≤ 1 := by decide
  have hnle : ¬ (1 : Int) ≤ 0 := by decide
  exact (A9U_iff_nonStrict hV hrefl hanti Φ u).symm.trans
    (threshold_iii Φ u cons 1 0 h2 hirr htrans htri hrefl hle hnle)

/-- **The refuting direction of the threshold law** (Proposition `prop:v410a-anchor`,
l. 13446–13448, proved there on paper only). With descriptor values in a strict total
order and the absence anchor (every non-conscious realization has a smaller degree than
every conscious one), S ∧ B_< implies TL, for a degree that need not be two-valued. On
degrees, `<` is irreflexive and `x ≤ y` excludes `y < x`. The manuscript does not adopt
the anchor (l. 13452). -/
theorem threshold_refuting_direction {D V U : Type} [LT V] [LT U] [LE U] (Φ : D → V)
    (u : D → U) (cons : D → Prop) (htri : ∀ a b : V, a < b ∨ a = b ∨ b < a)
    (hirrU : ∀ x : U, ¬ x < x) (hleU : ∀ x y : U, x ≤ y → ¬ y < x)
    (hanchor : AbsenceAnchor u cons) :
    A9U Φ u → ThresholdLaw Φ cons := by
  intro hA s t hs ht
  obtain ⟨hS, hB⟩ := hA
  rcases htri (Φ t) (Φ s) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have h1 : u t = u s := hS t s heq
    have h2 : u t < u s := hanchor s t hs ht
    rw [h1] at h2
    exact hirrU (u s) h2
  · exfalso
    have h1 : u s ≤ u t := hB s t hgt
    exact hleU (u s) (u t) h1 (hanchor s t hs ht)

/-- **The converse fails for a degree that is not two-valued** (l. 13450): two conscious
realizations with equal descriptor values and different degrees satisfy TL, vacuously,
and violate S. -/
theorem threshold_converse_fails :
    ThresholdLaw (fun _ : Bool => (0 : Int)) (fun _ : Bool => True) ∧
      ¬ Sufficient (fun _ : Bool => (0 : Int)) (fun s : Bool => cond s (1 : Int) 0) := by
  constructor
  · intro s t _ ht
    exact absurd trivial ht
  · intro hS
    have h := hS true false rfl
    exact absurd h (by decide)

/-! ## 4. Coverage, envelopes and independence relative to a premise base -/

/-- Equality of a map that respects `R` propagates along the generated equivalence. The
same statement, with the same proof, is `IntentoSu.respects_eqv` and
`CondicionalQ.respects_eqv`. -/
theorem respects_eqv {D X : Type} {R : D → D → Prop} {x : D → X}
    (h : Respects R x) : ∀ a b : D, Eqv R a b → x a = x b := by
  intro a b hab
  induction hab with
  | rel hr => exact h _ _ hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Coverage** (Lemma `v525-obl-cover`(a), l. 11944–11947; the same statement as
`CondicionalQ.coverage_iff`; `IntentoSu.entails_Su_iff` is a variant that quantifies over
every type of values instead of assuming two distinct values).
For values in a type with two distinct elements, the premise "x respects R" implies S_d
for every such `x` iff every fibre of `d` lies in one class of the equivalence
generated by `R`. -/
theorem coverage_iff {D I X : Type} (R : D → D → Prop) (d : D → I) (a b : X)
    (hab : a ≠ b) :
    (∀ x : D → X, Respects R x → Sufficient d x) ↔
      (∀ s t : D, d s = d t → Eqv R s t) := by
  constructor
  · intro h s t hst
    have hresp : Respects R (fun r => if Eqv R t r then a else b) := by
      intro r r' hrr'
      show (if Eqv R t r then a else b) = (if Eqv R t r' then a else b)
      by_cases h1 : Eqv R t r
      · have h2 : Eqv R t r' := Eqv.trans h1 (Eqv.rel hrr')
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ Eqv R t r' := fun h2 => h1 (Eqv.trans h2 (Eqv.symm (Eqv.rel hrr')))
        rw [if_neg h1, if_neg h2]
    have hs : (if Eqv R t s then a else b) = (if Eqv R t t then a else b) :=
      h _ hresp s t hst
    by_cases hts : Eqv R t s
    · exact Eqv.symm hts
    · exfalso
      rw [if_neg hts, if_pos (Eqv.refl t)] at hs
      exact hab hs.symm
  · intro h x hx s t hst
    exact respects_eqv hx s t (h s t hst)

/-- **Envelopes** (Lemma `v525-obl-cover`(b), l. 11947–11949). If every `R`-pair lies in
an equivalence `E` and some pair with equal `d` lies outside `E`, then some `x` respects
`R` and violates S_d: premises confined to an envelope cannot cover a pair outside it. -/
theorem envelope {D I X : Type} (R E : D → D → Prop) (d : D → I) (a b : X)
    (hab : a ≠ b) (hE : Equivalence E) (hRE : ∀ s t : D, R s t → E s t)
    (s t : D) (hd : d s = d t) (hst : ¬ E s t) :
    ∃ x : D → X, Respects R x ∧ ¬ Sufficient d x := by
  refine ⟨fun r => if E s r then a else b, ?_, ?_⟩
  · intro r r' hrr'
    show (if E s r then a else b) = (if E s r' then a else b)
    by_cases h1 : E s r
    · have h2 : E s r' := hE.trans h1 (hRE r r' hrr')
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ E s r' := fun h2 => h1 (hE.trans h2 (hE.symm (hRE r r' hrr')))
      rw [if_neg h1, if_neg h2]
  · intro hS
    have h3 : (if E s s then a else b) = (if E s t then a else b) := hS s t hd
    rw [if_pos (hE.refl s), if_neg hst] at h3
    exact hab h3

/-- **A premise base satisfied by an assignment that breaks S_d at one pair does not
imply S_d** (`QBridge.no_entailment_if_insensitive`, the same statement). Let `s ≠ t`
lie in one fibre of `d`. If `Prem` accepts the assignment that agrees with `x` outside
`t` and takes at `t` a value `e ≠ x s`, then `Prem` does not imply S_d. `Prem x` is not
assumed, and the accepted assignment violates S_d at `(s, t)`: premises satisfied by a
counterexample do not entail the property. The comment of `QBridge.lean` reads this as
"there is no third deductive route"; that reading is not proved, there or here. -/
theorem no_entailment_if_insensitive {D I X : Type} [DecidableEq D] (d : D → I)
    (Prem : (D → X) → Prop) (x : D → X) (s t : D) (hst : s ≠ t) (hd : d s = d t)
    (e : X) (he : e ≠ x s) (hins : Prem (fun r => if r = t then e else x r)) :
    ¬ (∀ w : D → X, Prem w → Sufficient d w) := by
  intro hall
  have h1 : (if s = t then e else x s) = (if t = t then e else x t) :=
    hall _ hins s t hd
  rw [if_neg hst, if_pos rfl] at h1
  exact he h1.symm

/-- The three premises of `QBridge.lean` on an assignment `u` (its `Premises`): `u` is
not constant; it agrees with a reference `r` on a reference domain `Ref`; and it is
equivariant for a dynamics `step` through some map `T`. They are a premise base chosen
in that file; they are not the premises of original Q. -/
structure ThreePremises {S E : Type} (step : S → S) (Ref : S → Prop) (r : S → E)
    (u : S → E) : Prop where
  nonconst : ∃ s t : S, u s ≠ u t
  refAgree : ∀ s : S, Ref s → u s = r s
  equivariant : ∃ T : E → E, ∀ s : S, u (step s) = T (u s)

/-- **Independence of S_u from three premises** (`QBridge.bridge_independent`). In a
model with four states, two bits `(x, z)`, descriptor `Φ(x, z) = x`, dynamics
`(x, z) ↦ (x, ¬z)` and reference `x` on the reference domain `z = false`, the three
premises neither imply S_u nor refute it. The independence is relative to these three
premises. It is not independence from the premises of Q, which the model does not
formalize: B_<, admissibility, LSS, OI, F and O, among others. -/
theorem bridge_independent_of_three_premises :
    ¬ (∀ u : Bool × Bool → Bool,
        ThreePremises (fun s : Bool × Bool => (s.1, !s.2)) (fun s => s.2 = false)
          (fun s => s.1) u →
        Sufficient (fun s : Bool × Bool => s.1) u) ∧
    ¬ (∀ u : Bool × Bool → Bool,
        ThreePremises (fun s : Bool × Bool => (s.1, !s.2)) (fun s => s.2 = false)
          (fun s => s.1) u →
        ¬ Sufficient (fun s : Bool × Bool => s.1) u) := by
  constructor
  · intro hall
    have hA : ThreePremises (fun s : Bool × Bool => (s.1, !s.2)) (fun s => s.2 = false)
        (fun s => s.1) (fun s => s.1 != s.2) := by
      refine ⟨⟨(false, false), (true, false), by decide⟩, ?_, ⟨not, ?_⟩⟩
      · intro s hs
        cases s with
        | mk x z =>
          cases x <;> cases z <;> first | rfl | exact absurd hs (by decide)
      · intro s
        cases s with
        | mk x z => cases x <;> cases z <;> rfl
    have h := hall _ hA (false, false) (false, true) rfl
    exact absurd h (by decide)
  · intro hall
    have hQ : ThreePremises (fun s : Bool × Bool => (s.1, !s.2)) (fun s => s.2 = false)
        (fun s => s.1) (fun s => s.1) := by
      refine ⟨⟨(false, false), (true, false), by decide⟩, ?_, ⟨id, ?_⟩⟩
      · intro s _
        rfl
      · intro s
        rfl
    exact hall _ hQ (by intro s t h; exact h)

/-- **Admissibility and OI do not give S_u.** Three realizations; the isomorphism
relation relates 0 and 1 and leaves 2 alone. The descriptor is constant, hence
admissible; the degree is 0 on 0 and 1 and is 1 on 2, so it is equal on the isomorphic
pair, and OI holds; S_u fails at the non-isomorphic pair `(0, 2)`. Admissibility and OI
constrain only isomorphic pairs, and a non-isomorphic pair with equal Φ is where S_u is
decided (Lemma `v525-obl-cover`(b) with `E = ≅_γ`, as used at l. 12042–12043; under OI,
`IntentoSu.oi_residual`). While Φ is unselected, descriptor equality can be proved only
for isomorphic pairs (l. 13164). `IntentoSu.cm1_not_Su` and
`ReduccionQ.countermodel_fails_TL` take equality as the isomorphism relation, for which
admissibility and OI hold for every function. -/
theorem adm_and_oi_do_not_give_Su :
    Admissible (fun s t : Fin 3 => s = t ∨ (s.val < 2 ∧ t.val < 2))
        (fun _ : Fin 3 => (0 : Nat)) ∧
      OI (fun s t : Fin 3 => s = t ∨ (s.val < 2 ∧ t.val < 2)) (fun _ : Fin 3 => True)
        (fun s : Fin 3 => if s.val = 2 then (1 : Nat) else 0) ∧
      ¬ Sufficient (fun _ : Fin 3 => (0 : Nat))
        (fun s : Fin 3 => if s.val = 2 then (1 : Nat) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t _
    rfl
  · show ∀ s t : Fin 3, (s = t ∨ (s.val < 2 ∧ t.val < 2)) → (True ∨ True) →
        (if s.val = 2 then (1 : Nat) else 0) = (if t.val = 2 then (1 : Nat) else 0)
    decide
  · intro hS
    have h := hS ⟨0, by decide⟩ ⟨2, by decide⟩ rfl
    exact absurd h (by decide)

/-! ## 5. Objects -/

/-- **P and F give O** (Theorem `thm:v522-full-O`, l. 9439–9443; the same argument as
`CondicionalQ.descent_of_suff`). If the five component sufficiencies hold and
physically equivalent realizations have equal inputs, then physically equivalent
realizations have the same original object. Neither premise is justified here: the
manuscript notes that the equivalence and F still need a physically adequate
interpretation (l. 9433–9436). -/
theorem conditionO_of_P_F {D : Type} (Q : Data D) (sim : D → D → Prop)
    (hP : ConditionP Q) (hF : ConditionF Q sim) : ConditionO Q sim := by
  intro s t hst
  obtain ⟨hc, hq, hu, hτ, hσ⟩ := hP
  obtain ⟨ec, eqQ, eu, eτ, eσ⟩ := hF s t hst
  show (Q.c s, Q.q s, Q.u s, Q.τ s, Q.σ s) = (Q.c t, Q.q t, Q.u t, Q.τ t, Q.σ t)
  rw [hc s t ec, hq s t eqQ, hu s t eu, hτ s t eτ, hσ s t eσ]

/-- **O is object descent** (Proposition `prop:v521-object`, l. 8984–8987, and
l. 9445–9447; `CondicionalQ.descent_iff_factor` is the existence part): O holds iff
there is exactly one map `Q₀` on the quotient by the physical relation with
`Q₀ ∘ π = e`. -/
theorem conditionO_iff_objectDescent {D : Type} (Q : Data D) (sim : D → D → Prop) :
    ConditionO Q sim ↔ ObjectDescent Q sim := by
  constructor
  · intro hO
    refine ⟨Quot.lift Q.obj hO, fun s => rfl, ?_⟩
    intro Q₁ hQ₁
    funext z
    exact @Quot.ind D sim (fun w => Q₁ w = Quot.lift Q.obj hO w) (fun s => hQ₁ s) z
  · intro hD s t hst
    obtain ⟨Q₀, hQ₀, _⟩ := hD
    rw [← hQ₀ s, ← hQ₀ t]
    exact congrArg Q₀ (Quot.sound hst)

/-! ## 6. Joint admissibility and joint satisfiability -/

/-- **With ℰ_adm read off the assignment, joint admissibility is automatic.** The
manuscript says that "without an independently defended ℰ_adm, joint admissibility is
automatic for the actual assignment and empty for proposed factors" (l. 12486–12488).
This theorem formalizes the first half under one reading, `ℰ_adm(s) = {e(s)}`; the second
half is not formalized. It illustrates why ℰ_adm must be defended independently and must
not be filled from the desired bridge (l. 4044–4045). -/
theorem jointAdmissibility_of_assignment {D : Type} (Q : Data D) :
    JointAdmissibility Q (fun s y => y = Q.obj s) := by
  intro s
  exact rfl

/-- **Separate nonemptiness is not joint satisfiability** (l. 4057): two classes can each
be nonempty while no structure lies in both; the other five classes are taken to be
everything. -/
theorem separate_nonemptiness_insufficient :
    (∃ m : Bool, m = true) ∧ (∃ m : Bool, m = false) ∧
      ¬ JointSatisfiability (fun m : Bool => m = true) (fun m : Bool => m = false)
        (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  intro h
  obtain ⟨m, h1, h2, _⟩ := h
  have h1' : m = true := h1
  have h2' : m = false := h2
  rw [h1'] at h2'
  exact absurd h2' (by decide)

end QObligations

#print axioms QObligations.sufficient_iff_factors
#print axioms QObligations.factor_unique_on_image
#print axioms QObligations.A9U_iff_nonStrict
#print axioms QObligations.A9U_of_iff_nonStrict
#print axioms QObligations.threshold_i
#print axioms QObligations.threshold_ii
#print axioms QObligations.threshold_iii
#print axioms QObligations.threshold_iv
#print axioms QObligations.threshold_iv_attained
#print axioms QObligations.binary_reduction_int
#print axioms QObligations.threshold_refuting_direction
#print axioms QObligations.threshold_converse_fails
#print axioms QObligations.respects_eqv
#print axioms QObligations.coverage_iff
#print axioms QObligations.envelope
#print axioms QObligations.no_entailment_if_insensitive
#print axioms QObligations.bridge_independent_of_three_premises
#print axioms QObligations.adm_and_oi_do_not_give_Su
#print axioms QObligations.conditionO_of_P_F
#print axioms QObligations.conditionO_iff_objectDescent
#print axioms QObligations.jointAdmissibility_of_assignment
#print axioms QObligations.separate_nonemptiness_insufficient
