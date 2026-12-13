import QAuditAnalytic.QGAdmissible
import QAuditAnalytic.FrontierReal

namespace QAudit
open QAuditFrontier

variable {n : ℕ}

theorem gsys_frontier (T : GSys n → GSys n → Prop) {K : Type} (κ : GSys n → K) :
    ∀ f : K → ℝ, IM T GSys.J (f ∘ κ) ↔ ∀ k k', Edge T GSys.J κ k k' → f k ≤ f k' :=
  (frontier_real T GSys.J κ).1

theorem relabel_no_edges {K : Type} (κ : GSys n → K) (k k' : K) :
    ¬ Edge (fun x y : GSys n => x.Iso y) GSys.J κ k k' := by
  rintro ⟨s, t, hT, hlt, -, -⟩
  have hT' : s.Iso t := hT
  rw [GSys.J_respects_iso hT'] at hlt
  exact lt_irrefl _ hlt

theorem relabel_IM_all {K : Type} (κ : GSys n → K) (f : K → ℝ) :
    IM (fun x y : GSys n => x.Iso y) GSys.J (f ∘ κ) :=
  (gsys_frontier (fun x y : GSys n => x.Iso y) κ f).2
    (fun k k' h => (relabel_no_edges κ k k' h).elim)

#print axioms gsys_frontier
#print axioms relabel_IM_all

end QAudit
