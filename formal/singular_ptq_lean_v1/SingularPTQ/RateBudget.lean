import Mathlib

namespace SingularPTQ

/-- Feasibility under an exact stored-rate budget. -/
def RateFeasible {α : Type*} (rate : α → ℕ) (budget : ℕ) : Set α :=
  {q | rate q ≤ budget}

/-- Increasing the storage budget can only enlarge the feasible quantizer family. -/
theorem rateFeasible_mono
    {α : Type*} (rate : α → ℕ) {small large : ℕ} (h : small ≤ large) :
    RateFeasible rate small ⊆ RateFeasible rate large := by
  intro q hq
  exact le_trans hq h

/-- A solution feasible at a smaller budget remains feasible at every larger budget. -/
theorem feasible_at_larger_budget
    {α : Type*} (rate : α → ℕ) (q : α) {small large : ℕ}
    (hq : q ∈ RateFeasible rate small) (h : small ≤ large) :
    q ∈ RateFeasible rate large :=
  rateFeasible_mono rate h hq

end SingularPTQ
