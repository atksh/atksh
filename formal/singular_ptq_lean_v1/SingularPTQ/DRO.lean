import Mathlib

namespace SingularPTQ

/-- Scalar output distortion under input variance `variance`. -/
def scalarDRODistortion (error variance : ℝ) : ℝ := error ^ 2 * variance

/-- Every variance in a nonnegative trace interval is bounded by the endpoint distortion. -/
theorem scalar_dro_upper
    (error variance budget : ℝ)
    (_hvar : 0 ≤ variance) (hbudget : variance ≤ budget) :
    scalarDRODistortion error variance ≤ scalarDRODistortion error budget := by
  unfold scalarDRODistortion
  exact mul_le_mul_of_nonneg_left hbudget (sq_nonneg error)

/-- The scalar uncertainty upper bound is attained at the trace budget. -/
theorem scalar_dro_attained (error budget : ℝ) :
    scalarDRODistortion error budget = error ^ 2 * budget := by
  rfl

/-- Two-sided scalar Fisher distortion. -/
def twoSidedDistortion (left error right : ℝ) : ℝ :=
  left * error ^ 2 * right

/--
Trace-bounded scalar input and output Fisher factors give the product-budget worst-case bound.
This is the one-dimensional exact analogue of the matrix spectral-norm DRO theorem.
-/
theorem two_sided_dro_upper
    (left error right leftBudget rightBudget : ℝ)
    (_hl0 : 0 ≤ left) (hl : left ≤ leftBudget)
    (hr0 : 0 ≤ right) (hr : right ≤ rightBudget)
    (hlB0 : 0 ≤ leftBudget) (_hrB0 : 0 ≤ rightBudget) :
    twoSidedDistortion left error right ≤
      twoSidedDistortion leftBudget error rightBudget := by
  unfold twoSidedDistortion
  have he : 0 ≤ error ^ 2 := sq_nonneg error
  calc
    left * error ^ 2 * right ≤ leftBudget * error ^ 2 * right := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl he) hr0
    _ ≤ leftBudget * error ^ 2 * rightBudget := by
      exact mul_le_mul_of_nonneg_left hr (mul_nonneg hlB0 he)

/-- The two-sided scalar bound is simultaneously attainable at both budgets. -/
theorem two_sided_dro_attained (error leftBudget rightBudget : ℝ) :
    twoSidedDistortion leftBudget error rightBudget =
      leftBudget * error ^ 2 * rightBudget := by
  rfl

end SingularPTQ
