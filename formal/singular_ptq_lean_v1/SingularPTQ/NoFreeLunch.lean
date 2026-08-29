import Mathlib

namespace SingularPTQ

/-- First deployment geometry in the two-coordinate no-free-lunch witness. -/
noncomputable def deploymentLoss₁ (x y : ℝ) : ℝ := (x ^ 2 + 4 * y ^ 2) / 2

/-- Second deployment geometry swaps the sensitive coordinate. -/
noncomputable def deploymentLoss₂ (x y : ℝ) : ℝ := (4 * x ^ 2 + y ^ 2) / 2

/-- Both deployment risks are minimized at the same teacher weight. -/
theorem deploymentLosses_teacher_zero :
    deploymentLoss₁ 0 0 = 0 ∧ deploymentLoss₂ 0 0 = 0 := by
  norm_num [deploymentLoss₁, deploymentLoss₂]

/-- Both deployment risks are globally nonnegative. -/
theorem deploymentLosses_nonnegative (x y : ℝ) :
    0 ≤ deploymentLoss₁ x y ∧ 0 ≤ deploymentLoss₂ x y := by
  constructor
  · unfold deploymentLoss₁
    positivity
  · unfold deploymentLoss₂
    positivity

/-- Under the first geometry, the first coordinate candidate is strictly better. -/
theorem deployment₁_prefers_first (a : ℝ) (ha : a ≠ 0) :
    deploymentLoss₁ a 0 < deploymentLoss₁ 0 a := by
  unfold deploymentLoss₁
  have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  nlinarith

/-- Under the second geometry, the second coordinate candidate is strictly better. -/
theorem deployment₂_prefers_second (a : ℝ) (ha : a ≠ 0) :
    deploymentLoss₂ 0 a < deploymentLoss₂ a 0 := by
  unfold deploymentLoss₂
  have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  nlinarith

/--
The same teacher and the same two quantized candidates can have opposite optimal orderings under
two deployment distributions. Weight-only information therefore cannot identify the task-optimal
candidate without an assumption on deployment geometry.
-/
theorem weight_only_no_free_lunch (a : ℝ) (ha : a ≠ 0) :
    deploymentLoss₁ a 0 < deploymentLoss₁ 0 a ∧
      deploymentLoss₂ 0 a < deploymentLoss₂ a 0 := by
  exact ⟨deployment₁_prefers_first a ha, deployment₂_prefers_second a ha⟩

end SingularPTQ
