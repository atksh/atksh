import Mathlib

namespace SingularPTQ

/-- Scalar pullback of a Fisher quadratic through a local Jacobian. -/
theorem scalar_pullback_fisher (F J v : ℝ) :
    (J * v) ^ 2 * F = v ^ 2 * (J ^ 2 * F) := by
  ring

/-- Scalar Fisher quadratic is invariant under a nonzero coordinate rescaling. -/
theorem scalar_fisher_reparameterization
    (F J Δ : ℝ) (hJ : J ≠ 0) :
    (J * Δ) ^ 2 * (F / J ^ 2) = Δ ^ 2 * F := by
  field_simp [hJ]

/--
A finite-sample Fisher quadratic vanishes when every score has zero pairing with the
candidate tangent. This is the algebraic core of the zero-fiber tangent implication.
-/
theorem finite_fisher_null
    {Ω : Type*} [Fintype Ω]
    (weight score : Ω → ℝ) (v : ℝ)
    (hzero : ∀ ω, score ω * v = 0) :
    (∑ ω, weight ω * (score ω * v) ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro ω hω
  simp [hzero ω]

/-- Every finite-sample scalar Fisher quadratic with nonnegative weights is nonnegative. -/
theorem finite_fisher_nonnegative
    {Ω : Type*} [Fintype Ω]
    (weight score : Ω → ℝ) (v : ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) :
    0 ≤ ∑ ω, weight ω * (score ω * v) ^ 2 := by
  apply Finset.sum_nonneg
  intro ω hω
  exact mul_nonneg (hw ω) (sq_nonneg _)

end SingularPTQ
