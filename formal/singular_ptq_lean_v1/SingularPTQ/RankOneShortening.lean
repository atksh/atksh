import Mathlib

namespace SingularPTQ

/-- A two-block quadratic with one discrete displacement and one continuous compensator. -/
def blockQuadratic (A B C x u : ℝ) : ℝ :=
  A * x ^ 2 + 2 * B * x * u + C * u ^ 2

/-- Continuous response that minimizes the quadratic when `C > 0`. -/
noncomputable def optimalResponse (B C x : ℝ) : ℝ := -(B * x) / C

/-- Scalar Schur-complement coefficient. -/
noncomputable def shortenedCoeff (A B C : ℝ) : ℝ := A - B ^ 2 / C

/-- Exact completion-of-the-square identity behind continuous-compensator elimination. -/
theorem blockQuadratic_complete_square
    (A B C x u : ℝ) (hC : C ≠ 0) :
    blockQuadratic A B C x u =
      shortenedCoeff A B C * x ^ 2 +
        C * (u - optimalResponse B C x) ^ 2 := by
  simp [blockQuadratic, shortenedCoeff, optimalResponse]
  field_simp [hC]
  ring

/-- Substituting the optimal response gives the shortened quadratic exactly. -/
theorem blockQuadratic_at_optimalResponse
    (A B C x : ℝ) (hC : C ≠ 0) :
    blockQuadratic A B C x (optimalResponse B C x) =
      shortenedCoeff A B C * x ^ 2 := by
  rw [blockQuadratic_complete_square A B C x (optimalResponse B C x) hC]
  simp

/-- The shortened value is a global lower bound over every continuous compensator. -/
theorem blockQuadratic_minimized
    (A B C x u : ℝ) (hC : 0 < C) :
    shortenedCoeff A B C * x ^ 2 ≤ blockQuadratic A B C x u := by
  rw [blockQuadratic_complete_square A B C x u (ne_of_gt hC)]
  have hsquare : 0 ≤ C * (u - optimalResponse B C x) ^ 2 :=
    mul_nonneg (le_of_lt hC) (sq_nonneg _)
  linarith

/-- A positive-semidefinite two-block quadratic has a nonnegative Schur coefficient. -/
theorem shortenedCoeff_nonnegative
    (A B C : ℝ) (hC : 0 < C) (hdet : B ^ 2 ≤ A * C) :
    0 ≤ shortenedCoeff A B C := by
  unfold shortenedCoeff
  exact sub_nonneg.mpr ((div_le_iff₀ hC).2 hdet)

/-- The global minimum is attained by the stated continuous response. -/
theorem blockQuadratic_global_min
    (A B C x : ℝ) (hC : 0 < C) :
    IsLeast (Set.range (fun u => blockQuadratic A B C x u))
      (shortenedCoeff A B C * x ^ 2) := by
  constructor
  · refine ⟨optimalResponse B C x, ?_⟩
    exact blockQuadratic_at_optimalResponse A B C x (ne_of_gt hC)
  · intro y hy
    rcases hy with ⟨u, rfl⟩
    exact blockQuadratic_minimized A B C x u hC

end SingularPTQ
