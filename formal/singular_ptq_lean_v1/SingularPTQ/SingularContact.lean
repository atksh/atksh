import Mathlib

namespace SingularPTQ

/-- A minimal singular teacher KL: locally quartic although its quadratic surrogate vanishes. -/
noncomputable def quarticKL (a : ℝ) : ℝ := a ^ 4 / 2

/-- The quartic discrepancy is nonnegative. -/
theorem quarticKL_nonnegative (a : ℝ) : 0 ≤ quarticKL a := by
  unfold quarticKL
  have hfour : 0 ≤ a ^ 4 := by positivity
  nlinarith

/-- The quartic discrepancy vanishes exactly on the teacher fiber `a = 0`. -/
theorem quarticKL_eq_zero_iff (a : ℝ) : quarticKL a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hpow : a ^ 4 = 0 := by
      unfold quarticKL at h
      nlinarith
    by_contra ha
    exact (pow_ne_zero 4 ha) hpow
  · rintro rfl
    norm_num [quarticKL]

/-- Away from the teacher fiber the quartic discrepancy is strictly positive. -/
theorem quarticKL_positive (a : ℝ) (ha : a ≠ 0) : 0 < quarticKL a := by
  unfold quarticKL
  have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hfour : 0 < a ^ 4 := by
    calc
      a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ > 0 := pow_pos hsq 2
  nlinarith

/-- The Fisher-only quadratic surrogate for the singular example is identically zero. -/
def singularFisherQuadratic (_a : ℝ) : ℝ := 0

/-- A zero Fisher quadratic cannot distinguish a nonzero point from the teacher, but KL can. -/
theorem fisher_insufficiency_witness (a : ℝ) (ha : a ≠ 0) :
    singularFisherQuadratic a = singularFisherQuadratic 0 ∧
      quarticKL 0 < quarticKL a := by
  constructor
  · rfl
  · simpa [quarticKL] using quarticKL_positive a ha

/-- Canonical even-order contact models are nonnegative. -/
def evenContact (c : ℝ) (k : ℕ) (t : ℝ) : ℝ := c * t ^ (2 * k)

/-- Positive-coefficient even contact never becomes negative. -/
theorem evenContact_nonnegative (c : ℝ) (k : ℕ) (t : ℝ) (hc : 0 ≤ c) :
    0 ≤ evenContact c k t := by
  unfold evenContact
  have hsq : 0 ≤ t ^ k * t ^ k := mul_self_nonneg (t ^ k)
  simpa [two_mul, pow_add] using mul_nonneg hc hsq

/-- Two quartic-contact examples can have different zero-fiber geometry. -/
def productSingularity (u v : ℝ) : ℝ := u ^ 2 * v ^ 2

def isolatedQuartic (u v : ℝ) : ℝ := u ^ 4 + v ^ 4

/-- The product singularity is exactly flat along either coordinate axis. -/
theorem productSingularity_axis (t : ℝ) : productSingularity t 0 = 0 := by
  simp [productSingularity]

/-- The isolated quartic is positive on a nonzero coordinate axis. -/
theorem isolatedQuartic_axis_positive (t : ℝ) (ht : t ≠ 0) :
    0 < isolatedQuartic t 0 := by
  simp [isolatedQuartic]
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  calc
    0 < (t ^ 2) ^ 2 := pow_pos hsq 2
    _ = t ^ 4 := by ring

/-- Both examples exhibit fourth-order scaling along the diagonal. -/
theorem quartic_diagonal_scaling (t : ℝ) :
    productSingularity t t = t ^ 4 ∧ isolatedQuartic t t = 2 * t ^ 4 := by
  constructor <;> simp [productSingularity, isolatedQuartic] <;> ring

end SingularPTQ
