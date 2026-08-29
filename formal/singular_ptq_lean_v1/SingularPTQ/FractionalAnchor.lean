import Mathlib

namespace SingularPTQ

/-- Coordinatewise affine decoder used by the floor/ceiling relaxation. -/
def affineDecode {ι : Type*} (lower step z : ι → ℝ) : ι → ℝ :=
  fun i => lower i + step i * z i

/-- A coordinate between adjacent grid points is exactly recovered by its fractional code. -/
theorem scalar_fractional_decode
    (lower upper teacher : ℝ) (hlu : lower < upper) :
    lower + (upper - lower) * ((teacher - lower) / (upper - lower)) = teacher := by
  have hne : upper - lower ≠ 0 := ne_of_gt (sub_pos.mpr hlu)
  field_simp [hne]
  ring

/-- The fractional code lies in the unit interval whenever the teacher lies in the grid cell. -/
theorem scalar_fractional_mem_unit
    (lower upper teacher : ℝ)
    (hlu : lower < upper) (hl : lower ≤ teacher) (hu : teacher ≤ upper) :
    0 ≤ (teacher - lower) / (upper - lower) ∧
      (teacher - lower) / (upper - lower) ≤ 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr hl) (le_of_lt (sub_pos.mpr hlu))
  · exact (div_le_one (sub_pos.mpr hlu)).2 (sub_le_sub_right hu lower)

/--
If a nonnegative teacher discrepancy vanishes at the teacher and the fractional decoder
reconstructs that teacher, then the fractional code is a global minimizer of the relaxation.
-/
theorem fractional_anchor_global_min
    {ι : Type*}
    (K : (ι → ℝ) → ℝ)
    (lower step p teacher : ι → ℝ)
    (hnonneg : ∀ θ, 0 ≤ K θ)
    (hdecode : affineDecode lower step p = teacher)
    (hzero : K teacher = 0) :
    ∀ z, K (affineDecode lower step p) ≤ K z := by
  intro z
  rw [hdecode, hzero]
  exact hnonneg z

/-- The relaxed objective value at the fractional teacher anchor is exactly zero. -/
theorem fractional_anchor_value
    {ι : Type*}
    (K : (ι → ℝ) → ℝ)
    (lower step p teacher : ι → ℝ)
    (hdecode : affineDecode lower step p = teacher)
    (hzero : K teacher = 0) :
    K (affineDecode lower step p) = 0 := by
  simpa [hdecode] using hzero

end SingularPTQ
