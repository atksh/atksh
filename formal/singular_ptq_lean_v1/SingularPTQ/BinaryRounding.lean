import Mathlib

namespace SingularPTQ

/-- Embed a Boolean rounding decision into the real numbers. -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bitVal_false : bitVal false = 0 := rfl
@[simp] theorem bitVal_true : bitVal true = 1 := rfl

/-- Boolean codes are idempotent after embedding into the reals. -/
theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by
  cases b <;> norm_num [bitVal]

/--
The squared floor/ceiling displacement is affine in a Boolean variable. This is the
algebraic step that turns diagonal fixed-grid distortion into a linear 0--1 objective.
-/
theorem binary_square_linearization (b : Bool) (p : ℝ) :
    (bitVal b - p) ^ 2 = (1 - 2 * p) * bitVal b + p ^ 2 := by
  cases b <;> norm_num [bitVal] <;> ring

/-- Below the midpoint, rounding down minimizes scalar squared distortion. -/
theorem round_down_optimal (p : ℝ) (hp : p ≤ (1 : ℝ) / 2) :
    (0 - p) ^ 2 ≤ (1 - p) ^ 2 := by
  nlinarith

/-- Above the midpoint, rounding up minimizes scalar squared distortion. -/
theorem round_up_optimal (p : ℝ) (hp : (1 : ℝ) / 2 ≤ p) :
    (1 - p) ^ 2 ≤ (0 - p) ^ 2 := by
  nlinarith

/-- Strict scalar preference below the midpoint. -/
theorem round_down_strict (p : ℝ) (hp : p < (1 : ℝ) / 2) :
    (0 - p) ^ 2 < (1 - p) ^ 2 := by
  nlinarith

/-- Strict scalar preference above the midpoint. -/
theorem round_up_strict (p : ℝ) (hp : (1 : ℝ) / 2 < p) :
    (1 - p) ^ 2 < (0 - p) ^ 2 := by
  nlinarith

end SingularPTQ
