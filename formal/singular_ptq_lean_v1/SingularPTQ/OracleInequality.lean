import Mathlib

namespace SingularPTQ

/-- A uniform absolute deviation yields upper and lower one-sided deviations. -/
theorem abs_deviation_two_sided
    (a b ε : ℝ) (h : |a - b| ≤ ε) :
    a ≤ b + ε ∧ b ≤ a + ε := by
  have habs := abs_le.mp h
  constructor <;> linarith

/--
Deterministic finite-class oracle inequality. An exact empirical minimizer is within twice
the uniform estimation error of every population comparator.
-/
theorem exact_search_oracle_inequality
    {α : Type*}
    (population empirical : α → ℝ)
    (qhat : α) (ε : ℝ)
    (hemp : ∀ q, empirical qhat ≤ empirical q)
    (huniform : ∀ q, |population q - empirical q| ≤ ε) :
    ∀ q, population qhat ≤ population q + 2 * ε := by
  intro q
  have hhat := (abs_deviation_two_sided
    (population qhat) (empirical qhat) ε (huniform qhat)).1
  have hq := (abs_deviation_two_sided
    (population q) (empirical q) ε (huniform q)).2
  have hmin := hemp q
  linarith

/-- A separated Taylor/jet interval certifies the true ordering of two candidates. -/
theorem remainder_ranking_certificate
    {α : Type*}
    (trueRisk jet : α → ℝ) (radius : α → ℝ)
    (a b : α)
    (ha : |trueRisk a - jet a| ≤ radius a)
    (hb : |trueRisk b - jet b| ≤ radius b)
    (hsep : jet a + radius a < jet b - radius b) :
    trueRisk a < trueRisk b := by
  have hau := (abs_deviation_two_sided
    (trueRisk a) (jet a) (radius a) ha).1
  have hbl := (abs_le.mp hb).1
  linarith

/-- A candidate whose upper interval lies below every competitor's lower interval is unique. -/
theorem unique_min_of_interval_separation
    {α : Type*}
    (trueRisk jet radius : α → ℝ)
    (best : α)
    (hdev : ∀ q, |trueRisk q - jet q| ≤ radius q)
    (hsep : ∀ q, q ≠ best → jet best + radius best < jet q - radius q) :
    ∀ q, q ≠ best → trueRisk best < trueRisk q := by
  intro q hq
  exact remainder_ranking_certificate trueRisk jet radius best q
    (hdev best) (hdev q) (hsep q hq)

end SingularPTQ
