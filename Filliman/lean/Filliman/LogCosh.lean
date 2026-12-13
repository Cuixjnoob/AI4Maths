module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Filliman

/-- The change of variable applied to each positive Gaussian hazard value. -/
noncomputable def hazardCoordinate (a : ℝ) : ℝ := (4 * a - 1) / (4 * a + 1)

theorem abs_hazardCoordinate_lt_one {a : ℝ} (ha : 0 < a) :
    |hazardCoordinate a| < 1 := by
  have hp : 0 < 4 * a + 1 := by positivity
  rw [hazardCoordinate, abs_lt]
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

theorem hasSum_log_squares {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    HasSum (fun n : ℕ => (u ^ (n + 1) - v ^ (n + 1)) ^ 2 / (2 * (n + 1)))
      (Real.log (1 - u * v) - Real.log (1 - u ^ 2) / 2 - Real.log (1 - v ^ 2) / 2) := by
  have hsq (x : ℝ) (hx : |x| < 1) : |x ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg x]
  have huv : |u * v| < 1 := by
    rw [abs_mul]
    calc
      |u| * |v| ≤ |u| * 1 := mul_le_mul_of_nonneg_left hv.le (abs_nonneg u)
      _ < 1 := by simpa using hu
  have h₁ := (Real.hasSum_pow_div_log_of_abs_lt_one (hsq u hu)).mul_left (1 / 2)
  have h₂ := (Real.hasSum_pow_div_log_of_abs_lt_one (hsq v hv)).mul_left (1 / 2)
  have h₃ := Real.hasSum_pow_div_log_of_abs_lt_one huv
  convert (h₁.add h₂).sub h₃ using 1
  · funext n
    simp only [mul_pow, pow_right_comm _ 2]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  · ring

/-- The pointwise expansion used before taking expectations in the angular estimate. -/
theorem hasSum_log_cosh_hazard {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n : ℕ =>
      (hazardCoordinate a ^ (n + 1) - hazardCoordinate b ^ (n + 1)) ^ 2 / (2 * (n + 1)))
      (Real.log (Real.cosh ((Real.log a - Real.log b) / 2))) := by
  let u := hazardCoordinate a
  let v := hazardCoordinate b
  have hu : |u| < 1 := abs_hazardCoordinate_lt_one ha
  have hv : |v| < 1 := abs_hazardCoordinate_lt_one hb
  have hu2 : 0 < 1 - u ^ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hu
    nlinarith
  have hv2 : 0 < 1 - v ^ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hv
    nlinarith
  have huv : 0 < 1 - u * v := by
    have h := abs_lt.mp hu
    have hk := abs_lt.mp hv
    have h1 := mul_pos (show 0 < 1 - u by linarith) (show 0 < 1 + v by linarith)
    have h2 := mul_pos (show 0 < 1 + u by linarith) (show 0 < 1 - v by linarith)
    nlinarith
  have hap : 0 < 4 * a + 1 := by positivity
  have hbp : 0 < 4 * b + 1 := by positivity
  have hquot : (1 - u * v) ^ 2 / ((1 - u ^ 2) * (1 - v ^ 2)) =
      (a + b) ^ 2 / (4 * a * b) := by
    apply (div_eq_div_iff (mul_ne_zero hu2.ne' hv2.ne') (by positivity)).2
    dsimp only [u, v, hazardCoordinate]
    field_simp [hap.ne', hbp.ne']
    ring
  let t := (Real.log a - Real.log b) / 2
  let s := Real.sqrt (a / b)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos ha hb)
  have hs2 : s ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have ht : t = Real.log s := by
    dsimp [t, s]
    rw [Real.log_sqrt (div_nonneg ha.le hb.le), Real.log_div ha.ne' hb.ne']
  have hc : Real.cosh t ^ 2 = (a + b) ^ 2 / (4 * a * b) := by
    rw [ht, Real.cosh_log hs]
    have hsum : s + s⁻¹ = (s ^ 2 + 1) / s := by field_simp [hs.ne']
    calc
      ((s + s⁻¹) / 2) ^ 2 = (s ^ 2 + 1) ^ 2 / (4 * s ^ 2) := by
        rw [hsum]
        field_simp [hs.ne']
        ring
      _ = (a + b) ^ 2 / (4 * a * b) := by
        rw [hs2]
        field_simp [ha.ne', hb.ne']
  have hlog := congrArg Real.log (hquot.trans hc.symm)
  rw [Real.log_div (pow_ne_zero _ huv.ne') (mul_ne_zero hu2.ne' hv2.ne'),
    Real.log_mul hu2.ne' hv2.ne', Real.log_pow, Real.log_pow] at hlog
  change HasSum _ (Real.log (Real.cosh t))
  convert hasSum_log_squares hu hv using 1
  norm_num at hlog
  linarith

end Filliman
