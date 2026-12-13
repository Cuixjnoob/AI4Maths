module

public import Minc4.Components
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Minc4

/-- Brégman's bound for a column of degree four. -/
noncomputable def rho : ℝ := (24 : ℝ) ^ (1 / 4 : ℝ)

theorem rho_pos : 0 < rho := by
  unfold rho
  positivity

theorem rho_pow_four : rho ^ (4 : ℕ) = 24 := by
  unfold rho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem rho_lt_nine_fourths : rho < 9 / 4 := by
  apply (pow_lt_pow_iff_left₀ rho_pos.le (by norm_num) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [rho_pow_four]
  norm_num

private theorem rho_pow_mul_four_add (k r : ℕ) :
    rho ^ (4 * k + r) = (24 : ℝ) ^ k * rho ^ r := by
  rw [pow_add, pow_mul, rho_pow_four]

private theorem scaled_base (r : ℕ) (hr : r < 4) :
    (451 : ℝ) * 148 * rho ^ (r + 1) ≤
      444 * (if r = 0 then 576 else if r = 1 then 1056 else if r = 2 then 1968 else 3608) := by
  interval_cases r
  · norm_num
    linarith [rho_lt_nine_fourths]
  · norm_num
    have h := pow_le_pow_left₀ rho_pos.le rho_lt_nine_fourths.le 2
    linarith
  · norm_num
    have h := pow_le_pow_left₀ rho_pos.le rho_lt_nine_fourths.le 3
    linarith
  · norm_num [rho_pow_four]

/-- The normalized threshold for all connected components of order at least nine
implies a coefficient at most the sharp uniform gap times the candidate value. -/
theorem large_threshold_le (n : ℕ) (hn : 9 ≤ n) :
    (451 : ℝ) * 148 * rho ^ (n - 7) ≤ 444 * (optimum n : ℝ) := by
  let k := n / 4 - 2
  let r := n % 4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have hr' : n % 4 < 4 := hr
  have hq : n / 4 = k + 2 := by dsimp [k]; omega
  have he : n - 7 = 4 * k + (r + 1) := by dsimp [k, r]; omega
  have h7 : n ≠ 7 := by omega
  have hbase := scaled_base r hr
  rw [he, rho_pow_mul_four_add]
  interval_cases h : n % 4 <;>
    have h' : r = _ := h
  all_goals
    simp only [optimum, canonical, h, hq, ite_false, h7, Counts.value, pow_zero, mul_one, pow_one,
      Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp [h', pow_add] at hbase ⊢
    have hscaled := mul_le_mul_of_nonneg_left hbase (pow_nonneg (by norm_num : (0:ℝ) ≤ 24) k)
    nlinarith only [hscaled]

theorem valid_of_order_eight {p : ℕ} (hp : p ≤ 360) : (Block.other 8 p).Valid := by
  change 4 ≤ 8 ∧ 451 * p < 444 * optimum 8
  have hb : optimum 8 = 576 := rfl
  omega

theorem valid_of_large_component {m p : ℕ} (hm : 9 ≤ m)
    (hp : (p : ℝ) < 148 * rho ^ (m - 7)) : (Block.other m p).Valid := by
  have h := (mul_lt_mul_of_pos_left hp (by norm_num : (0:ℝ) < 451)).trans_le
    (by simpa only [mul_assoc] using large_threshold_le m hm)
  change 4 ≤ m ∧ 451 * p < 444 * optimum m
  exact ⟨by omega, by exact_mod_cast h⟩

theorem valid_of_smaller_six {p : ℕ} (hp : p ≤ 80) : (Block.other 6 p).Valid := by
  change 4 ≤ 6 ∧ 451 * p < 444 * optimum 6
  have hb : optimum 6 = 82 := rfl
  omega

theorem valid_of_smaller_seven {p : ℕ} (hp : p ≤ 144) : (Block.other 7 p).Valid := by
  change 4 ≤ 7 ∧ 451 * p < 444 * optimum 7
  have hb : optimum 7 = 148 := rfl
  omega

end Minc4
