module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

open Finset
open scoped BigOperators

public section

namespace Polya

/-- Power coefficients of the degree-nineteen lower polynomial for
the Gaussian lens comparison. -/
@[expose] def lensCoefficient (i : ℕ) : ℚ :=
  (if i = 0 then 26 / 25 - 2 else 0) - (if i = 2 then 1 / 2 else 0) +
  (∑ k ∈ range 6, if i = 2 * k then 2 * (-1 / 5 : ℚ) ^ k / k.factorial else 0) -
  (∑ k ∈ range 9, if i = 2 * k then (-4 / 5 : ℚ) ^ k / k.factorial else 0) +
  ∑ k ∈ range 8,
    ((if i = 2 * k + 3 then 1 else 0) + (if i = 2 * k + 5 then 1 / 2 else 0)) *
      (79 / 100 : ℚ) * (-1 / 2 : ℚ) ^ k / (k.factorial * (2 * k + 3) : ℕ)

/-- Bernstein coefficients of `D(2x)` on the unit interval. -/
@[expose] def lensBernstein (j : ℕ) : ℚ :=
  ∑ k ∈ range 20, (2 : ℚ) ^ k * lensCoefficient k * j.choose k / (19 : ℕ).choose k

set_option maxHeartbeats 4000000 in
theorem lensBernstein_lower : ∀ j : Fin 20, (12 / 1000 : ℚ) ≤ lensBernstein j := by
  decide +kernel

private def weight (n j : ℕ) (x : ℝ) : ℝ :=
  (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)

private theorem weight_sum (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n + 1), weight n j x = 1 := by
  have h := add_pow x (1 - x) n
  rw [show x + (1 - x) = 1 by ring, one_pow] at h
  rw [h]
  exact sum_congr rfl (fun j _ ↦ by unfold weight; ring)

private theorem pow_as_bernstein (n k : ℕ) (hk : k ≤ n) (x : ℝ) :
    ∑ j ∈ range (n + 1), ((j.choose k : ℝ) / n.choose k) * weight n j x = x ^ k := by
  have hnz : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  calc
    _ = ∑ j ∈ Ico k (n + 1), ((j.choose k : ℝ) / n.choose k) * weight n j x := by
      symm
      apply sum_subset (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2)
      intro j hj hj'
      have hjk : j < k := lt_of_not_ge (fun h ↦ hj' (mem_Ico.mpr ⟨h, mem_range.mp hj⟩))
      simp [Nat.choose_eq_zero_of_lt hjk]
    _ = ∑ j ∈ range ((n - k) + 1), x ^ k * weight (n - k) j x := by
      rw [sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega]
      apply sum_congr rfl
      intro i _
      let j := k + i
      change (((j.choose k : ℕ) : ℝ) / n.choose k) * weight n j x = _
      have hcast : (n.choose j : ℝ) * (j.choose k : ℝ) =
          (n.choose k : ℝ) * ((n - k).choose i : ℝ) := by
        exact_mod_cast (show n.choose j * j.choose k = n.choose k * (n - k).choose i by
          rw [Nat.choose_mul (show k ≤ j by dsimp [j]; omega), show j - k = i by dsimp [j]; omega])
      have htsub : n - j = n - k - i := by dsimp [j]; omega
      simp only [weight, htsub]
      rw [show x ^ j = x ^ k * x ^ i by exact pow_add x k i]
      calc
        _ = (((n.choose j : ℝ) * (j.choose k : ℝ)) / n.choose k) *
            (x ^ k * x ^ i * (1 - x) ^ (n - k - i)) := by ring
        _ = _ := by rw [hcast, mul_div_cancel_left₀ _ hnz]; ring
    _ = x ^ k := by rw [← mul_sum, weight_sum, mul_one]

private theorem lens_bernstein_expansion (x : ℝ) :
    (∑ k ∈ range 20, (lensCoefficient k : ℝ) * (2 * x) ^ k) =
      ∑ j ∈ range 20, (lensBernstein j : ℝ) * weight 19 j x := by
  let a (k : ℕ) := (lensCoefficient k : ℝ) * 2 ^ k
  calc
    _ = ∑ k ∈ range 20, a k * x ^ k := by simp only [a, mul_pow, mul_assoc]
    _ = ∑ k ∈ range 20, ∑ j ∈ range 20,
        a k * (((j.choose k : ℝ) / (19 : ℕ).choose k) * weight 19 j x) := by
      apply sum_congr rfl
      intro k hk
      rw [← mul_sum, pow_as_bernstein 19 k (by have := mem_range.mp hk; omega)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp_rw [← mul_assoc]
      rw [← sum_mul, lensBernstein]
      push_cast
      congr 1
      apply sum_congr rfl
      intro k _
      unfold a
      ring

/-- A certified positive lower bound for the polynomial used in the
transverse lens estimate on its full interval `0 ≤ z ≤ 2`. -/
theorem lens_polynomial_lower {z : ℝ} (h0 : 0 ≤ z) (h2 : z ≤ 2) :
    (12 / 1000 : ℝ) ≤ ∑ k ∈ range 20, (lensCoefficient k : ℝ) * z ^ k := by
  let x := z / 2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  rw [show z = 2 * x by dsimp [x]; ring, lens_bernstein_expansion]
  calc
    _ = ∑ j ∈ range 20, (12 / 1000 : ℝ) * weight 19 j x := by
      rw [← mul_sum, weight_sum, mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hb : (12 / 1000 : ℝ) ≤ (lensBernstein j : ℝ) := by
        have H := (Rat.cast_le (K := ℝ)).mpr (lensBernstein_lower ⟨j, mem_range.mp hj⟩)
        push_cast at H
        exact H
      exact mul_le_mul_of_nonneg_right hb (by unfold weight; positivity)

end Polya
