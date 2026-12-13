module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

open Finset

public section

namespace Filliman

/-- The six midpoint centers, in millionths, from Appendix A. -/
@[expose] def centerA : Fin 6 → ℤ := ![408017, 300165, 160861, 131808, 73072, 66422]

@[expose] def centerB : Fin 6 → ℤ := ![300165, 131808, 66422, 36501, 21455, 13374]

@[expose] def centerV : Fin 6 → ℤ := ![338583, 148117, 194398, 89292, 114657, 49061]

@[expose] def centerW : Fin 6 → ℤ := ![-184774, 123967, -20955, 121802, 5826, 97602]

noncomputable def endpoint (center : ℤ) : ℝ := ((|center| + 25 : ℤ) : ℝ) / 1000000

noncomputable def lower (center : ℤ) : ℝ := ((center - 25 : ℤ) : ℝ) / 1000000

noncomputable def momentWeight (i : Fin 6) : ℝ := (i.val : ℝ) + 1

/-- Composition of the table's endpoint bounds by exact rational arithmetic.
The hypotheses are the 24 interval enclosures established by quadrature in the manuscript. -/
theorem gaussian_moments_from_intervals (a b v w : Fin 6 → ℝ)
    (ha : ∀ i, |a i - centerA i / 1000000| ≤ (25 / 1000000 : ℝ))
    (hb : ∀ i, |b i - centerB i / 1000000| ≤ (25 / 1000000 : ℝ))
    (hv : ∀ i, |v i - centerV i / 1000000| ≤ (25 / 1000000 : ℝ))
    (hw : ∀ i, |w i - centerW i / 1000000| ≤ (25 / 1000000 : ℝ)) :
    (177 / 1000 : ℝ) < (∑ i, (b i - a i ^ 2) / momentWeight i) ∧
    (34 / 1000 : ℝ) < (∑ i, (b i - a i ^ 2 - v i ^ 2) / momentWeight i) ∧
    (10 / 1000 : ℝ) < (∑ i, (b i - a i ^ 2 - v i ^ 2 - w i ^ 2 / 2) / momentWeight i) ∧
    (11 / 100 : ℝ) < v 0 ^ 2 := by
  have sq (u : ℝ) (c : ℤ) (h : |u - c / 1000000| ≤ (25 / 1000000 : ℝ)) :
      u ^ 2 ≤ endpoint c ^ 2 := by
    have hnorm : |u| ≤ endpoint c := by
      have he := abs_add_le (u - c / 1000000) ((c : ℝ) / 1000000)
      rw [sub_add_cancel, abs_div, abs_of_pos (show (0 : ℝ) < 1000000 by norm_num)] at he
      simp only [endpoint, Int.cast_add, Int.cast_ofNat, Int.cast_abs]
      linarith
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg u) hnorm 2)
  have hbl (i : Fin 6) : lower (centerB i) ≤ b i := by
    have H := (abs_le.mp (hb i)).1
    simp only [lower, Int.cast_sub, Int.cast_ofNat]
    linarith
  have H₁ :
      (177 / 1000 : ℝ) < ∑ i, (lower (centerB i) - endpoint (centerA i) ^ 2) / momentWeight i := by
    norm_num [Fin.sum_univ_succ, centerA, centerB, lower, endpoint, momentWeight, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
  have H₂ :
      (34 / 1000 : ℝ) <
        ∑ i, (lower (centerB i) - endpoint (centerA i) ^ 2 - endpoint (centerV i) ^ 2) / momentWeight i := by
    norm_num [Fin.sum_univ_succ, centerA, centerB, centerV, lower, endpoint, momentWeight,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  have H₃ :
      (10 / 1000 : ℝ) <
        ∑ i, (lower (centerB i) - endpoint (centerA i) ^ 2 - endpoint (centerV i) ^ 2 -
          endpoint (centerW i) ^ 2 / 2) / momentWeight i := by
    norm_num [Fin.sum_univ_succ, centerA, centerB, centerV, centerW, lower, endpoint, momentWeight,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hweight (i : Fin 6) : 0 < momentWeight i := by
    unfold momentWeight
    positivity
  refine ⟨H₁.trans_le (sum_le_sum fun i _ ↦ (div_le_div_iff_of_pos_right (hweight i)).mpr ?_),
    H₂.trans_le (sum_le_sum fun i _ ↦ (div_le_div_iff_of_pos_right (hweight i)).mpr ?_),
    H₃.trans_le (sum_le_sum fun i _ ↦ (div_le_div_iff_of_pos_right (hweight i)).mpr ?_), ?_⟩
  · linarith [sq (a i) (centerA i) (ha i), hbl i]
  · linarith [sq (a i) (centerA i) (ha i), hbl i, sq (v i) (centerV i) (hv i)]
  · linarith [sq (a i) (centerA i) (ha i), hbl i, sq (v i) (centerV i) (hv i),
      sq (w i) (centerW i) (hw i)]
  have hh := (abs_le.mp (hv 0)).1
  norm_num [centerV, Matrix.cons_val_zero] at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ v 0 + 169279/500000 by linarith)]

/-- The two angular constants follow from the low-degree polynomial and the odd
Hermite contribution. The analytic derivation of those inputs is independent of this step. -/
theorem angular_from_moments (K : ℝ → ℝ) (A B C V : ℝ)
    (ha : (177 / 1000 : ℝ) ≤ A) (hb : (34 / 1000 : ℝ) ≤ B)
    (hc : (10 / 1000 : ℝ) ≤ C) (hv : (11 / 100 : ℝ) ≤ V)
    (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, (1 - z) * (A + z * B + z^2 * C) ≤ K z)
    (hodd : ∀ z ∈ Set.Icc (0 : ℝ) 1, K z + 2 * z * V ≤ K (-z))
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (11 / 100 : ℝ) * (1 - s ^ 2) ≤ K s - (1 - s) / 1000 ∧
    (1 - |s|) * (176 / 1000 + (34 / 1000) * |s| + (10 / 1000) * |s| ^ 2) ≤
      K s - (1 - s) / 1000 := by
  let z := |s|
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr hs⟩
  have hZ : z ^ 2 = s ^ 2 := sq_abs _
  have hpoly :
      (1 - z) * (176 / 1000 + (34 / 1000) * z + (10 / 1000) * z ^ 2) ≤
        K z - (1 - z) / 1000 := by
    have hinner : 177 / 1000 + (34 / 1000) * z + (10 / 1000) * z ^ 2 ≤ A + z * B + z ^ 2 * C := by
      have H₁ := mul_le_mul_of_nonneg_left hb hz.1
      have H₂ := mul_le_mul_of_nonneg_left hc (sq_nonneg z)
      linarith
    have H := mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr hz.2)
    linarith only [hK z hz, H]
  have hsign : K z - (1 - z) / 1000 ≤ K s - (1 - s) / 1000 := by
    by_cases hs' : 0 ≤ s
    · have he : z = s := abs_of_nonneg hs'
      simp [he]
    · have he : s = -z := by dsimp [z]; rw [abs_of_neg (lt_of_not_ge hs'), neg_neg]
      have He := hodd z hz
      have H := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * z from by positivity)
      linarith [he, show K (-z) = K s by rw [← he]]
  have hsec :
      (11 / 100 : ℝ) * (1 - z ^ 2) ≤
        (1 - z) * (176 / 1000 + (34 / 1000) * z + (10 / 1000) * z ^ 2) := by
    have hh : 0 ≤ (1 - z)^2 * (66 / 1000 - (10 / 1000 : ℝ) * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.2])
    nlinarith only [hh]
  exact ⟨by rw [← hZ]; exact hsec.trans (hpoly.trans hsign), hpoly.trans hsign⟩

end Filliman
