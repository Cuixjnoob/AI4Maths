module

public import Filliman.Rounding
public import Filliman.OneBlock
public import Filliman.Projection

open Finset

@[expose] public section

namespace Filliman

/-- The largest product of `d` positive integer sizes with total `q * d + r`. -/
def balancedConstant (q d r : ℕ) : ℕ := q ^ (d - r) * (q + 1) ^ r

private theorem log_balance (q d r : ℕ) (hq : 0 < q) (hr : r ≤ d) :
    Real.log (balancedConstant q d r : ℝ) =
      (d : ℝ) * Real.log q + (r : ℝ) * Real.log (1 + 1 / (q : ℝ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₁ : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  unfold balancedConstant
  push_cast
  rw [Real.log_mul (pow_ne_zero _ hq'.ne') (pow_ne_zero _ hq₁.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_sub hr,
    show 1 + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) by field_simp,
    Real.log_div hq₁.ne' hq'.ne']
  ring

namespace LiftedProjection

variable {ι : Type*} [Fintype ι] (A : LiftedProjection ι)

private theorem row_entropy (R : ℝ → ℝ) (q : ℕ) (hq : 2 ≤ q)
    (hR : ∀ s, |s| ≤ 1 → (11 / 100 : ℝ) * (1 - s ^ 2) ≤ R s) (i : ι) :
    (∑ j, A.c j * A.rho i j ^ 2 * (Real.log (1 / A.c j) - 2 * R (A.rho i j))) ≤
      logChord q (∑ j, A.rho i j ^ 2) := by
  let x (j : ι) := (1 / A.c j) * Real.exp (-2 * R (A.rho i j))
  let w (j : ι) := A.c j * A.rho i j ^ 2
  have hw (j : ι) : 0 ≤ w j := mul_nonneg (A.c_pos j).le (sq_nonneg _)
  have hx (j : ι) : 0 < x j := mul_pos (div_pos zero_lt_one (A.c_pos j)) (Real.exp_pos _)
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := w) (p := x)
    (fun j _ ↦ hw j) (A.row_normalized i) (fun j _ ↦ hx j)
  simp only [smul_eq_mul] at H
  have Hx : (∑ j, w j * x j) ≤ Real.exp (logChord q (∑ j, A.rho i j ^ 2)) := calc
    _ = ∑ j, A.rho i j ^ 2 * Real.exp (-2 * R (A.rho i j)) := by
      apply sum_congr rfl
      intro j _
      unfold w x
      field_simp [(A.c_pos j).ne']
    _ ≤ ∑ j, damp (A.rho i j ^ 2) := by
      apply sum_le_sum
      intro j _
      unfold damp
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith [hR _ (A.rho_abs_le i j)]
    _ ≤ _ := round_row univ _ q hq fun j _ ↦ ⟨sq_nonneg _, A.rho_sq_le i j⟩
  have Hl : Real.log (∑ j, w j * x j) ≤ logChord q (∑ j, A.rho i j ^ 2) := by
    by_cases h : (∑ j, w j * x j) = 0
    · have hh : ∀ j, w j = 0 := by
        intro j
        have hh := single_le_sum (s := univ) (f := fun j ↦ w j * x j)
          (fun j _ ↦ mul_nonneg (hw j) (hx j).le) (mem_univ j)
        rw [h] at hh
        exact (mul_eq_zero.mp (le_antisymm hh (mul_nonneg (hw j) (hx j).le))).resolve_right (hx j).ne'
      have hh' : ∑ j, w j = 1 := A.row_normalized i
      simp [hh] at hh'
    · have hnon : 0 ≤ ∑ j, w j * x j := sum_nonneg fun j _ ↦ mul_nonneg (hw j) (hx j).le
      have he : 0 < (∑ j, w j * x j) := lt_of_le_of_ne hnon (Ne.symm h)
      exact (Real.log_le_iff_le_exp he).mpr Hx
  rw [show (∑ j, A.c j * A.rho i j ^ 2 * (Real.log (1 / A.c j) - 2 * R (A.rho i j))) =
      ∑ j, w j * Real.log (x j) by
    exact sum_congr rfl fun j _ ↦ by
      rw [show Real.log (x j) = Real.log (1 / A.c j) - 2 * R (A.rho i j) by
        unfold x
        rw [Real.log_mul (div_pos zero_lt_one (A.c_pos j)).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring]]
  exact H.trans Hl

private theorem weighted_rows (f : ι → ℝ) :
    (∑ i, A.c i * ∑ j, A.rho i j ^ 2 * f j) = ∑ j, f j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ i, A.c i * A.rho j i ^ 2) * f j := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ ↦ by rw [A.rho_symm i j]; ring
    _ = _ := by rw [A.row_normalized, one_mul]

private theorem entropy_ge_two (R : ℝ → ℝ) (q d r : ℕ) (hq : 2 ≤ q) (hr : r ≤ d)
    (hN : Fintype.card ι = q * d + r) (hd : ∑ i, A.c i = d)
    (hR : ∀ s, |s| ≤ 1 → (11 / 100 : ℝ) * (1 - s ^ 2) ≤ R s) :
    A.entropy / 2 - A.angularSum R ≤ Real.log (balancedConstant q d r : ℝ) / 2 := by
  let y (j : ι) := A.c j * Real.log (1 / A.c j)
  have hN' : (Fintype.card ι : ℝ) = (q : ℝ) * d + r := by exact_mod_cast hN
  have Hrows (i : ι) :
      A.c i * (∑ j, A.c j * A.rho i j ^ 2 * (Real.log (1 / A.c j) - 2 * R (A.rho i j))) =
      A.c i * (∑ j, A.rho i j ^ 2 * y j) - 2 * ∑ j, A.P i j ^ 2 * R (A.rho i j) := by
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← A.rho_sq_mul i j]
    unfold y
    ring
  have hrow := sum_le_sum (s := univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (A.row_entropy R q hq hR i) (A.c_pos i).le
  simp only [Hrows, sum_sub_distrib, ← mul_sum, weighted_rows] at hrow
  have hch :
      (∑ i, A.c i * logChord q (∑ j, A.rho i j ^ 2)) =
        Real.log (balancedConstant q d r : ℝ) := by
    unfold logChord
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    have HH : (∑ i, A.c i * ((∑ j, A.rho i j ^ 2) - (q : ℝ))) = (r : ℝ) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd]
      have hh := A.weighted_rows (fun _ ↦ 1)
      simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at hh
      linarith only [hh, hN']
    simp_rw [← mul_assoc]
    rw [← sum_mul, HH, hd, log_balance q d r (by omega) hr]
  rw [hch] at hrow
  change (∑ i, y i) / 2 - A.angularSum R ≤ _
  unfold angularSum
  linarith

private theorem oneContribution (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    c * (1-c) * oneCorrection (1/c - 1) =
      (c * Real.log (1/c) - (1-c) * Real.log 2) / 2 := by
  rcases lt_or_eq_of_le hc' with hh | rfl
  · have ha : 0 < 1/c-1 := sub_pos.mpr ((lt_div_iff₀ hc).mpr (by simpa using hh))
    rw [oneCorrection_formula ha, show 1 + (1 / c - 1) = 1 / c by ring]
    have hche : 1 - c ≠ 0 := sub_ne_zero.mpr hh.ne'
    field_simp [hc.ne', ha.ne', hche]
  · norm_num

private theorem entropy_one (R : ℝ → ℝ) (d r : ℕ) (hr : r ≤ d)
    (hN : Fintype.card ι = d + r) (hd : ∑ i, A.c i = d) (hR₀ : R 1 = 0)
    (hR : ∀ s, |s| ≤ 1 →
      (1 - |s|) * (176 / 1000 + (34 / 1000) * |s| + (10 / 1000) * |s| ^ 2) ≤ R s) :
    A.entropy / 2 - A.angularSum R ≤ Real.log (balancedConstant 1 d r : ℝ) / 2 := by
  classical
  let a (i : ι) := 1 / A.c i - 1
  let B (i j : ι) := if i = j then 0 else A.P i j ^ 2
  have ha (i : ι) : 0 ≤ a i :=
    sub_nonneg.mpr ((le_div_iff₀ (A.c_pos i)).mpr (by simpa using A.c_le_one i))
  have hB (i j : ι) : 0 ≤ B i j := by unfold B; split <;> positivity
  have hBs (i j : ι) : B i j = B j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp [B, h, Ne.symm h, A.symmetric.apply i j]
  have hBr (i : ι) : (∑ j, B i j) = A.c i * (1 - A.c i) := by
    have h := sum_erase_add univ (B i) (mem_univ i)
    have hp := sum_erase_add univ (fun j ↦ A.P i j ^ 2) (mem_univ i)
    have hs : ∑ j ∈ univ.erase i, B i j = ∑ j ∈ univ.erase i, A.P i j ^ 2 := by
      exact sum_congr rfl fun j hj ↦ by simp [B, Ne.symm (ne_of_mem_erase hj)]
    rw [hs, show B i i = 0 by simp [B], add_zero] at h
    rw [A.row_sq] at hp
    change (∑ j ∈ univ.erase i, A.P i j ^ 2) + A.c i ^ 2 = A.c i at hp
    nlinarith
  have hK :
      A.angularSum R = ∑ i, ∑ j, B i j * R (A.rho i j) := by
    unfold angularSum
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      by_cases h : i = j
      · subst j
        simp [B, A.rho_diag, hR₀]
      · simp [B, h]
  have hLeft :
      (∑ i, ∑ j, B i j * oneCorrection (a i)) =
        ∑ i, A.c i * (1 - A.c i) * oneCorrection (a i) := by
    simp_rw [← sum_mul, hBr]
  have hRight :
      (∑ i, ∑ j, B i j * oneCorrection (a j)) =
        ∑ i, A.c i * (1 - A.c i) * oneCorrection (a i) := by
    rw [sum_comm]
    refine (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_).trans hLeft
    rw [hBs j i]
  have hP :
      (∑ i, ∑ j, B i j * ((oneCorrection (a i) + oneCorrection (a j)) / 2)) ≤
        A.angularSum R := by
    rw [hK]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst j
      simp [B]
    exact mul_le_mul_of_nonneg_left
      (oneCorrection_pair _ _ _ _ (ha i) (ha j) (A.rho_abs_le i j) (A.complementary_sq i j hij)
        (hR _ (A.rho_abs_le i j))) (hB i j)
  have hS :
      (∑ i, ∑ j, B i j * ((oneCorrection (a i) + oneCorrection (a j)) / 2)) =
        (∑ i, A.c i * (1 - A.c i) * oneCorrection (a i)) := by
    simp_rw [← mul_div_assoc, ← sum_div, mul_add, sum_add_distrib]
    rw [hLeft, hRight]
    ring
  rw [hS] at hP
  simp_rw [a, oneContribution _ (A.c_pos _) (A.c_le_one _)] at hP
  rw [← sum_div, sum_sub_distrib, ← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← entropy, hd] at hP
  have hN' : (Fintype.card ι : ℝ) = (d : ℝ) + r := by exact_mod_cast hN
  rw [log_balance 1 d r (by omega) hr]
  norm_num
  rw [hN'] at hP
  linarith

/-- Equation (11), starting from the transport bound for `I` and the two
Gaussian angular inequalities. The trace of the lifted projection is `d`. -/
theorem projection_deficit (K : ℝ → ℝ) (I : ℝ) (q d r : ℕ)
    (hq : 1 ≤ q) (hr : r ≤ d) (hN : Fintype.card ι = q * d + r)
    (hd : ∑ i, A.c i = d) (hK₁ : K 1 = 0)
    (htransport : -(A.entropy / 2) + A.angularSum K ≤ Real.log I)
    (hR₂ : ∀ s, |s| ≤ 1 →
      (11 / 100 : ℝ) * (1 - s ^ 2) ≤ K s - (1 - s) / 1000)
    (hR₁ : ∀ s, |s| ≤ 1 →
      (1 - |s|) * (176 / 1000 + (34 / 1000) * |s| + (10 / 1000) * |s| ^ 2) ≤
        K s - (1 - s) / 1000) :
    A.angularDefect / 1000 ≤ Real.log I + Real.log (balancedConstant q d r : ℝ) / 2 := by
  let R (s : ℝ) := K s - (1 - s) / 1000
  have H : A.entropy / 2 - A.angularSum R ≤ Real.log (balancedConstant q d r : ℝ) / 2 := by
    by_cases h : q = 1
    · subst q
      exact A.entropy_one R d r hr (by simpa using hN) hd (by simp [R, hK₁]) hR₁
    · exact A.entropy_ge_two R q d r (by omega) hr hN hd hR₂
  rw [A.angular_split] at htransport
  change -(A.entropy / 2) + (A.angularSum R + A.angularDefect / 1000) ≤ Real.log I at htransport
  linarith

/-- Consequence of (11) in the equality case of the volume bound. -/
theorem block_average_of_zero_log_deficit (I : ℝ) (M : ℕ)
    (hbound : A.angularDefect / 1000 ≤ Real.log I + Real.log (M : ℝ) / 2)
    (heq : Real.log I + Real.log (M : ℝ) / 2 = 0) (i j : ι) :
    A.P i j = A.blockEntry i j := by
  have h := A.angularDefect_nonneg
  apply A.block_average_of_zero_defect _ i j
  linarith

/-- Minimum of the normalized positive volume, with the block form in the equality case. -/
theorem normalized_volume_minimum (I : ℝ) (M : ℕ) (hI : 0 < I) (hM : 0 < M)
    (hbound : A.angularDefect / 1000 ≤ Real.log I + Real.log (M : ℝ) / 2) :
    1 / Real.sqrt (M : ℝ) ≤ I ∧
      (I = 1 / Real.sqrt (M : ℝ) → ∀ i j, A.P i j = A.blockEntry i j) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs := Real.sqrt_pos.mpr hM'
  have hLog : Real.log (1 / Real.sqrt (M : ℝ)) = -Real.log (M : ℝ) / 2 := by
    rw [Real.log_div one_ne_zero hs.ne', Real.log_one, Real.log_sqrt hM'.le]
    ring
  have hD := A.angularDefect_nonneg
  constructor
  · apply (Real.log_le_log_iff (div_pos zero_lt_one hs) hI).mp
    rw [hLog]
    linarith
  · intro h i j
    apply A.block_average_of_zero_log_deficit I M hbound _ i j
    rw [h, hLog]
    ring

end LiftedProjection
end Filliman
