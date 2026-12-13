module

public import Filliman.Scalar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory intervalIntegral

public section

namespace Filliman

private noncomputable def kernel (a t : ℝ) := (1 + a) / (1 + a * t)

private theorem kernel_cont {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (kernel a) (uIcc (0 : ℝ) 1) := by
  unfold kernel
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have h := mul_nonneg ha ht.1
  linarith

/-- The complementary-projection correction in the case `q = 1`,
written as an integral to include its continuous value at zero. -/
noncomputable def oneCorrection (a : ℝ) : ℝ :=
    ((∫ t in (0 : ℝ)..1, kernel a t) - (1 + a) * Real.log 2) / 2

theorem oneCorrection_formula {a : ℝ} (ha : 0 < a) :
    oneCorrection a = (1 + a) / 2 * (Real.log (1 + a) / a - Real.log 2) := by
  have he : (∫ t in (0 : ℝ)..1, kernel a t) = (1 + a) * Real.log (1 + a) / a := by
    have hF (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t ↦ (1 + a) / a * Real.log (1 + a * t)) (kernel a t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have hpos : 0 < 1 + a * t := by have := mul_nonneg ha.le ht.1; linarith
      have H := (((((hasDerivAt_id t).const_mul a).const_add 1).log hpos.ne').const_mul
        ((1 + a) / a))
      convert H using 1
      · rfl
      · simp only [kernel, id_eq, mul_one]
        field_simp
    rw [integral_eq_sub_of_hasDerivAt hF (kernel_cont ha.le).intervalIntegrable]
    simp
    ring
  unfold oneCorrection
  rw [he]
  ring

theorem oneCorrection_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    oneCorrection b ≤ oneCorrection a := by
  have hb := ha.trans hab
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      kernel b t ≤ kernel a t + (b - a) * (1 - t) := by
    have hat : 0 ≤ a * t := mul_nonneg ha ht.1
    have hbt : 0 ≤ b * t := mul_nonneg hb ht.1
    have hd : 1 ≤ (1 + a * t) * (1 + b * t) := by
      nlinarith [mul_nonneg hat hbt]
    have hnon : 0 ≤ (b - a) * (1 - t) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.2)
    have H : kernel b t - kernel a t =
        ((b - a) * (1 - t)) / ((1 + a * t) * (1 + b * t)) := by
      unfold kernel
      have ha' : 1 + a * t ≠ 0 := by linarith
      have hb' : 1 + b * t ≠ 0 := by linarith
      have hh : 1 + t * a ≠ 0 := by simpa only [mul_comm t a] using ha'
      field_simp [ha', hb', hh]
      ring
    have H' := (div_le_iff₀ (by linarith : 0 < (1 + a * t) * (1 + b * t))).mpr
      (by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hd)] :
        (b - a) * (1 - t) ≤ (b - a) * (1 - t) * ((1 + a * t) * (1 + b * t)))
    linarith
  have hw : IntervalIntegrable (fun t : ℝ ↦ (b - a) * (1 - t)) volume 0 1 :=
    (show Continuous (fun t : ℝ ↦ (b - a) * (1 - t)) by fun_prop).intervalIntegrable 0 1
  have hi := integral_mono_on zero_le_one (kernel_cont hb).intervalIntegrable
    ((kernel_cont ha).intervalIntegrable.add hw) hpt
  rw [intervalIntegral.integral_add (kernel_cont ha).intervalIntegrable hw, intervalIntegral.integral_const_mul] at hi
  have H : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
    have hf (t : ℝ) : HasDerivAt (fun t ↦ t - t^2/2) (1-t) t := by
      convert (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1
      · rfl
      · simp only [id_eq]
        ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
      ((show Continuous (fun t : ℝ ↦ 1 - t) from by fun_prop).intervalIntegrable _ _)]
    norm_num
  rw [H] at hi
  have hh := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])
  unfold oneCorrection
  nlinarith

theorem oneCorrection_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (oneCorrection a + oneCorrection b) / 2 ≤ oneCorrection ((a + b) / 2) := by
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (kernel a t + kernel b t) / 2 ≤ kernel ((a + b) / 2) t := by
    have hat : 0 ≤ a * t := mul_nonneg ha ht.1
    have hbt : 0 ≤ b * t := mul_nonneg hb ht.1
    have habt : 0 ≤ (a + b) * t := mul_nonneg (add_nonneg ha hb) ht.1
    have hmidt : 0 ≤ (a + b) / 2 * t :=
      mul_nonneg (by positivity) ht.1
    have he : kernel ((a + b) / 2) t - (kernel a t + kernel b t) / 2 =
        (a - b) ^ 2 * t * (1 - t) / (2 * (1 + a * t) * (1 + b * t) * (2 + (a + b) * t)) := by
      unfold kernel
      have ha' : 1 + a * t ≠ 0 := by linarith
      have hb' : 1 + b * t ≠ 0 := by linarith
      have hm' : 1 + (a + b) / 2 * t ≠ 0 := by linarith
      have hp' : 2 + (a + b) * t ≠ 0 := by linarith
      field_simp [ha', hb', hm', hp']
      ring
    have hnon : 0 ≤ (a - b) ^ 2 * t * (1 - t) /
        (2 * (1 + a * t) * (1 + b * t) * (2 + (a + b) * t)) :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1) (by linarith [ht.2])) (by positivity)
    linarith
  have hₐ : IntervalIntegrable (kernel a) volume 0 1 := (kernel_cont ha).intervalIntegrable
  have hᵦ : IntervalIntegrable (kernel b) volume 0 1 := (kernel_cont hb).intervalIntegrable
  have hi := integral_mono_on zero_le_one ((hₐ.add hᵦ).div_const 2)
    (kernel_cont (show 0 ≤ (a + b) / 2 by positivity)).intervalIntegrable hpt
  rw [intervalIntegral.integral_div, integral_add hₐ hᵦ] at hi
  unfold oneCorrection
  linarith

private theorem integral_tangent :
    (∫ t in (0 : ℝ)..1, (1 - t) / (1 + t)^2) = 1 - Real.log 2 := by
  have hF (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ -2 / (1 + t) - Real.log (1 + t)) ((1 - t) / (1 + t)^2) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have h := ((hasDerivAt_id t).const_add 1)
    have hh := ((h.inv hpos.ne').const_mul (-2)).sub (h.log hpos.ne')
    convert hh using 1
    · ext x
      rw [div_eq_mul_inv]
      rfl
    · simp only [id_eq]
      field_simp [hpos.ne']
      ring
  rw [integral_eq_sub_of_hasDerivAt hF]
  · norm_num
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have : 0 < 1 + t := by linarith [ht.1]
    positivity

private theorem integral_curvature :
    (∫ t in (0 : ℝ)..1, t * (1 - t) / (1 + t)^3) = 3 / 4 - Real.log 2 := by
  have hF (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ -Real.log (1 + t) - 3 / (1 + t) + ((1 + t)⁻¹)^2)
        (t * (1 - t) / (1 + t)^3) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have h := (hasDerivAt_id t).const_add 1
    have hi := h.inv hpos.ne'
    have hh := (((h.log hpos.ne').neg.sub (hi.const_mul 3)).add (hi.pow 2))
    convert hh using 1
    · ext x
      rw [div_eq_mul_inv]
      rfl
    · simp only [id_eq, Pi.inv_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp [hpos.ne']
      ring
  rw [integral_eq_sub_of_hasDerivAt hF]
  · norm_num
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have : 0 < 1 + t := by linarith [ht.1]
    positivity

/-- The explicit quadratic upper bound of the `q = 1` argument. -/
theorem oneCorrection_upper {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    oneCorrection a ≤ (1 - a) * (169 / 1000 + (25 / 1000) * a) := by
  let L (t : ℝ) := (1 - t) / (1 + t)^2
  let C (t : ℝ) := t * (1 - t) / (1 + t)^3
  have hpos (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < 1 + t := by
    rw [uIcc_of_le zero_le_one] at ht
    linarith [ht.1]
  have hLi : IntervalIntegrable L volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht ↦ pow_ne_zero _ (hpos t ht).ne'))
  have hCi : IntervalIntegrable C volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht ↦ pow_ne_zero _ (hpos t ht).ne'))
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      kernel a t ≤ kernel 1 t + (a - 1) * L t - (a - 1)^2 * C t := by
    have hat := mul_nonneg ha.1 ht.1
    have hT : 0 ≤ t := ht.1
    have haT : a * t ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) ht.1]
    have he : kernel a t =
        kernel 1 t + (a - 1) * L t - (a - 1)^2 * (t * (1 - t) / ((1 + a*t) * (1 + t)^2)) := by
      unfold kernel L
      field_simp
      ring
    rw [he]
    have hh : C t ≤ t * (1 - t) / ((1 + a*t) * (1 + t)^2) := by
      apply div_le_div_of_nonneg_left (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by positivity)
      simpa [C, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        (mul_le_mul_of_nonneg_right (show 1 + a*t ≤ 1 + t by linarith) (sq_nonneg (1 + t)))
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (a - 1))]
  have h₁ : IntervalIntegrable (kernel 1) volume 0 1 := (kernel_cont zero_le_one).intervalIntegrable
  have hi := integral_mono_on zero_le_one (kernel_cont ha.1).intervalIntegrable
    ((h₁.add (hLi.const_mul _)).sub (hCi.const_mul _)) hpt
  rw [intervalIntegral.integral_sub (h₁.add (hLi.const_mul _)) (hCi.const_mul _),
    intervalIntegral.integral_add h₁ (hLi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ t in (0 : ℝ)..1, L t) = 1 - Real.log 2 from integral_tangent,
    show (∫ t in (0 : ℝ)..1, C t) = 3 / 4 - Real.log 2 from integral_curvature] at hi
  have hc₁ := oneCorrection_formula (a := 1) zero_lt_one
  norm_num at hc₁
  unfold oneCorrection at hc₁
  have H₁ := mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 694/1000 - Real.log 2 by
    linarith [Real.log_two_lt_d9])
  have H₂ := mul_nonneg (sq_nonneg (a - 1)) (show 0 ≤ 7/10 - Real.log 2 by
    linarith [Real.log_two_lt_d9])
  unfold oneCorrection
  nlinarith

/-- The degree-two angular bound dominates the correction for complementary entries. -/
theorem oneCorrection_pair (a b ρ R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : |ρ| ≤ 1)
    (hcomp : ρ ^ 2 ≤ a * b)
    (hR : (1 - |ρ|) * (176 / 1000 + (34 / 1000) * |ρ| + (10 / 1000) * |ρ| ^ 2) ≤ R) :
    (oneCorrection a + oneCorrection b) / 2 ≤ R := by
  have hab : |ρ| ≤ (a + b) / 2 := by
    have hS : ((a + b) / 2)^2 ≥ |ρ| ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (a - b)]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (show 0 ≤ (a + b) / 2 by positivity) hS
  have h :=  mul_nonneg (sub_nonneg.mpr hρ) (show 0 ≤ (7 / 1000 : ℝ) +
    (9 / 1000) * |ρ| + (10 / 1000) * |ρ| ^ 2 by positivity)
  have hle :
      (1 - |ρ|) * (169 / 1000 + (25 / 1000) * |ρ|) ≤
        (1 - |ρ|) * (176 / 1000 + (34 / 1000) * |ρ| + (10 / 1000) * |ρ| ^ 2) := by
    nlinarith only [h]
  exact (oneCorrection_midpoint ha hb).trans ((oneCorrection_antitone (abs_nonneg _) hab).trans
    ((oneCorrection_upper ⟨abs_nonneg _, hρ⟩).trans (hle.trans hR)))

end Filliman
