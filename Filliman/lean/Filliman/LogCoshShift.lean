module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

open MeasureTheory

public section

namespace Filliman

/-- Pairing opposite shifts gives the midpoint inequality for the log-cosh
remainder. The product of the two coshes exceeds the unshifted square by
`sinh c ^ 2`. -/
theorem log_cosh_shift_pair (x c : ℝ) :
    2 * Real.log (Real.cosh x) ≤ Real.log (Real.cosh (x + c)) + Real.log (Real.cosh (x - c)) := by
  have hprod : Real.cosh (x + c) * Real.cosh (x - c) =
      Real.cosh x ^ 2 + Real.sinh c ^ 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    calc
      _ = Real.cosh x ^ 2 * Real.cosh c ^ 2 - Real.sinh x ^ 2 * Real.sinh c ^ 2 := by ring
      _ = Real.cosh x ^ 2 * (1 + Real.sinh c ^ 2) -
          (Real.cosh x ^ 2 - 1) * Real.sinh c ^ 2 := by
        rw [show Real.cosh c ^ 2 = 1 + Real.sinh c ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq c],
          show Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 by
            linarith [Real.cosh_sq_sub_sinh_sq x]]
      _ = _ := by ring
  calc
    _ = Real.log (Real.cosh x ^ 2) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log (Real.cosh (x + c) * Real.cosh (x - c)) :=
      Real.log_le_log (pow_pos (Real.cosh_pos _) _) (hprod.symm ▸ le_add_of_nonneg_right (sq_nonneg _))
    _ = _ := Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'

private theorem abs_log_cosh_le (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _)), ← Real.log_exp |x|]
  apply Real.log_le_log (Real.cosh_pos _)
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

private theorem integrable_log_cosh_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) (c : ℝ) :
    Integrable (fun x ↦ Real.log (Real.cosh (Z x + c))) μ := by
  have hu : Integrable (fun x ↦ Z x + c) μ := hZ.add (integrable_const c)
  have hcontinuous : Continuous (fun x : ℝ ↦ Real.log (Real.cosh x)) :=
    Real.continuous_cosh.log (fun y ↦ (Real.cosh_pos y).ne')
  have hmeas := hcontinuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  apply hu.mono hmeas
  exact Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_log_cosh_le (Z x + c)

/-- The symmetric marginal difference arising from an exchangeable pair
allows removal of the constant shift in the transport bound. -/
theorem integral_log_cosh_le_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (hsym : Measure.map Z μ = Measure.map (fun x ↦ -Z x) μ) (c : ℝ) :
    (∫ x, Real.log (Real.cosh (Z x)) ∂μ) ≤
      ∫ x, Real.log (Real.cosh (Z x + c)) ∂μ := by
  let f (t : ℝ) := Real.log (Real.cosh t)
  have hf : Continuous f := Real.continuous_cosh.log (fun y ↦ (Real.cosh_pos y).ne')
  have h₀ : Integrable (fun x ↦ f (Z x)) μ := by
    simpa only [f, add_zero] using integrable_log_cosh_add hZ 0
  have hplus : Integrable (fun x ↦ f (Z x + c)) μ := integrable_log_cosh_add hZ c
  have hminus : Integrable (fun x ↦ f (Z x - c)) μ := by
    simpa only [sub_eq_add_neg] using integrable_log_cosh_add hZ (-c)
  have hmeas {ν : Measure ℝ} : AEStronglyMeasurable (fun y : ℝ ↦ f (y + c)) ν :=
    (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have heq :
      (∫ x, f (Z x + c) ∂μ) = ∫ x, f (Z x - c) ∂μ := by
    calc
      _ = ∫ y, f (y + c) ∂Measure.map Z μ := (integral_map hZ.aemeasurable hmeas).symm
      _ = ∫ y, f (y + c) ∂Measure.map (fun x ↦ -Z x) μ := by rw [hsym]
      _ = ∫ x, f (-Z x + c) ∂μ := integral_map hZ.aemeasurable.neg hmeas
      _ = _ := integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ by
        change f (-Z x + c) = f (Z x - c)
        rw [show -Z x + c = -(Z x - c) by ring]
        exact congrArg Real.log (Real.cosh_neg _)
  have h := integral_mono (h₀.const_mul 2) (hplus.add hminus) fun x ↦ log_cosh_shift_pair (Z x) c
  rw [integral_const_mul, integral_add' hplus hminus, ← heq] at h
  change (∫ x, f (Z x) ∂μ) ≤ ∫ x, f (Z x + c) ∂μ
  linarith only [h]

end Filliman
