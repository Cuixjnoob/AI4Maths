module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

open Filter MeasureTheory Set MeasureTheory.Measure
open scoped ENNReal

public section

namespace Filliman

private theorem integral_log_le_log_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → ℝ}
    (hpos : ∀ x, 0 < w x) (hw : Integrable w μ)
    (hlog : Integrable (fun x ↦ Real.log (w x)) μ) :
    0 < (∫ x, w x ∂μ) ∧ (∫ x, Real.log (w x) ∂μ) ≤ Real.log (∫ x, w x ∂μ) := by
  let J := ∫ x, w x ∂μ
  have hJ : 0 < J := by
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hw).2
    have hs : Function.support w = univ := by
      ext x
      simp [(hpos x).ne']
    rw [hs, measure_univ]
    exact zero_lt_one
  have hp (x : X) : Real.log (w x) - Real.log J ≤ w x / J - 1 := by
    rw [← Real.log_div (hpos x).ne' hJ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hpos x) hJ)
  have hi := integral_mono (hlog.sub (integrable_const (Real.log J)))
    ((hw.div_const J).sub (integrable_const 1)) hp
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hlog (integrable_const (Real.log J)),
    integral_sub (hw.div_const J) (integrable_const 1), integral_div] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  change (∫ x, Real.log (w x) ∂μ) - Real.log J ≤ J / J - 1 at hi
  rw [div_self hJ.ne', sub_self] at hi
  exact ⟨hJ, sub_nonpos.mp hi⟩

/-- The change-of-variables and Jensen step for an injective transport.
The positive probability density and the weight of the target are kept
explicit so the result applies to the Gaussian transport. -/
theorem log_cone_ge_integral_log_jacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [IsAddHaarMeasure ν]
    {F : E → E} {dF : E → E →L[ℝ] E} {C : Set E}
    {density weight : E → ℝ}
    (hderiv : ∀ x, HasFDerivAt F (dF x) x) (hinj : Function.Injective F)
    (himage : range F ⊆ C) (hdet : ∀ x, 0 < (dF x).det)
    (hDensity : Measurable density) (hPositive : ∀ x, 0 < density x)
    (hProbability : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (density x)))
    (hTarget : IntegrableOn (fun x ↦ Real.exp (-weight x)) C ν)
    (hLog : Integrable (fun x ↦ Real.log (dF x).det - weight (F x) - Real.log (density x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (density x))) :
    (∫ x, (Real.log (dF x).det - weight (F x) - Real.log (density x))
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (density x))) ≤
      Real.log (∫ x in C, Real.exp (-weight x) ∂ν) := by
  let μ := ν.withDensity fun x ↦ ENNReal.ofReal (density x)
  have : IsProbabilityMeasure μ := hProbability
  let g (x : E) := Real.exp (-weight x)
  let w (x : E) := (dF x).det * g (F x) / density x
  have hwpos (x : E) : 0 < w x := div_pos (mul_pos (hdet x) (Real.exp_pos _)) (hPositive x)
  have hwithin (x : E) (_ : x ∈ univ) : HasFDerivWithinAt F (dF x) univ x :=
    (hderiv x).hasFDerivWithinAt
  have hImageInt : IntegrableOn g (F '' univ) ν := by
    rw [image_univ]
    exact hTarget.mono_set himage
  have hJacInt := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    ν MeasurableSet.univ hwithin hinj.injOn g).mp hImageInt
  rw [integrableOn_univ] at hJacInt
  have hρ : Measurable (fun x ↦ ENNReal.ofReal (density x)) := hDensity.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂ν, ENNReal.ofReal (density x) < ∞ :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  have hWeighted (x : E) :
      (ENNReal.ofReal (density x)).toReal • w x = |(dF x).det| • g (F x) := by
    rw [ENNReal.toReal_ofReal (hPositive x).le, abs_of_pos (hdet x)]
    change density x * ((dF x).det * g (F x) / density x) = _
    rw [mul_comm (density x), div_mul_cancel₀ _ (hPositive x).ne']
    rfl
  have hw : Integrable w μ := by
    apply (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable hρtop).2
    exact hJacInt.congr (Filter.Eventually.of_forall (fun x ↦ (hWeighted x).symm))
  have hlogw (x : E) :
      Real.log (w x) = Real.log (dF x).det - weight (F x) - Real.log (density x) := by
    dsimp [w, g]
    rw [Real.log_div (mul_ne_zero (hdet x).ne' (Real.exp_pos _).ne') (hPositive x).ne',
      Real.log_mul (hdet x).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlogwInt : Integrable (fun x ↦ Real.log (w x)) μ :=
    hLog.congr (Filter.Eventually.of_forall (fun x ↦ (hlogw x).symm))
  obtain ⟨hpos, hJ⟩ := integral_log_le_log_integral hwpos hw hlogwInt
  simp_rw [hlogw] at hJ
  have hChange : (∫ x, w x ∂μ) = ∫ x in range F, g x ∂ν := by
    change (∫ x, w x ∂ν.withDensity (fun x ↦ ENNReal.ofReal (density x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρ hρtop]
    simp_rw [hWeighted]
    simpa only [image_univ, Measure.restrict_univ] using
      (integral_image_eq_integral_abs_det_fderiv_smul ν MeasurableSet.univ
        hwithin hinj.injOn g).symm
  apply hJ.trans
  apply Real.log_le_log hpos
  rw [hChange]
  exact setIntegral_mono_set hTarget (Filter.Eventually.of_forall (fun x ↦ (Real.exp_pos _).le))
    (Filter.Eventually.of_forall himage)

end Filliman
