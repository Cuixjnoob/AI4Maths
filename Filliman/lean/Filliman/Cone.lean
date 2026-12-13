module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

public section

namespace Filliman

/-- The positive-height cone with base `K` at height `a⁻¹`. -/
def sliceCone {k : ℕ} (K : Set (Fin k → ℝ)) (a : ℝ) :
    Set (ℝ × (Fin k → ℝ)) :=
  {x | 0 < x.1 ∧ x.2 ∈ (a * x.1) • K}

private theorem measurableSet_sliceCone {k : ℕ} {K : Set (Fin k → ℝ)}
    (hK : MeasurableSet K) {a : ℝ} (ha : 0 < a) :
    MeasurableSet (sliceCone K a) := by
  convert (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_fst).inter
    (hK.preimage (show Measurable (fun x : ℝ × (Fin k → ℝ) ↦ (a * x.1)⁻¹ • x.2) by
      fun_prop)) using 1
  ext x
  change (0 < x.1 ∧ x.2 ∈ (a * x.1) • K) ↔
    (0 < x.1 ∧ (a * x.1)⁻¹ • x.2 ∈ K)
  by_cases hx : 0 < x.1
  · simp only [hx, true_and]
    exact mem_smul_set_iff_inv_smul_mem₀ (mul_pos ha hx).ne' K x.2
  · simp [hx]

private theorem lintegral_height (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-(a * t)) * (a * t) ^ k) =
      ENNReal.ofReal ((k.factorial : ℝ) / a) := by
  have hInt : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-(a * t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
        (b := a) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)) one_pos ha)
  have hG : (∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(a * t))) =
      (1 / a) ^ (k + 1) * k.factorial := by
    have H := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (k : ℝ) + 1) (by positivity) ha
    have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    simp only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] at H
    rwa [hcast, Real.rpow_natCast] at H
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    calc
      _ = a ^ k * ∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(a * t)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        rw [mul_pow]
        ring
      _ = _ := by
        rw [hG, one_div, pow_succ (a⁻¹), inv_pow, div_eq_mul_inv]
        field_simp
  · convert hInt.const_mul (a ^ k) using 1
    funext t
    rw [mul_pow]
    ring
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_pos ha ht).le _)

/-- Integrating the exponential of the negative height over a cone multiplies
the volume of its base by `k! / a`, where the height coordinate is `a * t`. -/
theorem sliceCone_lintegral {k : ℕ} {K : Set (Fin k → ℝ)} (hK : MeasurableSet K)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in sliceCone K a, ENNReal.ofReal (Real.exp (-(a * x.1))) =
      volume K * ENNReal.ofReal ((k.factorial : ℝ) / a) := by
  let f : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(a * x.1)))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hC := measurableSet_sliceCone hK ha
  change ∫⁻ x in sliceCone K a, f x = _
  rw [← lintegral_indicator hC]
  change ∫⁻ x, (sliceCone K a).indicator f x ∂(volume.prod volume) = _
  rw [lintegral_prod _ (hf.indicator hC).aemeasurable]
  have hFiber (t : ℝ) :
      (∫⁻ y : Fin k → ℝ, (sliceCone K a).indicator f (t, y)) =
        (Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-(a * u)) *
          (a * u) ^ k) * volume K) t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have hpos : 0 < a * t := mul_pos ha ht
      rw [indicator_of_mem ht]
      have hsection : MeasurableSet ((a * t) • K) := by
        have he : (a * t) • K = (fun y : Fin k → ℝ ↦ (a * t)⁻¹ • y) ⁻¹' K := by
          ext y
          exact mem_smul_set_iff_inv_smul_mem₀ hpos.ne' K y
        rw [he]
        exact hK.preimage (by fun_prop)
      calc
        _ = ∫⁻ y : Fin k → ℝ, ((a * t) • K).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-(a * t)))) y := by
          apply lintegral_congr
          intro y
          have ht' : 0 < t := ht
          by_cases hy : y ∈ (a * t) • K <;> simp [sliceCone, f, ht', hy]
        _ = _ := by
          rw [lintegral_indicator_const hsection, Measure.addHaar_smul_of_nonneg volume hpos.le,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · rw [indicator_of_notMem ht]
      have ht' : ¬ 0 < t := ht
      simp [sliceCone, ht']
  simp_rw [hFiber]
  rw [lintegral_indicator measurableSet_Ioi,
    lintegral_mul_const _ (by fun_prop), lintegral_height k ha, mul_comm]


/-- Positive-height combinations of lifted vertices `(a⁻¹, v i)`. The
height-zero tip has no effect on the integral. -/
def vertexCone {ι : Type*} [Fintype ι] {k : ℕ} (v : ι → Fin k → ℝ) (a : ℝ) :
    Set (ℝ × (Fin k → ℝ)) :=
  {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧
    x = ((∑ i, w i) / a, ∑ i, w i • v i)}

theorem sliceCone_convexHull_eq_vertexCone {ι : Type*} [Fintype ι] {k : ℕ}
    (v : ι → Fin k → ℝ) {a : ℝ} (ha : 0 < a) :
    sliceCone (convexHull ℝ (Set.range v)) a = vertexCone v a := by
  classical
  ext x
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw, hsum, hy⟩ := hy
    let u (i : ι) : ℝ := if i ∈ s then (a * x.1) * w i else 0
    have hu (i : ι) : 0 ≤ u i := by
      by_cases hi : i ∈ s <;> simp [u, hi, mul_nonneg (mul_pos ha hx).le, hw]
    have husum : ∑ i, u i = a * x.1 := by
      simp only [u, ← sum_filter]
      rw [filter_mem_eq_inter, Finset.univ_inter, ← mul_sum, hsum, mul_one]
    have huvec : ∑ i, u i • v i = x.2 := by
      rw [← hxy, ← hy, affineCombination_eq_linear_combination s v w hsum]
      change (∑ i, u i • v i) = (a * x.1) • ∑ i ∈ s, w i • v i
      rw [Finset.smul_sum]
      simp only [u, ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter,
        Finset.univ_inter, mul_smul]
    refine ⟨u, hu, husum.symm ▸ mul_pos ha hx, Prod.ext ?_ huvec.symm⟩
    rw [husum, mul_comm, mul_div_cancel_right₀ _ ha.ne']
  · rintro ⟨w, hw, hs, rfl⟩
    let r : ℝ := ∑ i, w i
    let u (i : ι) : ℝ := w i / r
    change 0 < r / a ∧ (∑ i, w i • v i) ∈ (a * (r / a)) • convexHull ℝ (Set.range v)
    have hr : 0 < r := hs
    have hscale : a * (r / a) = r := by field_simp
    rw [hscale]
    refine ⟨div_pos hr ha, ∑ i, u i • v i, ?_, ?_⟩
    · refine mem_convexHull_of_exists_fintype u v (fun i ↦ div_nonneg (hw i) hr.le) ?_
        (fun i ↦ mem_range_self i) rfl
      simp only [u, ← sum_div]
      exact div_self hr.ne'
    · change r • (∑ i, u i • v i) = ∑ i, w i • v i
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro i _
      rw [smul_smul]
      change (r * (w i / r)) • v i = w i • v i
      rw [mul_comm r (w i / r), div_mul_cancel₀ _ hr.ne']

/-- The cone integral equals the volume of the projected convex hull times the
height factor. For the lift containing the all-ones vector the scale is `√N`. -/
theorem vertexCone_integral {ι : Type*} [Fintype ι] {k : ℕ}
    (v : ι → Fin k → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x in vertexCone v a, Real.exp (-(a * x.1)) =
      (k.factorial : ℝ) * (volume (convexHull ℝ (Set.range v))).toReal / a := by
  have hK := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  rw [← sliceCone_convexHull_eq_vertexCone v ha]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le))
    (by exact (show Measurable (fun x : ℝ × (Fin k → ℝ) ↦ Real.exp (-(a * x.1))) by
      fun_prop).aestronglyMeasurable)]
  rw [sliceCone_lintegral hK.measurableSet ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

end Filliman
