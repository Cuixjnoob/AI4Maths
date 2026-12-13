module

public import Polya.IntervalModes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

import Mathlib.Tactic

open MeasureTheory Set
open scoped BigOperators ENNReal

public section

namespace Polya

/-- The half-order weight at a longitudinal index, with scale length divided by π. -/
noncomputable def intervalRieszWeight (a E x : ℝ) : ℝ :=
  Real.sqrt (E - (x / a) ^ 2)

theorem intervalRieszWeight_continuous (a E : ℝ) : Continuous (intervalRieszWeight a E) := by
  unfold intervalRieszWeight
  fun_prop

private theorem weight_nonneg (a E x : ℝ) : 0 ≤ intervalRieszWeight a E x :=
  Real.sqrt_nonneg _

private theorem weight_antitone {a : ℝ} (ha : 0 < a) (E : ℝ) :
    AntitoneOn (intervalRieszWeight a E) (Ici 0) := by
  intro x hx y hy hxy
  apply Real.sqrt_le_sqrt
  apply sub_le_sub_left
  exact (sq_le_sq₀ (div_nonneg hx ha.le) (div_nonneg hy ha.le)).mpr
    (div_le_div_of_nonneg_right hxy ha.le)

private theorem weight_strict {a E x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hxy : x < y) (hcut : x < a * Real.sqrt E) :
    intervalRieszWeight a E y < intervalRieszWeight a E x := by
  have hxE : (x / a) ^ 2 < E := (Real.lt_sqrt (div_nonneg hx ha.le)).mp
    ((div_lt_iff₀ ha).mpr (by simpa only [mul_comm] using hcut))
  unfold intervalRieszWeight
  apply (Real.sqrt_lt_sqrt_iff_of_pos (sub_pos.mpr hxE)).mpr
  apply sub_lt_sub_left
  exact (sq_lt_sq₀ (div_nonneg hx ha.le) (div_nonneg (hx.trans hxy.le) ha.le)).mpr
    (div_lt_div_of_pos_right hxy ha)

private theorem weight_zero_after_cutoff {a E x : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    (hx : a * Real.sqrt E ≤ x) : intervalRieszWeight a E x = 0 := by
  have hx' : Real.sqrt E ≤ x / a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hx)
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg E) ((Real.sqrt_nonneg E).trans hx')).mpr hx'
  rw [Real.sq_sqrt hE] at hs
  exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hs)

private theorem integrableOn_after_cutoff {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    IntegrableOn (intervalRieszWeight a E) (Ioi (a * Real.sqrt E)) := by
  have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi (a * Real.sqrt E)) := by simp
  exact hzero.congr_fun (fun _ hx ↦ (weight_zero_after_cutoff ha hE hx.le).symm)
    measurableSet_Ioi

/-- Integrability of the supported profile on nonnegative indices. -/
theorem intervalRieszWeight_integrableOn {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    IntegrableOn (intervalRieszWeight a E) (Ioi 0) := by
  let A := a * Real.sqrt E
  have hA : 0 ≤ A := mul_nonneg ha.le (Real.sqrt_nonneg E)
  rw [← Ioc_union_Ioi_eq_Ioi hA]
  exact IntegrableOn.union
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mp
      ((intervalRieszWeight_continuous a E).intervalIntegrable 0 A))
    (integrableOn_after_cutoff ha hE)

private theorem quarter_disk_integral :
    (∫ x : ℝ in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 4 := by
  let g (x : ℝ) := Real.sqrt (1 - x ^ 2)
  have hcont : Continuous g := by unfold g; fun_prop
  have heven : (∫ x in (-1 : ℝ)..0, g x) = ∫ x in (0 : ℝ)..1, g x := by
    rw [← show (∫ x in (0 : ℝ)..1, g (-x)) = ∫ x in (-1 : ℝ)..0, g x by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g)]
    apply intervalIntegral.integral_congr
    intro x _
    simp [g]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable 0 1)
  rw [heven, show (∫ x in (-1 : ℝ)..1, g x) = Real.pi / 2 from integral_sqrt_one_sub_sq] at hsplit
  change (∫ x in (0 : ℝ)..1, g x) = Real.pi / 4
  linarith

/-- Integral of the half-order interval profile at any positive energy. -/
theorem intervalRieszWeight_integral {a E : ℝ} (ha : 0 < a) (hE : 0 < E) :
    (∫ x in Ioi 0, intervalRieszWeight a E x) = Real.pi * a * E / 4 := by
  let s := Real.sqrt E
  let A := a * s
  have hs : 0 < s := Real.sqrt_pos.mpr hE
  have hss : s ^ 2 = E := Real.sq_sqrt hE.le
  have hA : 0 < A := mul_pos ha hs
  have htail : (∫ x in Ioi A, intervalRieszWeight a E x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (show EqOn (intervalRieszWeight a E) (fun _ ↦ 0) (Ioi A) from
        fun _ hx ↦ weight_zero_after_cutoff ha hE.le hx.le), integral_zero]
  rw [← intervalIntegral.integral_interval_add_Ioi
    (intervalRieszWeight_integrableOn ha hE.le) (integrableOn_after_cutoff ha hE.le),
    htail, add_zero]
  have hscale (x : ℝ) : intervalRieszWeight a E x =
      s * Real.sqrt (1 - (x / A) ^ 2) := by
    have hr : E - (x / a) ^ 2 = E * (1 - (x / A) ^ 2) := by
      rw [← hss]
      unfold A
      field_simp
    rw [intervalRieszWeight, hr, Real.sqrt_mul hE.le]
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul]
  change s * (∫ x in (0 : ℝ)..A, (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (x / A)) = _
  rw [intervalIntegral.integral_comp_div (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) hA.ne',
    zero_div, div_self hA.ne', smul_eq_mul,
    quarter_disk_integral]
  change s * (a * s * (Real.pi / 4)) = _
  rw [← hss]
  ring

/-- Positive-index and nonnegative-index half-order sums strictly bracket the integral. -/
theorem interval_halfOrder_strict {a E : ℝ} (ha : 0 < a) (hE : 0 < E) :
    (∑' j : ℕ, intervalRieszWeight a E (j + 1 : ℕ)) < Real.pi * a * E / 4 ∧
    Real.pi * a * E / 4 < ∑' j : ℕ, intervalRieszWeight a E j := by
  let f := intervalRieszWeight a E
  have hf : Continuous f := intervalRieszWeight_continuous a E
  have hanti : AntitoneOn f (Ici 0) := weight_antitone ha E
  have hanti1 : AntitoneOn f (Ici 1) := hanti.mono (Ici_subset_Ici.mpr zero_le_one)
  have hn (x : ℝ) : 0 ≤ f x := weight_nonneg a E x
  have hin : IntegrableOn f (Ioi 0) := intervalRieszWeight_integrableOn ha hE.le
  have hin1 : IntegrableOn f (Ioi 1) := hin.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsum : Summable (fun j : ℕ ↦ f j) :=
    hanti.summable_of_integrableOn_Ioi_zero hin (fun x _ ↦ hn x)
  have hsum1 : Summable (fun j : ℕ ↦ f (j + 1 : ℕ)) := (summable_nat_add_iff 1).mpr hsum
  have hanti1' : AntitoneOn f (Ici ((1 : ℕ) : ℝ)) := by simpa only [Nat.cast_one] using hanti1
  have hin1' : IntegrableOn f (Ioi ((1 : ℕ) : ℝ)) := by simpa only [Nat.cast_one] using hin1
  have htailD : (∑' j : ℕ, f (j + 1 + 1 : ℕ)) ≤ (∫ x in Ioi 1, f x) := by
    simpa only [Nat.cast_one] using
      hanti1'.tsum_comp_add_le_integral 1 hin1' (fun x _ ↦ hn x)
  have htailN : (∫ x in Ioi 1, f x) ≤ ∑' j : ℕ, f (j + 1 : ℕ) := by
    simpa only [Nat.cast_one] using
      hanti1'.integral_le_tsum_comp_add 1 hsum (fun x _ ↦ hn x)
  have hrad : 0 < a * Real.sqrt E := mul_pos ha (Real.sqrt_pos.mpr hE)
  let t := min (1 / 2 : ℝ) (a * Real.sqrt E / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (half_pos hrad)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htc : t < a * Real.sqrt E := (min_le_right _ _).trans_lt (half_lt_self hrad)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hfirstD : f 1 < ∫ x in (0 : ℝ)..1, f x := by
    have hc := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (f := fun _ ↦ f 1) continuousOn_const hf.continuousOn
      (fun x hx ↦ hanti hx.1.le zero_le_one hx.2) ⟨t, ht, weight_strict ha ht0.le ht1 htc⟩
    simpa using hc
  have hfirstN : (∫ x in (0 : ℝ)..1, f x) < f 0 := by
    have hc := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hf.continuousOn (g := fun _ ↦ f 0) continuousOn_const
      (fun x hx ↦ hanti le_rfl hx.1.le hx.1.le) ⟨t, ht, weight_strict ha le_rfl ht0 hrad⟩
    simpa using hc
  have hsplit : (∫ x in (0 : ℝ)..1, f x) + (∫ x in Ioi 1, f x) =
      Real.pi * a * E / 4 := (intervalIntegral.integral_interval_add_Ioi hin hin1).trans
        (intervalRieszWeight_integral ha hE)
  change (∑' j : ℕ, f (j + 1 : ℕ)) < _ ∧ _ < ∑' j : ℕ, f j
  rw [hsum1.tsum_eq_zero_add, hsum.tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one]
  exact ⟨by linarith, by linarith⟩

/-- The interval comparison in length coordinates. -/
theorem interval_halfOrder_length_strict {length E : ℝ} (hl : 0 < length) (hE : 0 < E) :
    (∑' j : ℕ, intervalRieszWeight (length / Real.pi) E (j + 1 : ℕ)) < length * E / 4 ∧
    length * E / 4 < ∑' j : ℕ, intervalRieszWeight (length / Real.pi) E j := by
  convert interval_halfOrder_strict (div_pos hl Real.pi_pos) hE using 2 <;> field_simp

/-- The half-order inequality evaluated at the classical interval eigenvalues. -/
theorem interval_modes_halfOrder_strict {L E : ℝ} (hL : 0 < L) (hE : 0 < E) :
    (∑' j : ℕ, Real.sqrt (E - intervalFrequency L (j + 1) ^ 2)) < L * E / 4 ∧
    L * E / 4 < ∑' j : ℕ, Real.sqrt (E - intervalFrequency L j ^ 2) := by
  have hweight (j : ℕ) : intervalRieszWeight (L / Real.pi) E j =
      Real.sqrt (E - intervalFrequency L j ^ 2) := by
    unfold intervalRieszWeight intervalFrequency
    rw [div_div_eq_mul_div, mul_comm (j : ℝ) Real.pi]
  simpa only [hweight] using interval_halfOrder_length_strict hL hE

/-- The strict interval comparison survives summation over a nonempty family
of finite total length. The extended sum allows an infinite Neumann mean. -/
theorem intervalFamily_halfOrder_strict {ι : Type*} [Nonempty ι] (length : ι → ℝ)
    (hl : ∀ i, 0 < length i) {E : ℝ} (hE : 0 < E)
    (hfinite : (∑' i, ENNReal.ofReal (length i)) ≠ ∞) :
    (∑' i, ENNReal.ofReal (∑' j : ℕ, intervalRieszWeight (length i / Real.pi) E (j + 1 : ℕ))) <
      (∑' i, ENNReal.ofReal (length i)) * ENNReal.ofReal (E / 4) ∧
    (∑' i, ENNReal.ofReal (length i)) * ENNReal.ofReal (E / 4) <
      ∑' i, ENNReal.ofReal (∑' j : ℕ, intervalRieszWeight (length i / Real.pi) E j) := by
  let D (i : ι) := ENNReal.ofReal (∑' j : ℕ, intervalRieszWeight (length i / Real.pi) E (j + 1 : ℕ))
  let N (i : ι) := ENNReal.ofReal (∑' j : ℕ, intervalRieszWeight (length i / Real.pi) E j)
  let B (i : ι) := ENNReal.ofReal (length i * E / 4)
  have hscale (i : ι) : B i = ENNReal.ofReal (length i) * ENNReal.ofReal (E / 4) := by
    change ENNReal.ofReal (length i * E / 4) = _
    rw [mul_div_assoc, ENNReal.ofReal_mul (hl i).le]
  have hB : ∑' i, B i = (∑' i, ENNReal.ofReal (length i)) * ENNReal.ofReal (E / 4) := by
    simp only [hscale, ENNReal.tsum_mul_right]
  have hBfinite : (∑' i, B i) ≠ ∞ := by
    rw [hB]
    exact ENNReal.mul_ne_top hfinite ENNReal.ofReal_ne_top
  have hpoint (i : ι) : D i < B i ∧ B i < N i := by
    have hs := interval_halfOrder_length_strict (hl i) hE
    have hb : 0 < length i * E / 4 := div_pos (mul_pos (hl i) hE) (by norm_num)
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff hb).mpr hs.1,
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le).mpr hs.2⟩
  let i₀ : ι := Classical.choice inferInstance
  have hDle : (∑' i, D i) ≤ (∑' i, B i) := tsum_le_tsum (fun i ↦ (hpoint i).1.le)
  change (∑' i, D i) < _ ∧ _ < ∑' i, N i
  rw [← hB]
  exact ⟨ENNReal.tsum_lt_tsum (ne_of_lt (hDle.trans_lt (lt_top_iff_ne_top.mpr hBfinite)))
      (fun i ↦ (hpoint i).1.le) (hpoint i₀).1,
    ENNReal.tsum_lt_tsum hBfinite (fun i ↦ (hpoint i).2.le) (hpoint i₀).2⟩

end Polya
