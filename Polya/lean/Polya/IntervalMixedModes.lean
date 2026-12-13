module

public import Polya.IntervalModes

open intervalIntegral
open MeasureTheory (volume)
open scoped Interval

public section

namespace Polya

private theorem cosine_zero_mixedFrequency {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (h : Real.cos (c * L) = 0) : ∃ n : ℕ, mixedFrequency L n = c := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hmul : 0 < (2 * (k : ℝ) + 1) * Real.pi := by
    have hpos := mul_pos hc hL
    rw [hk] at hpos
    linarith only [hpos]
  have hk' : (0 : ℝ) < 2 * (k : ℝ) + 1 :=
    pos_of_mul_pos_left hmul Real.pi_pos.le
  have hki : 0 < 2 * k + 1 := by exact_mod_cast hk'
  have hkn : 0 ≤ k := by omega
  have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
  refine ⟨k.toNat, ?_⟩
  rw [mixedFrequency, hcast, div_eq_iff hL.ne', hk]
  ring

private theorem positive_mixed_spectralValue {L spectralValue : ℝ} (hL : 0 < L)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, -(deriv (deriv u) x) = spectralValue * u x)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) (hend : deriv u L * u L = deriv u 0 * u 0)
    {p q : ℝ} (hp : p ∈ Set.Icc 0 L) (hq : q ∈ Set.Icc 0 L)
    (hneumann : deriv u p = 0) (hdirichlet : u q = 0) : 0 < spectralValue := by
  have hnonneg := nonneg_spectralValue hL hu hu' hODE hnonzero hend
  by_contra! hnonpos
  have hz : spectralValue = 0 := le_antisymm hnonpos hnonneg
  have hsecond (x : ℝ) (hx : x ∈ Set.Icc 0 L) : HasDerivAt (deriv u) 0 x := by
    have h := hODE x hx
    rw [hz, zero_mul] at h
    exact (hu' x).hasDerivAt.congr_deriv (neg_eq_zero.mp h)
  have hleft : deriv u 0 = 0 :=
    (eq_at_left_of_zero_deriv hL.le hsecond p hp).symm.trans hneumann
  have hfirst (x : ℝ) (hx : x ∈ Set.Icc 0 L) : HasDerivAt u 0 x :=
    (hu x).hasDerivAt.congr_deriv ((eq_at_left_of_zero_deriv hL.le hsecond x hx).trans hleft)
  have hzero : u 0 = 0 :=
    (eq_at_left_of_zero_deriv hL.le hfirst q hq).symm.trans hdirichlet
  obtain ⟨x, hx, hne⟩ := hnonzero
  exact hne ((eq_at_left_of_zero_deriv hL.le hfirst x ⟨hx.1.le, hx.2.le⟩).trans hzero)

/-- A nonzero classical eigenfunction with a Dirichlet condition at zero and a Neumann
condition at the right endpoint is a multiple of a half-integer sine mode. -/
theorem classical_dirichlet_neumann_modes {L spectralValue : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, -(deriv (deriv u) x) = spectralValue * u x)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) (h0 : u 0 = 0) (h1 : deriv u L = 0) :
    ∃ n : ℕ, spectralValue = mixedFrequency L n ^ 2 ∧
      ∃ b : ℝ, b ≠ 0 ∧ ∀ x ∈ Set.Icc 0 L, u x = b * mixedSine L n x := by
  have hLmem : L ∈ Set.Icc 0 L := ⟨hL.le, le_rfl⟩
  have h0mem : 0 ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hpositive := positive_mixed_spectralValue hL hu hu' hODE hnonzero
    (by simp [h0, h1]) hLmem h0mem h1 h0
  let c := Real.sqrt spectralValue
  have hc : 0 < c := Real.sqrt_pos.mpr hpositive
  have hcsq : c ^ 2 = spectralValue := Real.sq_sqrt hpositive.le
  have hSol := oscillatory_solution hL.le hc hu hu' (by simpa only [hcsq] using hODE)
  have hd : deriv u 0 ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hn⟩ := hnonzero
    exact hn (by simpa [h0, hz] using (hSol x ⟨hx.1.le, hx.2.le⟩).1)
  have hcos : Real.cos (c * L) = 0 := by
    have h := (hSol L hLmem).2
    rw [h0, h1, mul_zero, neg_zero, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  obtain ⟨n, hfreq⟩ := cosine_zero_mixedFrequency hL hc hcos
  refine ⟨n, by rw [hfreq, hcsq], deriv u 0 / c, div_ne_zero hd hc.ne', ?_⟩
  intro x hx
  simpa [h0, mixedSine, hfreq] using (hSol x hx).1

/-- A nonzero classical eigenfunction with a Neumann condition at zero and a Dirichlet
condition at the right endpoint is a multiple of a half-integer cosine mode. -/
theorem classical_neumann_dirichlet_modes {L spectralValue : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, -(deriv (deriv u) x) = spectralValue * u x)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) (h0 : deriv u 0 = 0) (h1 : u L = 0) :
    ∃ n : ℕ, spectralValue = mixedFrequency L n ^ 2 ∧
      ∃ b : ℝ, b ≠ 0 ∧ ∀ x ∈ Set.Icc 0 L, u x = b * mixedCosine L n x := by
  have hLmem : L ∈ Set.Icc 0 L := ⟨hL.le, le_rfl⟩
  have h0mem : 0 ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hpositive := positive_mixed_spectralValue hL hu hu' hODE hnonzero
    (by simp [h0, h1]) h0mem hLmem h0 h1
  let c := Real.sqrt spectralValue
  have hc : 0 < c := Real.sqrt_pos.mpr hpositive
  have hcsq : c ^ 2 = spectralValue := Real.sq_sqrt hpositive.le
  have hSol := oscillatory_solution hL.le hc hu hu' (by simpa only [hcsq] using hODE)
  have hu0 : u 0 ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hn⟩ := hnonzero
    exact hn (by simpa [h0, hz] using (hSol x ⟨hx.1.le, hx.2.le⟩).1)
  have hcos : Real.cos (c * L) = 0 := by
    have h := (hSol L hLmem).1
    rw [h0, h1, zero_div, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hu0
  obtain ⟨n, hfreq⟩ := cosine_zero_mixedFrequency hL hc hcos
  refine ⟨n, by rw [hfreq, hcsq], u 0, hu0, ?_⟩
  intro x hx
  simpa [h0, mixedCosine, hfreq] using (hSol x hx).1

/-- A mixed sine mode satisfies the energy equation against tests that vanish at zero. -/
theorem mixedSine_form_equation {L : ℝ} (hL : L ≠ 0) (n : ℕ) {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ [[0, L]], HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' volume 0 L) (h0 : v 0 = 0) :
    (∫ x in 0..L, deriv (mixedSine L n) x * v' x) =
      mixedFrequency L n ^ 2 * ∫ x in 0..L, mixedSine L n x * v x := by
  have hLderiv := (mixedSine_dirichlet_neumann hL n).2
  refine interval_form_eq_of_equation (by unfold mixedSine; fun_prop) ?_
    (fun x _ => mixedSine_eigen_equation L n x) hv hv' (by simp [h0, hLderiv])
  rw [deriv_mixedSine]
  unfold mixedCosine
  fun_prop

/-- A mixed cosine mode satisfies the energy equation against tests that vanish at the
right endpoint. -/
theorem mixedCosine_form_equation {L : ℝ} (hL : L ≠ 0) (n : ℕ) {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ [[0, L]], HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' volume 0 L) (h1 : v L = 0) :
    (∫ x in 0..L, deriv (mixedCosine L n) x * v' x) =
      mixedFrequency L n ^ 2 * ∫ x in 0..L, mixedCosine L n x * v x := by
  have h0deriv := (mixedCosine_neumann_dirichlet hL n).1
  refine interval_form_eq_of_equation (by unfold mixedCosine; fun_prop) ?_
    (fun x _ => mixedCosine_eigen_equation L n x) hv hv' (by simp [h0deriv, h1])
  rw [deriv_mixedCosine]
  unfold mixedSine
  fun_prop

private theorem mixed_difference_cos_integral {L : ℝ} (hL : L ≠ 0) (m n : ℕ) :
    (∫ x in 0..L, Real.cos (mixedFrequency L m * x - mixedFrequency L n * x)) =
      if m = n then L else 0 := by
  have hd (x : ℝ) : mixedFrequency L m * x - mixedFrequency L n * x =
      (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / L * x := by
    push_cast
    unfold mixedFrequency
    ring
  have heq : (m : ℤ) - (n : ℤ) = 0 ↔ m = n := by omega
  simp_rw [hd, integral_cos_int_frequency hL, heq]

private theorem mixed_sum_cos_integral {L : ℝ} (hL : L ≠ 0) (m n : ℕ) :
    (∫ x in 0..L, Real.cos (mixedFrequency L m * x + mixedFrequency L n * x)) = 0 := by
  have hs (x : ℝ) : mixedFrequency L m * x + mixedFrequency L n * x =
      (((m : ℤ) + (n : ℤ) + 1 : ℤ) : ℝ) * Real.pi / L * x := by
    push_cast
    unfold mixedFrequency
    ring
  have hne : (m : ℤ) + (n : ℤ) + 1 ≠ 0 := by omega
  simp_rw [hs, integral_cos_int_frequency hL, ite_eq_right hne]

/-- The mixed sine modes are orthogonal and have diagonal mass `L / 2`. -/
theorem mixedSine_mul_integral {L : ℝ} (hL : L ≠ 0) (m n : ℕ) :
    (∫ x in 0..L, mixedSine L m x * mixedSine L n x) = if m = n then L / 2 else 0 := by
  have hprod (x : ℝ) : mixedSine L m x * mixedSine L n x =
      (Real.cos (mixedFrequency L m * x - mixedFrequency L n * x) -
        Real.cos (mixedFrequency L m * x + mixedFrequency L n * x)) / 2 := by
    unfold mixedSine
    rw [← Real.two_mul_sin_mul_sin]
    ring
  simp_rw [hprod]
  rw [integral_div, integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mixed_difference_cos_integral hL,
    mixed_sum_cos_integral hL, sub_zero]
  by_cases hmn : m = n <;> simp [hmn]

/-- The mixed cosine modes are orthogonal and have diagonal mass `L / 2`. -/
theorem mixedCosine_mul_integral {L : ℝ} (hL : L ≠ 0) (m n : ℕ) :
    (∫ x in 0..L, mixedCosine L m x * mixedCosine L n x) = if m = n then L / 2 else 0 := by
  have hprod (x : ℝ) : mixedCosine L m x * mixedCosine L n x =
      (Real.cos (mixedFrequency L m * x - mixedFrequency L n * x) +
        Real.cos (mixedFrequency L m * x + mixedFrequency L n * x)) / 2 := by
    unfold mixedCosine
    rw [← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [hprod]
  rw [integral_div, integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mixed_difference_cos_integral hL,
    mixed_sum_cos_integral hL, add_zero]
  by_cases hmn : m = n <;> simp [hmn]

private theorem exists_nonzero_of_pos_square_integral {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℝ} (hmass : 0 < ∫ x in 0..L, u x * u x) :
    ∃ x ∈ Set.Ioo 0 L, u x ≠ 0 := by
  by_contra! hzero
  have heq : Set.EqOn (fun x => u x * u x) (fun _ => (0 : ℝ)) (Set.Ioo 0 L) := by
    intro x hx
    simp [hzero x hx]
  rw [integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq] at hmass
  simp at hmass

theorem mixedSine_nonzero_on_interval {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∃ x ∈ Set.Ioo 0 L, mixedSine L n x ≠ 0 := by
  apply exists_nonzero_of_pos_square_integral hL
  simpa [mixedSine_mul_integral hL.ne'] using half_pos hL

theorem mixedCosine_nonzero_on_interval {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∃ x ∈ Set.Ioo 0 L, mixedCosine L n x ≠ 0 := by
  apply exists_nonzero_of_pos_square_integral hL
  simpa [mixedCosine_mul_integral hL.ne'] using half_pos hL

end Polya
