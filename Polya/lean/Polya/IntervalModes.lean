module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open intervalIntegral
open MeasureTheory (volume)
open scoped Interval

public section

namespace Polya

/-- The frequency of the integer mode on an interval of length `L`. -/
@[expose] noncomputable def intervalFrequency (L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi / L

/-- The Dirichlet modes use positive indices. The mode of index zero vanishes. -/
@[expose] noncomputable def intervalSine (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (intervalFrequency L n * x)

/-- The Neumann modes include the constant mode at index zero. -/
@[expose] noncomputable def intervalCosine (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos (intervalFrequency L n * x)

/-- The mixed boundary conditions use half-integer frequencies. -/
@[expose] noncomputable def mixedFrequency (L : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 2) * Real.pi / L

@[expose] noncomputable def mixedSine (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (mixedFrequency L n * x)

@[expose] noncomputable def mixedCosine (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos (mixedFrequency L n * x)

private theorem deriv_sine_wave (c : ℝ) :
    deriv (fun x => Real.sin (c * x)) = fun x => c * Real.cos (c * x) := by
  ext x
  simpa only [id, mul_one, mul_comm] using
    ((hasDerivAt_id x).const_mul c).sin.deriv

private theorem deriv_cosine_wave (c : ℝ) :
    deriv (fun x => Real.cos (c * x)) = fun x => -(c * Real.sin (c * x)) := by
  ext x
  simpa only [id, mul_one, neg_mul, mul_neg, mul_comm] using
    ((hasDerivAt_id x).const_mul c).cos.deriv

private theorem negative_second_deriv_sine (c x : ℝ) :
    -(deriv (deriv (fun x => Real.sin (c * x))) x) = c ^ 2 * Real.sin (c * x) := by
  rw [deriv_sine_wave, deriv_const_mul_field', deriv_cosine_wave]
  ring

private theorem negative_second_deriv_cosine (c x : ℝ) :
    -(deriv (deriv (fun x => Real.cos (c * x))) x) = c ^ 2 * Real.cos (c * x) := by
  rw [deriv_cosine_wave]
  simp_rw [← neg_mul]
  rw [deriv_const_mul_field', deriv_sine_wave]
  ring

theorem deriv_intervalSine (L : ℝ) (n : ℕ) :
    deriv (intervalSine L n) = fun x => intervalFrequency L n * intervalCosine L n x :=
  deriv_sine_wave _

theorem deriv_intervalCosine (L : ℝ) (n : ℕ) :
    deriv (intervalCosine L n) = fun x => -(intervalFrequency L n * intervalSine L n x) :=
  deriv_cosine_wave _

theorem intervalSine_eigen_equation (L : ℝ) (n : ℕ) (x : ℝ) :
    -(deriv (deriv (intervalSine L n)) x) =
      intervalFrequency L n ^ 2 * intervalSine L n x :=
  negative_second_deriv_sine _ _

theorem intervalCosine_eigen_equation (L : ℝ) (n : ℕ) (x : ℝ) :
    -(deriv (deriv (intervalCosine L n)) x) =
      intervalFrequency L n ^ 2 * intervalCosine L n x :=
  negative_second_deriv_cosine _ _

theorem intervalSine_endpoints {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    intervalSine L n 0 = 0 ∧ intervalSine L n L = 0 := by
  simp [intervalSine, intervalFrequency, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi]

theorem intervalCosine_neumann_endpoints {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    deriv (intervalCosine L n) 0 = 0 ∧ deriv (intervalCosine L n) L = 0 := by
  rw [deriv_intervalCosine]
  obtain ⟨h₀, h₁⟩ := intervalSine_endpoints hL n
  simp [h₀, h₁]

theorem deriv_mixedSine (L : ℝ) (n : ℕ) :
    deriv (mixedSine L n) = fun x => mixedFrequency L n * mixedCosine L n x :=
  deriv_sine_wave _

theorem deriv_mixedCosine (L : ℝ) (n : ℕ) :
    deriv (mixedCosine L n) = fun x => -(mixedFrequency L n * mixedSine L n x) :=
  deriv_cosine_wave _

theorem mixedSine_eigen_equation (L : ℝ) (n : ℕ) (x : ℝ) :
    -(deriv (deriv (mixedSine L n)) x) = mixedFrequency L n ^ 2 * mixedSine L n x :=
  negative_second_deriv_sine _ _

theorem mixedCosine_eigen_equation (L : ℝ) (n : ℕ) (x : ℝ) :
    -(deriv (deriv (mixedCosine L n)) x) = mixedFrequency L n ^ 2 * mixedCosine L n x :=
  negative_second_deriv_cosine _ _

private theorem mixedCosine_end {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    mixedCosine L n L = 0 := by
  rw [mixedCosine, mixedFrequency, div_mul_cancel₀ _ hL, add_mul, one_div_mul_eq_div,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

theorem mixedSine_dirichlet_neumann {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    mixedSine L n 0 = 0 ∧ deriv (mixedSine L n) L = 0 := by
  rw [deriv_mixedSine]
  constructor
  · simp [mixedSine]
  · simp [mixedCosine_end hL n]

theorem mixedCosine_neumann_dirichlet {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    deriv (mixedCosine L n) 0 = 0 ∧ mixedCosine L n L = 0 := by
  rw [deriv_mixedCosine]
  exact ⟨by simp [mixedSine], mixedCosine_end hL n⟩

/-- An integer-frequency cosine has zero integral on the interval except at frequency zero. -/
theorem integral_cos_int_frequency {L : ℝ} (hL : L ≠ 0) (k : ℤ) :
    (∫ x in 0..L, Real.cos ((k : ℝ) * Real.pi / L * x)) = if k = 0 then L else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hfreq : (k : ℝ) * Real.pi / L ≠ 0 :=
      div_ne_zero (mul_ne_zero hk' Real.pi_ne_zero) hL
    rw [integral_comp_mul_left Real.cos hfreq, integral_cos]
    simp [hk, div_mul_cancel₀ _ hL, Real.sin_int_mul_pi]

/-- The interval sine product vanishes off the diagonal, has mass `L / 2` for a positive
diagonal index, and vanishes at index zero. -/
theorem intervalSine_mul_integral {L : ℝ} (hL : L ≠ 0) (m n : ℕ) :
    (∫ x in 0..L, intervalSine L m x * intervalSine L n x) =
      if m = n ∧ m ≠ 0 then L / 2 else 0 := by
  let c (k : ℤ) (x : ℝ) := Real.cos ((k : ℝ) * Real.pi / L * x)
  have hprod (x : ℝ) :
      intervalSine L m x * intervalSine L n x =
        (c ((m : ℤ) - (n : ℤ)) x - c ((m : ℤ) + (n : ℤ)) x) / 2 := by
    unfold c intervalSine intervalFrequency
    push_cast
    have hd : ((m : ℝ) - n) * Real.pi / L * x =
        (m : ℝ) * Real.pi / L * x - (n : ℝ) * Real.pi / L * x := by ring
    have hs : ((m : ℝ) + n) * Real.pi / L * x =
        (m : ℝ) * Real.pi / L * x + (n : ℝ) * Real.pi / L * x := by ring
    rw [hd, hs, ← Real.two_mul_sin_mul_sin]
    ring
  simp_rw [hprod]
  rw [integral_div, integral_sub (Continuous.intervalIntegrable (by dsimp [c]; fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp [c]; fun_prop) _ _)]
  simp_rw [c, integral_cos_int_frequency hL]
  by_cases hmn : m = n
  · subst n
    by_cases hm : m = 0
    · simp [hm]
    · have hsum : (m : ℤ) + (m : ℤ) ≠ 0 := by omega
      simp [hm, hsum]
  · have hdif : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    have hsum : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
    simp [hmn, hdif, hsum]

/-- The interval cosine product vanishes off the diagonal. The mass of the constant
mode is `L`, and the remaining diagonal entries are `L / 2`. -/
theorem intervalCosine_mul_integral {L : ℝ} (hL : L ≠ 0) (m n : ℕ) :
    (∫ x in 0..L, intervalCosine L m x * intervalCosine L n x) =
      if m = n then if m = 0 then L else L / 2 else 0 := by
  let c (k : ℤ) (x : ℝ) := Real.cos ((k : ℝ) * Real.pi / L * x)
  have hprod (x : ℝ) :
      intervalCosine L m x * intervalCosine L n x =
        (c ((m : ℤ) - (n : ℤ)) x + c ((m : ℤ) + (n : ℤ)) x) / 2 := by
    unfold c intervalCosine intervalFrequency
    push_cast
    have hd : ((m : ℝ) - n) * Real.pi / L * x =
        (m : ℝ) * Real.pi / L * x - (n : ℝ) * Real.pi / L * x := by ring
    have hs : ((m : ℝ) + n) * Real.pi / L * x =
        (m : ℝ) * Real.pi / L * x + (n : ℝ) * Real.pi / L * x := by ring
    rw [hd, hs, ← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [hprod]
  rw [integral_div, integral_add (Continuous.intervalIntegrable (by dsimp [c]; fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp [c]; fun_prop) _ _)]
  simp_rw [c, integral_cos_int_frequency hL]
  by_cases hmn : m = n
  · subst n
    by_cases hm : m = 0
    · simp [hm]
    · have hsum : (m : ℤ) + (m : ℤ) ≠ 0 := by omega
      simp [hm, hsum]
  · have hdif : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    have hsum : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
    simp [hmn, hdif, hsum]

/-- Integration by parts gives the energy equation when the two endpoint products agree. -/
theorem interval_form_eq_of_equation {L spectralValue : ℝ} {u v v' : ℝ → ℝ}
    (hu : Continuous u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ [[0, L]], -(deriv (deriv u) x) = spectralValue * u x)
    (hv : ∀ x ∈ [[0, L]], HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' volume 0 L)
    (hend : deriv u L * v L = deriv u 0 * v 0) :
    (∫ x in 0..L, deriv u x * v' x) = spectralValue * ∫ x in 0..L, u x * v x := by
  have hderiv (x : ℝ) (hx : x ∈ [[0, L]]) :
      HasDerivAt (deriv u) (-(spectralValue * u x)) x := by
    rw [← hODE x hx, neg_neg]
    exact (hu' x).hasDerivAt
  have hint : IntervalIntegrable (fun x => -(spectralValue * u x)) volume 0 L :=
    (continuous_const.mul hu).neg.intervalIntegrable _ _
  rw [integral_mul_deriv_eq_deriv_mul hderiv hv hint hv', hend, sub_self, zero_sub,
    ← integral_neg, ← integral_const_mul]
  congr 1
  funext x
  ring

/-- The Dirichlet mode satisfies the energy identity against differentiable test
functions that vanish at both endpoints. -/
theorem intervalSine_form_equation (L : ℝ) (n : ℕ) {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ [[0, L]], HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' volume 0 L)
    (h0 : v 0 = 0) (h1 : v L = 0) :
    (∫ x in 0..L, deriv (intervalSine L n) x * v' x) =
      intervalFrequency L n ^ 2 * ∫ x in 0..L, intervalSine L n x * v x := by
  refine interval_form_eq_of_equation (by unfold intervalSine; fun_prop) ?_
    (fun x _ => intervalSine_eigen_equation L n x) hv hv' (by simp [h0, h1])
  rw [deriv_intervalSine]
  unfold intervalCosine
  fun_prop

/-- The Neumann mode satisfies the energy identity without a boundary condition
on the differentiable test function. -/
theorem intervalCosine_form_equation {L : ℝ} (hL : L ≠ 0) (n : ℕ) {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ [[0, L]], HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' volume 0 L) :
    (∫ x in 0..L, deriv (intervalCosine L n) x * v' x) =
      intervalFrequency L n ^ 2 * ∫ x in 0..L, intervalCosine L n x * v x := by
  obtain ⟨h0, h1⟩ := intervalCosine_neumann_endpoints hL n
  refine interval_form_eq_of_equation (by unfold intervalCosine; fun_prop) ?_
    (fun x _ => intervalCosine_eigen_equation L n x) hv hv' (by simp [h0, h1])
  rw [deriv_intervalCosine]
  unfold intervalSine
  fun_prop


/-- A function with zero derivative on the interval equals its value at the left endpoint. -/
theorem eq_at_left_of_zero_deriv {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc 0 L, HasDerivAt f 0 x) (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    f x = f 0 := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (C := 0) (fun x hx => (hf x hx).differentiableAt)
    (fun x hx => by rw [(hf x hx).deriv, norm_zero])
    (convex_Icc 0 L) (show 0 ∈ Set.Icc 0 L from ⟨le_rfl, hL⟩) hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))

private theorem affine_of_second_deriv_zero {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, deriv (deriv u) x = 0) (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    u x = u 0 + deriv u 0 * x := by
  have hslope (t : ℝ) (ht : t ∈ Set.Icc 0 L) : deriv u t = deriv u 0 :=
    eq_at_left_of_zero_deriv hL
      (fun y hy => (hu' y).hasDerivAt.congr_deriv (hODE y hy)) t ht
  let f : ℝ → ℝ := u - fun t => deriv u 0 * t
  have hfd (t : ℝ) (ht : t ∈ Set.Icc 0 L) : HasDerivAt f 0 t := by
    have h := (hu t).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv u 0))
    simpa only [f, id, mul_one, hslope t ht, sub_self] using h
  have hconst := eq_at_left_of_zero_deriv hL hfd x hx
  dsimp [f] at hconst
  linarith

/-- The solution and its derivative for `-u'' = c²u` in terms of their initial values. -/
theorem oscillatory_solution {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ t ∈ Set.Icc 0 L, -(deriv (deriv u) t) = c ^ 2 * u t)
    (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    u x = u 0 * Real.cos (c * x) + (deriv u 0 / c) * Real.sin (c * x) ∧
      deriv u x = -(c * u 0) * Real.sin (c * x) + deriv u 0 * Real.cos (c * x) := by
  have hs (t : ℝ) : HasDerivAt (fun y => Real.sin (c * y)) (c * Real.cos (c * t)) t := by
    rw [← congrFun (deriv_sine_wave c) t]
    exact (show DifferentiableAt ℝ (fun y => Real.sin (c * y)) t by fun_prop).hasDerivAt
  have hcos (t : ℝ) : HasDerivAt (fun y => Real.cos (c * y)) (-(c * Real.sin (c * t))) t := by
    rw [← congrFun (deriv_cosine_wave c) t]
    exact (show DifferentiableAt ℝ (fun y => Real.cos (c * y)) t by fun_prop).hasDerivAt
  have hdd (t : ℝ) (ht : t ∈ Set.Icc 0 L) :
      HasDerivAt (deriv u) (-(c ^ 2 * u t)) t := by
    rw [← hODE t ht, neg_neg]
    exact (hu' t).hasDerivAt
  let A (t : ℝ) := c * u t * Real.cos (c * t) - deriv u t * Real.sin (c * t)
  let B (t : ℝ) := c * u t * Real.sin (c * t) + deriv u t * Real.cos (c * t)
  have hA (t : ℝ) (ht : t ∈ Set.Icc 0 L) : HasDerivAt A 0 t := by
    convert (((hu t).hasDerivAt.const_mul c).mul (hcos t)).sub ((hdd t ht).mul (hs t))
      using 1
    ring
  have hB (t : ℝ) (ht : t ∈ Set.Icc 0 L) : HasDerivAt B 0 t := by
    convert (((hu t).hasDerivAt.const_mul c).mul (hs t)).add ((hdd t ht).mul (hcos t))
      using 1
    ring
  have hAc : A x = c * u 0 := by
    simpa [A] using eq_at_left_of_zero_deriv hL hA x hx
  have hBc : B x = deriv u 0 := by
    simpa [B] using eq_at_left_of_zero_deriv hL hB x hx
  have hvalue : A x * Real.cos (c * x) + B x * Real.sin (c * x) = c * u x := by
    dsimp [A, B]
    nlinarith only [congrArg (fun a : ℝ => c * u x * a) (Real.sin_sq_add_cos_sq (c * x))]
  have hderiv : -A x * Real.sin (c * x) + B x * Real.cos (c * x) = deriv u x := by
    dsimp [A, B]
    nlinarith only [congrArg (fun a : ℝ => deriv u x * a) (Real.sin_sq_add_cos_sq (c * x))]
  rw [hAc, hBc] at hvalue hderiv
  refine ⟨mul_left_cancel₀ hc.ne' ?_, hderiv.symm⟩
  rw [← hvalue]
  field_simp

private theorem sine_zero_frequency {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (h : Real.sin (c * L) = 0) : ∃ n : ℕ, 0 < n ∧ intervalFrequency L n = c := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hk' : (0 : ℝ) < (k : ℝ) :=
    pos_of_mul_pos_left (hk.symm ▸ mul_pos hc hL) Real.pi_pos.le
  have hki : 0 < k := by exact_mod_cast hk'
  have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hki.le
  refine ⟨k.toNat, by omega, ?_⟩
  rw [intervalFrequency, hcast, hk, mul_div_cancel_right₀ _ hL.ne']

private theorem square_mass_pos {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ} (hu : Continuous u)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) :
    0 < ∫ x in 0..L, u x * u x := by
  obtain ⟨x, hx, hn⟩ := hnonzero
  let S := Function.support u ∩ Set.Ioo 0 L
  have hopen : IsOpen S := hu.isOpen_support.inter isOpen_Ioo
  have hpos : 0 < volume S := hopen.measure_pos volume ⟨x, hn, hx⟩
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => mul_self_nonneg (u x)))
    ((hu.mul hu).intervalIntegrable 0 L)]
  refine ⟨hL, hpos.trans_le (MeasureTheory.measure_mono ?_)⟩
  rintro t ⟨ht, htI⟩
  exact ⟨mul_ne_zero ht ht, htI.1, htI.2.le⟩

/-- A nonzero solution has nonnegative spectral value when its endpoint energy terms agree. -/
theorem nonneg_spectralValue {L spectralValue : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, -(deriv (deriv u) x) = spectralValue * u x)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0)
    (hend : deriv u L * u L = deriv u 0 * u 0) : 0 ≤ spectralValue := by
  have henergy := interval_form_eq_of_equation hu.continuous hu'
    (by simpa only [Set.uIcc_of_le hL.le] using hODE)
    (fun x _ => (hu x).hasDerivAt) (hu'.continuous.intervalIntegrable _ _) hend
  apply nonneg_of_mul_nonneg_left _ (square_mass_pos hL hu.continuous hnonzero)
  rw [← henergy]
  exact integral_nonneg_of_forall hL.le (fun x => mul_self_nonneg (deriv u x))

/-- Every nonzero classical Dirichlet eigenfunction on the interval has a positive
integer mode index and is a scalar multiple of that sine mode on the interval. -/
theorem classical_dirichlet_modes {L spectralValue : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, -(deriv (deriv u) x) = spectralValue * u x)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) (h0 : u 0 = 0) (h1 : u L = 0) :
    ∃ n : ℕ, 0 < n ∧ spectralValue = intervalFrequency L n ^ 2 ∧
      ∃ b : ℝ, ∀ x ∈ Set.Icc 0 L, u x = b * intervalSine L n x := by
  have hnonneg := nonneg_spectralValue hL hu hu' hODE hnonzero (by simp [h0, h1])
  have hpositive : 0 < spectralValue := by
    by_contra! hn
    have hz : spectralValue = 0 := le_antisymm hn hnonneg
    have hAff := affine_of_second_deriv_zero hL.le hu hu' (fun x hx => by
      have h := hODE x hx
      rw [hz, zero_mul] at h
      exact neg_eq_zero.mp h)
    have hc : deriv u 0 * L = 0 := by
      simpa [h0, h1] using (hAff L ⟨hL.le, le_rfl⟩).symm
    have hd := (mul_eq_zero.mp hc).resolve_right hL.ne'
    obtain ⟨x, hx, hn⟩ := hnonzero
    exact hn (by simpa [h0, hd] using hAff x ⟨hx.1.le, hx.2.le⟩)
  let c := Real.sqrt spectralValue
  have hc : 0 < c := Real.sqrt_pos.mpr hpositive
  have hcsq : c ^ 2 = spectralValue := Real.sq_sqrt hnonneg
  have hSol := oscillatory_solution hL.le hc hu hu' (by simpa only [hcsq] using hODE)
  have hd : deriv u 0 ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hn⟩ := hnonzero
    exact hn (by simpa [h0, hz] using (hSol x ⟨hx.1.le, hx.2.le⟩).1)
  have hsin : Real.sin (c * L) = 0 := by
    have hh := (hSol L ⟨hL.le, le_rfl⟩).1
    rw [h0, h1, zero_mul, zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (div_ne_zero hd hc.ne')
  obtain ⟨n, hn, hfreq⟩ := sine_zero_frequency hL hc hsin
  refine ⟨n, hn, by rw [hfreq, hcsq], deriv u 0 / c, ?_⟩
  intro x hx
  simpa [h0, intervalSine, hfreq] using (hSol x hx).1

/-- Every nonzero classical Neumann eigenfunction on the interval is a scalar multiple
of one of the nonnegative-index cosine modes, including the constant mode. -/
theorem classical_neumann_modes {L spectralValue : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hODE : ∀ x ∈ Set.Icc 0 L, -(deriv (deriv u) x) = spectralValue * u x)
    (hnonzero : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) (h0 : deriv u 0 = 0) (h1 : deriv u L = 0) :
    ∃ n : ℕ, spectralValue = intervalFrequency L n ^ 2 ∧
      ∃ b : ℝ, ∀ x ∈ Set.Icc 0 L, u x = b * intervalCosine L n x := by
  have hnonneg := nonneg_spectralValue hL hu hu' hODE hnonzero (by simp [h0, h1])
  rcases hnonneg.eq_or_lt with hz | hp
  · refine ⟨0, by simp [← hz, intervalFrequency], u 0, ?_⟩
    intro x hx
    have hAff := affine_of_second_deriv_zero hL.le hu hu' (fun t ht => by
      have h := hODE t ht
      rw [← hz, zero_mul] at h
      exact neg_eq_zero.mp h) x hx
    simpa [h0, intervalCosine, intervalFrequency] using hAff
  · let c := Real.sqrt spectralValue
    have hc : 0 < c := Real.sqrt_pos.mpr hp
    have hcsq : c ^ 2 = spectralValue := Real.sq_sqrt hnonneg
    have hSol := oscillatory_solution hL.le hc hu hu' (by simpa only [hcsq] using hODE)
    have hu0 : u 0 ≠ 0 := by
      intro hzero
      obtain ⟨x, hx, hn⟩ := hnonzero
      exact hn (by simpa [h0, hzero] using (hSol x ⟨hx.1.le, hx.2.le⟩).1)
    have hsin : Real.sin (c * L) = 0 := by
      have hh := (hSol L ⟨hL.le, le_rfl⟩).2
      rw [h0, h1, zero_mul, add_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero hc.ne' hu0))
    obtain ⟨n, _, hfreq⟩ := sine_zero_frequency hL hc hsin
    refine ⟨n, by rw [hfreq, hcsq], u 0, ?_⟩
    intro x hx
    simpa [h0, intervalCosine, hfreq] using (hSol x hx).1

end Polya
