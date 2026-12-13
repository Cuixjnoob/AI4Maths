module

public import PolyaSquare.Ritz
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

open Filter Finset MeasureTheory Set
open scoped BigOperators

public section

namespace PolyaSquare

/-- The open square of side length twice the parameter, centered at the origin. -/
@[expose] def centeredSquare (s : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-s) s ×ˢ Ioo (-s) s

private def closedSquare (s : ℝ) : Set (ℝ × ℝ) :=
  Icc (-s) s ×ˢ Icc (-s) s

/-- The open square frame with outer side length two and inner side length twice the parameter. -/
def centeredFrame (r : ℝ) : Set (ℝ × ℝ) :=
  centeredSquare 1 \ closedSquare r

private theorem centeredSquare_ae_eq_closedSquare (s : ℝ) :
    centeredSquare s =ᵐ[(volume : Measure (ℝ × ℝ))] closedSquare s :=
  Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (μ := volume)) (Ioo_ae_eq_Icc (μ := volume))

private theorem integral_centered_power (s : ℝ) (hs : 0 ≤ s) (a : ℕ) :
    (∫ x in Icc (-s) s, x ^ a) =
      if a % 2 = 1 then 0 else 2 * s ^ (a + 1) / ((a + 1 : ℕ) : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_pow, neg_pow]
  split_ifs with ha
  · have hs' : Even (a + 1) := Nat.even_iff.mpr (by omega)
    rw [hs'.neg_one_pow, one_mul, sub_self, zero_div]
  · have hs' : Odd (a + 1) := Nat.odd_iff.mpr (by omega)
    rw [hs'.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_mul]
    push_cast
    rfl

private theorem integral_closedSquare_powers (s : ℝ) (hs : 0 ≤ s) (a b : ℕ) :
    (∫ z in closedSquare s, z.1 ^ a * z.2 ^ b) =
      if a % 2 = 1 ∨ b % 2 = 1 then 0
      else 4 * s ^ (a + b + 2) / (((a + 1) * (b + 1) : ℕ) : ℝ) := by
  change (∫ z in Icc (-s) s ×ˢ Icc (-s) s, z.1 ^ a * z.2 ^ b
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  rw [setIntegral_prod_mul (fun x ↦ x ^ a) (fun y ↦ y ^ b) (Icc (-s) s) (Icc (-s) s),
    integral_centered_power s hs, integral_centered_power s hs]
  by_cases ha : a % 2 = 1
  · simp [ha]
  · by_cases hb : b % 2 = 1
    · simp [hb]
    · simp only [ha, hb, or_self, ite_false]
      rw [div_mul_div_comm, Nat.cast_mul,
        show a + b + 2 = (a + 1) + (b + 1) by omega, pow_add]
      ring

private theorem integrableOn_closedSquare_powers (s : ℝ) (a b : ℕ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ a * z.2 ^ b) (closedSquare s) :=
  (((continuous_fst.pow a).mul (continuous_snd.pow b)).continuousOn).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- The exact moment formula in the Ritz calculation, over the actual open square frame. -/
theorem integral_frame_powers (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (a b : ℕ) :
    (∫ z in centeredFrame (r : ℝ), z.1 ^ a * z.2 ^ b) = 4 * (moment r a b : ℝ) := by
  have h0' : 0 ≤ (r : ℝ) := by exact_mod_cast h0
  have h1' : (r : ℝ) ≤ 1 := by exact_mod_cast h1
  have hset : centeredFrame (r : ℝ) =ᵐ[(volume : Measure (ℝ × ℝ))]
      (closedSquare 1 \ closedSquare (r : ℝ)) :=
    (centeredSquare_ae_eq_closedSquare 1).diff
      (EventuallyEqSet.refl _ (closedSquare (r : ℝ)))
  have hsub : closedSquare (r : ℝ) ⊆ closedSquare 1 := by
    exact prod_mono (Icc_subset_Icc (by linarith) h1') (Icc_subset_Icc (by linarith) h1')
  have hmeas : MeasurableSet (closedSquare (r : ℝ)) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_congr_set hset, setIntegral_sdiff hmeas
    (integrableOn_closedSquare_powers 1 a b) hsub,
    integral_closedSquare_powers 1 zero_le_one, integral_closedSquare_powers _ h0']
  classical
  by_cases hp : a % 2 = 1 ∨ b % 2 = 1
  · simp [hp, moment]
  · simp [hp, moment, Rat.cast_div, Rat.cast_pow]
    ring

/-- The full square and the frame with zero-radius hole have identical power moments. -/
theorem integral_square_powers (a b : ℕ) :
    (∫ z in centeredSquare 1, z.1 ^ a * z.2 ^ b) = 4 * (moment 0 a b : ℝ) := by
  rw [setIntegral_congr_set (centeredSquare_ae_eq_closedSquare 1),
    integral_closedSquare_powers 1 zero_le_one]
  classical
  by_cases hp : a % 2 = 1 ∨ b % 2 = 1
  · simp [hp, moment]
  · simp [hp, moment, div_eq_mul_inv, mul_comm]

/-- The trial function corresponding to a pair of monomial exponents. -/
@[expose] def trialMonomial (m : ℕ × ℕ) (z : ℝ × ℝ) : ℝ :=
  z.1 ^ m.1 * z.2 ^ m.2

/-- The matrix mass entry is the integral of the product of the two actual trial functions. -/
theorem integral_monomial_mass (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m n : ℕ × ℕ) :
    (∫ z in centeredFrame (r : ℝ), trialMonomial m z * trialMonomial n z) =
      4 * (moment r (m.1 + n.1) (m.2 + n.2) : ℝ) := by
  rw [show (fun z ↦ trialMonomial m z * trialMonomial n z) =
      fun z ↦ (z.1 : ℝ) ^ (m.1 + n.1) * (z.2 : ℝ) ^ (m.2 + n.2) by
    funext z
    rw [trialMonomial, trialMonomial, pow_add, pow_add]
    ring]
  exact integral_frame_powers r h0 h1 _ _

/-- The first partial derivative of a trial monomial. -/
theorem deriv_monomial_fst (m : ℕ × ℕ) (z : ℝ × ℝ) :
    deriv (fun x ↦ trialMonomial m (x, z.2)) z.1 =
      (m.1 : ℝ) * z.1 ^ (m.1 - 1) * z.2 ^ m.2 := by
  simp only [trialMonomial, deriv_mul_const_field, deriv_pow_field]

/-- The second partial derivative of a trial monomial. -/
theorem deriv_monomial_snd (m : ℕ × ℕ) (z : ℝ × ℝ) :
    deriv (fun y ↦ trialMonomial m (z.1, y)) z.2 =
      (m.2 : ℝ) * (z.1 ^ m.1 * z.2 ^ (m.2 - 1)) := by
  simp only [trialMonomial, deriv_const_mul_field, deriv_pow_field]
  ring

private theorem integral_monomial_stiffness_fst (a b c d : ℕ) :
    (∫ z in centeredSquare 1,
      deriv (fun x ↦ trialMonomial (a, b) (x, z.2)) z.1 *
      deriv (fun x ↦ trialMonomial (c, d) (x, z.2)) z.1) =
    4 * ((a : ℝ) * c * (moment 0 (a + c - 2) (b + d) : ℝ)) := by
  simp only [deriv_monomial_fst]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hc : c = 0
    · simp [hc]
    · have hpow : a + c - 2 = (a - 1) + (c - 1) := by omega
      simp_rw [show ∀ z : ℝ × ℝ,
          (a : ℝ) * z.1 ^ (a - 1) * z.2 ^ b *
              ((c : ℝ) * z.1 ^ (c - 1) * z.2 ^ d) =
            ((a : ℝ) * c) * (z.1 ^ (a + c - 2) * z.2 ^ (b + d)) by
        intro z; rw [hpow, pow_add, pow_add]; ring]
      rw [integral_const_mul, integral_square_powers]
      ring

private theorem integral_monomial_stiffness_snd (a b c d : ℕ) :
    (∫ z in centeredSquare 1,
      deriv (fun y ↦ trialMonomial (a, b) (z.1, y)) z.2 *
      deriv (fun y ↦ trialMonomial (c, d) (z.1, y)) z.2) =
    4 * ((b : ℝ) * d * (moment 0 (a + c) (b + d - 2) : ℝ)) := by
  simp only [deriv_monomial_snd]
  by_cases hb : b = 0
  · simp [hb]
  · by_cases hd : d = 0
    · simp [hd]
    · have hpow : b + d - 2 = (b - 1) + (d - 1) := by omega
      simp_rw [show ∀ z : ℝ × ℝ,
          (b : ℝ) * (z.1 ^ a * z.2 ^ (b - 1)) *
              ((d : ℝ) * (z.1 ^ c * z.2 ^ (d - 1))) =
            ((b : ℝ) * d) * (z.1 ^ (a + c) * z.2 ^ (b + d - 2)) by
        intro z; rw [hpow, pow_add, pow_add]; ring]
      rw [integral_const_mul, integral_square_powers]
      ring

/-- Each encoded entry is one fourth of the true trial mass times the threshold
minus the two full-square derivative energy entries. -/
theorem ritzEntry_eq_integrals (r threshold : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m n : ℕ × ℕ) :
    4 * (ritzEntry r threshold m n : ℝ) =
      (threshold : ℝ) * (∫ z in centeredFrame (r : ℝ), trialMonomial m z * trialMonomial n z) -
        (∫ z in centeredSquare 1,
          deriv (fun x ↦ trialMonomial m (x, z.2)) z.1 *
          deriv (fun x ↦ trialMonomial n (x, z.2)) z.1) -
        (∫ z in centeredSquare 1,
          deriv (fun y ↦ trialMonomial m (z.1, y)) z.2 *
          deriv (fun y ↦ trialMonomial n (z.1, y)) z.2) := by
  obtain ⟨a, b⟩ := m
  obtain ⟨c, d⟩ := n
  rw [integral_monomial_mass r h0 h1, integral_monomial_stiffness_fst,
    integral_monomial_stiffness_snd]
  unfold ritzEntry
  push_cast
  ring

private theorem centeredSquare_subset_closedSquare (s : ℝ) :
    centeredSquare s ⊆ closedSquare s :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem frame_subset_closedSquare (r : ℝ) :
    centeredFrame r ⊆ closedSquare 1 :=
  sdiff_subset.trans (centeredSquare_subset_closedSquare 1)

private theorem integrableOn_of_continuous {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hs : s ⊆ closedSquare 1) (hu : Continuous u) : IntegrableOn u s :=
  (hu.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hs

private theorem integral_combination_sq {ι : Type*} [Fintype ι]
    {s : Set (ℝ × ℝ)} (hs : s ⊆ closedSquare 1) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (c : ι → ℝ) :
    (∫ z in s, (∑ i, c i * f i z) ^ 2) =
      ∑ i, c i * ∑ j, (∫ z in s, f i z * f j z) * c j := by
  have hint (i j : ι) : IntegrableOn (fun z ↦ (c i * c j) * (f i z * f j z)) s :=
    integrableOn_of_continuous hs (continuous_const.mul ((hf i).mul (hf j)))
  have hsum (z : ℝ × ℝ) : (∑ i, c i * f i z) ^ 2 =
      ∑ i, ∑ j, (c i * c j) * (f i z * f j z) := by
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl (fun j _ ↦ by ring)
  simp_rw [hsum]
  rw [integral_finsetSum univ (fun i _ ↦ integrable_finsetSum univ (fun j _ ↦ hint i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum univ (fun j _ ↦ hint i j)]
  simp only [integral_const_mul, mul_sum]
  exact sum_congr rfl (fun j _ ↦ by ring)

/-- The polynomial determined by coefficients in the ordered Ritz monomial basis. -/
@[expose] noncomputable def trialPolynomial (degree : ℕ) (c : Fin (monomials degree).length → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  ∑ i, c i * trialMonomial ((monomials degree).get i) z

@[expose] noncomputable def trialMass (s : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z in s, (u z) ^ 2

@[expose] noncomputable def trialStiffness (s : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ :=
  (∫ z in s, (deriv (fun x ↦ u (x, z.2)) z.1) ^ 2) +
    (∫ z in s, (deriv (fun y ↦ u (z.1, y)) z.2) ^ 2)

private theorem deriv_trialPolynomial_fst (degree : ℕ) (c : Fin (monomials degree).length → ℝ)
    (z : ℝ × ℝ) :
    deriv (fun x ↦ trialPolynomial degree c (x, z.2)) z.1 =
      ∑ i, c i * deriv (fun x ↦ trialMonomial ((monomials degree).get i) (x, z.2)) z.1 := by
  unfold trialPolynomial
  rw [deriv_fun_sum (by intro i _; unfold trialMonomial; fun_prop)]
  simp only [deriv_const_mul_field]

private theorem deriv_trialPolynomial_snd (degree : ℕ) (c : Fin (monomials degree).length → ℝ)
    (z : ℝ × ℝ) :
    deriv (fun y ↦ trialPolynomial degree c (z.1, y)) z.2 =
      ∑ i, c i * deriv (fun y ↦ trialMonomial ((monomials degree).get i) (z.1, y)) z.2 := by
  unfold trialPolynomial
  rw [deriv_fun_sum (by intro i _; unfold trialMonomial; fun_prop)]
  simp only [deriv_const_mul_field]

private theorem continuous_monomial_fst_deriv (m : ℕ × ℕ) :
    Continuous (fun z : ℝ × ℝ ↦ deriv (fun x ↦ trialMonomial m (x, z.2)) z.1) := by
  simp only [deriv_monomial_fst]
  fun_prop

private theorem continuous_monomial_snd_deriv (m : ℕ × ℕ) :
    Continuous (fun z : ℝ × ℝ ↦ deriv (fun y ↦ trialMonomial m (z.1, y)) z.2) := by
  simp only [deriv_monomial_snd]
  fun_prop

/-- The whole Ritz quadratic form is the signed mass and stiffness form of the trial polynomial. -/
theorem quadratic_ritzMatrix_eq_trial_forms (r threshold : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (degree : ℕ) (c : Fin (monomials degree).length → ℝ) :
    4 * quadratic ((ritzMatrix r threshold degree).map (fun q : ℚ ↦ (q : ℝ))) c =
      (threshold : ℝ) * trialMass (centeredFrame (r : ℝ)) (trialPolynomial degree c) -
        trialStiffness (centeredSquare 1) (trialPolynomial degree c) := by
  let m (i : Fin (monomials degree).length) := (monomials degree).get i
  let f (i : Fin (monomials degree).length) := trialMonomial (m i)
  let fx (i : Fin (monomials degree).length) (z : ℝ × ℝ) :=
    deriv (fun x ↦ trialMonomial (m i) (x, z.2)) z.1
  let fy (i : Fin (monomials degree).length) (z : ℝ × ℝ) :=
    deriv (fun y ↦ trialMonomial (m i) (z.1, y)) z.2
  unfold trialMass trialStiffness
  simp_rw [deriv_trialPolynomial_fst, deriv_trialPolynomial_snd]
  change _ = (threshold : ℝ) * (∫ z in centeredFrame (r : ℝ), (∑ i, c i * f i z) ^ 2) -
    ((∫ z in centeredSquare 1, (∑ i, c i * fx i z) ^ 2) +
      (∫ z in centeredSquare 1, (∑ i, c i * fy i z) ^ 2))
  rw [integral_combination_sq (frame_subset_closedSquare _) f
      (by intro i; unfold f trialMonomial; fun_prop) c,
    integral_combination_sq (centeredSquare_subset_closedSquare 1) fx
      (fun i ↦ continuous_monomial_fst_deriv (m i)) c,
    integral_combination_sq (centeredSquare_subset_closedSquare 1) fy
      (fun i ↦ continuous_monomial_snd_deriv (m i)) c]
  simp only [quadratic, Matrix.map_apply, ritzMatrix, mul_sum, sub_add_eq_sub_sub,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hij := ritzEntry_eq_integrals r threshold h0 h1 (m i) (m j)
  dsimp only [f, fx, fy, m] at hij ⊢
  linear_combination c i * c j * hij

private theorem integral_sq_mono {s t : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hst : s ⊆ t) (ht : t ⊆ closedSquare 1) (hu : Continuous u) :
    (∫ z in s, (u z) ^ 2) ≤ ∫ z in t, (u z) ^ 2 :=
  setIntegral_mono_set (integrableOn_of_continuous ht (hu.pow 2))
    (Eventually.of_forall (fun z ↦ sq_nonneg (u z))) (Eventually.of_forall hst)

/-- A positive Ritz direction gives a genuine polynomial with Rayleigh quotient strictly
below the trial threshold on any domain between the comparison frame and the outer square. -/
theorem ritz_trialRayleigh_lt (r threshold : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hτ : 0 ≤ threshold) (degree : ℕ) (c : Fin (monomials degree).length → ℝ)
    {s : Set (ℝ × ℝ)} (hframe : centeredFrame (r : ℝ) ⊆ s) (hs : s ⊆ centeredSquare 1)
    (hpos : 0 < quadratic ((ritzMatrix r threshold degree).map (fun q : ℚ ↦ (q : ℝ))) c) :
    0 < trialMass s (trialPolynomial degree c) ∧
      trialStiffness s (trialPolynomial degree c) / trialMass s (trialPolynomial degree c) <
        (threshold : ℝ) := by
  let u := trialPolynomial degree c
  have hu : Continuous u := by unfold u trialPolynomial trialMonomial; fun_prop
  have hmass : trialMass (centeredFrame (r : ℝ)) u ≤ trialMass s u :=
    integral_sq_mono hframe (hs.trans (centeredSquare_subset_closedSquare 1)) hu
  have hfirst : Continuous (fun z : ℝ × ℝ ↦ deriv (fun x ↦ u (x, z.2)) z.1) := by
    simp_rw [u, deriv_trialPolynomial_fst, deriv_monomial_fst]
    fun_prop
  have hsecond : Continuous (fun z : ℝ × ℝ ↦ deriv (fun y ↦ u (z.1, y)) z.2) := by
    simp_rw [u, deriv_trialPolynomial_snd, deriv_monomial_snd]
    fun_prop
  have hstiff : trialStiffness s u ≤ trialStiffness (centeredSquare 1) u :=
    add_le_add (integral_sq_mono hs (centeredSquare_subset_closedSquare 1) hfirst)
      (integral_sq_mono hs (centeredSquare_subset_closedSquare 1) hsecond)
  have hτ' : (0 : ℝ) ≤ (threshold : ℝ) := by exact_mod_cast hτ
  have hform : 0 < (threshold : ℝ) * trialMass s u - trialStiffness s u := by
    have hcomp := sub_le_sub (mul_le_mul_of_nonneg_left hmass hτ') hstiff
    rw [← quadratic_ritzMatrix_eq_trial_forms r threshold h0 h1 degree c] at hcomp
    exact (mul_pos (by norm_num) hpos).trans_le hcomp
  have hstiffnonneg : 0 ≤ trialStiffness s u :=
    add_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (integral_nonneg (fun _ ↦ sq_nonneg _))
  have hmasspos : 0 < trialMass s u := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hτ' hn]
  exact ⟨hmasspos, (div_lt_iff₀ hmasspos).mpr (by linarith)⟩

end PolyaSquare
