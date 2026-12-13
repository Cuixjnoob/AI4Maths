module

public import PolyaSquare.FrameMoments
public import PolyaSquare.RitzInertia
public import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Set
open scoped BigOperators ContDiff

public noncomputable section

namespace PolyaSquare

private def trialPolynomialLinear (degree : ℕ) :
    (Fin (monomials degree).length → ℝ) →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun := trialPolynomial degree
  map_add' c d := by
    funext z
    simp [trialPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext z
    simp [trialPolynomial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- A space of smooth test functions whose restrictions to `s` give `k`
independent functions in the mass form with Rayleigh quotients below `energy`. -/
@[expose] def HasSmoothTrialSpace (s : Set (ℝ × ℝ)) (k : ℕ) (energy : ℝ) : Prop :=
  ∃ W : Submodule ℝ ((ℝ × ℝ) → ℝ), Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧
    (∀ u v : W, u.val =ᵐ[volume.restrict s] v.val → u = v) ∧
    ∀ u ∈ W, ContDiff ℝ ∞ u ∧
      (u ≠ 0 → 0 < trialMass s u ∧ trialStiffness s u / trialMass s u < energy)

/-- The certified Ritz subspace yields a space of smooth trial polynomials.
The restrictions remain linearly independent modulo equality almost everywhere
on the physical set. Their Rayleigh quotients are below the requested energy. -/
theorem ritz_polynomial_trial_space {r threshold : ℚ} {degree k : ℕ}
    (hc : positivePivots r threshold degree = some k)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hτ : 0 ≤ threshold)
    {s : Set (ℝ × ℝ)} (hframe : centeredFrame (r : ℝ) ⊆ s) (hs : s ⊆ centeredSquare 1)
    {energy : ℝ} (henergy : (threshold : ℝ) ≤ energy) : HasSmoothTrialSpace s k energy := by
  obtain ⟨V, hdim, hpos⟩ := ritz_positive_subspace hc
  let T := (trialPolynomialLinear degree).comp V.subtype
  have hRay (c : V) (hnz : c ≠ 0) : 0 < trialMass s (T c) ∧
      trialStiffness s (T c) / trialMass s (T c) < (threshold : ℝ) :=
    ritz_trialRayleigh_lt r threshold h0 h1 hτ degree c.val hframe hs
      (hpos c.val c.property (fun h ↦ hnz (Subtype.ext h)))
  have hInjAE (x y : V) (hxy : T x =ᵐ[volume.restrict s] T y) : x = y := by
    by_contra hne
    have hmass := (hRay (x - y) (sub_ne_zero.mpr hne)).1
    have hzero : (fun z ↦ (T (x - y) z) ^ 2) =ᵐ[volume.restrict s] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hxy] with z hz
      simp [map_sub, Pi.sub_apply, hz]
    rw [trialMass, integral_congr_ae hzero, integral_zero] at hmass
    exact (lt_irrefl 0) hmass
  have hInj : Function.Injective T :=
    fun x y hxy ↦ hInjAE x y (Filter.Eventually.of_forall (congrFun hxy))
  refine ⟨LinearMap.range T, inferInstance, (LinearMap.finrank_range_of_inj hInj).trans hdim, ?_, ?_⟩
  · intro u v huv
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp u.property
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp v.property
    have hxy : T x =ᵐ[volume.restrict s] T y := by simpa only [hx, hy] using huv
    exact Subtype.ext (hx.symm.trans ((congrArg T (hInjAE x y hxy)).trans hy))
  · intro u hu
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
    refine ⟨?_, fun hnz ↦ ?_⟩
    · change ContDiff ℝ ∞ (trialPolynomial degree x.val)
      unfold trialPolynomial trialMonomial
      fun_prop
    · have hc' : x ≠ 0 := fun h ↦ hnz (by rw [h, map_zero])
      obtain ⟨hMass, hQ⟩ := hRay x hc'
      exact ⟨hMass, hQ.trans_le henergy⟩

/-- The thresholds in the Ritz table are below the scaled energy
`π² z² / 4` at the corresponding smallest squared outer side. -/
theorem ritz_table_thresholds :
    17 < Real.pi ^ 2 * 7 / 4 ∧
    36 < Real.pi ^ 2 * 15 / 4 ∧
    59 < Real.pi ^ 2 * 24 / 4 ∧
    118 < Real.pi ^ 2 * 48 / 4 := by
  have hpi : (157 / 50 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
  have hp : (157 / 50 : ℝ) ^ 2 < Real.pi ^ 2 :=
    (sq_lt_sq₀ (by norm_num) Real.pi_pos.le).mpr hpi
  constructor
  · linarith only [hp]
  constructor
  · linarith only [hp]
  constructor <;> linarith only [hp]

private theorem ritz_table_row {r threshold : ℚ} {degree k : ℕ} {Z₀ zSquared : ℝ}
    (hc : positivePivots r threshold degree = some k)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hτ : 0 ≤ threshold)
    (henergy : (threshold : ℝ) < Real.pi ^ 2 * Z₀ / 4)
    {s : Set (ℝ × ℝ)} (hs : s ⊆ centeredSquare 1)
    (hframe : centeredFrame (r : ℝ) ⊆ s) (hz : Z₀ ≤ zSquared) :
    HasSmoothTrialSpace s k (Real.pi ^ 2 * zSquared / 4) :=
  ritz_polynomial_trial_space hc h0 h1 hτ hframe hs (henergy.le.trans (by gcongr))

/-- On the normalized domain, each row of the Ritz table gives a trial
space of the stated dimension at energy `π² zSquared / 4`. -/
theorem ritz_table_trial_spaces {s : Set (ℝ × ℝ)} (hs : s ⊆ centeredSquare 1)
    {zSquared : ℝ} :
    let energy := Real.pi ^ 2 * zSquared / 4
    (centeredFrame (↑(7 / 10 : ℚ)) ⊆ s → 7 ≤ zSquared → HasSmoothTrialSpace s 7 energy) ∧
    (centeredFrame (↑(3 / 5 : ℚ)) ⊆ s → 15 ≤ zSquared → HasSmoothTrialSpace s 12 energy) ∧
    (centeredFrame (↑(2 / 3 : ℚ)) ⊆ s → 24 ≤ zSquared → HasSmoothTrialSpace s 16 energy) ∧
    (centeredFrame (↑(1 / 2 : ℚ)) ⊆ s → 24 ≤ zSquared → HasSmoothTrialSpace s 18 energy) ∧
    (centeredFrame (↑(5 / 8 : ℚ)) ⊆ s → 48 ≤ zSquared → HasSmoothTrialSpace s 29 energy) := by
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hc₅⟩ := ritz_pivot_counts
  obtain ⟨ht₁, ht₂, ht₃, ht₅⟩ := ritz_table_thresholds
  exact ⟨ritz_table_row hc₁ (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast ht₁) hs,
    ritz_table_row hc₂ (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast ht₂) hs,
    ritz_table_row hc₃ (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast ht₃) hs,
    ritz_table_row hc₄ (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast ht₃) hs,
    ritz_table_row hc₅ (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast ht₅) hs⟩

end PolyaSquare
