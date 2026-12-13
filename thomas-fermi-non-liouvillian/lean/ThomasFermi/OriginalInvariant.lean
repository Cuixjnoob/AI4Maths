/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import ThomasFermi.AlgebraicReduction
import ThomasFermi.Infinity
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

namespace ThomasFermi

open Polynomial
open scoped Differential

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Polynomials in the second original coordinate `Y` over `K[T]`. -/
abbrev Original (K : Type*) [Field K] := K[X][X]

private def force : Original K :=
  C (14 * (X : K[X])) * X + C (24 * (X : K[X]) ^ 3 * (X - 1))

/-- The derivation in the scaled original coordinates, including the action on
coefficients from the differential base field. -/
def originalDerivation (d : Derivation ℤ K K) : Derivation ℤ (Original K) (Original K) :=
  let Y : Original K := X
  let A : Original K := force
  let T₂ : Original K := C (2 * (X : K[X]))
  Y • coefficientDerivation (polynomialDerivation K) +
    A • polynomialDerivation K[X] + T₂ • coefficientDerivation (coefficientDerivation d)

private theorem originalDerivation_apply (d : Derivation ℤ K K) (F : Original K) :
    originalDerivation d F =
      X * coefficientDerivation (polynomialDerivation K) F +
      force * derivative F + C (2 * (X : K[X])) * coefficientDerivation (coefficientDerivation d) F :=
  rfl

private theorem originalDerivation_C (d : Derivation ℤ K K) (p : K[X]) :
    originalDerivation d (C p) =
      X * C (derivative p) + C ((2 * (X : K[X])) * coefficientDerivation d p) := by
  have hC₁ : coefficientDerivation (polynomialDerivation K) (C p) = C (derivative p) :=
    coefficientDerivation_C (polynomialDerivation K) p
  have hC₂ : coefficientDerivation (coefficientDerivation d) (C p) =
      C (coefficientDerivation d p) := coefficientDerivation_C (coefficientDerivation d) p
  rw [originalDerivation_apply, hC₁, derivative_C, mul_zero, add_zero, hC₂, ← map_mul]

private theorem originalDerivation_X (d : Derivation ℤ K K) :
    originalDerivation d X = force := by
  have hX₁ : coefficientDerivation (polynomialDerivation K) (X : Original K) = 0 :=
    coefficientDerivation_X (polynomialDerivation K)
  have hX₂ : coefficientDerivation (coefficientDerivation d) (X : Original K) = 0 :=
    coefficientDerivation_X (coefficientDerivation d)
  rw [originalDerivation_apply, hX₁, hX₂, derivative_X, mul_one, mul_zero, mul_zero, zero_add, add_zero]

/-- Evaluate the bivariate relation at a pair of field elements. -/
def originalEval (u v : L) : Original K →+* L :=
  eval₂RingHom (aeval u : K[X] →ₐ[K] L).toRingHom v

@[simp] theorem originalEval_C (u v : L) (p : K[X]) :
    originalEval (K := K) u v (C p) = aeval u p := eval₂_C _ _

@[simp] theorem originalEval_X (u v : L) : originalEval (K := K) u v X = v :=
  eval₂_X _ _

private theorem evaluate_inner_deriv [Differential K] [Differential L] [DifferentialAlgebra K L]
    (u : L) (p : K[X]) :
    (aeval u p)′ =
      aeval u (coefficientDerivation Differential.deriv p) + u′ * aeval u (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => simp [deriv_algebraMap]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
    ring
  | monomial n a ih =>
    let P : K[X] := C a * X ^ n
    have hPX : C a * X ^ (n + 1) = P * X := by rw [pow_succ, ← mul_assoc]
    have ih' : (aeval u P)′ = aeval u (coefficientDerivation Differential.deriv P) +
        u′ * aeval u (derivative P) := ih
    rw [hPX, map_mul, Differential.deriv.leibniz, ih',
      (coefficientDerivation (Differential.deriv : Derivation ℤ K K)).leibniz P X,
      coefficientDerivation_X, derivative_mul (f := P) (g := (X : K[X])), derivative_X]
    simp only [map_mul, aeval_X, map_add, mul_zero, zero_add, mul_one, smul_eq_mul]
    ring

/-- Evaluation along a solution of the scaled system intertwines the polynomial
derivation with the ambient derivation multiplied by `2u`. -/
theorem eval_originalDerivation [Differential K] [Differential L] [DifferentialAlgebra K L]
    (u v : L) (hu : 2 * u * u′ = v) (hv : v′ = 7 * v + 12 * u ^ 2 * (u - 1))
    (F : Original K) :
    originalEval u v (originalDerivation Differential.deriv F) = 2 * u * (originalEval u v F)′ := by
  induction F using Polynomial.induction_on with
  | C p =>
    simp only [originalDerivation_C, map_add, map_mul, originalEval_X, originalEval_C,
      map_ofNat, aeval_X, evaluate_inner_deriv]
    linear_combination -aeval u (derivative p) * hu
  | add P Q ihP ihQ =>
    simp only [map_add, ihP, ihQ]
    ring
  | monomial n a ih =>
    let P : Original K := C a * X ^ n
    have hPX : C a * X ^ (n + 1) = P * X := by rw [pow_succ, ← mul_assoc]
    have ih' :
        originalEval u v (originalDerivation Differential.deriv P) = 2 * u * (originalEval u v P)′ := ih
    have hX : originalEval (K := K) u v (originalDerivation Differential.deriv X) =
        2 * u * v′ := by
      rw [originalDerivation_X, force, hv]
      simp only [map_add, map_mul, originalEval_C, originalEval_X, map_ofNat, aeval_X,
        map_pow, map_sub, map_one]
      ring
    rw [hPX, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, ih', hX, originalEval_X, Differential.deriv.leibniz]
    ring

private theorem coefficientDerivation_coeff {R : Type*} [CommRing R]
    (d : Derivation ℤ R R) (P : R[X]) (i : ℕ) :
    (coefficientDerivation d P).coeff i = d (P.coeff i) := rfl

private theorem natDegree_coefficientDerivation_le {R : Type*} [CommRing R]
    (d : Derivation ℤ R R) (P : R[X]) : (coefficientDerivation d P).natDegree ≤ P.natDegree := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coefficientDerivation_coeff, coeff_eq_zero_of_natDegree_lt hi, map_zero]

private theorem natDegree_force_le : (force : Original K).natDegree ≤ 1 := by
  unfold force
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le ..).trans (by rw [natDegree_C, natDegree_X, zero_add])
  · exact (natDegree_C _).le.trans (by decide)

private theorem natDegree_force_mul_derivative_le (F : Original K) (hF : F.natDegree ≠ 0) :
    (force * derivative F).natDegree ≤ F.natDegree := by
  have hd := natDegree_derivative_le F
  have hforce : (force : Original K).natDegree ≤ 1 := natDegree_force_le
  exact (natDegree_mul_le ..).trans (by omega)

private theorem natDegree_originalDerivation_le (d : Derivation ℤ K K) (F : Original K)
    (hF : F.natDegree ≠ 0) : (originalDerivation d F).natDegree ≤ F.natDegree + 1 := by
  rw [originalDerivation_apply]
  refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
  · have H := natDegree_coefficientDerivation_le (polynomialDerivation K) F
    exact (natDegree_mul_le ..).trans (by simp only [natDegree_X]; omega)
  · exact (natDegree_force_mul_derivative_le F hF).trans (Nat.le_succ _)
  · have H := natDegree_coefficientDerivation_le (coefficientDerivation d) F
    exact (natDegree_mul_le ..).trans (by simp only [natDegree_C, zero_add]; omega)

private theorem leading_originalDerivation (d : Derivation ℤ K K) (F : Original K)
    (hF : F.natDegree ≠ 0) :
    (originalDerivation d F).coeff (F.natDegree + 1) = derivative F.leadingCoeff := by
  have h₁ : (force * derivative F).coeff (F.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_force_mul_derivative_le F hF)
      (Nat.lt_succ_self _))
  have h₂ : (coefficientDerivation (coefficientDerivation d) F).coeff (F.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_coefficientDerivation_le _ F)
      (Nat.lt_succ_self _))
  have hcoef : (coefficientDerivation (polynomialDerivation K) F).coeff F.natDegree =
      derivative F.leadingCoeff := coefficientDerivation_coeff (polynomialDerivation K) F _
  rw [originalDerivation_apply, coeff_add, coeff_add, h₁, add_zero, coeff_C_mul, h₂,
    mul_zero, add_zero, coeff_X_mul, hcoef]

/-- A positive-degree invariant polynomial in the original coordinates
can be divided by a nonzero constant to make it monic, and its cofactor
has no dependence on `Y`. -/
theorem monic_original_invariant [CharZero K] (d : Derivation ℤ K K) {F Q : Original K}
    (hF : F.natDegree ≠ 0) (heq : originalDerivation d F = Q * F) :
    ∃ c : K, c ≠ 0 ∧ ∃ q : K[X],
      (C (C c⁻¹) * F).Monic ∧ (C (C c⁻¹) * F).natDegree = F.natDegree ∧
        originalDerivation d (C (C c⁻¹) * F) = C q * (C (C c⁻¹) * F) := by
  have hFn : F ≠ 0 := by rintro rfl; exact hF natDegree_zero
  have hQ : Q.natDegree ≤ 1 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    have hl := natDegree_originalDerivation_le d F hF
    rw [heq, natDegree_mul hQ hFn] at hl
    omega
  have hQform := eq_X_add_C_of_natDegree_le_one hQ
  have hlead := congrArg (fun P : Original K ↦ P.coeff (F.natDegree + 1)) heq
  change (originalDerivation d F).coeff _ = (Q * F).coeff _ at hlead
  rw [leading_originalDerivation d F hF, hQform, add_mul, coeff_add, mul_assoc,
    coeff_C_mul, coeff_X_mul, ← leadingCoeff, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self F.natDegree), mul_zero, add_zero] at hlead
  obtain ⟨hlc, hQ₁⟩ := derivative_eq_mul_forces_constant (leadingCoeff_ne_zero.mpr hFn) hlead
  have hQconst : Q = C (Q.coeff 0) := calc
    Q = _ := hQform
    _ = _ := by rw [hQ₁, map_zero, zero_mul, zero_add]
  let c := F.leadingCoeff.coeff 0
  have hc : F.leadingCoeff = C c := eq_C_of_natDegree_eq_zero hlc
  have hc₀ : c ≠ 0 := fun hz ↦ (leadingCoeff_ne_zero.mpr hFn) (by rw [hc, hz, map_zero])
  let w : Original K := C (C c⁻¹)
  let q : K[X] := Q.coeff 0 + (2 * (X : K[X])) * C (d c⁻¹ * c)
  refine ⟨c, hc₀, q, ?_, ?_, ?_⟩
  · change (w * F).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, hc, ← map_mul, inv_mul_cancel₀ hc₀, map_one]
  · exact natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hc₀))
  · change originalDerivation d (w * F) = C q * (w * F)
    have hw : originalDerivation d w = C (2 * (X : K[X])) * C (C (d c⁻¹)) := by
      simp [w, originalDerivation_C]
    have hcancel : C (C c) * w = (1 : Original K) := by
      rw [show w = C (C c⁻¹) by rfl, ← map_mul, ← map_mul, mul_inv_cancel₀ hc₀, map_one, map_one]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hw, heq, hQconst]
    have hq : C q = C (Q.coeff 0) +
        C (2 * (X : K[X])) * (C (C (d c⁻¹)) * C (C c)) := by
      simp only [q, map_add, map_mul]
    rw [hq]
    calc
      _ = (C (Q.coeff 0) * w) * F + (C (2 * (X : K[X])) * C (C (d c⁻¹))) * F := by ring
      _ = _ := by
        have haux :
            C (2 * (X : K[X])) * (C (C (d c⁻¹)) * C (C c)) * w =
              C (2 * (X : K[X])) * C (C (d c⁻¹)) := by
          rw [mul_assoc, mul_assoc, hcancel, mul_one]
        linear_combination -F * haux

open IntermediateField
open scoped nonZeroDivisors

private theorem primitive_representative (g : (RatFunc K)[X]) (hg : g ≠ 0) :
    ∃ (F : Original K) (s : RatFunc K), F.IsPrimitive ∧ s ≠ 0 ∧
      F.map (algebraMap K[X] (RatFunc K)) = C s * g := by
  let : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  let b := algebraMap K[X] (RatFunc K)
  let P := IsLocalization.integerNormalization (K[X])⁰ g
  obtain ⟨a, ha, hP⟩ := IsLocalization.integerNormalization_spec (K[X])⁰ g
  have hb : Function.Injective b := IsFractionRing.injective K[X] (RatFunc K)
  have hab : b a ≠ 0 := by
    intro hz
    apply mem_nonZeroDivisors_iff_ne_zero.mp ha
    apply hb
    rw [hz, map_zero]
  have hP' : P.map b = C (b a) * g := by
    simpa only [P, b, Algebra.smul_def, C_mul', ← IsScalarTower.algebraMap_apply] using hP
  let F := P.primPart
  let c := b P.content
  have hcontent : P.map b = C c * F.map b := by
    conv_lhs => rw [P.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C]
  have hc : c ≠ 0 := by
    intro hz
    have h := hP'.symm.trans hcontent
    rw [hz, map_zero, zero_mul] at h
    exact mul_ne_zero (C_ne_zero.mpr hab) hg h
  refine ⟨F, b a / c, P.isPrimitive_primPart, div_ne_zero hab hc, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hc)
  rw [← hcontent, hP', ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hc]

private theorem eval_fraction_relation (u v : L) (hu : Transcendental K u) (F : Original K) :
    aeval v ((F.map (algebraMap K[X] (RatFunc K))).map
      (RatFunc.algEquivOfTranscendental u hu).toRingHom) = originalEval u v F := by
  let A := K⟮u⟯
  let e := RatFunc.algEquivOfTranscendental u hu
  have hcomp : ((algebraMap A L).comp e.toRingHom).comp (algebraMap K[X] (RatFunc K)) =
      (aeval u : K[X] →ₐ[K] L).toRingHom := by
    apply RingHom.ext
    intro p
    change algebraMap A L (e (algebraMap K[X] (RatFunc K) p)) = aeval u p
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    have h := AlgHom.congr_fun (Polynomial.aeval_algHom (K⟮u⟯).val (AdjoinSimple.gen K u)) p
    exact h.symm
  rw [aeval_def, eval₂_map, eval₂_map, RingHom.comp_assoc, ← RingHom.comp_assoc, hcomp]
  rfl

/-- With the first coordinate transcendental and the second algebraic over
its generated field, clearing the minimal polynomial and applying Gauss's
lemma produces a generator of the bivariate evaluation kernel. -/
theorem primitive_solution_relation (u v : L) (hu : Transcendental K u)
    (hv : IsAlgebraic K⟮u⟯ v) :
    ∃ F : Original K, F.natDegree ≠ 0 ∧ originalEval u v F = 0 ∧
      ∀ H : Original K, originalEval u v H = 0 → F ∣ H := by
  let A := K⟮u⟯
  let e := RatFunc.algEquivOfTranscendental u hu
  let eP := Polynomial.mapEquiv e.toRingEquiv
  let I := algebraMap K[X] (RatFunc K)
  let M := minpoly A v
  let g := eP.symm M
  have hg : g ≠ 0 := fun hz ↦ (minpoly.ne_zero hv.isIntegral) (by
    change M = 0
    rw [← eP.apply_symm_apply M, ← show g = eP.symm M from rfl, hz, map_zero])
  obtain ⟨F, s, hF, hs, hmap⟩ := primitive_representative g hg
  have hts (P : Original K) : aeval v (eP (P.map I)) = originalEval u v P :=
    eval_fraction_relation u v hu P
  have hem : eP g = M := eP.apply_symm_apply _
  have hM : M.natDegree ≠ 0 := (minpoly.natDegree_pos hv.isIntegral).ne'
  have hdegree : F.natDegree = M.natDegree := calc
    _ = (F.map I).natDegree := (natDegree_map_eq_of_injective (IsFractionRing.injective _ _) F).symm
    _ = g.natDegree := by rw [hmap, natDegree_C_mul hs]
    _ = M.natDegree := by
      rw [← hem]
      change _ = (g.map e.toRingHom).natDegree
      exact (natDegree_map e.toRingHom).symm
  refine ⟨F, by rwa [hdegree], ?_, ?_⟩
  · rw [← hts, hmap, map_mul, hem, map_mul, show aeval v M = 0 from minpoly.aeval A v, mul_zero]
  · intro P hP
    have hmin : M ∣ eP (P.map I) := minpoly.dvd A v (by rwa [hts])
    obtain ⟨Q, hQ⟩ := hmin
    have hrel : P.map I = g * eP.symm Q := eP.injective (by
      rw [map_mul, hem, eP.apply_symm_apply]
      exact hQ)
    apply hF.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc K)
    refine ⟨C s⁻¹ * eP.symm Q, ?_⟩
    rw [hmap, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
    exact hrel

/-- Algebraic dependence with a transcendental first coordinate gives the
monic invariant polynomial in the original coordinates. -/
theorem monic_invariant_of_algebraic_solution [CharZero K] [Differential K] [Differential L]
    [DifferentialAlgebra K L] (u v : L) (hu : Transcendental K u)
    (hv : IsAlgebraic K⟮u⟯ v) (hu' : 2 * u * u′ = v)
    (hv' : v′ = 7 * v + 12 * u ^ 2 * (u - 1)) :
    ∃ (F : Original K) (q : K[X]), F.Monic ∧ F.natDegree ≠ 0 ∧ originalEval u v F = 0 ∧
      originalDerivation Differential.deriv F = C q * F := by
  obtain ⟨F, hdeg, hzero, hkernel⟩ := primitive_solution_relation u v hu hv
  obtain ⟨Q, hQ⟩ := hkernel (originalDerivation Differential.deriv F) (by
    rw [eval_originalDerivation u v hu' hv', hzero, map_zero, mul_zero])
  obtain ⟨c, _, q, hmonic, hdeg', heq⟩ := monic_original_invariant Differential.deriv hdeg
    (by rw [hQ, mul_comm])
  exact ⟨C (C c⁻¹) * F, q, hmonic, by rwa [hdeg'], by rw [map_mul, hzero, mul_zero], heq⟩



/-- A nonzero algebraic relation of a solution with transcendental first
coordinate is sufficient for a monic polynomial invariant in the original
coordinates. -/
theorem monic_invariant_of_solution_relation [CharZero K] [Differential K] [Differential L]
    [DifferentialAlgebra K L] (u v : L) (hu : Transcendental K u)
    (R : Original K) (hR : R ≠ 0) (hrel : originalEval u v R = 0)
    (hu' : 2 * u * u′ = v) (hv' : v′ = 7 * v + 12 * u ^ 2 * (u - 1)) :
    ∃ (F : Original K) (q : K[X]), F.Monic ∧ F.natDegree ≠ 0 ∧ originalEval u v F = 0 ∧
      originalDerivation Differential.deriv F = C q * F := by
  let I := algebraMap K[X] (RatFunc K)
  let e := RatFunc.algEquivOfTranscendental u hu
  have hv : IsAlgebraic K⟮u⟯ v := by
    refine ⟨(R.map I).map e.toRingHom, ?_, (eval_fraction_relation u v hu R).trans hrel⟩
    intro hz
    apply hR
    apply Polynomial.map_injective I (IsFractionRing.injective K[X] (RatFunc K))
    apply Polynomial.map_injective e.toRingHom e.injective
    simpa only [Polynomial.map_zero] using hz
  exact monic_invariant_of_algebraic_solution u v hu hv hu' hv'

end

end ThomasFermi
