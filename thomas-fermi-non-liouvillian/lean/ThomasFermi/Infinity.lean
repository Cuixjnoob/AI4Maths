/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import ThomasFermi.LeadingPolynomial
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace ThomasFermi

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Polynomials in the outer variable `h` with coefficients in `K[z]`. -/
abbrev AtInfinity (K : Type*) [Field K] := (K[X])[X]

/-- Apply a derivation to polynomial coefficients and hold the variable fixed. -/
def coefficientDerivation {R : Type*} [CommRing R] (d : Derivation ℤ R R) :
    Derivation ℤ R[X] R[X] := @Differential.mapCoeffs R _ ⟨d⟩

@[simp] theorem coefficientDerivation_C {R : Type*} [CommRing R] (d : Derivation ℤ R R)
    (r : R) : coefficientDerivation d (C r) = C (d r) :=
  @Differential.mapCoeffs_C R _ ⟨d⟩ r

@[simp] theorem coefficientDerivation_X {R : Type*} [CommRing R] (d : Derivation ℤ R R) :
    coefficientDerivation d X = 0 := @Differential.mapCoeffs_X R _ ⟨d⟩

/-- Formal differentiation in the polynomial variable as an integer-linear derivation. -/
def polynomialDerivation (R : Type*) [CommRing R] : Derivation ℤ R[X] R[X] :=
  (derivative' (R := R)).restrictScalars ℤ

@[simp] theorem polynomialDerivation_apply {R : Type*} [CommRing R] (P : R[X]) :
    polynomialDerivation R P = derivative P := rfl

abbrev z : AtInfinity K := C X
abbrev h : AtInfinity K := X

/-- The Thomas--Fermi derivation in the coordinates at infinity. -/
def infinityDerivation (d : Derivation ℤ K K) : Derivation ℤ (AtInfinity K) (AtInfinity K) :=
  let Z : AtInfinity K := z
  let H : AtInfinity K := h
  (-(Z * H)) • coefficientDerivation (polynomialDerivation K) +
    (48 - 5 * H^2 + 28 * Z * H - 48 * Z^2) • polynomialDerivation K[X] +
    (4 * Z) • coefficientDerivation (coefficientDerivation d)

omit [CharZero K] in
theorem infinityDerivation_apply (d : Derivation ℤ K K) (P : AtInfinity K) :
    infinityDerivation d P =
      -(z*h) * coefficientDerivation (polynomialDerivation K) P +
      (48 - 5*h^2 + 28*z*h - 48*z^2) * derivative P +
      4*z * coefficientDerivation (coefficientDerivation d) P := by
  rfl

@[simp] theorem infinityDerivation_z (d : Derivation ℤ K K) :
    infinityDerivation d z = -(z * h) := by
  have hz₁ : coefficientDerivation (polynomialDerivation K) (z : AtInfinity K) = 1 :=
    (coefficientDerivation_C (polynomialDerivation K) (X : K[X])).trans
      (show C (derivative (X : K[X])) = 1 by simp)
  have hz₂ : coefficientDerivation (coefficientDerivation d) (z : AtInfinity K) = 0 :=
    (coefficientDerivation_C (coefficientDerivation d) (X : K[X])).trans
      ((congrArg (C : K[X] →+* AtInfinity K) (coefficientDerivation_X d)).trans C_0)
  rw [infinityDerivation_apply, hz₁, hz₂]
  simp [z]

@[simp] theorem infinityDerivation_h (d : Derivation ℤ K K) :
    infinityDerivation d h = 48 - 5*h^2 + 28*z*h - 48*z^2 := by
  have hh₁ := coefficientDerivation_X (polynomialDerivation K)
  have hh₂ := coefficientDerivation_X (coefficientDerivation d)
  rw [infinityDerivation_apply, hh₁, hh₂]
  simp [h]

theorem infinityDerivation_C (d : Derivation ℤ K K) (P : K[X]) :
    infinityDerivation d (C P) = -(z*h) * C (derivative P) +
      4*z * C (coefficientDerivation d P) := by
  have hd₁ : coefficientDerivation (polynomialDerivation K) (C P) = C (derivative P) :=
    coefficientDerivation_C (polynomialDerivation K) P
  have hd₂ : coefficientDerivation (coefficientDerivation d) (C P) =
      C (coefficientDerivation d P) := coefficientDerivation_C (coefficientDerivation d) P
  rw [infinityDerivation_apply, hd₁, hd₂]
  simp

private theorem infinityDerivation_z_pow_mul (d : Derivation ℤ K K) (k : ℕ)
    (P : AtInfinity K) :
    infinityDerivation d (z^k * P) = z^k * (infinityDerivation d P - (k : AtInfinity K) * h * P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Derivation.leibniz, ih, infinityDerivation_z]
    simp only [smul_eq_mul, Nat.cast_succ]
    ring

/-- Specialize `z` to zero, retaining `h` as the polynomial variable. -/
def specialize : AtInfinity K →+* K[X] := mapRingHom (evalRingHom 0)

omit [CharZero K] in
@[simp] theorem specialize_C (f : K[X]) : specialize (C f) = C (f.coeff 0) := by
  simp [specialize, coeff_zero_eq_eval_zero]

omit [CharZero K] in
@[simp] theorem specialize_h : specialize (h : AtInfinity K) = X := by
  simp [specialize, h]

omit [CharZero K] in
@[simp] theorem specialize_z : specialize (z : AtInfinity K) = 0 := by
  simp [z]

@[simp] theorem specialize_infinityDerivation (d : Derivation ℤ K K) (P : AtInfinity K) :
    specialize (infinityDerivation d P) = -5 * leadingQuadratic * derivative (specialize P) := by
  have hd : specialize (derivative P) = derivative (specialize P) := by
    exact (derivative_map P (evalRingHom 0)).symm
  simp only [infinityDerivation_apply, map_add, map_sub, map_neg, map_mul, map_pow,
    specialize_h, specialize_z, map_ofNat, hd, mul_zero, zero_mul, neg_zero, zero_add,
    add_zero, zero_pow (show 2 ≠ 0 by decide), sub_zero]
  unfold leadingQuadratic
  have hq : C (48 / 5 : K) * 5 = (48 : K[X]) := by
    rw [← map_ofNat C 5, ← map_mul]
    norm_num [map_ofNat]
  linear_combination -hq * derivative (specialize P)

omit [CharZero K] in
private theorem z_dvd_of_specialize_zero (P : AtInfinity K) (hP : specialize P = 0) : z ∣ P := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply X_dvd_iff.mpr
  have hi := congrArg (fun F : K[X] => F.coeff i) hP
  simpa [specialize, ← coeff_zero_eq_eval_zero] using hi

/-- If two monic polynomials agree at order zero and obey the invariance equation
through degree seven, their coefficients and scalar cofactors agree through that degree. -/
theorem agree_through_seven (d : Derivation ℤ K K) {A W : AtInfinity K} {r s : K[X]}
    {m : ℕ} (hm : 0 < m) (hA : A.Monic) (hW : W.Monic)
    (hAd : A.natDegree = 2*m) (hWd : W.natDegree = 2*m)
    (hW0 : specialize W = leadingQuadratic ^ m) (hr0 : r.coeff 0 = 0)
    (hAeq : infinityDerivation d A = (-(5 * (↑(2*m) : AtInfinity K) * h) + C r) * A)
    (hWeq : z^8 ∣ infinityDerivation d W - (-(5 * (↑(2*m) : AtInfinity K) * h) + C s) * W) :
    z^8 ∣ A - W ∧ X^8 ∣ r - s := by
  have hdeg : (A - W).natDegree < 2*m :=
    IsMonicOfDegree.natDegree_sub_lt (by omega) ⟨hAd, hA⟩ ⟨hWd, hW⟩
  have hstep : ∀ k ≤ 8, z^k ∣ A - W ∧ X^k ∣ r - s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      obtain ⟨⟨P, hP⟩, ⟨c, hc⟩⟩ := ih (by omega)
      obtain ⟨E, hE⟩ := hWeq
      have hC : C r - C s = z^k * C c := by
        rw [← map_sub, hc, map_mul, map_pow]
      have hdiff :
          infinityDerivation d P - (k : AtInfinity K) * h * P =
            (-(5 * (↑(2*m) : AtInfinity K) * h) + C r) * P + C c * W - z^(8-k) * E := by
        have h1 := congrArg (infinityDerivation d) hP
        rw [map_sub, infinityDerivation_z_pow_mul, hAeq] at h1
        have hcut : (z : AtInfinity K)^8 = z^k * z^(8-k) := by
          rw [← pow_add, Nat.add_sub_of_le (show k ≤ 8 by omega)]
        rw [hcut] at hE
        apply mul_left_cancel₀ (pow_ne_zero k (C_ne_zero.mpr (X_ne_zero : (X : K[X]) ≠ 0)))
        linear_combination -h1 - hE + (-(5 * (↑(2*m) : AtInfinity K) * h) + C r) * hP + W * hC
      have hs :
          -(C (5 : K)) * leadingQuadratic * derivative (specialize P) +
            C (10*(m : K) - (k : K)) * X * specialize P = C (c.coeff 0) * leadingQuadratic^m := by
        have h0 := congrArg specialize hdiff
        have hpos : 8-k ≠ 0 := by omega
        simp only [map_sub, map_add, map_mul, map_natCast, map_pow, map_neg, map_ofNat,
          specialize_infinityDerivation, specialize_h, specialize_C, coeff_X_zero,
          hW0, hr0, map_zero, add_zero, zero_pow hpos, zero_mul, sub_zero,
          Nat.cast_mul, Nat.cast_ofNat] at h0
        simp only [map_sub, map_mul, map_ofNat, map_natCast]
        linear_combination h0
      have hPd : P.natDegree < 2*m := by
        rwa [hP, ← map_pow, natDegree_C_mul (pow_ne_zero k X_ne_zero)] at hdeg
      have hP0 : specialize P = 0 :=
        lowerCoefficient_eq_zero (by omega) (natDegree_map_le.trans_lt hPd) hs
      have hc0 : c.coeff 0 = 0 := by
        have hvan : C (c.coeff 0) * leadingQuadratic ^ m = 0 := by simpa [hP0] using hs.symm
        have hj : (leadingQuadratic : K[X]).Monic := monic_X_pow_sub_C _ (by decide)
        exact C_eq_zero.mp ((mul_eq_zero.mp hvan).resolve_right (pow_ne_zero m hj.ne_zero))
      obtain ⟨P', eqP⟩ := z_dvd_of_specialize_zero P hP0
      obtain ⟨c', eqc⟩ := X_dvd_iff.mpr hc0
      exact ⟨⟨P', by rw [hP, eqP, pow_succ, mul_assoc]⟩,
        ⟨c', by rw [hc, eqc, pow_succ, mul_assoc]⟩⟩
  exact hstep 8 le_rfl

end

end ThomasFermi
