/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import ThomasFermi.OriginalInvariant
import ThomasFermi.Obstruction
import ThomasFermi.Scaling
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse

namespace ThomasFermi

open Polynomial
open scoped Differential

noncomputable section

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

/-- The substitution into the coordinates at infinity intertwines the
original derivation with the scaled derivation on the whole evaluated
polynomial. Its coefficient action is scaled by `4z`. -/
theorem eval_originalDerivation_at_infinity (d : Derivation ℤ K K) (D : Derivation ℤ L L)
    {z h : L} (hz₀ : z ≠ 0)
    (hcoeff : ∀ c, D (algebraMap K L c) = 4 * z * algebraMap K L (d c))
    (hz : D z = -(z * h)) (hh : D h = 48 - 5 * h ^ 2 + 28 * z * h - 48 * z ^ 2)
    (F : Original K) :
    let T := z⁻¹ ^ 2
    let Y := z⁻¹ ^ 5 * h
    D (originalEval T Y F) = 2 * z ^ 3 * originalEval T Y (originalDerivation d F) := by
  let T := z⁻¹ ^ 2
  let Y := z⁻¹ ^ 5 * h
  change D (originalEval T Y F) = 2 * z ^ 3 * originalEval T Y (originalDerivation d F)
  let : Differential K := ⟨d⟩
  let : Differential L := ⟨(4 * z)⁻¹ • D⟩
  have hz4 : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz₀
  let : DifferentialAlgebra K L := ⟨fun c ↦ by
    change (4 * z)⁻¹ * D (algebraMap K L c) = algebraMap K L (d c)
    rw [hcoeff, ← mul_assoc, inv_mul_cancel₀ hz4, one_mul]⟩
  have hscale : 2 * z ^ 3 * (2 * T) = 4 * z := by
    dsimp [T]
    field_simp
    ring
  obtain ⟨hT, hY⟩ := infinity_coordinate_change D hz₀ hz hh
  have hTu : 2 * T * T′ = Y := by
    change 2 * T * ((4 * z)⁻¹ * D T) = Y
    rw [show D T = 2 * z ^ 3 * Y from hT]
    calc
      _ = (2 * z ^ 3 * (2 * T)) * (4 * z)⁻¹ * Y := by ring
      _ = _ := by rw [hscale, mul_inv_cancel₀ hz4, one_mul]
  have hYu : Y′ = 7 * Y + 12 * T ^ 2 * (T - 1) := by
    change (4 * z)⁻¹ * D Y = _
    rw [show D Y = 2 * z ^ 3 * (14 * T * Y + 24 * T ^ 3 * (T - 1)) from hY]
    calc
      _ = ((4 * z)⁻¹ * (2 * z ^ 3 * (2 * T))) * (7 * Y + 12 * T ^ 2 * (T - 1)) := by ring
      _ = _ := by rw [hscale, inv_mul_cancel₀ hz4, one_mul]
  rw [show originalEval T Y (originalDerivation d F) = 2 * T * (originalEval T Y F)′ from
    eval_originalDerivation T Y hTu hYu F, ← mul_assoc, hscale]
  change D (originalEval T Y F) = (4 * z) * ((4 * z)⁻¹ * D (originalEval T Y F))
  rw [← mul_assoc, mul_inv_cancel₀ hz4, one_mul]

private theorem deriv_power_of_coordinate (D : Derivation ℤ L L) {z h : L}
    (hz : D z = -(z * h)) (m : ℕ) : D (z ^ m) = -(m : L) * h * z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, D.leibniz, ih, Nat.cast_succ, hz]
    simp only [smul_eq_mul]
    ring

/-- A polynomial invariant in the original coordinates gives the claimed
cofactor identity for the rescaled expression at infinity. This theorem
uses the actual substitution `T = z⁻²`, `Y = z⁻⁵ h`. -/
theorem evaluated_invariant_at_infinity (d : Derivation ℤ K K) (D : Derivation ℤ L L)
    {z h : L} (hz₀ : z ≠ 0)
    (hcoeff : ∀ c, D (algebraMap K L c) = 4 * z * algebraMap K L (d c))
    (hz : D z = -(z * h)) (hh : D h = 48 - 5 * h ^ 2 + 28 * z * h - 48 * z ^ 2)
    {F : Original K} {q : K[X]} (hF : originalDerivation d F = C q * F) :
    let T := z⁻¹ ^ 2
    let Y := z⁻¹ ^ 5 * h
    let A := z ^ (5 * F.natDegree) * originalEval T Y F
    D A = (-(5 * (F.natDegree : L) * h) + 2 * z ^ 3 * aeval T q) * A := by
  dsimp only
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, deriv_power_of_coordinate D hz,
    eval_originalDerivation_at_infinity d D hz₀ hcoeff hz hh F, hF, map_mul, originalEval_C,
    Nat.cast_mul, Nat.cast_ofNat]
  ring


/-- When the transformed scalar cofactor is a polynomial, its constant
and seventh coefficients vanish. Reversing the original cofactor clears
the denominator, and the resulting polynomial has only odd powers. -/
theorem infinity_cofactor_vanishing {z : L} (hz₀ : z ≠ 0) (hz : Transcendental K z)
    (q r : K[X]) (heval : aeval z r = 2 * z ^ 3 * aeval (z⁻¹ ^ 2) q) :
    r.coeff 0 = 0 ∧ r.coeff 7 = 0 := by
  let : Invertible (z⁻¹ ^ 2) := invertibleOfNonzero (pow_ne_zero _ (inv_ne_zero hz₀))
  have hq := eval₂_reverse_mul_pow (algebraMap K L) (z⁻¹ ^ 2) q
  rw [invOf_eq_inv, ← inv_pow, inv_inv, ← aeval_def, ← aeval_def] at hq
  have hpow : (z ^ 2) ^ q.natDegree * (z⁻¹ ^ 2) ^ q.natDegree = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hz₀, one_pow, one_pow]
  have hqrev : aeval (z ^ 2) q.reverse = z ^ (2 * q.natDegree) * aeval (z⁻¹ ^ 2) q := by
    have hb : (z⁻¹ ^ 2) ^ q.natDegree ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hz₀))
    apply mul_right_cancel₀ hb
    rw [hq, pow_mul]
    calc
      _ = (z ^ 2) ^ q.natDegree * (z⁻¹ ^ 2) ^ q.natDegree * aeval (z⁻¹ ^ 2) q := by
        rw [hpow, one_mul]
      _ = _ := by ring
  have hpoly : r * X ^ (2 * q.natDegree) =
      C (2 : K) * (X ^ 3 * expand K 2 q.reverse) := by
    apply (transcendental_iff_injective.mp hz)
    rw [expand_eq_comp_X_pow, map_mul, map_mul, map_mul, map_pow, map_pow, aeval_X,
      aeval_C, map_ofNat, aeval_comp, map_pow, aeval_X, heval, hqrev]
    ring
  have h0 := congrArg (fun p : K[X] ↦ p.coeff (2 * q.natDegree)) hpoly
  change (r * X ^ (2 * q.natDegree)).coeff _ =
    (C (2 : K) * (X ^ 3 * expand K 2 q.reverse)).coeff _ at h0
  rw [mul_comm r, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow_mul'] at h0
  rw [ite_eq_left le_rfl, Nat.sub_self] at h0
  have hzero : (if 3 ≤ 2 * q.natDegree then
      (expand K 2 q.reverse).coeff (2 * q.natDegree - 3) else 0) = 0 := by
    split_ifs with hthree
    · rw [coeff_expand (by decide : 0 < 2), ite_eq_right (by omega : ¬ 2 ∣ 2 * q.natDegree - 3)]
    · rfl
  rw [hzero, mul_zero] at h0
  refine ⟨h0, ?_⟩
  have h7 := congrArg (fun p : K[X] ↦ p.coeff (7 + 2 * q.natDegree)) hpoly
  change (r * X ^ (2 * q.natDegree)).coeff _ =
    (C (2 : K) * (X ^ 3 * expand K 2 q.reverse)).coeff _ at h7
  rw [mul_comm r, coeff_X_pow_mul, coeff_C_mul,
    show 7 + 2 * q.natDegree = 2 * (q.natDegree + 2) + 3 by omega,
    coeff_X_pow_mul, coeff_expand_mul' (by decide : 0 < 2),
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le q)
      (by omega : q.natDegree < q.natDegree + 2)), mul_zero] at h7
  exact h7

private theorem eval_coefficient_derivation_at_infinity (d : Derivation ℤ K K)
    (D : Derivation ℤ L L) {z h : L} (hz₀ : z ≠ 0)
    (hcoeff : ∀ c, D (algebraMap K L c) = 4 * z * algebraMap K L (d c))
    (hz : D z = -(z * h)) (p : K[X]) :
    D (aeval z p) = -(z * h) * aeval z (derivative p) +
      4 * z * aeval z (coefficientDerivation d p) := by
  let : Differential K := ⟨d⟩
  let : Differential L := ⟨(4 * z)⁻¹ • D⟩
  have hz4 : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz₀
  let : DifferentialAlgebra K L := ⟨fun c ↦ by
    change (4 * z)⁻¹ * D (algebraMap K L c) = algebraMap K L (d c)
    rw [hcoeff, ← mul_assoc, inv_mul_cancel₀ hz4, one_mul]⟩
  have hδ := Differential.deriv_aeval_eq z p
  change (4 * z)⁻¹ * D (aeval z p) = aeval z (coefficientDerivation d p) +
    aeval z (derivative p) * ((4 * z)⁻¹ * D z) at hδ
  have hcancel : 4 * z * (4 * z)⁻¹ = 1 := mul_inv_cancel₀ hz4
  calc
    _ = 4 * z * ((4 * z)⁻¹ * D (aeval z p)) := by rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by
      rw [hδ, hz, mul_add]
      rw [show 4 * z * (aeval z (derivative p) * ((4 * z)⁻¹ * -(z * h))) =
          (4 * z * (4 * z)⁻¹) * (-(z * h) * aeval z (derivative p)) by ring,
        hcancel, one_mul, add_comm]

/-- Evaluation in the two new coordinates commutes with the polynomial
derivation used for the obstruction at infinity. -/
theorem eval_infinityDerivation_at_coordinates [CharZero K] (d : Derivation ℤ K K) (D : Derivation ℤ L L)
    {z₀ h₀ : L} (hz₀ : z₀ ≠ 0)
    (hcoeff : ∀ c, D (algebraMap K L c) = 4 * z₀ * algebraMap K L (d c))
    (hz : D z₀ = -(z₀ * h₀))
    (hh : D h₀ = 48 - 5 * h₀ ^ 2 + 28 * z₀ * h₀ - 48 * z₀ ^ 2)
    (A : AtInfinity K) :
    D (originalEval z₀ h₀ A) = originalEval z₀ h₀ (infinityDerivation d A) := by
  have eZ : originalEval (K := K) z₀ h₀ z = z₀ := by simp
  have eH : originalEval (K := K) z₀ h₀ h = h₀ := by simp
  induction A using Polynomial.induction_on with
  | C p =>
    rw [originalEval_C, infinityDerivation_C]
    simp only [map_add, map_mul, map_neg, originalEval_C, eZ, eH, map_ofNat]
    exact eval_coefficient_derivation_at_infinity d D hz₀ hcoeff hz p
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
  | monomial n a ih =>
    let P : AtInfinity K := C a * X ^ n
    have hPX : C a * X ^ (n + 1) = P * X := by rw [pow_succ, ← mul_assoc]
    have ih' : D (originalEval z₀ h₀ P) = originalEval z₀ h₀ (infinityDerivation d P) := ih
    have hX : D h₀ = originalEval (K := K) z₀ h₀ (infinityDerivation d X) := by
      rw [show infinityDerivation d (X : AtInfinity K) = _ from infinityDerivation_h d, hh]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eZ, eH]
    rw [hPX, map_mul, D.leibniz, (infinityDerivation d).leibniz]
    simp only [smul_eq_mul, map_add, map_mul, originalEval_X, hX, ih']

/-- The original invariant contradicts the obstruction as soon as the
rescaled expression and scalar cofactor have polynomial representatives
in the new coordinates, with the rescaled polynomial monic of the original
degree. -/
theorem no_regular_invariant_at_infinity [CharZero K]
    (d : Derivation ℤ K K) (D : Derivation ℤ L L) (a : K) (ha : a ^ 2 = 48 / 5) (hda : d a = 0)
    {z₀ h₀ : L} (hz₀ : z₀ ≠ 0)
    (hcoeff : ∀ c, D (algebraMap K L c) = 4 * z₀ * algebraMap K L (d c))
    (hz : D z₀ = -(z₀ * h₀)) (hh : D h₀ = 48 - 5 * h₀ ^ 2 + 28 * z₀ * h₀ - 48 * z₀ ^ 2)
    (hInject : Function.Injective (originalEval (K := K) z₀ h₀))
    {F : Original K} {q : K[X]} (hF : originalDerivation d F = C q * F)
    (hFdeg : F.natDegree ≠ 0)
    {A : AtInfinity K} {r : K[X]} (hA : A.Monic) (hdeg : A.natDegree = F.natDegree)
    (hAeval : originalEval z₀ h₀ A =
      z₀ ^ (5 * F.natDegree) * originalEval (z₀⁻¹ ^ 2) (z₀⁻¹ ^ 5 * h₀) F)
    (hr : aeval z₀ r = 2 * z₀ ^ 3 * aeval (z₀⁻¹ ^ 2) q) : False := by
  have hzt : Transcendental K z₀ := transcendental_iff_injective.mpr fun p q hpq ↦ by
    apply C_injective
    apply hInject
    simpa only [originalEval_C] using hpq
  obtain ⟨hr₀, hr₇⟩ := infinity_cofactor_vanishing hz₀ hzt q r hr
  have heval :
      D (originalEval z₀ h₀ A) =
        (-(5 * (A.natDegree : L) * h₀) + aeval z₀ r) * originalEval z₀ h₀ A := by
    rw [hAeval, hdeg, hr]
    exact evaluated_invariant_at_infinity d D hz₀ hcoeff hz hh hF
  apply no_invariant_at_infinity d a ha hda A r hA (by rwa [hdeg]) hr₀ hr₇
  apply hInject
  rw [← eval_infinityDerivation_at_coordinates d D hz₀ hcoeff hz hh]
  simp only [map_mul, map_add, map_neg, map_ofNat, map_natCast, originalEval_C,
    show originalEval (K := K) z₀ h₀ h = h₀ by simp]
  exact heval

end

end ThomasFermi
