/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import ThomasFermi.Certificate
import ThomasFermi.Infinity

namespace ThomasFermi

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem branch_constant (d : Derivation ℤ K K) {a : K} (ha : d a = 0) :
    coefficientDerivation d (branch a) = 0 := by
  rw [branch_explicit]
  have dnum (n : ℕ) [n.AtLeastTwo] : d (OfNat.ofNat n : K) = 0 := d.map_natCast n
  simp only [map_add, coefficientDerivation_C, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_inv, Derivation.leibniz_div, dnum, ha, coefficientDerivation_X,
    smul_zero, zero_smul, add_zero, sub_zero, map_zero]

/-- The part of a linear factor's cofactor which is independent of `h`. -/
def branchCofactor (a : K) : K[X] := -5 * branch a + 28 * X + X * derivative (branch a)

private theorem branch_factor (d : Derivation ℤ K K) {a : K} (ha : a^2 = 48/5)
    (hda : d a = 0) :
    z^8 ∣ infinityDerivation d (h - C (branch a)) -
      (-5*h + C (branchCofactor a)) * (h - C (branch a)) := by
  have hres := branch_certificate a ha
  have hcS := _root_.map_dvd (C : K[X] →+* AtInfinity K) hres
  simp only [map_pow, map_add, map_sub, map_mul, map_ofNat] at hcS
  apply dvd_neg.mp
  convert hcS using 1
  rw [map_sub, infinityDerivation_h, infinityDerivation_C]
  simp only [branch_constant d hda, map_zero, mul_zero, add_zero, branchCofactor, map_add, map_mul,
    map_ofNat, map_neg]
  ring

private theorem invariant_mul {R : Type*} [CommRing R] (d : Derivation ℤ R R)
    {x p q c e : R} (hp : x ∣ d p - c*p) (hq : x ∣ d q - e*q) :
    x ∣ d (p*q) - (c+e)*(p*q) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  refine ⟨P*q + p*Q, ?_⟩
  rw [d.leibniz]
  simp only [smul_eq_mul]
  linear_combination q*hP + p*hQ

private theorem invariant_pow {R : Type*} [CommRing R] (d : Derivation ℤ R R)
    {x p c : R} (hp : x ∣ d p - c*p) (m : ℕ) : x ∣ d (p^m) - (m : R)*c*(p^m) := by
  induction m with
  | zero => simp
  | succ m hm =>
    convert invariant_mul d hp hm using 1
    rw [pow_succ', Nat.cast_succ]
    ring

private theorem branchCofactor_seven (a : K) (ha : a^2 = 48/5) :
    (branchCofactor a).coeff 7 = 2 * (192125 / 43046721) := by
  rw [branchCofactor, coeff_add, coeff_add, show (-5 : K[X]) = C (-5) by rw [map_neg, map_ofNat],
    show (28 : K[X]) = C 28 by rw [map_ofNat], coeff_C_mul, coeff_C_mul, coeff_X_mul,
    coeff_derivative, branch_seven a ha]
  norm_num [coeff_X]

/-- The polynomial identity at infinity cannot hold for a positive-degree monic polynomial
with vanishing scalar cofactor coefficients at orders zero and seven. -/
theorem no_invariant_at_infinity (d : Derivation ℤ K K) (a : K) (ha : a^2 = 48/5)
    (hda : d a = 0) (A : AtInfinity K) (r : K[X]) (hA : A.Monic)
    (hdeg : A.natDegree ≠ 0) (hr₀ : r.coeff 0 = 0) (hr₇ : r.coeff 7 = 0)
    (heq : infinityDerivation d A = (-(5 * (↑A.natDegree : AtInfinity K) * h) + C r) * A) :
    False := by
  let n := A.natDegree
  have hA₀ : (specialize A).Monic := hA.map _
  have hA₀deg : (specialize A).natDegree = n := hA.natDegree_map _
  have hleading := congrArg specialize heq
  simp only [specialize_infinityDerivation, map_neg, map_add, map_mul, map_ofNat,
    map_natCast, specialize_h, specialize_C, hr₀, map_zero, add_zero] at hleading
  have hlead : leadingQuadratic * derivative (specialize A) = C (n : K) * X * specialize A := by
    apply mul_left_cancel₀ (show (-5 : K[X]) ≠ 0 by norm_num)
    simp only [map_natCast]
    linear_combination hleading
  obtain ⟨m, hn, _⟩ := leadingPolynomial_eq hA₀ hA₀deg hlead
  have hm : 0 < m := by
    by_contra! hfalse
    have hzero : m = 0 := by omega
    exact hdeg (by simp [← show n = A.natDegree from rfl, hn, hzero])
  let W : AtInfinity K := ((h - C (branch a)) * (h - C (branch (-a))))^m
  let s : K[X] := (m : K[X]) * (branchCofactor a + branchCofactor (-a))
  have hW : W.Monic := ((monic_X_sub_C _).mul (monic_X_sub_C _)).pow m
  have hWdeg : W.natDegree = 2*m := by
    dsimp only [W, h]
    rw [natDegree_pow, natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hW0 : specialize W = leadingQuadratic^m := by
    simp only [W, map_pow, map_mul, map_sub, specialize_h, specialize_C, branch_zero]
    congr 1
    unfold leadingQuadratic
    rw [← ha, map_pow, map_neg]
    ring
  have ha' : (-a)^2 = 48/5 := by rw [neg_sq, ha]
  have hW_eq : z^8 ∣ infinityDerivation d W -
      (-(5 * (↑(2*m) : AtInfinity K) * h) + C s) * W := by
    have hf := invariant_mul (infinityDerivation d) (branch_factor d ha hda)
      (branch_factor d ha' (by rw [map_neg, hda, neg_zero]))
    have hpow := invariant_pow (infinityDerivation d) hf m
    have hcofactor : (-(5 * (↑(2*m) : AtInfinity K) * h) + C s) =
        (m : AtInfinity K) * ((-5*h + C (branchCofactor a)) + (-5*h + C (branchCofactor (-a)))) := by
      simp only [s, map_add, map_mul, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hcofactor]
    exact hpow
  have hnd : A.natDegree = 2*m := hn
  have hA_eq := heq
  rw [hnd] at hA_eq
  have hdiv := (agree_through_seven d hm hA hW hnd hWdeg hW0 hr₀ hA_eq hW_eq).2
  have hvan := (X_pow_dvd_iff.mp hdiv) 7 (by decide)
  dsimp only [s] at hvan
  rw [coeff_sub, hr₇, zero_sub, neg_eq_zero, ← map_natCast C, coeff_C_mul, coeff_add,
    branchCofactor_seven a ha, branchCofactor_seven (-a) ha'] at hvan
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  exact (mul_ne_zero hmK (by norm_num)) hvan

end

end ThomasFermi
