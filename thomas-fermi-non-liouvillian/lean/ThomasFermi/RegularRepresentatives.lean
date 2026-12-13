/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import ThomasFermi.InfinityFraction

namespace ThomasFermi

open Finset Polynomial
open scoped Polynomial

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A reciprocal substitution followed by clearing the denominator. -/
private def scaledReverse (m : ℕ) (p : K[X]) : K[X] :=
  X ^ (m - 2 * p.natDegree) * expand K 2 p.reverse

private theorem eval_scaledReverse {z : L} (hz : z ≠ 0) (p : K[X]) {m : ℕ}
    (hm : 2 * p.natDegree ≤ m) :
    aeval z (scaledReverse m p) = z ^ m * aeval (z⁻¹ ^ 2) p := by
  let : Invertible (z⁻¹ ^ 2) := invertibleOfNonzero (pow_ne_zero _ (inv_ne_zero hz))
  have hrev := eval₂_reverse_mul_pow (algebraMap K L) (z⁻¹ ^ 2) p
  rw [invOf_eq_inv, ← inv_pow, inv_inv, ← aeval_def, ← aeval_def] at hrev
  have hi : z ^ (2 * p.natDegree) * (z⁻¹ ^ 2) ^ p.natDegree = 1 := by
    rw [pow_mul, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_pow]
  have heval : aeval (z ^ 2) p.reverse =
      z ^ (2 * p.natDegree) * aeval (z⁻¹ ^ 2) p := by
    apply mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hz)))
    rw [hrev]
    calc
      _ = (z ^ (2 * p.natDegree) * (z⁻¹ ^ 2) ^ p.natDegree) *
          aeval (z⁻¹ ^ 2) p := by rw [hi, one_mul]
      _ = _ := by
        rw [mul_assoc, mul_comm ((z⁻¹ ^ 2) ^ p.natDegree) (aeval (z⁻¹ ^ 2) p), ← mul_assoc]
  rw [scaledReverse, map_mul, map_pow, aeval_X, expand_aeval, heval,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

private def regularPolynomial (F : Original K) : AtInfinity K :=
  ∑ j ∈ range (F.natDegree + 1), monomial j (scaledReverse (5 * (F.natDegree - j)) (F.coeff j))

private theorem coeff_regularPolynomial (F : Original K) (j : ℕ) :
    (regularPolynomial F).coeff j =
      if j ≤ F.natDegree then scaledReverse (5 * (F.natDegree - j)) (F.coeff j) else 0 := by
  classical
  rw [regularPolynomial, finsetSum_coeff]
  by_cases hj : j ≤ F.natDegree
  · rw [ite_eq_left hj, sum_eq_single j]
    · rw [coeff_monomial_same]
    · intro i _ hi
      exact coeff_monomial_of_ne _ hi.symm
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · rw [ite_eq_right hj]
    apply sum_eq_zero
    intro i hi
    apply coeff_monomial_of_ne
    intro hij
    exact hj (by simpa only [hij, mem_range, Nat.lt_succ_iff] using hi)

private theorem monic_regularPolynomial {F : Original K} (hF : F.Monic) :
    (regularPolynomial F).Monic ∧ (regularPolynomial F).natDegree = F.natDegree := by
  have hb : (regularPolynomial F).natDegree ≤ F.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr
      (fun j hj ↦ by simp [coeff_regularPolynomial, Nat.not_le_of_gt hj])
  have htop : (regularPolynomial F).coeff F.natDegree = 1 := by
    rw [coeff_regularPolynomial, ite_eq_left le_rfl, coeff_natDegree, hF.leadingCoeff]
    have hr : (1 : K[X]).reverse = 1 := by simpa only [C_1] using (reverse_C (1 : K))
    simp only [scaledReverse, Nat.sub_self, Nat.mul_zero, Nat.zero_sub, pow_zero,
      one_mul, hr, map_one]
  have he := le_antisymm hb (le_natDegree_of_ne_zero
    (show (regularPolynomial F).coeff F.natDegree ≠ 0 by rw [htop]; exact one_ne_zero))
  refine ⟨?_, he⟩
  unfold Monic
  rw [← coeff_natDegree, he, htop]

private theorem originalEval_monomial (z h : L) (j : ℕ) (p : K[X]) :
    originalEval z h (monomial j p) = aeval z p * h ^ j :=
  eval₂_monomial (aeval z).toRingHom h

/-- Explicit polynomial representatives of the rescaled invariant and cofactor
once the weighted degree bound and original cofactor degree bound are known. -/
theorem regular_representatives_of_degree_bounds {F : Original K} (hF : F.Monic)
    (hweighted : ∀ j ≤ F.natDegree, 2 * (F.coeff j).natDegree ≤ 5 * (F.natDegree - j))
    {q : K[X]} (hq : q.natDegree ≤ 1) {z h : L} (hz : z ≠ 0) :
    ∃ (A : AtInfinity K) (r : K[X]), A.Monic ∧ A.natDegree = F.natDegree ∧
      originalEval z h A =
        z ^ (5 * F.natDegree) * originalEval (z⁻¹ ^ 2) (z⁻¹ ^ 5 * h) F ∧
      aeval z r = 2 * z ^ 3 * aeval (z⁻¹ ^ 2) q := by
  obtain ⟨hm, hdeg⟩ := monic_regularPolynomial hF
  refine ⟨regularPolynomial F, C (2 : K) * scaledReverse 3 q, hm, hdeg, ?_, ?_⟩
  · have heval : originalEval (z⁻¹ ^ 2) (z⁻¹ ^ 5 * h) F =
        ∑ j ∈ range (F.natDegree + 1),
          originalEval (z⁻¹ ^ 2) (z⁻¹ ^ 5 * h) (monomial j (F.coeff j)) := by
      nth_rw 1 [as_sum_range F]
      rw [map_sum]
    rw [regularPolynomial, map_sum, heval, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ F.natDegree := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    rw [originalEval_monomial, originalEval_monomial, eval_scaledReverse hz _ (hweighted j hj')]
    have hzpow : z ^ (5 * F.natDegree) * (z⁻¹ ^ 5) ^ j = z ^ (5 * (F.natDegree - j)) := by
      rw [← pow_mul, show 5 * F.natDegree = 5 * (F.natDegree - j) + 5 * j by omega,
        pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    rw [mul_pow, ← hzpow]
    ring
  · rw [map_mul, aeval_C, map_ofNat, eval_scaledReverse hz q (by omega)]
    ring

attribute [local instance] fractionInfinityAlgebra

local instance [CharZero K] : Algebra ℤ (InfinityFraction K) := Ring.toIntAlgebra _

/-- The two degree bounds suffice to rule out a monic invariant in the
original coordinates. The polynomial representatives and coordinate field
are constructed within the proof. -/
theorem no_original_invariant_of_degree_bounds [CharZero K] (d : Derivation ℤ K K)
    (a : K) (ha : a ^ 2 = 48 / 5) (hda : d a = 0)
    {F : Original K} {q : K[X]} (hm : F.Monic) (hF : F.natDegree ≠ 0)
    (hInvariant : originalDerivation d F = C q * F)
    (hweighted : ∀ j ≤ F.natDegree, 2 * (F.coeff j).natDegree ≤ 5 * (F.natDegree - j))
    (hq : q.natDegree ≤ 1) : False := by
  have : CharZero (InfinityFraction K) :=
    charZero_of_injective_algebraMap (algebraMap K (InfinityFraction K)).injective
  obtain ⟨D, _, hZ, hcoeff, hz, hh, hInject⟩ := infinity_fraction_model d
  obtain ⟨A, r, hA, hAd, hEval, hr⟩ :=
    regular_representatives_of_degree_bounds hm hweighted hq (h := fractionH K) hZ
  exact no_regular_invariant_at_infinity d D a ha hda hZ hcoeff hz hh hInject
    hInvariant hF hA hAd hEval hr

end

end ThomasFermi
