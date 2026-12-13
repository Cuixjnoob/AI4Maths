/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import ThomasFermi.LeadingPolynomial

namespace ThomasFermi

open Polynomial IntermediateField
open scoped Differential

variable {K : Type*} [Field K] [CharZero K]

/-- The derivative of an algebraic element lies in the simple extension it generates. -/
theorem deriv_mem_adjoin {L : Type*} [Field L] [CharZero L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L] {u : L}
    (hu : IsAlgebraic K u) : u′ ∈ K⟮u⟯ := by
  let : FiniteDimensional K K⟮u⟯ := IntermediateField.adjoin.finiteDimensional hu.isIntegral
  let u₀ : K⟮u⟯ := ⟨u, mem_adjoin_simple_self K u⟩
  have heq := deriv_algebraMap (A := K⟮u⟯) (B := L) u₀
  change u′ = (↑(u₀′) : L) at heq
  rw [heq]
  exact (u₀′).property

/-- If the first coordinate is algebraic then the second coordinate is also algebraic. -/
theorem algebraic_v_of_algebraic_u {L : Type*} [Field L] [CharZero L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L] {u v : L}
    (hu : IsAlgebraic K u) (hv : 2*u*u′ = v) : IsAlgebraic K v := by
  let : FiniteDimensional K K⟮u⟯ := IntermediateField.adjoin.finiteDimensional hu.isIntegral
  have hmem : v ∈ K⟮u⟯ := by
    rw [← hv]
    have htwo : (2 : L) ∈ K⟮u⟯ := by
      rw [← one_add_one_eq_two]
      exact add_mem (one_mem _) (one_mem _)
    exact mul_mem (mul_mem htwo (mem_adjoin_simple_self K u)) (deriv_mem_adjoin hu)
  let v₀ : K⟮u⟯ := ⟨v, hmem⟩
  exact (IsAlgebraic.of_finite K v₀).algebraMap (A := L)

/-- The leading-coefficient equation for an invariant polynomial forces a constant
leading coefficient and eliminates the linear term in the cofactor. -/
theorem derivative_eq_mul_forces_constant {p q : K[X]} (hp : p ≠ 0)
    (heq : derivative p = q * p) : p.natDegree = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · exact ⟨derivative_eq_zero.mp (by simp [heq, hq]), hq⟩
  by_cases hd : p.natDegree = 0
  · have hz : derivative p = 0 := derivative_eq_zero.mpr hd
    exact False.elim ((mul_ne_zero hq hp) (heq.symm.trans hz))
  have hlt := natDegree_derivative_lt hd
  rw [heq, natDegree_mul hq hp] at hlt
  omega

/-- The top coefficient comparison rules out negative powers in the normalized Laurent
polynomial once its scalar cofactor is regular at zero. -/
theorem no_negative_order {P : K[X]} {n : ℕ} {j : ℤ} (hP : P ≠ 0)
    (hd : P.natDegree ≤ n) (hj : j ≤ 0)
    (heq : -5 * leadingQuadratic * derivative P + C (5 * (n : K) - (j : K)) * X * P = 0) :
    j = 0 ∧ P.natDegree = n := by
  let N := P.natDegree
  have hderiv : ((X^2 : K[X]) * derivative P).coeff (N+1) = (N : K) * P.leadingCoeff := by
    by_cases hN : N = 0
    · have hz : derivative P = 0 := derivative_eq_zero.mpr hN
      simp [hN, hz]
    rw [show N+1 = (N-1)+2 by omega, coeff_X_pow_mul, coeff_derivative]
    have hs : N-1+1 = N := by omega
    rw [hs, ← leadingCoeff, mul_comm]
    have hcast : ((N-1 : ℕ) : K) + 1 = (N : K) := by exact_mod_cast hs
    rw [hcast]
  have hconst : (C (48/5 : K) * derivative P).coeff (N+1) = 0 := by
    rw [coeff_C_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul, mul_zero]
    change N < N+1+1
    omega
  have hl := congrArg (fun p : K[X] => p.coeff (N+1)) heq
  have hfive : (-5 : K[X]) = C (-5 : K) := by rw [map_neg, map_ofNat]
  rw [hfive] at hl
  have hleading : (leadingQuadratic * derivative P).coeff (N+1) = (N : K) * P.leadingCoeff := by
    simp only [leadingQuadratic, sub_mul, coeff_sub, hderiv, hconst, sub_zero]
  have hx : (X * P).coeff (N+1) = P.leadingCoeff := coeff_X_mul P N
  simp only [coeff_add, coeff_zero, mul_assoc, coeff_C_mul, hleading, hx] at hl
  change -5 * ((N : K) * P.leadingCoeff) + (5 * (n : K) - (j : K)) * P.leadingCoeff = 0 at hl
  have hscalar : (-5 * (N : K) + (5 * (n : K) - (j : K))) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (leadingCoeff_ne_zero.mpr hP)
    linear_combination hl
  have hcast : (j : K) = 5 * ((n : K) - (N : K)) := by linear_combination -hscalar
  have hjN : j = 5 * ((n : ℤ) - (N : ℤ)) := by exact_mod_cast hcast
  change N ≤ n at hd
  omega

end ThomasFermi
