/-
  Generated entirely by ChatGPT 6.2 Sol. No human mathematical or writing contributions.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace ThomasFermi

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The leading quadratic at the divisor at infinity. -/
def leadingQuadratic : K[X] := X ^ 2 - C (48 / 5 : K)

omit [CharZero K] in
private theorem leadingQuadratic_monic : (leadingQuadratic : K[X]).Monic :=
  monic_X_pow_sub_C _ (by decide)

omit [CharZero K] in
private theorem leadingQuadratic_natDegree : (leadingQuadratic : K[X]).natDegree = 2 := by
  simp [leadingQuadratic]

omit [CharZero K] in
private theorem leadingQuadratic_derivative : derivative (leadingQuadratic : K[X]) = C 2 * X := by
  simp [leadingQuadratic, derivative_pow]

private theorem leadingQuadratic_dvd_of_dvd_X_mul {p : K[X]}
    (h : leadingQuadratic ∣ X * p) : leadingQuadratic ∣ p := by
  have h₁ : leadingQuadratic ∣ X * (X * p) := dvd_mul_of_dvd_right h X
  have h₂ : leadingQuadratic ∣ leadingQuadratic * p := dvd_mul_right _ _
  have h₃ : X * (X * p) - leadingQuadratic * p = C (48 / 5 : K) * p := by
    unfold leadingQuadratic
    ring
  have h₄ : leadingQuadratic ∣ C (48 / 5 : K) * p := h₃ ▸ dvd_sub h₁ h₂
  obtain ⟨q, hq⟩ := h₄
  refine ⟨C ((48 / 5 : K)⁻¹) * q, ?_⟩
  have hqK : (48 / 5 : K) ≠ 0 := by norm_num
  calc
    p = C ((48 / 5 : K)⁻¹) * (C (48 / 5 : K) * p) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hqK, map_one, one_mul]
    _ = _ := by rw [hq]; ring

/-- The leading equation determines the polynomial and forces even degree. -/
theorem leadingPolynomial_eq {n : ℕ} {p : K[X]} (hm : p.Monic) (hd : p.natDegree = n)
    (h : leadingQuadratic * derivative p = C (n : K) * X * p) :
    ∃ m : ℕ, n = 2 * m ∧ p = leadingQuadratic ^ m := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨0, by simpa using hn, by simpa using hm.natDegree_eq_zero.mp (hd.trans hn)⟩
    have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
    have hdvd : (leadingQuadratic : K[X]) ∣ p := by
      apply leadingQuadratic_dvd_of_dvd_X_mul
      refine ⟨C ((n : K)⁻¹) * derivative p, ?_⟩
      calc
        X * p = C ((n : K)⁻¹) * (C (n : K) * X * p) := by
          rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hnK, map_one, one_mul]
        _ = _ := by rw [← h]; ring
    obtain ⟨q, hq⟩ := hdvd
    have hqm : q.Monic := leadingQuadratic_monic.of_mul_monic_left (hq ▸ hm)
    have hn_eq : n = 2 + q.natDegree := by
      rw [← hd, hq, leadingQuadratic_monic.natDegree_mul hqm, leadingQuadratic_natDegree]
    have hq_eq : leadingQuadratic * derivative q = C (q.natDegree : K) * X * q := by
      rw [hq, derivative_mul, leadingQuadratic_derivative] at h
      have hcast : C (n : K) = C (q.natDegree : K) + C 2 := by
        rw [hn_eq, Nat.cast_add, Nat.cast_ofNat, map_add, add_comm]
      rw [hcast] at h
      simp only [map_ofNat] at h
      apply mul_left_cancel₀ leadingQuadratic_monic.ne_zero
      linear_combination h
    obtain ⟨m, hnm, hpow⟩ := ih q.natDegree (by omega) hqm rfl hq_eq
    refine ⟨m + 1, by omega, ?_⟩
    rw [hq, hpow, pow_succ']

/-- There is no resonance at orders 1 through 9 for a polynomial of smaller degree. -/
theorem lowerCoefficient_eq_zero {m k : ℕ} {p : K[X]} {c : K}
    (hk : k < 10) (hp : p.natDegree < 2 * m)
    (h : -(C (5 : K)) * leadingQuadratic * derivative p +
        C ((10 : K) * (m : K) - (k : K)) * X * p = C c * leadingQuadratic ^ m) :
    p = 0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    by_contra hp₀
    have hscalar : (10 : K) * (↑(m + 1) : K) - (k : K) ≠ 0 := by
      intro he
      have hnat : 10 * (m + 1) = k := by
        exact_mod_cast (sub_eq_zero.mp he)
      omega
    have hdvd : (leadingQuadratic : K[X]) ∣ p := by
      apply leadingQuadratic_dvd_of_dvd_X_mul
      have hmul : leadingQuadratic ∣ C ((10 : K) * (↑(m + 1) : K) - (k : K)) * X * p := by
        have h₁ : leadingQuadratic ∣ C c * leadingQuadratic ^ (m + 1) := by
          rw [pow_succ']
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        have h₂ : leadingQuadratic ∣ -(C (5 : K)) * leadingQuadratic * derivative p := by
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        exact (eq_sub_of_add_eq' h) ▸ dvd_sub h₁ h₂
      let a : K := (10 : K) * (↑(m + 1) : K) - (k : K)
      obtain ⟨r, hr⟩ := hmul
      refine ⟨C a⁻¹ * r, ?_⟩
      calc
        X * p = C a⁻¹ * (C a * X * p) := by
          rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hscalar, map_one, one_mul]
        _ = _ := by rw [hr]; ring
    obtain ⟨q, hq⟩ := hdvd
    have hq₀ : q ≠ 0 := fun e => hp₀ (by simp [hq, e])
    have hq_deg : q.natDegree < 2 * m := by
      rw [hq, natDegree_mul leadingQuadratic_monic.ne_zero hq₀,
        leadingQuadratic_natDegree] at hp
      omega
    have hq_eq : -(C (5 : K)) * leadingQuadratic * derivative q +
        C ((10 : K) * (m : K) - (k : K)) * X * q = C c * leadingQuadratic ^ m := by
      rw [hq, derivative_mul, leadingQuadratic_derivative, pow_succ', Nat.cast_add,
        Nat.cast_one] at h
      simp only [mul_add, map_add, map_sub] at h ⊢
      simp only [map_ofNat] at h ⊢
      norm_num only [mul_one, map_ofNat, C_eq_natCast] at h ⊢
      apply mul_left_cancel₀ leadingQuadratic_monic.ne_zero
      linear_combination h
    exact hq₀ (ih hq_deg hq_eq)

end

end ThomasFermi
