/-
  AI-generated proof by ChatGPT 6.2 Sol. No human mathematical or writing contributions.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace ThomasFermi

open Polynomial
open scoped Differential

noncomputable section

/-- The universal expansion before substituting `s = z / a`. -/
def normalizedBranch : ℚ[X] :=
  1 + C (28/9) * X + C (4/81) * X^2 + C (32/729) * X^3 +
    C (440/6561) * X^4 + C (9728/59049) * X^5 +
    C (112736/177147) * X^6 + C (6295552/1594323) * X^7

/-- Exact residual certificate for the seven coefficients after the constant term. -/
theorem normalizedBranch_certificate :
    X^8 ∣ 5 * normalizedBranch^2 - X * normalizedBranch * derivative normalizedBranch
      - 28 * X * normalizedBranch - 5 + 48 * X^2 := by
  refine ⟨C (-410918080/4782969) + C (90649600/387420489) * X
    - C (143212544/387420489) * X^3 - C (160614476800/94143178827) * X^4
    - C (709735350272/94143178827) * X^5 - C (79267949969408/2541865828329) * X^6, ?_⟩
  apply Polynomial.funext
  intro t
  simp only [normalizedBranch, derivative_add, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow, Nat.cast_ofNat, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X, eval_ofNat, eval_one, eval_zero]
  ring

@[simp] theorem normalizedBranch_zero : normalizedBranch.coeff 0 = 1 := by
  simp [normalizedBranch]

@[simp] theorem normalizedBranch_seven : normalizedBranch.coeff 7 = 6295552 / 1594323 := by
  norm_num [normalizedBranch, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]

variable {K : Type*} [Field K] [CharZero K]

/-- The branch jet with constant term `a` in the variable `z`. -/
def branch (a : K) : K[X] :=
  C a * (normalizedBranch.map (Rat.castHom K)).comp (C a⁻¹ * X)

theorem branch_explicit (a : K) : branch a =
    C a + C (a * (28/9) * a⁻¹) * X + C (a * (4/81) * a⁻¹ ^ 2) * X^2 +
    C (a * (32/729) * a⁻¹ ^ 3) * X^3 + C (a * (440/6561) * a⁻¹ ^ 4) * X^4 +
    C (a * (9728/59049) * a⁻¹ ^ 5) * X^5 +
    C (a * (112736/177147) * a⁻¹ ^ 6) * X^6 +
    C (a * (6295552/1594323) * a⁻¹ ^ 7) * X^7 := by
  let : Infinite K := Infinite.of_injective (Rat.castHom K) (Rat.castHom K).injective
  apply Polynomial.funext
  intro t
  simp only [branch, normalizedBranch, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_one, eval_comp, Rat.coe_castHom,
    eval_add, eval_C, eval_mul, eval_pow, eval_X, eval_one, Rat.cast_div, Rat.cast_ofNat]
  ring

@[simp] theorem branch_zero (a : K) : (branch a).coeff 0 = a := by
  rw [branch_explicit, coeff_zero_eq_eval_zero]
  simp

/-- Both signs of the leading square root have the same nonzero coefficient. -/
theorem branch_seven (a : K) (ha : a^2 = 48/5) :
    (branch a).coeff 7 = 192125 / 43046721 := by
  rw [branch_explicit]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num only [reduceCtorEq, ite_false, ite_true, zero_add]
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  calc
    a * (6295552 / 1594323 : K) * a⁻¹ ^ 7 = (6295552 / 1594323 : K) / (a^2)^3 := by
      field_simp
    _ = _ := by rw [ha]; norm_num

set_option maxHeartbeats 700000 in
/-- The branch residual is divisible by the eighth power of the infinity variable. -/
theorem branch_certificate (a : K) (ha : a^2 = 48/5) :
    X^8 ∣ 5 * branch a ^ 2 - X * branch a * derivative (branch a)
      - 28 * X * branch a - 48 + 48 * X^2 := by
  let g := normalizedBranch.map (Rat.castHom K)
  let z₀ : K[X] := C a⁻¹ * X
  have ha₀ : a ≠ 0 := by rintro rfl; norm_num at ha
  have hc : C a * C a⁻¹ = (1 : K[X]) := by rw [← map_mul, mul_inv_cancel₀ ha₀, map_one]
  have hz : X = C a * z₀ := by rw [show z₀ = C a⁻¹ * X from rfl, ← mul_assoc, hc, one_mul]
  have hg : X^8 ∣ 5*g^2 - X*g*derivative g - 28*X*g - 5 + 48*X^2 := by
    simpa only [g, derivative_map, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat] using
      Polynomial.map_dvd (Rat.castHom K) normalizedBranch_certificate
  have hcomp : z₀^8 ∣
      5 * g.comp z₀ ^ 2 - z₀ * g.comp z₀ * (derivative g).comp z₀
        - 28 * z₀ * g.comp z₀ - 5 + 48 * z₀^2 := by
    simpa only [map_pow, map_mul, map_add, map_sub, map_ofNat, coe_compRingHom_apply, X_comp]
      using _root_.map_dvd (compRingHom z₀) hg
  have hderiv : derivative (branch a) = (derivative g).comp z₀ := by
    change derivative (C a * g.comp z₀) = _
    rw [derivative_C_mul, derivative_comp]
    have hzderiv : derivative z₀ = C a⁻¹ := derivative_C_mul_X _
    rw [hzderiv]
    calc
      C a * (C a⁻¹ * (derivative g).comp z₀) =
          (C a * C a⁻¹) * (derivative g).comp z₀ := by rw [mul_assoc]
      _ = _ := by rw [hc, one_mul]
  have hscalar : (5 : K[X]) * C a ^ 2 = 48 := by
    rw [← map_pow, ← map_ofNat C 5, ← map_mul, ha]
    norm_num [map_ofNat]
  have hresidual : 5 * branch a ^ 2 - X * branch a * derivative (branch a)
      - 28 * X * branch a - 48 + 48 * X^2 =
      C a ^ 2 * (5 * g.comp z₀ ^ 2 - z₀ * g.comp z₀ * (derivative g).comp z₀
        - 28 * z₀ * g.comp z₀ - 5 + 48 * z₀^2) := by
    rw [hderiv, show branch a = C a * g.comp z₀ from rfl]
    conv_lhs => rw [hz]
    linear_combination hscalar
  rw [hresidual]
  apply dvd_mul_of_dvd_right _ _
  apply dvd_trans _ hcomp
  exact pow_dvd_pow_of_dvd ⟨C a⁻¹, show z₀ = X * C a⁻¹ from mul_comm _ _⟩ 8

end

end ThomasFermi
