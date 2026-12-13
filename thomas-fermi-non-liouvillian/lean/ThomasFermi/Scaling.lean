/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace ThomasFermi

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The logarithmic derivative `x d/dx`. -/
def eulerDerivation (d : Derivation ℤ K K) (x : K) : Derivation ℤ K K := x • d

@[simp] theorem eulerDerivation_apply (d : Derivation ℤ K K) (x a : K) :
    eulerDerivation d x a = x * d a := rfl

/-- The second-order identity for the scaling `w = x³ y / 144`. -/
theorem scale_identity (d : Derivation ℤ K K) {x : K} (hx : d x = 1) (y : K) :
    let δ := eulerDerivation d x
    let w := x^3*y/144
    δ (δ w) - 7 * δ w + 12 * w = x^5 * d (d y) / 144 := by
  dsimp only
  let δ := eulerDerivation d x
  have hδx : δ x = x := by simp [δ, hx]
  have hδ144 : δ (144 : K) = 0 := δ.map_natCast 144
  have hδy : δ y = x * d y := rfl
  have hδdy : δ (d y) = x * d (d y) := rfl
  have hδx3 : δ (x^3) = 3*x^3 := by
    rw [δ.leibniz_pow, hδx]
    norm_num [nsmul_eq_mul, smul_eq_mul]
    ring
  change δ (δ (x^3*y/144)) - 7*δ (x^3*y/144) + 12*(x^3*y/144) = _
  have hδw : δ (x^3*y/144) = (144 : K)⁻¹ * (x^3 * δ y + 3*x^3*y) := by
    rw [δ.leibniz_div_const _ _ hδ144, δ.leibniz, hδx3]
    simp only [smul_eq_mul]
    ring
  have hδinv : δ (144 : K)⁻¹ = 0 := by rw [δ.leibniz_inv, hδ144, smul_zero]
  calc
    _ = δ ((144 : K)⁻¹ * (x^3 * δ y + 3*x^3*y)) -
          7*((144 : K)⁻¹ * (x^3 * δ y + 3*x^3*y)) + 12*(x^3*y/144) := by
      rw [hδw]
    _ = _ := by
      simp only [δ.leibniz, map_add, hδx3, hδx, hδinv, hδdy, hδy,
        show δ (3 : K) = 0 from δ.map_natCast 3, smul_eq_mul, mul_zero, add_zero]
      ring

/-- The Thomas--Fermi polynomial system, using the algebraic relations for the chosen
positive square root and the corresponding right-hand side. -/
theorem scaled_system (d : Derivation ℤ K K) {x y u : K} (hx : d x = 1)
    (hsqrt : u^2 = x^3*y/144) (hode : x^5*d (d y) = 1728*u^3) :
    let δ := eulerDerivation d x
    let v := δ (x^3*y/144)
    2*u*δ u = v ∧ δ v = 7*v + 12*u^2*(u - 1) := by
  let δ := eulerDerivation d x
  change 2*u*δ u = δ (x^3*y/144) ∧ _
  constructor
  · rw [← hsqrt, δ.leibniz_pow]
    norm_num [nsmul_eq_mul, smul_eq_mul]
    ring
  · have hs := scale_identity d hx y
    dsimp only at hs ⊢
    rw [hode] at hs
    change δ (δ (x^3*y/144)) - 7*δ (x^3*y/144) + 12*(x^3*y/144) = _ at hs
    change δ (δ (x^3*y/144)) = 7*δ (x^3*y/144) + 12*u^2*(u - 1)
    rw [← hsqrt] at hs ⊢
    linear_combination hs

/-- The coordinate identities for the substitution `T = z⁻²`, `Y = z⁻⁵ h`,
where the original derivation is multiplied by `2 z³`. -/
theorem infinity_coordinate_change (D : Derivation ℤ K K) {z h : K} (hz₀ : z ≠ 0)
    (hz : D z = -(z*h)) (hh : D h = 48 - 5*h^2 + 28*z*h - 48*z^2) :
    let T := z⁻¹ ^ 2
    let Y := z⁻¹ ^ 5 * h
    D T = 2*z^3*Y ∧ D Y = 2*z^3*(14*T*Y + 24*T^3*(T - 1)) := by
  dsimp only
  constructor
  · rw [D.leibniz_pow, D.leibniz_inv, hz]
    norm_num [nsmul_eq_mul, smul_eq_mul]
    field_simp
    <;> ring
  · rw [D.leibniz, D.leibniz_pow, D.leibniz_inv, hz, hh]
    norm_num [nsmul_eq_mul, smul_eq_mul]
    field_simp
    <;> ring

end

end ThomasFermi
