/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import ThomasFermi.InfinityCoordinates
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace ThomasFermi

open Polynomial
open scoped nonZeroDivisors

noncomputable section

/-- A derivation on a domain extends to its fraction field. The localization
lifts the ring map that places the derivation in the square-zero coordinate. -/
private theorem exists_fractionDerivation {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (d : Derivation ℤ R R) :
    ∃ D : F →+ F, (∀ x y, D (x * y) = x * D y + y * D x) ∧
      ∀ x : R, D (algebraMap R F x) = algebraMap R F (d x) := by
  let ι := algebraMap R F
  let ε : R →+* TrivSqZeroExt F F := {
    toFun := fun x ↦ ⟨ι x, ι (d x)⟩
    map_one' := by
      ext <;> simp [Derivation.map_one_eq_zero]
    map_zero' := by
      ext <;> simp
    map_add' := by
      intro x y
      apply TrivSqZeroExt.ext
      · exact map_add ι x y
      · change ι (d (x + y)) = ι (d x) + ι (d y)
        rw [map_add, map_add]
    map_mul' := by
      intro x y
      apply TrivSqZeroExt.ext
      · exact map_mul ι x y
      · change ι (d (x * y)) = ι x * ι (d y) + ι (d x) * ι y
        simp [Derivation.leibniz, smul_eq_mul, mul_comm]
  }
  have hu (x : R⁰) : IsUnit (ε x) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    show ι (x : R) ≠ 0
    intro hx
    apply mem_nonZeroDivisors_iff_ne_zero.mp x.property
    apply IsFractionRing.injective R F
    simpa only [map_zero] using hx
  let φ : F →+* TrivSqZeroExt F F := IsLocalization.lift hu
  have hφ (x : R) : φ (ι x) = ε x := IsLocalization.lift_eq hu x
  let π := (TrivSqZeroExt.fstHom F F F).toRingHom
  have hπ : π.comp φ = RingHom.id F := by
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro x
    change (φ (ι x)).fst = ι x
    rw [hφ]
    rfl
  have hfst (x : F) : (φ x).fst = x := RingHom.congr_fun hπ x
  let s : F →+ F := {
    toFun := fun x ↦ (φ x).snd
    map_zero' := by simp
    map_add' := by simp
  }
  refine ⟨s, fun x y ↦ ?_, fun x ↦ congrArg TrivSqZeroExt.snd (hφ x)⟩
  change (φ (x * y)).snd = x * (φ y).snd + y * (φ x).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
  change x * (φ y).snd + (φ x).snd * y = x * (φ y).snd + y * (φ x).snd
  rw [mul_comm (φ x).snd y]

variable {K : Type*} [Field K] [CharZero K]

/-- The rational function field in the two coordinates at infinity. -/
abbrev InfinityFraction (K : Type*) [Field K] := FractionRing (AtInfinity K)

/-- Scalars enter the coordinate field by the polynomial coefficient map. -/
@[instance_reducible] def fractionInfinityAlgebra : Algebra K (InfinityFraction K) :=
  ((algebraMap (AtInfinity K) (InfinityFraction K)).comp (algebraMap K (AtInfinity K))).toAlgebra

attribute [local instance] fractionInfinityAlgebra

local instance : Algebra ℤ (InfinityFraction K) := Ring.toIntAlgebra _

/-- Embed a polynomial in the two coordinates in its fraction field. -/
abbrev embedInfinity (K : Type*) [Field K] : AtInfinity K →+* InfinityFraction K :=
  algebraMap (AtInfinity K) (InfinityFraction K)

/-- The first Laurent coordinate is sent to the fraction field by the
ordinary polynomial inclusion. -/
abbrev fractionZ (K : Type*) [Field K] : InfinityFraction K := embedInfinity K z

/-- The second coordinate in the same fraction field. -/
abbrev fractionH (K : Type*) [Field K] : InfinityFraction K := embedInfinity K h

omit [CharZero K] in
private theorem eval_fraction_coordinates :
    originalEval (K := K) (fractionZ K) (fractionH K) = embedInfinity K := by
  have hp : (aeval (fractionZ K) : K[X] →ₐ[K] InfinityFraction K).toRingHom =
      (embedInfinity K).comp C := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, RingHom.comp_apply]
      rfl
    · exact aeval_X _
  apply Polynomial.ringHom_ext
  · intro p
    rw [originalEval_C]
    exact RingHom.congr_fun hp p
  · exact originalEval_X _ _

set_option backward.isDefEq.respectTransparency false in
/-- The fraction field of the two-variable polynomial ring supplies a concrete
injective coordinate model and an extension of the derivation. -/
theorem infinity_fraction_model (d : Derivation ℤ K K) :
    ∃ D : Derivation ℤ (InfinityFraction K) (InfinityFraction K),
      (∀ A : AtInfinity K, D (embedInfinity K A) = embedInfinity K (infinityDerivation d A)) ∧
      fractionZ K ≠ 0 ∧
      (∀ c : K, D (algebraMap K (InfinityFraction K) c) =
        4 * fractionZ K * algebraMap K (InfinityFraction K) (d c)) ∧
      D (fractionZ K) = -(fractionZ K * fractionH K) ∧
      D (fractionH K) =
        48 - 5 * fractionH K ^ 2 + 28 * fractionZ K * fractionH K - 48 * fractionZ K ^ 2 ∧
      Function.Injective (originalEval (K := K) (fractionZ K) (fractionH K)) := by
  let i := embedInfinity K
  have hi : Function.Injective i := IsFractionRing.injective (AtInfinity K) (InfinityFraction K)
  obtain ⟨s, hLeibniz, hs⟩ :=
    exists_fractionDerivation (F := InfinityFraction K) (infinityDerivation d)
  let D : Derivation ℤ (InfinityFraction K) (InfinityFraction K) :=
    Derivation.mk' s.toIntLinearMap hLeibniz
  have hD (A : AtInfinity K) : D (i A) = i (infinityDerivation d A) := hs A
  refine ⟨D, hD, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    exact C_ne_zero.mpr X_ne_zero (hi (by simpa only [map_zero] using hz))
  · intro c
    change D (i (C (C c))) = 4 * i z * i (C (C (d c)))
    rw [hD, infinityDerivation_C, derivative_C, map_zero, mul_zero, zero_add,
      coefficientDerivation_C, map_mul, map_mul, map_ofNat]
  · change D (i z) = -(i z * i h)
    rw [hD, infinityDerivation_z, map_neg, map_mul]
  · change D (i h) = 48 - 5 * i h ^ 2 + 28 * i z * i h - 48 * i z ^ 2
    rw [hD, infinityDerivation_h]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  · rw [eval_fraction_coordinates]
    exact hi

end

end ThomasFermi
