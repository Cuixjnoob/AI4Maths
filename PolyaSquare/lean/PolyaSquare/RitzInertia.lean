module

public import PolyaSquare.Ritz
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

open Finset
open scoped BigOperators

public noncomputable section

namespace PolyaSquare

private theorem matrix_quadratic_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : M.toQuadraticForm' x = quadratic M x := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', quadratic.eq_def]
  rfl

private def shear {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℝ) :
    (ℝ × V) ≃ₗ[ℝ] (ℝ × V) where
  toFun x := (x.1 + f x.2, x.2)
  invFun x := (x.1 - f x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · simp [mul_add, smul_eq_mul]
    · rfl

private def headCorrection {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (∑ i, M 0 i.succ * v i) / M 0 0
  map_add' v w := by simp [mul_add, sum_add_distrib, add_div]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ c]
    rw [← mul_sum, mul_div_assoc, RingHom.id_apply]

private def eliminationEquiv {n m : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm ≪≫ₗ
    shear (headCorrection M) ≪≫ₗ (LinearEquiv.refl ℝ ℝ).prodCongr e ≪≫ₗ
    Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) ↦ ℝ)

private theorem eliminationEquiv_apply {n m : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (x : ℝ) (v : Fin n → ℝ) :
    eliminationEquiv M e (Fin.cons x v) =
      Fin.cons (x + (∑ i, M 0 i.succ * v i) / M 0 0) (e v) := rfl

private theorem schurComplement_cast {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    schurComplement (M.map (fun x : ℚ ↦ (x : ℝ))) =
      (schurComplement M).map (fun x : ℚ ↦ (x : ℝ)) := by
  ext i j
  simp [schurComplement.eq_1, Matrix.map_apply]

private theorem schurComplement_isSymm {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hM : M.IsSymm) :
    (schurComplement M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schurComplement.eq_1]
  rw [hM.apply i.succ j.succ, hM.apply 0 j.succ, hM.apply i.succ 0,
    mul_comm (M 0 j.succ) (M i.succ 0)]

/-- A successful rational elimination certificate is an explicit diagonalization
of the corresponding real quadratic form by a linear change of coordinates. -/
theorem quadratic_diagonalize_of_pivots {n : ℕ} {ps : List ℚ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : M.IsSymm) (hc : pivots n M = some ps) :
    ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin ps.length → ℝ), ∀ x,
      quadratic (M.map (fun y : ℚ ↦ (y : ℝ))) x = ∑ i, (ps.get i : ℝ) * (e x i) ^ 2 := by
  induction n generalizing ps with
  | zero =>
      rw [pivots.eq_1, Option.some.injEq] at hc
      subst ps
      exact ⟨LinearEquiv.refl ℝ _, fun x ↦ by simp [quadratic.eq_def]⟩
  | succ n ih =>
      by_cases hp : M 0 0 = 0
      · simp [pivots.eq_2, hp] at hc
      · rw [pivots.eq_2, ite_eq_right hp] at hc
        have hlookup : (fun i j : Fin n ↦
            ((Vector.ofFn fun k ↦ Vector.ofFn fun l ↦ schurComplement M k l).get i).get j) =
              schurComplement M := by
          funext i j
          simp [Vector.get, Fin.cast]
        dsimp only at hc
        rw [hlookup] at hc
        cases hs : pivots n (schurComplement M) with
        | none => simp [hs] at hc
        | some tail =>
            simp [hs] at hc
            subst ps
            obtain ⟨e, he⟩ := ih (schurComplement_isSymm hM) hs
            let B := M.map (fun y : ℚ ↦ (y : ℝ))
            have hB : B.IsSymm := hM.map _
            have hB0 : B 0 0 ≠ 0 := by
              change (M 0 0 : ℝ) ≠ 0
              exact_mod_cast hp
            refine ⟨eliminationEquiv B e, fun x ↦ ?_⟩
            rw [← Fin.cons_self_tail x, quadratic_schur B hB hB0,
              schurComplement_cast M, he, eliminationEquiv_apply]
            simp [Fin.sum_univ_succ, B]

private theorem card_positive_get (ps : List ℚ) :
    #{i : Fin ps.length | 0 < (ps.get i : ℝ)} = (ps.filter (0 < ·)).length := by
  classical
  rw [Finset.card_filter]
  simp only [Rat.cast_pos]
  induction ps with
  | nil => simp
  | cons p tail ih =>
      simp only [List.length_cons, Fin.sum_univ_succ]
      change (if 0 < p then 1 else 0) +
        (∑ i : Fin tail.length, if 0 < tail.get i then 1 else 0) = _
      rw [ih]
      by_cases hp : 0 < p <;> simp [hp, Nat.add_comm]

/-- The positive inertia of the real form is exactly the number of positive
pivots in a successful rational elimination certificate. -/
theorem sigPos_of_pivots {n : ℕ} {ps : List ℚ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : M.IsSymm) (hc : pivots n M = some ps) :
    sigPos (M.map (fun y : ℚ ↦ (y : ℝ))).toQuadraticForm' =
      (ps.filter (0 < ·)).length := by
  classical
  obtain ⟨e, he⟩ := quadratic_diagonalize_of_pivots hM hc
  have hEquiv : QuadraticMap.Equivalent (M.map (fun y : ℚ ↦ (y : ℝ))).toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ (fun i ↦ (ps.get i : ℝ))) := by
    refine ⟨⟨e, fun x ↦ ?_⟩⟩
    rw [matrix_quadratic_apply, QuadraticMap.weightedSumSquares_apply]
    change (∑ i, (ps.get i : ℝ) * (e x i * e x i)) = _
    simpa only [pow_two] using (he x).symm
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hEquiv,
    ← Finset.coe_filter_univ (fun i : Fin ps.length ↦ 0 < (ps.get i : ℝ)),
    Set.ncard_coe_finset, card_positive_get]

private theorem ritzMatrix_isSymm (r threshold : ℚ) (degree : ℕ) :
    (ritzMatrix r threshold degree).IsSymm := by
  ext i j
  simp [ritzMatrix.eq_def, ritzEntry.eq_def, Nat.add_comm, Nat.mul_comm]

/-- Positive inertia of the signed real matrix in the Ritz table. -/
def ritzInertia (r threshold : ℚ) (degree : ℕ) : ℕ :=
  sigPos ((ritzMatrix r threshold degree).map (fun y : ℚ ↦ (y : ℝ))).toQuadraticForm'

theorem ritzInertia_of_positivePivots {r threshold : ℚ} {degree k : ℕ}
    (hc : positivePivots r threshold degree = some k) : ritzInertia r threshold degree = k := by
  rw [positivePivots.eq_def] at hc
  cases h : pivots _ (ritzMatrix r threshold degree) with
  | none => simp [h] at hc
  | some ps =>
      simp [h] at hc
      exact (sigPos_of_pivots (ritzMatrix_isSymm r threshold degree) h).trans hc

/-- A successful Ritz certificate supplies a real trial subspace of the
certified dimension on which the signed form is strictly positive. -/
theorem ritz_positive_subspace {r threshold : ℚ} {degree k : ℕ}
    (hc : positivePivots r threshold degree = some k) :
    ∃ V : Submodule ℝ (Fin (monomials degree).length → ℝ),
      Module.finrank ℝ V = k ∧ ∀ x ∈ V, x ≠ 0 →
        0 < quadratic ((ritzMatrix r threshold degree).map (fun y : ℚ ↦ (y : ℝ))) x := by
  let M := (ritzMatrix r threshold degree).map (fun y : ℚ ↦ (y : ℝ))
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef M.toQuadraticForm'
  refine ⟨V, hV.trans (ritzInertia_of_positivePivots hc), fun x hx hnz ↦ ?_⟩
  change 0 < quadratic M x
  rw [← matrix_quadratic_apply]
  exact hpos ⟨x, hx⟩ (fun h ↦ hnz (congrArg Subtype.val h))

/-- The last column of the Ritz table gives the exact positive inertia of
each real signed form. -/
theorem ritz_inertia_counts :
    ritzInertia (7 / 10) 17 7 = 7 ∧
    ritzInertia (3 / 5) 36 7 = 12 ∧
    ritzInertia (2 / 3) 59 10 = 16 ∧
    ritzInertia (1 / 2) 59 7 = 18 ∧
    ritzInertia (5 / 8) 118 10 = 29 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ritz_pivot_counts
  exact ⟨ritzInertia_of_positivePivots h1, ritzInertia_of_positivePivots h2,
    ritzInertia_of_positivePivots h3, ritzInertia_of_positivePivots h4,
    ritzInertia_of_positivePivots h5⟩

end PolyaSquare
