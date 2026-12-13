module

public import Minc4.Components
public import Minc4.Witnesses
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

open Equiv
open scoped BigOperators

namespace Minc4

private noncomputable def fiberEquiv {ι : Type*} {α : ι → Type*} (i : ι) :
    α i ≃ {x : Σ j, α j // x.1 = i} :=
  Equiv.ofBijective (fun x => ⟨⟨i, x⟩, rfl⟩) (by
    constructor
    · intro x y h
      simpa using congrArg Subtype.val h
    · rintro ⟨⟨j, y⟩, h⟩
      cases h
      exact ⟨y, rfl⟩)

private theorem exists_fiber_perms {ι : Type*} {α : ι → Type*}
    (σ : Perm (Σ j, α j)) (hσ : ∀ x, (σ x).1 = x.1) :
    ∃ τ : ∀ i, Perm (α i), Perm.sigmaCongrRight τ = σ := by
  let restricted (i : ι) : Perm {x : Σ j, α j // x.1 = i} :=
    σ.subtypePerm (fun x => by rw [hσ])
  let τ (i : ι) : Perm (α i) :=
    (fiberEquiv i).trans ((restricted i).trans (fiberEquiv i).symm)
  refine ⟨τ, Equiv.ext ?_⟩
  rintro ⟨i, x⟩
  let y := restricted i (fiberEquiv i x)
  exact congrArg Subtype.val ((fiberEquiv i).apply_symm_apply y)

/-- Only permutations preserving each block contribute to the permanent. -/
theorem permanent_blockDiagonal {ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {R : Type*} [CommSemiring R] (A : ∀ i, Matrix (α i) (α i) R) :
    (Matrix.blockDiagonal' A).permanent = ∏ i, (A i).permanent := by
  classical
  let e : (∀ i, Perm (α i)) ↪ Perm (Σ i, α i) :=
    ⟨Perm.sigmaCongrRightHom α, Perm.sigmaCongrRightHom_injective⟩
  let f (σ : Perm (Σ i, α i)) : R := ∏ x, Matrix.blockDiagonal' A (σ x) x
  calc
    (Matrix.blockDiagonal' A).permanent =
        ∑ σ ∈ (Finset.univ.map e), f σ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun σ _ hn => ?_)
      have hm : ¬ ∀ x, (σ x).1 = x.1 := by
        intro h
        obtain ⟨τ, hτ⟩ := exists_fiber_perms σ h
        exact hn (Finset.mem_map.mpr ⟨τ, Finset.mem_univ _, hτ⟩)
      obtain ⟨⟨i, x⟩, hx⟩ := not_forall.mp hm
      rcases h : σ ⟨i, x⟩ with ⟨j, y⟩
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨i, x⟩ : Sigma α))
      rw [h]
      exact Matrix.blockDiagonal'_apply_ne A y x (by simpa [h] using hx)
    _ = ∏ i, (A i).permanent := by
      rw [Finset.sum_map]
      simp only [Matrix.permanent]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      change (∏ x, Matrix.blockDiagonal' A (Perm.sigmaCongrRight τ x) x) = _
      rw [Fintype.prod_sigma]
      simp only [Perm.sigmaCongrRight, Equiv.sigmaCongrRight_apply,
        Matrix.blockDiagonal'_apply_eq]

/-- Independent changes of the row and column index types preserve a permanent. -/
theorem permanent_submatrix_equiv {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {R : Type*} [CommSemiring R] (A : Matrix n n R) (row col : m ≃ n) :
    (A.submatrix row col).permanent = A.permanent := by
  classical
  unfold Matrix.permanent
  -- The bijection sends the matching σ in the relabelled matrix to row ∘ σ ∘ col⁻¹.
  let matching : Perm m ≃ Perm n := {
    toFun σ := col.symm.trans (σ.trans row)
    invFun σ := col.trans (σ.trans row.symm)
    left_inv σ := by ext x; simp
    right_inv σ := by ext x; simp }
  refine Fintype.sum_equiv matching _ _ (fun σ => ?_)
  refine Fintype.prod_equiv col _ _ (fun x => ?_)
  simp [matching, Matrix.submatrix]

/-- The indices of a direct sum, with one fiber of the prescribed size for each block. -/
abbrev BlockIndex (bs : List Block) :=
  Σ i : Fin bs.length, Fin (bs[i]).order

theorem card_blockIndex (bs : List Block) :
    Fintype.card (BlockIndex bs) = totalOrder bs := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map bs Block.order)

theorem permanent_blocks (bs : List Block)
    (A : ∀ i : Fin bs.length, Matrix (Fin (bs[i]).order) (Fin (bs[i]).order) ℕ)
    (hA : ∀ i, (A i).permanent = (bs[i]).value) :
    (Matrix.blockDiagonal' A).permanent = totalValue bs := by
  rw [permanent_blockDiagonal]
  simp_rw [hA]
  rw [← List.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map bs Block.value)

/-- A matrix split into square blocks whose orders and permanents are recorded in `bs`.
The labels of the blocks have the meaning supplied by the connected component classification. -/
structure MatrixDecomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (bs : List Block) where
  blocks : ∀ i : Fin bs.length, Matrix (Fin (bs[i]).order) (Fin (bs[i]).order) ℕ
  row : BlockIndex bs ≃ Fin n
  col : BlockIndex bs ≃ Fin n
  blockForm : A.submatrix row col = Matrix.blockDiagonal' blocks
  blockValues : ∀ i, (blocks i).permanent = (bs[i]).value

namespace MatrixDecomposition

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} {bs : List Block}

theorem order_eq (D : MatrixDecomposition A bs) : totalOrder bs = n := by
  rw [← card_blockIndex bs, ← Fintype.card_fin n]
  exact Fintype.card_congr D.row

theorem permanent_eq (D : MatrixDecomposition A bs) : A.permanent = totalValue bs := by
  rw [← permanent_submatrix_equiv A D.row D.col, D.blockForm]
  exact permanent_blocks bs D.blocks D.blockValues

theorem maximum_le (D : MatrixDecomposition A bs) (h : AllValid bs) :
    A.permanent ≤ optimum n := by
  simpa [D.permanent_eq, D.order_eq] using component_value_le bs h

theorem maximum_eq_iff (D : MatrixDecomposition A bs) (h : AllValid bs) :
    A.permanent = optimum n ↔ AllIdeal bs ∧ (complete bs).Normal := by
  simpa [D.permanent_eq, D.order_eq] using component_value_eq_iff bs h

theorem gap_le (D : MatrixDecomposition A bs) (h : AllValid bs)
    (hn : A.permanent ≠ optimum n) :
    451 * A.permanent ≤ 444 * optimum n := by
  rw [D.permanent_eq, ← D.order_eq] at hn ⊢
  exact component_gap_le bs h hn

theorem gap_eq_iff (D : MatrixDecomposition A bs) (h : AllValid bs) :
    451 * A.permanent = 444 * optimum n ↔ AllIdeal bs ∧ (complete bs).Near := by
  simpa [D.permanent_eq, D.order_eq] using component_gap_eq_iff bs h

end MatrixDecomposition

end Minc4
