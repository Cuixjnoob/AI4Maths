module

public import Minc4.Attainment
public import Minc4.BlockPermanent

import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Minc4

open scoped BigOperators

private def blockWitness (b : Block) : Matrix (Fin b.order) (Fin b.order) ℕ :=
  match b with
  | .ideal k => witness k
  | .other _ _ => 0

private theorem blockWitness_regular {b : Block} (hb : b.IsIdeal) :
    RegularFour (blockWitness b) := by
  cases b with
  | ideal k => exact witness_regular k
  | other _ _ => exact hb.elim

private theorem blockWitness_permanent {b : Block} (hb : b.IsIdeal) :
    (blockWitness b).permanent = b.value := by
  cases b with
  | ideal k => exact witness_permanent k
  | other _ _ => exact hb.elim

private theorem blockDiagonal_entries {bs : List Block}
    (B : ∀ i : Fin bs.length, Matrix (Fin bs[i].order) (Fin bs[i].order) ℕ)
    (hB : ∀ i, RegularFour (B i)) (r c : BlockIndex bs) :
    Matrix.blockDiagonal' B r c ≤ 1 := by
  rcases r with ⟨i, x⟩
  rcases c with ⟨j, y⟩
  by_cases h : i = j
  · subst j
    simpa only [Matrix.blockDiagonal'_apply_eq] using (hB i).1 x y
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    decide

private theorem blockDiagonal_rows {bs : List Block}
    (B : ∀ i : Fin bs.length, Matrix (Fin bs[i].order) (Fin bs[i].order) ℕ)
    (hB : ∀ i, RegularFour (B i)) (r : BlockIndex bs) :
    ∑ c, Matrix.blockDiagonal' B r c = 4 := by
  rcases r with ⟨i, x⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simpa only [Matrix.blockDiagonal'_apply_eq] using (hB i).2.1 x
  · intro j _ hj
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), Finset.sum_const_zero]
  · simp

private theorem blockDiagonal_cols {bs : List Block}
    (B : ∀ i : Fin bs.length, Matrix (Fin bs[i].order) (Fin bs[i].order) ℕ)
    (hB : ∀ i, RegularFour (B i)) (c : BlockIndex bs) :
    ∑ r, Matrix.blockDiagonal' B r c = 4 := by
  rcases c with ⟨i, x⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simpa only [Matrix.blockDiagonal'_apply_eq] using (hB i).2.2 x
  · intro j _ hj
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Finset.sum_const_zero]
  · simp

/-- A list of ideal blocks can be realized by a degree-four matrix with the
indicated permanent. The summands are the five concrete matrices in Witnesses.lean. -/
theorem realize_ideal_matrix (bs : List Block) (hi : AllIdeal bs) {n : ℕ}
    (hn : totalOrder bs = n) :
    ∃ A : Matrix (Fin n) (Fin n) ℕ, RegularFour A ∧ A.permanent = totalValue bs := by
  classical
  let B (i : Fin bs.length) := blockWitness bs[i]
  have hB (i : Fin bs.length) : RegularFour (B i) :=
    blockWitness_regular (hi _ (List.getElem_mem i.isLt))
  have hp (i : Fin bs.length) : (B i).permanent = bs[i].value :=
    blockWitness_permanent (hi _ (List.getElem_mem i.isLt))
  let e : Fin n ≃ BlockIndex bs := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_blockIndex, hn])
  let A := (Matrix.blockDiagonal' B).submatrix e e
  refine ⟨A, ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
  · exact blockDiagonal_entries B hB (e i) (e j)
  · calc
      ∑ j, A i j = ∑ c, Matrix.blockDiagonal' B (e i) c :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 4 := blockDiagonal_rows B hB (e i)
  · calc
      ∑ i, A i j = ∑ r, Matrix.blockDiagonal' B r (e j) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 4 := blockDiagonal_cols B hB (e j)
  · exact (permanent_submatrix_equiv _ e e).trans (permanent_blocks bs B hp)

/-- The candidate maximum is attained by a degree-four matrix at every legal order. -/
theorem regular_four_maximum_attained (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℕ, RegularFour A ∧ A.permanent = optimum n := by
  obtain ⟨bs, hi, horder, hvalue⟩ := component_maximum_attained n hn
  obtain ⟨A, hreg, hp⟩ := realize_ideal_matrix bs hi horder
  exact ⟨A, hreg, hp.trans hvalue⟩

/-- A concrete nonmaximizing witness for equality in the proposed uniform gap,
at every order congruent to three modulo four and at least eleven. -/
theorem regular_four_sharp_gap_attained (j : ℕ) (hj : 1 ≤ j) :
    ∃ A : Matrix (Fin (4 * j + 7)) (Fin (4 * j + 7)) ℕ, RegularFour A ∧
      A.permanent ≠ optimum (4 * j + 7) ∧
      451 * A.permanent = 444 * optimum (4 * j + 7) := by
  obtain ⟨bs, hi, horder, hvalue⟩ := component_sharp_gap_attained j hj
  obtain ⟨A, hreg, hp⟩ := realize_ideal_matrix bs hi horder
  rw [← hp, horder] at hvalue
  refine ⟨A, hreg, ?_, hvalue⟩
  have := optimum_pos (4 * j + 7)
  omega

end Minc4
