module

public import Minc4.Components
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Minc4

open scoped BigOperators

def rowCodes : Kind → List ℕ
  | .j => [15, 15, 15, 15]
  | .d => [15, 23, 27, 29, 30]
  | .e => [15, 23, 39, 57, 58, 60]
  | .f => [15, 15, 23, 105, 114, 116, 120]
  | .g => [15, 23, 39, 89, 106, 116, 120]

def witness (k : Kind) : Matrix (Fin k.counts.order) (Fin k.counts.order) ℕ :=
  fun i j => if ((rowCodes k)[i.val]?.getD 0).testBit j.val then 1 else 0

/-- Every rectangular degree-four block has the same number of rows and columns. -/
theorem equal_card_of_degree_four {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℕ) (hr : ∀ i, ∑ j, A i j = 4) (hc : ∀ j, ∑ i, A i j = 4) :
    Fintype.card ι = Fintype.card κ := by
  have h : Fintype.card ι * 4 = Fintype.card κ * 4 := calc
    _ = ∑ i, ∑ j, A i j := by simp [hr]
    _ = ∑ j, ∑ i, A i j := Finset.sum_comm
    _ = _ := by simp [hc]
  omega

/-- A square matrix of zeros and ones with every row and column sum equal to four. -/
def RegularFour {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j, A i j ≤ 1) ∧ (∀ i, ∑ j, A i j = 4) ∧ (∀ j, ∑ i, A i j = 4)

theorem witness_regular (k : Kind) : RegularFour (witness k) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold witness
    split <;> decide
  · cases k <;> fin_cases i <;> decide +kernel
  · cases k <;> fin_cases j <;> decide +kernel

/-- Expand by the row matched to the first column. -/
theorem permanent_expand {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 *
      (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Matrix.permanent, Finset.mul_sum, Fin.prod_univ_succ,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  · have hperm := Matrix.permanent_permute_cols j.cycleRange
      (A.submatrix (Fin.succ j).succAbove Fin.succ)
    rw [← hperm, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Matrix.submatrix_apply]

/-- A computable permanent for the finite witnesses. Zero entries omit the
corresponding minor completely. -/
private def permanentRecursive : {n : ℕ} → Matrix (Fin n) (Fin n) ℕ → ℕ
  | 0, _ => 1
  | _ + 1, A => ∑ i, if A i 0 = 0 then 0
      else A i 0 * permanentRecursive (A.submatrix i.succAbove Fin.succ)

private theorem permanentRecursive_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    permanentRecursive A = A.permanent := by
  induction n with
  | zero => exact Matrix.permanent_isEmpty.symm
  | succ n ih =>
    rw [permanentRecursive, permanent_expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    split_ifs with h
    · simp [h]
    · rfl

theorem witness_permanent (k : Kind) : (witness k).permanent = k.counts.value := by
  rw [← permanentRecursive_correct]
  cases k <;> decide +kernel

private theorem g_has_distinct_rows (i j : Fin 7)
    (h : ∀ k : Fin 7, witness .g i k = witness .g j k) : i = j := by
  have hcheck :
      ((List.finRange 7).all fun i => (List.finRange 7).all fun j =>
        (i == j) || (List.finRange 7).any fun k => decide (witness .g i k ≠ witness .g j k)) =
      true := by decide +kernel
  have hi := List.all_eq_true.mp hcheck i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  rcases Bool.or_eq_true_iff.mp hj with heq | hne
  · exact eq_of_beq heq
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hne
    exact (of_decide_eq_true hk (h k)).elim

/-- F has a repeated row, while all rows of G are distinct. -/
theorem witness_f_g_not_equiv (s t : Equiv.Perm (Fin 7)) :
    (witness .f).submatrix s t ≠ witness .g := by
  intro h
  have heq : ∀ k : Fin 7, witness .f (0 : Fin 7) k = witness .f (1 : Fin 7) k := fun _ => rfl
  have hrows : s.symm 0 = s.symm 1 := by
    apply g_has_distinct_rows
    intro k
    rw [← h]
    change witness .f (s (s.symm 0)) (t k) = witness .f (s (s.symm 1)) (t k)
    rw [s.apply_symm_apply, s.apply_symm_apply]
    exact heq (t k)
  exact (by decide : (0 : Fin 7) ≠ 1) (s.symm.injective hrows)

end Minc4
