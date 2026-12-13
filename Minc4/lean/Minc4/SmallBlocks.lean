module

public import Minc4.BlockPermanent
public import Minc4.Witnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

@[expose] public section

namespace Minc4

open Finset

/-- The zero count is the row length minus the row sum of a binary vector. -/
private theorem card_zeros_eq {n k : ℕ} {row : Fin n → ℕ} (hb : ∀ j, row j ≤ 1)
    (hr : ∑ j, row j = k) : (univ.filter fun j => row j = 0).card = n - k := by
  calc
    _ = ∑ j : Fin n, (if row j = 0 then 1 else 0) := by
      simp
    _ = ∑ j : Fin n, (1 - row j) := by
      congr 1
      funext j
      have h := hb j
      split <;> omega
    _ = n - k := by
      rw [sum_tsub_distrib _ (fun j _ => hb j), hr]
      simp

/-- At order four every entry of a regular matrix must be one. -/
theorem regular_four_order_four (A : Matrix (Fin 4) (Fin 4) ℕ) (hA : RegularFour A) :
    A = witness .j := by
  ext i j
  have h := card_zeros_eq (hA.1 i) (hA.2.1 i)
  have hne : A i j ≠ 0 := by
    intro hj
    have hjmem : j ∈ univ.filter (fun k => A i k = 0) := by simp [hj]
    have hpos := card_pos.mpr ⟨j, hjmem⟩
    omega
  have hAij : A i j = 1 := by have := hA.1 i j; omega
  rw [hAij]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- In a regular matrix of order five, the zero positions form a permutation. -/
private theorem exists_zero_permutation (A : Matrix (Fin 5) (Fin 5) ℕ) (hA : RegularFour A) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j, A i j = 0 ↔ σ i = j := by
  classical
  have rowZero : ∀ i, ∃ j, ∀ k, A i k = 0 ↔ j = k := by
    intro i
    obtain ⟨j, hj⟩ := card_eq_one.mp (card_zeros_eq (hA.1 i) (hA.2.1 i))
    refine ⟨j, fun k => ?_⟩
    have hmem : k ∈ univ.filter (fun u => A i u = 0) ↔ k ∈ ({j} : Finset (Fin 5)) := by rw [hj]
    simpa [eq_comm] using hmem
  choose σ hσ using rowZero
  have hinj : Function.Injective σ := by
    intro i k heq
    have hi : A i (σ i) = 0 := (hσ i _).2 rfl
    have hk : A k (σ i) = 0 := (hσ k _).2 heq.symm
    obtain ⟨j, hj⟩ := card_eq_one.mp (card_zeros_eq (fun k => hA.1 k (σ i)) (hA.2.2 (σ i)))
    have h₁ : i = j := by
      have : i ∈ univ.filter (fun u => A u (σ i) = 0) := by simp [hi]
      simpa [hj] using this
    have h₂ : k = j := by
      have : k ∈ univ.filter (fun u => A u (σ i) = 0) := by simp [hk]
      simpa [hj] using this
    exact h₁.trans h₂.symm
  let e := Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨e, hσ⟩

/-- At order five every regular matrix is a column permutation of the
complement-of-a-permutation witness. -/
theorem regular_four_order_five (A : Matrix (Fin 5) (Fin 5) ℕ) (hA : RegularFour A) :
    ∃ τ : Equiv.Perm (Fin 5), A.submatrix id τ = witness .d := by
  obtain ⟨σ, hσ⟩ := exists_zero_permutation A hA
  obtain ⟨σ₀, h₀⟩ := exists_zero_permutation (witness .d) (witness_regular .d)
  refine ⟨σ₀.symm.trans σ, ?_⟩
  ext i j
  change A i (σ (σ₀.symm j)) = witness .d i j
  have hleft := hA.1 i (σ (σ₀.symm j))
  have hright := (witness_regular .d).1 i j
  have hzeros : A i (σ (σ₀.symm j)) = 0 ↔ witness .d i j = 0 := by
    rw [hσ, h₀, σ.apply_eq_iff_eq, ← σ₀.apply_eq_iff_eq, σ₀.apply_symm_apply]
  omega

theorem regular_four_order_four_permanent (A : Matrix (Fin 4) (Fin 4) ℕ) (hA : RegularFour A) :
    A.permanent = 24 := by
  calc
    A.permanent = (witness .j).permanent := congrArg Matrix.permanent (regular_four_order_four A hA)
    _ = 24 := witness_permanent .j

theorem regular_four_order_five_permanent (A : Matrix (Fin 5) (Fin 5) ℕ) (hA : RegularFour A) :
    A.permanent = 44 := by
  obtain ⟨τ, hτ⟩ := regular_four_order_five A hA
  calc
    A.permanent = (A.submatrix id τ).permanent :=
      (permanent_submatrix_equiv A (Equiv.refl (Fin 5)) τ).symm
    _ = (witness .d).permanent := congrArg Matrix.permanent hτ
    _ = 44 := witness_permanent .d

/-- Decode one column of an integer row mask. -/
private def entry (row j : ℕ) : ℕ := (row.testBit j).toNat

private def rowDegree (n row : ℕ) : ℕ := (List.ofFn (fun j : Fin n => entry row j)).sum

private def rowCode {n : ℕ} (row : Fin n → ℕ) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun j => decide (row j = 1))).toNat

private theorem rowCode_lt {n : ℕ} (row : Fin n → ℕ) : rowCode row < 2 ^ n := by
  simpa [rowCode] using
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (row j = 1))).isLt

private theorem entry_rowCode {n : ℕ} (row : Fin n → ℕ) (h : ∀ j, row j ≤ 1) (j : Fin n) :
    entry (rowCode row) j = row j := by
  have hd :
      (List.ofFn fun k : Fin n => decide (row k = 1)).getD j.val false = decide (row j = 1) := by
    simp [List.getD_eq_getElem?_getD, j.isLt]
  change ((BitVec.ofBoolListLE (List.ofFn fun k : Fin n => decide (row k = 1))).getLsbD
      j.val).toNat = row j
  rw [BitVec.getLsbD_ofBoolListLE, hd]
  have h₁ := h j
  by_cases hj : row j = 1
  · simp [hj]
  · have : row j = 0 := by omega
    simp [this]

private theorem rowDegree_rowCode {n : ℕ} (row : Fin n → ℕ) (h : ∀ j, row j ≤ 1) :
    rowDegree n (rowCode row) = ∑ j, row j := by
  rw [rowDegree, List.sum_ofFn]
  simp_rw [entry_rowCode row h]

/-- The first row can be relabelled to have its four ones in the first four columns. -/
private theorem first_row_normalize {n : ℕ} (hn : 4 ≤ n) (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : RegularFour A) (i : Fin n) : ∃ τ : Equiv.Perm (Fin n), ∀ j, A i (τ j) = entry 15 j := by
  classical
  let s : Finset (Fin n) := univ.filter fun j => A i j = 1
  have hs : s.card = 4 := by
    have he : ∀ j, (if A i j = 1 then 1 else 0) = A i j := by
      intro j
      have h := hA.1 i j
      split <;> omega
    have : s.card = ∑ j, (if A i j = 1 then 1 else 0) := by simp [s]
    rw [this]
    simp_rw [he, hA.2.1]
  have hsc : sᶜ.card = n - 4 := by rw [card_compl, Fintype.card_fin, hs]
  let e : Fin 4 ⊕ Fin (n-4) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  let τ := e.symm.trans (finSumEquivOfFinset hs hsc)
  have h₁ : ∀ j, entry 15 j = if j < 4 then 1 else 0 := by
    intro j
    change ((15 : ℕ).testBit j).toNat = if j < 4 then 1 else 0
    by_cases hj : j < 4
    · have hsmall : ∀ k : Fin 4, entry 15 k = 1 := by decide +kernel
      simpa [entry, hj] using hsmall ⟨j, hj⟩
    · have hp : 15 < 2 ^ j := by
        exact (by decide : 15 < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hj, Nat.testBit_eq_false_of_lt hp]
  refine ⟨τ, fun j => ?_⟩
  rw [← e.apply_symm_apply j]
  generalize e.symm j = u
  cases u with
  | inl u =>
    have hu : (finSumEquivOfFinset hs hsc (Sum.inl u)) ∈ s := by simp
    have he : (e (Sum.inl u)).val = u.val := rfl
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, h₁, he, ite_eq_left u.isLt]
    exact (Finset.mem_filter.mp hu).2
  | inr u =>
    have hu : (finSumEquivOfFinset hs hsc (Sum.inr u)) ∈ sᶜ := by simp
    have hzero : A i (finSumEquivOfFinset hs hsc (Sum.inr u)) = 0 := by
      have hu' := Finset.mem_compl.mp hu
      have hne : A i (finSumEquivOfFinset hs hsc (Sum.inr u)) ≠ 1 :=
        fun hp => hu' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      have h := hA.1 i (finSumEquivOfFinset hs hsc (Sum.inr u))
      omega
    have he : (e (Sum.inr u)).val = 4 + u.val := rfl
    have hnot : ¬ 4 + u.val < 4 := by omega
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, hzero, h₁, he, ite_eq_right hnot]

private def colCount (rows : List ℕ) (j : ℕ) : ℕ :=
  (rows.map fun row => entry row j).sum

private theorem colCount_le (rows : List ℕ) (j : ℕ) : colCount rows j ≤ rows.length := by
  induction rows with
  | nil => simp [colCount]
  | cons row rows ih =>
    have hb : entry row j ≤ 1 := Bool.toNat_le _
    simp only [List.length_cons, colCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

private def rowChoices (n : ℕ) : List ℕ :=
  (List.range (2 ^ n)).filter (fun row => rowDegree n row == 4)

/-- Search sorted rows with known remaining column sums. After selecting a row,
reject any residual column sum outside the range attainable by the remaining rows. -/
private def searchRows (n : ℕ) : ℕ → ℕ → (Fin n → ℕ) → List (List ℕ)
  | 0, _, _ => [[]]
  | depth + 1, lower, required =>
    ((rowChoices n).filter (fun row => lower ≤ row)).flatMap fun row =>
      if (List.finRange n).all (fun j =>
          decide (entry row j ≤ required j ∧ required j - entry row j ≤ depth)) then
        (searchRows n depth row (fun j => required j - entry row j)).map (row :: ·)
      else []

private theorem searchRows_complete (n : ℕ) (rows : List ℕ) (lower : ℕ)
    (required : Fin n → ℕ) (hrows : ∀ row ∈ rows, row ∈ rowChoices n)
    (hsort : rows.Pairwise (· ≤ ·)) (hlower : ∀ row ∈ rows, lower ≤ row)
    (hrequired : ∀ j : Fin n, colCount rows j = required j) :
    rows ∈ searchRows n rows.length lower required := by
  induction rows generalizing lower required with
  | nil => simp [searchRows]
  | cons row rows ih =>
    rw [List.length_cons, searchRows]
    apply List.mem_flatMap.mpr
    refine ⟨row, by simp [hrows, hlower], ?_⟩
    have hneed (j : Fin n) : required j = entry row j.val + colCount rows j.val := by
      rw [← hrequired, colCount, List.map_cons, List.sum_cons]
      rfl
    have hpass :
        (List.finRange n).all (fun j =>
          decide (entry row j ≤ required j ∧ required j - entry row j ≤ rows.length)) = true := by
      apply List.all_eq_true.mpr
      intro j _
      have hbound := colCount_le rows j
      exact decide_eq_true (by rw [hneed]; omega)
    simp only [hpass, ite_true]
    apply List.mem_map_of_mem
    exact ih row (fun j => required j - entry row j)
      (fun m hm => hrows m (List.mem_cons_of_mem _ hm))
      (List.pairwise_cons.mp hsort).2
      (List.pairwise_cons.mp hsort).1
      (fun j => by rw [hneed]; omega)

private def normalizedRows (n : ℕ) : List (List ℕ) :=
  (searchRows n (n - 1) 15 (fun j => 4 - entry 15 j)).map (15 :: ·)

private def codeMatrix (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => entry (rows.getD i 0) j

private theorem normalizedRows_complete {n : ℕ} (hn : 4 ≤ n) (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : RegularFour A) (hmin : ∀ code ∈ rowChoices n, 15 ≤ code) :
    ∃ rows ∈ normalizedRows n, ∃ (σ τ : Equiv.Perm (Fin n)), A.submatrix σ τ = codeMatrix n rows := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨τ, hτ⟩ := first_row_normalize hn A hA i₀
  let code (i : Fin n) := rowCode fun j => A i (τ j)
  let σ := Tuple.sort code
  let f := code ∘ σ
  let rows := List.ofFn f
  have hcode (i : Fin n) : code i ∈ rowChoices n := by
    have hsum : ∑ j, A i (τ j) = 4 :=
      (Fintype.sum_equiv τ (fun j => A i (τ j)) (A i) fun _ => rfl).trans (hA.2.1 i)
    have hdeg : rowDegree n (code i) = 4 :=
      (rowDegree_rowCode _ (fun j => hA.1 i (τ j))).trans hsum
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (rowCode_lt _), beq_iff_eq.mpr hdeg⟩
  have hcode0 : code i₀ = 15 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · have he := (entry_rowCode _ (fun k => hA.1 i₀ (τ k)) ⟨j, hj⟩).trans (hτ ⟨j, hj⟩)
      change ((code i₀).testBit j).toNat = ((15 : ℕ).testBit j).toNat at he
      cases h₁ : (code i₀).testBit j <;> cases h₂ : (15 : ℕ).testBit j <;> simp_all
    · have hp : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt ((rowCode_lt _ : code i₀ < 2 ^ n).trans_le hp)]
      exact (Nat.testBit_eq_false_of_lt
        ((by decide : 15 < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  have hf : Monotone f := Tuple.monotone_sort code
  have hf0 : f i₀ = 15 := by
    have hi : i₀ ≤ σ.symm i₀ := Nat.zero_le _
    have hle := hf hi
    have hfi : f (σ.symm i₀) = 15 := by simp [f, hcode0]
    exact le_antisymm (hle.trans_eq hfi) (hmin (code (σ i₀)) (hcode _))
  have hcols (j : Fin n) : colCount rows j = 4 := by
    rw [colCount, List.map_ofFn, List.sum_ofFn]
    change (∑ i : Fin n, entry (f i) j) = 4
    have hentry (i : Fin n) : entry (f i) j = A (σ i) (τ j) :=
      entry_rowCode _ (fun k => hA.1 (σ i) (τ k)) j
    simp_rw [hentry]
    exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).trans (hA.2.2 (τ j))
  have hrlength : rows.length = n := List.length_ofFn
  obtain ⟨first, rest, hs⟩ := List.exists_cons_of_ne_nil (l := rows) (by
    intro he
    rw [he, List.length_nil] at hrlength
    omega)
  have hfirst : first = 15 := by
    have h0 : 0 < n := by omega
    have he : rows.getD 0 0 = f i₀ := by simp [rows, i₀, List.getD_eq_getElem?_getD, h0]
    simpa [hs, hf0] using he
  subst first
  have hslen : rest.length = n - 1 := by rw [hs, List.length_cons] at hrlength; omega
  have hsrows : ∀ row ∈ rest, row ∈ rowChoices n := by
    intro row hr
    have hm : row ∈ rows := by rw [hs]; exact List.mem_cons_of_mem _ hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hcode (σ i)
  have hssort : (15 :: rest).Pairwise (· ≤ ·) := hs ▸ hf.sortedLE_ofFn.pairwise
  have hsrequired (j : Fin n) : colCount rest j = 4 - entry 15 j := by
    have hj := hcols j
    rw [hs] at hj
    simp only [colCount, List.map_cons, List.sum_cons] at hj
    unfold colCount
    omega
  have hrest := searchRows_complete n rest 15 (fun j => 4 - entry 15 j) hsrows
    (List.pairwise_cons.mp hssort).2 (List.pairwise_cons.mp hssort).1 hsrequired
  rw [hslen] at hrest
  refine ⟨rows, ?_, σ, τ, ?_⟩
  · rw [hs]
    exact List.mem_map_of_mem hrest
  · ext i j
    change A (σ i) (τ j) = entry (rows.getD i 0) j
    have he : rows.getD i 0 = f i := by simp [rows, List.getD_eq_getElem?_getD, i.isLt]
    rw [he]
    exact (entry_rowCode _ (fun k => hA.1 (σ i) (τ k)) j).symm

private def codedSubmatrix (n : ℕ) (rows cols : List ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => entry (rows.getD i 0) (cols.getD j 0)

private def listPermanent (rows : List ℕ) : List ℕ → ℕ
  | [] => 1
  | col :: cols =>
    (List.ofFn fun i : Fin rows.length =>
      if rows[i].testBit col then listPermanent (rows.eraseIdx i.val) cols else 0).sum

private theorem listPermanent_correct {n : ℕ} (rows cols : List ℕ)
    (hr : rows.length = n) (hc : cols.length = n) :
    listPermanent rows cols = (codedSubmatrix n rows cols).permanent := by
  induction n generalizing rows cols with
  | zero =>
    have hnil : cols = [] := List.length_eq_zero_iff.mp hc
    simp [hnil, listPermanent, Matrix.permanent_isEmpty]
  | succ n ih =>
    obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil (l := cols) (by
      intro he
      simp [he] at hc)
    have hjs : js.length = n := by simpa only [List.length_cons, Nat.succ_inj] using hc
    rw [listPermanent, List.sum_ofFn, permanent_expand]
    refine Fintype.sum_equiv (finCongr hr) _ _ (fun i => ?_)
    have hri : i.val < n + 1 := by rw [← hr]; exact i.isLt
    have hrest : (rows.eraseIdx i.val).length = n := by
      rw [List.length_eraseIdx_of_lt i.isLt, hr]
      rfl
    have hm : codedSubmatrix n (rows.eraseIdx i.val) js =
        (codedSubmatrix (n + 1) rows (j :: js)).submatrix
          (finCongr hr i).succAbove Fin.succ := by
      ext u v
      have hleft : u.val < (rows.eraseIdx i.val).length := by simp [hrest]
      have hrow : (rows.eraseIdx i.val).getD u 0 = rows.getD ((finCongr hr i).succAbove u) 0 := by
        rw [List.getD_eq_getElem _ _ hleft, List.getElem_eraseIdx]
        by_cases h : u.val < i.val
        · have hcast : u.castSucc < finCongr hr i := h
          rw [dite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ hcast]
          exact (List.getD_eq_getElem _ _ (h.trans i.isLt)).symm
        · have hcast : finCongr hr i ≤ u.castSucc := Nat.le_of_not_gt h
          have hb : u.val + 1 < rows.length := by rw [hr]; exact Nat.succ_lt_succ u.isLt
          rw [dite_eq_right h, Fin.succAbove_of_le_castSucc _ _ hcast]
          exact (List.getD_eq_getElem _ _ hb).symm
      simp only [codedSubmatrix, Matrix.submatrix_apply, Fin.val_succ, List.getD_cons_succ, hrow]
    rw [ih _ _ hrest hjs, hm]
    simp only [codedSubmatrix, Fin.val_zero, List.getD_cons_zero, finCongr_apply, Fin.val_cast,
      List.getD_eq_getElem _ _ i.isLt, entry]
    cases rows[i].testBit j <;> simp

private def computedPermanent (n : ℕ) (rows : List ℕ) : ℕ :=
  listPermanent rows (List.range n)

private theorem computedPermanent_correct {n : ℕ} (rows : List ℕ) (hr : rows.length = n) :
    computedPermanent n rows = (codeMatrix n rows).permanent := by
  rw [computedPermanent, listPermanent_correct _ _ hr (List.length_range)]
  congr 1
  ext i j
  simp [codedSubmatrix, codeMatrix, List.getD_eq_getElem?_getD, j.isLt]

/-- Insert the head in every position of each permutation of the tail. -/
private def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap fun ys =>
      (List.range (ys.length + 1)).map fun i => ys.insertIdx i x

private theorem perm_of_mem_permutations {α : Type} {xs : List α} {ys : List α}
    (h : ys ∈ permutations xs) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil =>
    have he : ys = [] := by simpa [permutations] using h
    rw [he]
  | cons x xs ih =>
    obtain ⟨zs, hzs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact (List.perm_insertIdx x zs (Nat.le_of_lt_succ (List.mem_range.mp hi))).trans
      (.cons _ (ih hzs))

private def reorderMask {n : ℕ} (cols : List (Fin n)) (mask : ℕ) : ℕ :=
  (BitVec.ofBoolListLE (cols.map (fun j => mask.testBit j.val))).toNat

/-- Enumerate column permutations of a representative and sort the resulting rows. -/
private def sortedOrbit (n : ℕ) (rep : List ℕ) : List (List ℕ) :=
  (permutations (List.finRange n)).map fun cols =>
    (rep.map (reorderMask cols)).mergeSort (· ≤ ·)

private theorem ofFn_getD {n : ℕ} (rows : List ℕ) (h : rows.length = n) :
    List.ofFn (fun i : Fin n => rows.getD i.val 0) = rows := by
  subst n
  have he : (fun i : Fin rows.length => rows.getD i.val 0) = rows.get := by
    funext i
    rw [List.getD_eq_getElem _ _ i.isLt]
    rfl
  rw [he, List.ofFn_get]

private theorem sortedOrbit_sound {n : ℕ} {rep rows : List ℕ} (hr : rep.length = n)
    (h : rows ∈ sortedOrbit n rep) :
    ∃ σ τ : Equiv.Perm (Fin n), (codeMatrix n rep).submatrix σ τ = codeMatrix n rows := by
  classical
  obtain ⟨cols, hcols, rfl⟩ := List.mem_map.mp h
  have hperm := perm_of_mem_permutations hcols
  have hcl : cols.length = n := hperm.length_eq.trans List.length_finRange
  have hnd : cols.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let col (j : Fin n) := cols.get (j.cast hcl.symm)
  have hcol : Function.Injective col := fun i j hij =>
    Fin.ext (congrArg (fun k : Fin cols.length => k.val) (hnd.injective_get hij))
  let τ := Equiv.ofBijective col ⟨hcol, Finite.surjective_of_injective hcol⟩
  let f (i : Fin n) := reorderMask cols (rep.getD i 0)
  let σ := Tuple.sort f
  have hf : List.ofFn f = rep.map (reorderMask cols) := by
    rw [← ofFn_getD rep hr, List.map_ofFn]
    rfl
  have hsorted : List.ofFn (f ∘ σ) = (rep.map (reorderMask cols)).mergeSort (· ≤ ·) := by
    have hrowperm := σ.ofFn_comp_perm f
    rw [hf] at hrowperm
    exact (hrowperm.trans (List.mergeSort_perm _ _).symm).eq_of_pairwise
      (fun (_ _ : ℕ) _ _ => Nat.le_antisymm)
      (Tuple.monotone_sort f).sortedLE_ofFn.pairwise List.sortedLE_mergeSort.pairwise
  refine ⟨σ, τ, ?_⟩
  ext i j
  change entry (rep.getD (σ i) 0) (τ j) =
    entry (((rep.map (reorderMask cols)).mergeSort (· ≤ ·)).getD i 0) j
  rw [← hsorted]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  change entry (rep.getD (σ i) 0) (τ j) =
    entry (reorderMask cols (rep.getD (σ i) 0)) j
  apply congrArg Bool.toNat
  symm
  change (BitVec.ofBoolListLE (cols.map fun k =>
    (rep.getD (σ i) 0).testBit k.val)).getLsbD j.val =
    (rep.getD (σ i) 0).testBit (τ j).val
  have hj : j.val < (cols.map fun k => (rep.getD (σ i) 0).testBit k.val).length := by
    rw [List.length_map, hcl]
    exact j.isLt
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ hj, List.getElem_map]
  rfl

private theorem rowChoices_min_six : ∀ row ∈ rowChoices 6, 15 ≤ row := by
  have h : (rowChoices 6).all (fun row => decide (15 ≤ row)) = true := by decide +kernel
  exact fun row hr => of_decide_eq_true (List.all_eq_true.mp h row hr)

private theorem rowChoices_min_seven : ∀ row ∈ rowChoices 7, 15 ≤ row := by
  have h : (rowChoices 7).all (fun row => decide (15 ≤ row)) = true := by decide +kernel
  exact fun row hr => of_decide_eq_true (List.all_eq_true.mp h row hr)

private def checkSmallBlocks (n cutoff : ℕ) (representatives : List (List ℕ)) : Bool :=
  let orbit := representatives.flatMap (sortedOrbit n)
  (normalizedRows n).all fun rows => decide (computedPermanent n rows ≤ cutoff) || orbit.contains rows

/-- The only compiler-backed step for order six is the closed finite evaluation. -/
private theorem checked_six : checkSmallBlocks 6 80 [rowCodes .e] = true := by
  change checkSmallBlocks 6 80 [[15, 23, 39, 57, 58, 60]] = true
  decide +native

/-- The only compiler-backed step for order seven is the closed finite evaluation. -/
private theorem checked_seven : checkSmallBlocks 7 144 [rowCodes .f, rowCodes .g] = true := by
  change checkSmallBlocks 7 144 [[15, 15, 23, 105, 114, 116, 120], [15, 23, 39, 89, 106, 116, 120]] =
    true
  decide +native

private theorem searchRows_length (n depth lower : ℕ) (required : Fin n → ℕ) {rows : List ℕ}
    (h : rows ∈ searchRows n depth lower required) : rows.length = depth := by
  induction depth generalizing rows lower required with
  | zero =>
    have he : rows = [] := by simpa [searchRows] using h
    simp [he]
  | succ depth ih =>
    rw [searchRows] at h
    obtain ⟨row, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp h
      rw [List.length_cons, ih _ _ hrest]
    · simp at h

private theorem normalizedRows_length {n : ℕ} (hn : 0 < n) {rows : List ℕ}
    (h : rows ∈ normalizedRows n) : rows.length = n := by
  obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp h
  rw [List.length_cons, searchRows_length _ _ _ _ hrest]
  omega

private theorem checkSmallBlocks_sound {n cutoff : ℕ} {representatives : List (List ℕ)} (hn : 4 ≤ n)
    (hmin : ∀ row ∈ rowChoices n, 15 ≤ row) (hlen : ∀ rep ∈ representatives, rep.length = n)
    (hcheck : checkSmallBlocks n cutoff representatives = true)
    (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A) :
    A.permanent ≤ cutoff ∨
      ∃ rep ∈ representatives, ∃ σ τ : Equiv.Perm (Fin n), (codeMatrix n rep).submatrix σ τ = A := by
  obtain ⟨rows, hrows, σ, τ, hform⟩ := normalizedRows_complete hn A hA hmin
  rw [checkSmallBlocks] at hcheck
  have hb := List.all_eq_true.mp hcheck rows hrows
  rcases Bool.or_eq_true_iff.mp hb with hsmall | horbit
  · left
    have hp := of_decide_eq_true hsmall
    rw [computedPermanent_correct _ (normalizedRows_length (by omega) hrows)] at hp
    have he : A.permanent = (codeMatrix n rows).permanent :=
      (permanent_submatrix_equiv A σ τ).symm.trans (congrArg Matrix.permanent hform)
    exact he ▸ hp
  · right
    obtain ⟨rep, hrep, h⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp horbit)
    obtain ⟨σ', τ', h'⟩ := sortedOrbit_sound (hlen rep hrep) h
    refine ⟨rep, hrep, σ.symm.trans σ', τ.symm.trans τ', ?_⟩
    ext i j
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℕ => B (σ.symm i) (τ.symm j))
      (h'.trans hform.symm)
    simpa only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using he

private theorem codeMatrix_witness (k : Kind) : codeMatrix k.counts.order (rowCodes k) = witness k := by
  ext i j
  simp only [codeMatrix, witness, List.getD_eq_getElem?_getD, entry]
  cases ((rowCodes k)[i.val]?.getD 0).testBit j.val <;> rfl

/-- A regular matrix of order six has permanent at most 80 or is equivalent to E. -/
theorem regular_four_order_six (A : Matrix (Fin 6) (Fin 6) ℕ) (hA : RegularFour A) :
    A.permanent ≤ 80 ∨ ∃ σ τ : Equiv.Perm (Fin 6), (witness .e).submatrix σ τ = A := by
  have hc := checkSmallBlocks_sound (by decide : 4 ≤ 6) rowChoices_min_six
    (by simp; rfl) checked_six A hA
  rcases hc with hs | ⟨rep, hrep, σ, τ, h⟩
  · exact Or.inl hs
  · have he : rep = rowCodes .e := List.mem_singleton.mp hrep
    subst rep
    refine Or.inr ⟨σ, τ, ?_⟩
    exact (congrArg (fun B : Matrix (Fin 6) (Fin 6) ℕ => B.submatrix σ τ)
      (codeMatrix_witness .e)).symm.trans h

/-- A regular matrix of order seven has permanent at most 144 or is equivalent to F or G. -/
theorem regular_four_order_seven (A : Matrix (Fin 7) (Fin 7) ℕ) (hA : RegularFour A) :
    A.permanent ≤ 144 ∨
      (∃ σ τ : Equiv.Perm (Fin 7), (witness .f).submatrix σ τ = A) ∨
      (∃ σ τ : Equiv.Perm (Fin 7), (witness .g).submatrix σ τ = A) := by
  have hc := checkSmallBlocks_sound (by decide : 4 ≤ 7) rowChoices_min_seven
    (by simp; decide) checked_seven A hA
  rcases hc with hs | ⟨rep, hrep, σ, τ, h⟩
  · exact Or.inl hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrep
    rcases hrep with rfl | rfl
    · refine Or.inr (Or.inl ⟨σ, τ, ?_⟩)
      exact (congrArg (fun B : Matrix (Fin 7) (Fin 7) ℕ => B.submatrix σ τ)
        (codeMatrix_witness .f)).symm.trans h
    · refine Or.inr (Or.inr ⟨σ, τ, ?_⟩)
      exact (congrArg (fun B : Matrix (Fin 7) (Fin 7) ℕ => B.submatrix σ τ)
        (codeMatrix_witness .g)).symm.trans h

end Minc4
