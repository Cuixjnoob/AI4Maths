module

public import Minc4.Bregman
public import Minc4.PrefixWeights
public import Minc4.Witnesses

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

public section

open Equiv Finset
open scoped BigOperators Matrix

namespace Minc4

variable {n : ℕ}

/-- The number of neighbors of a column among the exposed rows. -/
def exposedDegree (A : Matrix (Fin n) (Fin n) ℕ) (rows : Finset (Fin n)) (j : Fin n) : ℕ :=
  ∑ i ∈ rows, A i j

def touchedColumns (A : Matrix (Fin n) (Fin n) ℕ) (rows : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => 0 < exposedDegree A rows j

def assignedColumns {rows : Finset (Fin n)} (assignment : rows ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map assignment

/-- An exposed assignment uses an edge at each exposed row and covers each column of exposed
degree four. -/
noncomputable def prefixAssignments (A : Matrix (Fin n) (Fin n) ℕ) (rows : Finset (Fin n)) :
    Finset (rows ↪ Fin n) := by
  classical
  letI : Fintype (rows ↪ Fin n) := Fintype.ofFinite _
  exact Finset.univ.filter (fun assignment => (∀ i : rows, A i (assignment i) = 1) ∧
    ∀ j, exposedDegree A rows j = 4 → j ∈ assignedColumns assignment)

@[simp] theorem mem_prefixAssignments {A : Matrix (Fin n) (Fin n) ℕ} {rows : Finset (Fin n)}
    {assignment : rows ↪ Fin n} : assignment ∈ prefixAssignments A rows ↔
      (∀ i : rows, A i (assignment i) = 1) ∧
        ∀ j, exposedDegree A rows j = 4 → j ∈ assignedColumns assignment := by
  unfold prefixAssignments
  simp

private def restrictRows (rows : Finset (Fin n)) (σ : Perm (Fin n)) : rows ↪ Fin n :=
  (Function.Embedding.subtype (fun i => i ∈ rows)).trans σ.toEmbedding

private theorem sum_unexposed_add_exposed (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    (rows : Finset (Fin n)) (j : Fin n) : (∑ i ∈ rowsᶜ, A i j) + exposedDegree A rows j = 4 := by
  rw [exposedDegree, Finset.sum_compl_add_sum, hA.2.2]

private theorem restrictRows_mem_prefixAssignments (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : RegularFour A) (rows : Finset (Fin n)) {σ : Perm (Fin n)}
    (hσ : σ ∈ perfectMatchings Aᵀ) : restrictRows rows σ ∈ prefixAssignments A rows := by
  rw [mem_prefixAssignments]
  have hEdges : ∀ i, A i (σ i) = 1 := mem_perfectMatchings.mp hσ
  refine ⟨fun i => hEdges i, fun j hj => ?_⟩
  let i := σ.symm j
  have hij : σ i = j := σ.apply_symm_apply j
  have hi : i ∈ rows := by
    by_contra hRow
    have hEntry : A i j = 1 := by simpa [hij] using hEdges i
    have hOne : A i j ≤ ∑ k ∈ rowsᶜ, A k j :=
      Finset.single_le_sum (f := fun k => A k j) (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr hRow)
    have hSum := sum_unexposed_add_exposed A hA rows j
    omega
  exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hij⟩

noncomputable section

private def remainingRows (rows : Finset (Fin n)) : Fin (n - rows.card) ≃ (rowsᶜ : Finset _) :=
  (Finset.equivFinOfCardEq (by simp [Finset.card_compl])).symm

private def remainingCols {rows : Finset (Fin n)} (assignment : rows ↪ Fin n) :
    Fin (n - rows.card) ≃ ((assignedColumns assignment)ᶜ : Finset _) :=
  (Finset.equivFinOfCardEq (by simp [assignedColumns, Finset.card_compl])).symm

/-- The square completion matrix after deleting the exposed rows and their assigned columns. -/
def prefixCompletionMatrix (A : Matrix (Fin n) (Fin n) ℕ) {rows : Finset (Fin n)}
    (assignment : rows ↪ Fin n) : Matrix (Fin (n - rows.card)) (Fin (n - rows.card)) ℕ :=
  A.submatrix (fun i => remainingRows rows i) (fun j => remainingCols assignment j)

private def splitFinset (s : Finset (Fin n)) : (s ⊕ (sᶜ : Finset _)) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl s) (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans
    (Equiv.Set.sumCompl (s : Set (Fin n)))

private def assignedColEquiv {rows : Finset (Fin n)} (assignment : rows ↪ Fin n) :
    rows ≃ assignedColumns assignment :=
  Equiv.ofBijective (fun i => ⟨assignment i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) (by
    refine ⟨fun i k h => assignment.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨j, hj⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, rfl⟩)

private def extendAssignment {rows : Finset (Fin n)} (assignment : rows ↪ Fin n)
    (τ : Perm (Fin (n - rows.card))) : Perm (Fin n) :=
  (splitFinset rows).symm.trans
    ((Equiv.sumCongr (assignedColEquiv assignment)
      ((remainingRows rows).symm.trans (τ.trans (remainingCols assignment)))).trans
      (splitFinset (assignedColumns assignment)))

private theorem extendAssignment_exposed {rows : Finset (Fin n)} (assignment : rows ↪ Fin n)
    (τ : Perm (Fin (n - rows.card))) (i : rows) : extendAssignment assignment τ i = assignment i := by
  have hi : (splitFinset rows).symm i = Sum.inl i := (Equiv.symm_apply_eq _).mpr rfl
  simp only [extendAssignment, Equiv.trans_apply, hi, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

private theorem extendAssignment_unexposed {rows : Finset (Fin n)} (assignment : rows ↪ Fin n)
    (τ : Perm (Fin (n - rows.card))) (i : Fin (n - rows.card)) :
    extendAssignment assignment τ (remainingRows rows i) = remainingCols assignment (τ i) := by
  have hi : (splitFinset rows).symm (remainingRows rows i) = Sum.inr (remainingRows rows i) :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [extendAssignment, Equiv.trans_apply, hi, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_apply_apply]
  rfl

private theorem extendAssignment_injective {rows : Finset (Fin n)} (assignment : rows ↪ Fin n) :
    Function.Injective (extendAssignment assignment) := by
  intro τ υ h
  ext i : 1
  apply (remainingCols assignment).injective
  apply Subtype.ext
  rw [← extendAssignment_unexposed assignment, ← extendAssignment_unexposed assignment, h]

private theorem exists_completion_of_restriction {rows : Finset (Fin n)} (assignment : rows ↪ Fin n)
    {σ : Perm (Fin n)} (hσ : restrictRows rows σ = assignment) :
    ∃ τ, extendAssignment assignment τ = σ := by
  have hAgrees (i : rows) : σ i = assignment i := DFunLike.congr_fun hσ i
  have hUnused (i : (rowsᶜ : Finset _)) : σ i ∈ (assignedColumns assignment)ᶜ := by
    apply Finset.mem_compl.mpr
    intro hAssigned
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hAssigned
    have hki : (k : Fin n) = i := σ.injective ((hAgrees k).trans hk)
    exact (Finset.mem_compl.mp i.prop) (hki ▸ k.prop)
  let τFun := fun i : Fin (n - rows.card) =>
    (remainingCols assignment).symm ⟨σ (remainingRows rows i), hUnused (remainingRows rows i)⟩
  have hτ (i : Fin (n - rows.card)) : (remainingCols assignment (τFun i) : Fin n) =
      σ (remainingRows rows i) := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hInj : Function.Injective τFun := by
    intro i k h
    apply (remainingRows rows).injective
    apply Subtype.ext
    apply σ.injective
    rw [← hτ, ← hτ, h]
  let τ := Equiv.ofBijective τFun hInj.bijective_of_finite
  refine ⟨τ, Equiv.ext (fun i => ?_)⟩
  by_cases hi : i ∈ rows
  · exact (extendAssignment_exposed assignment τ ⟨i, hi⟩).trans (hAgrees ⟨i, hi⟩).symm
  · obtain ⟨k, hk⟩ := (remainingRows rows).surjective ⟨i, Finset.mem_compl.mpr hi⟩
    have he : (remainingRows rows k : Fin n) = i := congrArg Subtype.val hk
    rw [← he, extendAssignment_unexposed]
    exact hτ k

private theorem mem_perfectMatchings_extend_iff (A : Matrix (Fin n) (Fin n) ℕ)
    {rows : Finset (Fin n)} (assignment : rows ↪ Fin n) (hAdj : ∀ i : rows, A i (assignment i) = 1)
    (τ : Perm (Fin (n - rows.card))) : extendAssignment assignment τ ∈ perfectMatchings Aᵀ ↔
      τ ∈ perfectMatchings (prefixCompletionMatrix A assignment)ᵀ := by
  rw [mem_perfectMatchings, mem_perfectMatchings]
  constructor
  · intro h j
    have he : A (remainingRows rows j) (extendAssignment assignment τ (remainingRows rows j)) = 1 :=
      h (remainingRows rows j)
    rw [extendAssignment_unexposed] at he
    exact he
  · intro h i
    change A i (extendAssignment assignment τ i) = 1
    by_cases hi : i ∈ rows
    · rw [extendAssignment_exposed assignment τ ⟨i, hi⟩]
      exact hAdj ⟨i, hi⟩
    · obtain ⟨k, hk⟩ := (remainingRows rows).surjective ⟨i, Finset.mem_compl.mpr hi⟩
      have he : (remainingRows rows k : Fin n) = i := congrArg Subtype.val hk
      rw [← he, extendAssignment_unexposed]
      exact h k

private theorem completionFiber_card (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    {rows : Finset (Fin n)} {assignment : rows ↪ Fin n} (hAssignment : assignment ∈ prefixAssignments A rows) :
    ((perfectMatchings Aᵀ).filter (fun σ => restrictRows rows σ = assignment)).card =
      (prefixCompletionMatrix A assignment).permanent := by
  classical
  rw [← Matrix.permanent_transpose (prefixCompletionMatrix A assignment),
    permanent_eq_card_perfectMatchings (prefixCompletionMatrix A assignment)ᵀ (fun _ _ => hA.1 _ _)]
  let hMatches := mem_perfectMatchings_extend_iff A assignment (mem_prefixAssignments.mp hAssignment).1
  symm
  refine Finset.card_nbij (extendAssignment assignment) ?_ (extendAssignment_injective assignment).injOn ?_
  · intro τ hτ
    refine Finset.mem_filter.mpr ⟨(hMatches τ).mpr hτ, ?_⟩
    ext i : 1
    exact extendAssignment_exposed assignment τ i
  · intro σ hσ
    obtain ⟨hPerfect, hRestriction⟩ := Finset.mem_filter.mp hσ
    obtain ⟨τ, hτ⟩ := exists_completion_of_restriction assignment hRestriction
    exact ⟨τ, (hMatches τ).mp (by rwa [hτ]), hτ⟩

/-- Partition the full matchings by their assignments on the exposed rows. Each fiber is counted
by the permanent of its completion matrix. -/
theorem permanent_eq_sum_prefix_completions (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    (rows : Finset (Fin n)) :
    A.permanent = ∑ assignment ∈ prefixAssignments A rows, (prefixCompletionMatrix A assignment).permanent := by
  classical
  rw [← Matrix.permanent_transpose A, permanent_eq_card_perfectMatchings Aᵀ (fun i j => hA.1 j i)]
  have hMaps : Set.MapsTo (restrictRows rows) (perfectMatchings Aᵀ) (prefixAssignments A rows) :=
    fun _ hσ => restrictRows_mem_prefixAssignments A hA rows hσ
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  exact Finset.sum_congr rfl (fun _ hAssignment => completionFiber_card A hA hAssignment)

private theorem completion_column_degree (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    {rows : Finset (Fin n)} (assignment : rows ↪ Fin n) (j : Fin (n - rows.card)) :
    (∑ i, prefixCompletionMatrix A assignment i j) =
      4 - exposedDegree A rows (remainingCols assignment j) := by
  calc
    (∑ i, prefixCompletionMatrix A assignment i j) =
        ∑ i : (rowsᶜ : Finset _), A i (remainingCols assignment j) :=
      Fintype.sum_equiv (remainingRows rows) _ _ (fun _ => rfl)
    _ = ∑ i ∈ rowsᶜ, A i (remainingCols assignment j) :=
      (Finset.sum_subtype rowsᶜ (fun _ => Iff.rfl) (fun i => A i (remainingCols assignment j))).symm
    _ = _ := by
      have h := sum_unexposed_add_exposed A hA rows (remainingCols assignment j)
      omega

private theorem assignedColumns_subset_touched (A : Matrix (Fin n) (Fin n) ℕ) {rows : Finset (Fin n)}
    {assignment : rows ↪ Fin n} (hAssignment : assignment ∈ prefixAssignments A rows) :
    assignedColumns assignment ⊆ touchedColumns A rows := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hEntry := (mem_prefixAssignments.mp hAssignment).1 i
  have hTerm : A i (assignment i) ≤ exposedDegree A rows (assignment i) :=
    Finset.single_le_sum (f := fun k => A k (assignment i)) (fun _ _ => Nat.zero_le _) i.prop
  omega

private theorem bregmanFactor_four : bregmanFactor 4 = rho := by
  norm_num [bregmanFactor, rho, Nat.factorial_succ, one_div]

private theorem prefixCompletion_permanent_le (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    {rows : Finset (Fin n)} {assignment : rows ↪ Fin n} (hAssignment : assignment ∈ prefixAssignments A rows) :
    ((prefixCompletionMatrix A assignment).permanent : ℝ) ≤
      rho ^ (n - (touchedColumns A rows).card) *
        ∏ j ∈ touchedColumns A rows \ assignedColumns assignment, bregmanFactor (4 - exposedDegree A rows j) := by
  let touched := touchedColumns A rows
  let used := assignedColumns assignment
  have hSubset : used ⊆ touched := assignedColumns_subset_touched A hAssignment
  have hUnion : touchedᶜ ∪ (touched \ used) = usedᶜ := by
    ext j
    by_cases hj : j ∈ touched
    · simp [hj]
    · have hn : j ∉ used := fun hu => hj (hSubset hu)
      simp [hj, hn]
  have hDisjoint : Disjoint touchedᶜ (touched \ used) :=
    Finset.disjoint_left.mpr (fun _ hu ht => (Finset.mem_compl.mp hu) (Finset.mem_sdiff.mp ht).1)
  have hUnusedProduct : (∏ j ∈ touchedᶜ, bregmanFactor (4 - exposedDegree A rows j)) =
      rho ^ (n - touched.card) := by
    calc
      (∏ j ∈ touchedᶜ, bregmanFactor (4 - exposedDegree A rows j)) = ∏ j ∈ touchedᶜ, rho := by
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hz : exposedDegree A rows j = 0 := Nat.eq_zero_of_not_pos (fun hp =>
          Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
        simpa only [hz, Nat.sub_zero] using bregmanFactor_four
      _ = _ := by simp [Finset.card_compl]
  calc
    ((prefixCompletionMatrix A assignment).permanent : ℝ) ≤
        ∏ j, bregmanFactor (∑ i, prefixCompletionMatrix A assignment i j) :=
      permanent_le_bregman _ (fun _ _ => hA.1 _ _)
    _ = ∏ j, bregmanFactor (4 - exposedDegree A rows (remainingCols assignment j)) := by
      simp_rw [completion_column_degree A hA]
    _ = ∏ j ∈ usedᶜ, bregmanFactor (4 - exposedDegree A rows j) := by
      rw [Finset.prod_subtype usedᶜ (fun _ => Iff.rfl)]
      exact Fintype.prod_equiv (remainingCols assignment) _ _ (fun _ => rfl)
    _ = _ := by rw [← hUnion, Finset.prod_union hDisjoint, hUnusedProduct]

/-- The exposed-row bound. The untouched columns contribute the common factor `rho^(n-c)`,
where `c` is the number of touched columns. The remaining factors come from unused touched columns. -/
theorem permanent_le_exposedRows (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    (rows : Finset (Fin n)) :
    (A.permanent : ℝ) ≤ rho ^ (n - (touchedColumns A rows).card) *
      ∑ assignment ∈ prefixAssignments A rows,
        ∏ j ∈ touchedColumns A rows \ assignedColumns assignment, bregmanFactor (4 - exposedDegree A rows j) := by
  calc
    (A.permanent : ℝ) =
        ∑ assignment ∈ prefixAssignments A rows, ((prefixCompletionMatrix A assignment).permanent : ℝ) := by
      exact_mod_cast permanent_eq_sum_prefix_completions A hA rows
    _ ≤ ∑ assignment ∈ prefixAssignments A rows, rho ^ (n - (touchedColumns A rows).card) *
          ∏ j ∈ touchedColumns A rows \ assignedColumns assignment, bregmanFactor (4 - exposedDegree A rows j) :=
      Finset.sum_le_sum (fun _ hAssignment => prefixCompletion_permanent_le A hA hAssignment)
    _ = _ := (Finset.mul_sum _ _ _).symm

private def unusedTouchedDegreeCount (A : Matrix (Fin n) (Fin n) ℕ) (rows used : Finset (Fin n))
    (degree : ℕ) : ℕ := ((touchedColumns A rows \ used).filter fun j => exposedDegree A rows j = degree).card

private theorem prefixFactors_eq_powers (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    {rows : Finset (Fin n)} {assignment : rows ↪ Fin n} (hAssignment : assignment ∈ prefixAssignments A rows) :
    (∏ j ∈ touchedColumns A rows \ assignedColumns assignment, bregmanFactor (4 - exposedDegree A rows j)) =
      Prefix.bThree ^ unusedTouchedDegreeCount A rows (assignedColumns assignment) 1 *
        Prefix.bTwo ^ unusedTouchedDegreeCount A rows (assignedColumns assignment) 2 := by
  let unused := touchedColumns A rows \ assignedColumns assignment
  calc
    (∏ j ∈ unused, bregmanFactor (4 - exposedDegree A rows j)) = ∏ j ∈ unused,
        (if exposedDegree A rows j = 1 then Prefix.bThree else 1) *
          (if exposedDegree A rows j = 2 then Prefix.bTwo else 1) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      obtain ⟨hTouched, hUnused⟩ := Finset.mem_sdiff.mp hj
      have hPos : 0 < exposedDegree A rows j := (Finset.mem_filter.mp hTouched).2
      have hNotFull : exposedDegree A rows j ≠ 4 := fun h => hUnused ((mem_prefixAssignments.mp hAssignment).2 j h)
      have hSum := sum_unexposed_add_exposed A hA rows j
      have hDegree : exposedDegree A rows j = 1 ∨ exposedDegree A rows j = 2 ∨ exposedDegree A rows j = 3 := by
        omega
      rcases hDegree with h | h | h <;>
        norm_num [h, bregmanFactor, Prefix.bThree, Prefix.bTwo, Nat.factorial_succ, one_div]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, unused, unusedTouchedDegreeCount]

/-- The pruning terms obtained by grouping the eligible assignments by their used column sets. -/
def prefixTerms (A : Matrix (Fin n) (Fin n) ℕ) (rows : Finset (Fin n)) : List Prefix.WeightTerm :=
  let assignments := prefixAssignments A rows
  ((assignments.image assignedColumns).toList).map fun used =>
    ⟨(assignments.filter fun assignment => assignedColumns assignment = used).card,
      unusedTouchedDegreeCount A rows used 1, unusedTouchedDegreeCount A rows used 2⟩

/-- The exact grouped weight agrees with the sum of completion weights before grouping. -/
theorem exactUpper_prefixTerms (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    (rows : Finset (Fin n)) : Prefix.exactUpper (prefixTerms A rows) =
      ∑ assignment ∈ prefixAssignments A rows,
        ∏ j ∈ touchedColumns A rows \ assignedColumns assignment, bregmanFactor (4 - exposedDegree A rows j) := by
  let assignments := prefixAssignments A rows
  let columnSets := assignments.image assignedColumns
  simp only [prefixTerms, Prefix.exactUpper, List.map_map, Function.comp_apply, Finset.sum_map_toList]
  calc
    _ = ∑ used ∈ columnSets, ∑ _ ∈ assignments.filter (fun assignment => assignedColumns assignment = used),
        ∏ j ∈ touchedColumns A rows \ used, bregmanFactor (4 - exposedDegree A rows j) := by
      refine Finset.sum_congr rfl (fun used hu => ?_)
      obtain ⟨assignment, hAssignment, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.sum_const, nsmul_eq_mul, prefixFactors_eq_powers A hA hAssignment]
    _ = _ := Finset.sum_fiberwise_of_maps_to' (fun _ hAssignment => Finset.mem_image_of_mem _ hAssignment)
      (fun used => ∏ j ∈ touchedColumns A rows \ used, bregmanFactor (4 - exposedDegree A rows j))

/-- An accepted integer comparison on the actual assignment counts gives the strict bound used
to prune every completion of a prefix. -/
theorem permanent_lt_of_integer_prune (A : Matrix (Fin n) (Fin n) ℕ) (hA : RegularFour A)
    (rows : Finset (Fin n)) (hTouched : 8 ≤ (touchedColumns A rows).card)
    (hPrune : Prefix.integerUpper (prefixTerms A rows) < Prefix.lowerThreshold ((touchedColumns A rows).card - 7)) :
    (A.permanent : ℝ) < 148 * rho ^ (n - 7) := by
  let c := (touchedColumns A rows).card
  have hc : c ≤ n := by simpa [c] using Finset.card_le_univ (touchedColumns A rows)
  calc
    (A.permanent : ℝ) ≤ rho ^ (n - c) * Prefix.exactUpper (prefixTerms A rows) := by
      rw [exactUpper_prefixTerms A hA rows]
      exact permanent_le_exposedRows A hA rows
    _ < rho ^ (n - c) * (148 * rho ^ (c - 7)) :=
      mul_lt_mul_of_pos_left (Prefix.integer_prune_sound _ _ hPrune) (pow_pos rho_pos _)
    _ = _ := by
      have hExp : n - c + (c - 7) = n - 7 := by omega
      rw [mul_left_comm (rho ^ (n - c)), ← pow_add, hExp]

end

end Minc4
