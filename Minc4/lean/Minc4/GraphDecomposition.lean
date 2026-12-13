module

public import Minc4.BlockPermanent
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Choose

public section

open scoped BigOperators

namespace Minc4

/-- The graph of the nonzero entries, with the row and column vertices disjoint. -/
@[expose] def bipartiteGraph {ι κ : Type*} (A : Matrix ι κ ℕ) : SimpleGraph (ι ⊕ κ) where
  Adj u v := match u, v with
    | .inl i, .inr j | .inr j, .inl i => A i j ≠ 0
    | _, _ => False
  symm.symm := by
    intro u v
    cases u <;> cases v <;> exact id
  loopless.irrefl := by
    intro u
    cases u <;> exact id

abbrev MatrixComponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :=
  (bipartiteGraph A).ConnectedComponent

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)

private abbrev rowComponent (i : Fin n) : MatrixComponent A :=
  (bipartiteGraph A).connectedComponentMk (.inl i)

private abbrev colComponent (j : Fin n) : MatrixComponent A :=
  (bipartiteGraph A).connectedComponentMk (.inr j)

private abbrev Rows (c : MatrixComponent A) := {i // rowComponent A i = c}
private abbrev Cols (c : MatrixComponent A) := {j // colComponent A j = c}

noncomputable section

local instance : Fintype (MatrixComponent A) := Fintype.ofFinite _
local instance : DecidableEq (MatrixComponent A) := Classical.decEq _
@[instance_reducible] private def fintypeRows (c : MatrixComponent A) : Fintype (Rows A c) :=
  Fintype.ofFinite _
@[instance_reducible] private def fintypeCols (c : MatrixComponent A) : Fintype (Cols A c) :=
  Fintype.ofFinite _
attribute [local instance] fintypeRows fintypeCols

private theorem entry_eq_zero_of_component_ne {i j : Fin n}
    (h : rowComponent A i ≠ colComponent A j) : A i j = 0 := by
  by_contra hentry
  exact h (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (bipartiteGraph A).Adj (.inl i) (.inr j) from hentry))

private theorem sum_component {f : Fin n → ℕ} {p : Fin n → Prop} [Fintype (Subtype p)]
    (hf : ∀ x, ¬p x → f x = 0) : (∑ x : Subtype p, f x) = ∑ x, f x := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f]
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => hf x (by simpa using hx))

private theorem rowSum_component (hA : RegularFour A) (c : MatrixComponent A) (i : Rows A c) :
    (∑ j : Cols A c, A i j) = 4 := by
  rw [sum_component, hA.2.1]
  intro j hj
  exact entry_eq_zero_of_component_ne A (by rwa [i.prop, ne_comm])

private theorem colSum_component (hA : RegularFour A) (c : MatrixComponent A) (j : Cols A c) :
    (∑ i : Rows A c, A i j) = 4 := by
  rw [sum_component (f := fun i => A i j), hA.2.2]
  intro i hi
  exact entry_eq_zero_of_component_ne A (by rwa [j.prop])

/-- Each component of a regular matrix has equally many row and column vertices. -/
def componentOrder (c : MatrixComponent A) : ℕ := Fintype.card (Rows A c)

private theorem cols_card_eq (hA : RegularFour A) (c : MatrixComponent A) :
    Fintype.card (Cols A c) = componentOrder A c :=
  (equal_card_of_degree_four (fun (i : Rows A c) (j : Cols A c) => A i j) (rowSum_component A hA c)
    (colSum_component A hA c)).symm

private def rowIndex (c : MatrixComponent A) : Fin (componentOrder A c) ≃ Rows A c :=
  (Fintype.equivFin (Rows A c)).symm

private def colIndex (hA : RegularFour A) (c : MatrixComponent A) :
    Fin (componentOrder A c) ≃ Cols A c :=
  (Fintype.equivFinOfCardEq (cols_card_eq A hA c)).symm

/-- The matrix induced by a component, after numbering its row and column vertices. -/
def componentMatrix (hA : RegularFour A) (c : MatrixComponent A) :
    Matrix (Fin (componentOrder A c)) (Fin (componentOrder A c)) ℕ :=
  A.submatrix (fun i => rowIndex A c i) (fun j => colIndex A hA c j)

theorem componentMatrix_regular (hA : RegularFour A) (c : MatrixComponent A) :
    RegularFour (componentMatrix A hA c) := by
  refine ⟨fun i j => hA.1 _ _, fun i => ?_, fun j => ?_⟩
  · rw [← rowSum_component A hA c (rowIndex A c i)]
    exact Fintype.sum_equiv (colIndex A hA c) _ _ (fun _ => rfl)
  · rw [← colSum_component A hA c (colIndex A hA c j)]
    exact Fintype.sum_equiv (rowIndex A c) _ _ (fun _ => rfl)

theorem componentMatrix_connected (hA : RegularFour A) (c : MatrixComponent A) :
    (bipartiteGraph (componentMatrix A hA c)).Connected := by
  let vertexEquiv : (_ ⊕ _) ≃ c :=
    (Equiv.sumCongr (rowIndex A c) (colIndex A hA c)).trans
      (Equiv.subtypeSum (p := fun v => v ∈ c)).symm
  let iso : bipartiteGraph (componentMatrix A hA c) ≃g c.toSimpleGraph :=
    ⟨vertexEquiv, by rintro (i | j) (i' | j') <;> rfl⟩
  exact iso.connected_iff.mpr c.connected_toSimpleGraph

theorem componentOrder_ge_four (hA : RegularFour A) (c : MatrixComponent A) :
    4 ≤ componentOrder A c := by
  obtain ⟨i | i⟩ := (componentMatrix_connected A hA c).nonempty <;>
    calc
      4 = ∑ j, componentMatrix A hA c i j := ((componentMatrix_regular A hA c).2.1 i).symm
      _ ≤ ∑ _ : Fin (componentOrder A c), 1 :=
        Finset.sum_le_sum (fun j _ => (componentMatrix_regular A hA c).1 i j)
      _ = componentOrder A c := by simp

private def rowRelabel : (Σ c : MatrixComponent A, Fin (componentOrder A c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (rowIndex A)).trans (Equiv.sigmaFiberEquiv (rowComponent A))

private def colRelabel (hA : RegularFour A) :
    (Σ c : MatrixComponent A, Fin (componentOrder A c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (colIndex A hA)).trans (Equiv.sigmaFiberEquiv (colComponent A))

private theorem graphBlockForm (hA : RegularFour A) :
    A.submatrix (rowRelabel A) (colRelabel A hA) = Matrix.blockDiagonal' (componentMatrix A hA) := by
  classical
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases h : c = d
  · subst d
    exact (Matrix.blockDiagonal'_apply_eq (componentMatrix A hA) c i j).symm
  · rw [Matrix.blockDiagonal'_apply_ne (componentMatrix A hA) i j h]
    apply entry_eq_zero_of_component_ne A
    change rowComponent A (rowIndex A c i) ≠ colComponent A (colIndex A hA d j)
    simpa only [(rowIndex A c i).prop, (colIndex A hA d j).prop] using h

theorem permanent_eq_prod_components (hA : RegularFour A) [Fintype (MatrixComponent A)] :
    A.permanent = ∏ c, (componentMatrix A hA c).permanent := by
  classical
  rw [← permanent_submatrix_equiv A (rowRelabel A) (colRelabel A hA), graphBlockForm,
    permanent_blockDiagonal]

/-- An ideal label identifies the matrix itself up to independent row and column permutations. -/
@[expose] def Block.RealizedBy : (b : Block) → Matrix (Fin b.order) (Fin b.order) ℕ → Prop
  | .ideal k, B => ∃ row col : Equiv.Perm (Fin k.counts.order), B.submatrix row col = witness k
  | .other _ _, _ => True

/-- Any classification of the connected regular matrices gives a certified block decomposition
of an arbitrary regular matrix. Ideal labels retain their row and column equivalences. -/
theorem exists_valid_component_decomposition (hA : RegularFour A)
    (classify : ∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ),
      4 ≤ m → RegularFour B → (bipartiteGraph B).Connected →
      ∃ b : Block, ∃ h : b.order = m, b.Valid ∧ B.permanent = b.value ∧
        b.RealizedBy (B.submatrix (finCongr h) (finCongr h))) :
    ∃ bs : List Block, ∃ D : MatrixDecomposition A bs, AllValid bs ∧
      ∀ i : Fin bs.length, (bs[i]).RealizedBy (D.blocks i) := by
  classical
  have classified (c : MatrixComponent A) := classify (componentMatrix A hA c)
    (componentOrder_ge_four A hA c) (componentMatrix_regular A hA c)
    (componentMatrix_connected A hA c)
  choose label hSize hValid hValue hShape using classified
  let components := (Fintype.equivFin (MatrixComponent A)).symm
  let bs := List.ofFn (label ∘ components)
  let index : Fin bs.length ≃ MatrixComponent A := (finCongr List.length_ofFn).trans components
  have hLabel (i : Fin bs.length) : bs[i] = label (index i) := by
    simp [bs, index]
    rfl
  have hOrder (i : Fin bs.length) : (bs[i]).order = componentOrder A (index i) :=
    (congrArg Block.order (hLabel i)).trans (hSize (index i))
  let relabel : BlockIndex bs ≃ (Σ c : MatrixComponent A, Fin (componentOrder A c)) :=
    Equiv.sigmaCongr index (fun i => finCongr (hOrder i))
  let blocks (i : Fin bs.length) : Matrix (Fin (bs[i]).order) (Fin (bs[i]).order) ℕ :=
    (componentMatrix A hA (index i)).submatrix (finCongr (hOrder i)) (finCongr (hOrder i))
  have diagonal : A.submatrix (relabel.trans (rowRelabel A)) (relabel.trans (colRelabel A hA)) =
      Matrix.blockDiagonal' blocks := by
    ext ⟨i, x⟩ ⟨j, y⟩
    change (A.submatrix (rowRelabel A) (colRelabel A hA)) (relabel ⟨i, x⟩) (relabel ⟨j, y⟩) = _
    rw [graphBlockForm]
    change Matrix.blockDiagonal' (componentMatrix A hA) ⟨index i, finCongr (hOrder i) x⟩
      ⟨index j, finCongr (hOrder j) y⟩ = _
    by_cases h : i = j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (index.injective.ne h),
        Matrix.blockDiagonal'_apply_ne _ _ _ h]
  have values (i : Fin bs.length) : (blocks i).permanent = (bs[i]).value := by
    change ((componentMatrix A hA (index i)).submatrix (finCongr (hOrder i))
      (finCongr (hOrder i))).permanent = _
    rw [permanent_submatrix_equiv, hLabel, hValue]
  refine ⟨bs, ⟨blocks, relabel.trans (rowRelabel A), relabel.trans (colRelabel A hA), diagonal,
    values⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact hValid (components i)
  · intro i
    have transfer (b : Block) (hb : b = label (index i)) (hm : b.order = componentOrder A (index i)) :
        b.RealizedBy ((componentMatrix A hA (index i)).submatrix (finCongr hm) (finCongr hm)) := by
      subst b
      exact hShape (index i)
    exact transfer _ (hLabel i) (hOrder i)

end

end Minc4
