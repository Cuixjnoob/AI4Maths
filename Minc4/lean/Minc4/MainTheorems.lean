module

public import Minc4.GraphDecomposition
public import Minc4.LargeComponents
public import Minc4.SmallBlocks

public section

namespace Minc4

/-- The two remaining connected-component estimates needed by the global
classification. The prefix calculation in the manuscript supplies them. -/
structure ConnectedBounds : Prop where
  orderEight : ∀ (B : Matrix (Fin 8) (Fin 8) ℕ), RegularFour B →
    (bipartiteGraph B).Connected → B.permanent ≤ 360
  largeOrder : ∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ), 9 ≤ m → RegularFour B →
    (bipartiteGraph B).Connected → (B.permanent : ℝ) < 148 * rho ^ (m - 7)

private theorem ideal_classification (k : Kind)
    (B : Matrix (Fin k.counts.order) (Fin k.counts.order) ℕ)
    (he : ∃ row col : Equiv.Perm (Fin k.counts.order), B.submatrix row col = witness k) :
    ∃ b : Block, ∃ h : b.order = k.counts.order, b.Valid ∧
      B.permanent = b.value ∧ b.RealizedBy (B.submatrix (finCongr h) (finCongr h)) := by
  obtain ⟨row, col, heq⟩ := he
  refine ⟨.ideal k, rfl, trivial, ?_, ?_⟩
  · rw [← permanent_submatrix_equiv B row col, heq]
    exact witness_permanent k
  · simp [Block.RealizedBy]
    exact ⟨row, col, heq⟩

private theorem to_witness {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    {row col : Equiv.Perm (Fin n)} (h : A.submatrix row col = B) :
    B.submatrix row.symm col.symm = A := by
  ext i j
  have he := congrFun (congrFun h (row.symm i)) (col.symm j)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using he.symm

private theorem classify_connected (bounds : ConnectedBounds) {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℕ) (hm : 4 ≤ m) (hB : RegularFour B)
    (hc : (bipartiteGraph B).Connected) :
    ∃ b : Block, ∃ h : b.order = m, b.Valid ∧
      B.permanent = b.value ∧ b.RealizedBy (B.submatrix (finCongr h) (finCongr h)) := by
  have cases_m : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ 9 ≤ m := by omega
  rcases cases_m with rfl | rfl | rfl | rfl | rfl | hlarge
  · exact ideal_classification .j B
      ⟨Equiv.refl _, Equiv.refl _, regular_four_order_four B hB⟩
  · obtain ⟨col, he⟩ := regular_four_order_five B hB
    exact ideal_classification .d B ⟨Equiv.refl _, col, he⟩
  · rcases regular_four_order_six B hB with h | ⟨row, col, he⟩
    · exact ⟨.other 6 B.permanent, rfl, valid_of_smaller_six h, rfl, by simp [Block.RealizedBy]⟩
    · exact ideal_classification .e B ⟨row.symm, col.symm, to_witness he⟩
  · rcases regular_four_order_seven B hB with h | ⟨row, col, he⟩ | ⟨row, col, he⟩
    · exact ⟨.other 7 B.permanent, rfl, valid_of_smaller_seven h, rfl, by simp [Block.RealizedBy]⟩
    · exact ideal_classification .f B ⟨row.symm, col.symm, to_witness he⟩
    · exact ideal_classification .g B ⟨row.symm, col.symm, to_witness he⟩
  · exact ⟨.other 8 B.permanent, rfl, valid_of_order_eight (bounds.orderEight B hB hc),
      rfl, by simp [Block.RealizedBy]⟩
  · exact ⟨.other m B.permanent, rfl,
      valid_of_large_component hlarge (bounds.largeOrder B hlarge hB hc), rfl, by simp [Block.RealizedBy]⟩

/-- Produce the classified decomposition directly from a regular matrix. -/
theorem regular_four_decomposition (bounds : ConnectedBounds)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : RegularFour A) :
    ∃ bs : List Block, ∃ D : MatrixDecomposition A bs, AllValid bs ∧
      ∀ i : Fin bs.length, bs[i].RealizedBy (D.blocks i) :=
  exists_valid_component_decomposition A hA (classify_connected bounds)

theorem regular_four_maximum_le (bounds : ConnectedBounds)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : RegularFour A) :
    A.permanent ≤ optimum n := by
  obtain ⟨_, D, hv, _⟩ := regular_four_decomposition bounds hA
  exact D.maximum_le hv

theorem regular_four_gap_le (bounds : ConnectedBounds)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : RegularFour A)
    (hne : A.permanent ≠ optimum n) :
    451 * A.permanent ≤ 444 * optimum n := by
  obtain ⟨_, D, hv, _⟩ := regular_four_decomposition bounds hA
  exact D.gap_le hv hne

theorem regular_four_maximum_eq_iff (bounds : ConnectedBounds)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : RegularFour A) :
    A.permanent = optimum n ↔
      ∃ bs : List Block, ∃ D : MatrixDecomposition A bs,
        AllIdeal bs ∧ (complete bs).Normal ∧ ∀ i : Fin bs.length, bs[i].RealizedBy (D.blocks i) := by
  constructor
  · intro he
    obtain ⟨bs, D, hv, hr⟩ := regular_four_decomposition bounds hA
    obtain ⟨hi, hn⟩ := (D.maximum_eq_iff hv).mp he
    exact ⟨bs, D, hi, hn, hr⟩
  · rintro ⟨bs, D, hi, hn, _⟩
    have hv : AllValid bs := fun b hb ↦ by cases b <;> first | trivial | exact (hi _ hb).elim
    exact (D.maximum_eq_iff hv).mpr ⟨hi, hn⟩

theorem regular_four_gap_eq_iff (bounds : ConnectedBounds)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : RegularFour A) :
    451 * A.permanent = 444 * optimum n ↔
      ∃ bs : List Block, ∃ D : MatrixDecomposition A bs,
        AllIdeal bs ∧ (complete bs).Near ∧ ∀ i : Fin bs.length, bs[i].RealizedBy (D.blocks i) := by
  constructor
  · intro he
    obtain ⟨bs, D, hv, hr⟩ := regular_four_decomposition bounds hA
    obtain ⟨hi, hn⟩ := (D.gap_eq_iff hv).mp he
    exact ⟨bs, D, hi, hn, hr⟩
  · rintro ⟨bs, D, hi, hn, _⟩
    have hv : AllValid bs := fun b hb ↦ by cases b <;> first | trivial | exact (hi _ hb).elim
    exact (D.gap_eq_iff hv).mpr ⟨hi, hn⟩

end Minc4
