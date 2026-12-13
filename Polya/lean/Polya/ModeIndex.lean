module

public import Polya.Cylinders
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Tactic

open Finset

public section

namespace Polya

/-- The signed form on finitely supported coefficients of separated modes. -/
def modeForm {α : Type*} (gap : α → ℝ) (v : α →₀ ℝ) : ℝ :=
  v.sum fun i x ↦ gap i * x ^ 2

private theorem finite_of_coordinates {α : Type*} (s : Finset α)
    (V : Submodule ℝ (α →₀ ℝ))
    (h : ∀ v : V, (∀ i ∈ s, v.val i = 0) → v = 0) :
    Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ s.card := by
  let eval : V →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v i ↦ v.val i
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  have hi : Function.Injective eval := by
    intro v w he
    refine sub_eq_zero.mp (h (v - w) ?_)
    intro i hi
    have hcoord : v.val i = w.val i := congrFun he ⟨i, hi⟩
    change (v.val - w.val) i = 0
    rw [Finsupp.sub_apply, hcoord, sub_self]
  refine ⟨Module.Finite.of_injective eval hi, ?_⟩
  simpa [Module.finrank_pi_fintype] using (LinearMap.finrank_le_finrank_of_injective hi)

private theorem finrank_supported_finset {α : Type*} (s : Finset α) :
    Module.finrank ℝ (Finsupp.supported ℝ ℝ (s : Set α)) = s.card := by
  rw [(Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (s : Set α)).finrank_eq]
  simp [Module.finrank_finsupp_self]

/-- The inclusive index counts all the nonnegative diagonal entries. -/
theorem modeForm_nonnegative_index {α : Type*} (gap : α → ℝ) (s : Finset α)
    (hon : ∀ i ∈ s, 0 ≤ gap i) (hoff : ∀ i ∉ s, gap i < 0) :
    (∃ V : Submodule ℝ (α →₀ ℝ), Module.finrank ℝ V = s.card ∧
      ∀ v : V, 0 ≤ modeForm gap v.val) ∧
    (∀ V : Submodule ℝ (α →₀ ℝ), (∀ v : V, 0 ≤ modeForm gap v.val) →
      Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ s.card) := by
  constructor
  · refine ⟨Finsupp.supported ℝ ℝ (s : Set α), finrank_supported_finset s, ?_⟩
    intro v
    apply sum_nonneg
    intro i hi
    have hs := (Finsupp.mem_supported ℝ v.val).mp v.property hi
    exact mul_nonneg (hon i hs) (sq_nonneg _)
  · intro V hV
    apply finite_of_coordinates s V
    intro v hv
    by_contra hne
    have hnonzero : v.val ≠ 0 := fun he ↦ hne (Subtype.ext he)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hnonzero
    have hout (j : α) (hj : j ∈ v.val.support) : j ∉ s :=
      fun hs ↦ (Finsupp.mem_support_iff.mp hj) (hv j hs)
    have hneg : modeForm gap v.val < 0 :=
      sum_neg' (fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg (hoff j (hout j hj)).le (sq_nonneg _))
        ⟨i, hi, mul_neg_of_neg_of_pos (hoff i (hout i hi))
          (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩
    exact (not_lt_of_ge (hV v)) hneg

/-- The strict index counts the positive diagonal entries, excluding zeros. -/
theorem modeForm_positive_index {α : Type*} (gap : α → ℝ) (s : Finset α)
    (hon : ∀ i ∈ s, 0 < gap i) (hoff : ∀ i ∉ s, gap i ≤ 0) :
    (∃ V : Submodule ℝ (α →₀ ℝ), Module.finrank ℝ V = s.card ∧
      ∀ v : V, v ≠ 0 → 0 < modeForm gap v.val) ∧
    (∀ V : Submodule ℝ (α →₀ ℝ), (∀ v : V, v ≠ 0 → 0 < modeForm gap v.val) →
      Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ s.card) := by
  constructor
  · refine ⟨Finsupp.supported ℝ ℝ (s : Set α), finrank_supported_finset s, ?_⟩
    intro v hv
    have hnonzero : v.val ≠ 0 := fun he ↦ hv (Subtype.ext he)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hnonzero
    have hpos (j : α) (hj : j ∈ v.val.support) : 0 < gap j * v.val j ^ 2 := by
      have hs := (Finsupp.mem_supported ℝ v.val).mp v.property hj
      exact mul_pos (hon j hs) (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    exact sum_pos' (fun j hj ↦ (hpos j hj).le) ⟨i, hi, hpos i hi⟩
  · intro V hV
    apply finite_of_coordinates s V
    intro v hv
    by_contra hne
    have hle : modeForm gap v.val ≤ 0 := sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg
        (hoff j (fun hs ↦ (Finsupp.mem_support_iff.mp hj) (hv j hs))) (sq_nonneg _)
    exact (not_lt_of_ge hle) (hV v hne)

variable {ι : Type*} [Fintype ι]

/-- Dirichlet modes have a positive longitudinal index. -/
noncomputable def dirichletModeGap (base : ι → ℝ) (E a : ℝ) (p : ι × {j : ℕ // 0 < j}) : ℝ :=
  E - base p.1 - ((p.2.val : ℝ) / a) ^ 2

/-- Neumann modes may have zero longitudinal index. -/
noncomputable def neumannModeGap (base : ι → ℝ) (E a : ℝ) (p : ι × ℕ) : ℝ :=
  E - base p.1 - ((p.2 : ℝ) / a) ^ 2

/-- For separated Dirichlet coefficients, the maximum dimension of a
nonnegative subspace equals the inclusive product count. -/
theorem dirichlet_mode_index (base : ι → ℝ) (E : ℝ) {a : ℝ} (ha : 0 < a) :
    (∃ V : Submodule ℝ ((ι × {j : ℕ // 0 < j}) →₀ ℝ),
      Module.finrank ℝ V = dirichletCount base E a ∧
        ∀ v : V, 0 ≤ modeForm (dirichletModeGap base E a) v.val) ∧
    (∀ V : Submodule ℝ ((ι × {j : ℕ // 0 < j}) →₀ ℝ),
      (∀ v : V, 0 ≤ modeForm (dirichletModeGap base E a) v.val) →
        Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ dirichletCount base E a) := by
  classical
  let modes (i : ι) := dirichletModes a (E - base i)
  let good : Finset (ι × {j : ℕ // 0 < j}) :=
    univ.biUnion fun i ↦ ((modes i).subtype (0 < ·)).image (i, ·)
  have hmem (p : ι × {j : ℕ // 0 < j}) : p ∈ good ↔ 0 ≤ dirichletModeGap base E a p := by
    rcases p with ⟨i, j⟩
    simp [good, modes, dirichletModeGap, mem_dirichletModes ha, j.property, sub_nonneg]
  have hc (i : ι) : ((modes i).subtype (0 < ·)).card = (modes i).card := by
    rw [card_subtype, filter_eq_self.mpr]
    intro j hj
    exact ((mem_dirichletModes ha j).mp hj).1
  have hcard : good.card = dirichletCount base E a := by
    unfold good dirichletCount
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i _
      rw [card_image_of_injective _ (Prod.mk_right_injective i), hc]
    · intro i _ k _ hik
      refine disjoint_left.mpr fun p hp hq ↦ ?_
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      obtain ⟨l, _, hl⟩ := mem_image.mp hq
      exact hik ((congrArg Prod.fst hj).trans (congrArg Prod.fst hl).symm)
  rw [← hcard]
  exact modeForm_nonnegative_index _ good (fun p hp ↦ (hmem p).mp hp)
    (fun p hp ↦ lt_of_not_ge ((hmem p).not.mp hp))

/-- For separated Neumann coefficients, the maximum dimension of a positive
subspace equals the strict product count. -/
theorem neumann_mode_index (base : ι → ℝ) (E : ℝ) {a : ℝ} (ha : 0 < a) :
    (∃ V : Submodule ℝ ((ι × ℕ) →₀ ℝ), Module.finrank ℝ V = neumannCount base E a ∧
      ∀ v : V, v ≠ 0 → 0 < modeForm (neumannModeGap base E a) v.val) ∧
    (∀ V : Submodule ℝ ((ι × ℕ) →₀ ℝ),
      (∀ v : V, v ≠ 0 → 0 < modeForm (neumannModeGap base E a) v.val) →
        Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ neumannCount base E a) := by
  classical
  let good : Finset (ι × ℕ) :=
    univ.biUnion fun i ↦ (neumannModes a (E - base i)).image (i, ·)
  have hmem (p : ι × ℕ) : p ∈ good ↔ 0 < neumannModeGap base E a p := by
    rcases p with ⟨i, j⟩
    simp [good, neumannModeGap, mem_neumannModes ha, sub_pos]
  have hcard : good.card = neumannCount base E a := by
    unfold good neumannCount
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i _
      exact card_image_of_injective _ (Prod.mk_right_injective i)
    · intro i _ k _ hik
      refine disjoint_left.mpr fun p hp hq ↦ ?_
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      obtain ⟨l, _, hl⟩ := mem_image.mp hq
      exact hik ((congrArg Prod.fst hj).trans (congrArg Prod.fst hl).symm)
  rw [← hcard]
  exact modeForm_positive_index _ good (fun p hp ↦ (hmem p).mp hp)
    (fun p hp ↦ le_of_not_gt ((hmem p).not.mp hp))

end Polya
