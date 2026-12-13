module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

open Finset
open scoped BigOperators

public section

namespace Polya

/-- Positive integer indices whose longitudinal energy is at most `gap`. -/
noncomputable def dirichletModes (a gap : ℝ) : Finset ℕ :=
  Ico 1 (⌊a * Real.sqrt gap⌋₊ + 1)

/-- Nonnegative integer indices whose longitudinal energy is strictly below `gap`. -/
noncomputable def neumannModes (a gap : ℝ) : Finset ℕ :=
  range ⌈a * Real.sqrt gap⌉₊

theorem mem_dirichletModes {a gap : ℝ} (ha : 0 < a) (j : ℕ) :
    j ∈ dirichletModes a gap ↔ 0 < j ∧ ((j : ℝ) / a) ^ 2 ≤ gap := by
  rw [dirichletModes, mem_Ico, Nat.lt_succ_iff, ← Nat.succ_le_iff]
  constructor <;> rintro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩
  · exact (Real.le_sqrt' (div_pos (by exact_mod_cast hj) ha)).mp
      ((div_le_iff₀ ha).mpr (by simpa only [mul_comm] using
        (Nat.le_floor_iff' (Nat.ne_of_gt (show 0 < j from hj))).mp h))
  · apply (Nat.le_floor_iff' (Nat.ne_of_gt (show 0 < j from hj))).mpr
    rw [mul_comm a (Real.sqrt gap), ← div_le_iff₀ ha]
    exact (Real.le_sqrt' (div_pos (by exact_mod_cast hj) ha)).mpr h

theorem mem_neumannModes {a gap : ℝ} (ha : 0 < a) (j : ℕ) :
    j ∈ neumannModes a gap ↔ ((j : ℝ) / a) ^ 2 < gap := by
  rw [neumannModes, mem_range, Nat.lt_ceil, mul_comm a (Real.sqrt gap), ← div_lt_iff₀ ha,
    Real.lt_sqrt (div_nonneg (Nat.cast_nonneg j) ha.le)]

variable {ι : Type*} [Fintype ι]

/-- The half-order Riesz sum for a finite list of transverse energies, with
multiplicity encoded by `ι`. Square roots of nonpositive gaps are zero. -/
noncomputable def halfOrder (eigenvalues : ι → ℝ) (E : ℝ) : ℝ :=
  ∑ i, Real.sqrt (E - eigenvalues i)

@[expose] noncomputable def dirichletCount (eigenvalues : ι → ℝ) (E a : ℝ) : ℕ :=
  ∑ i, (dirichletModes a (E - eigenvalues i)).card

@[expose] noncomputable def neumannCount (eigenvalues : ι → ℝ) (E a : ℝ) : ℕ :=
  ∑ i, (neumannModes a (E - eigenvalues i)).card

/-- Both rounding errors are less than or equal to the number of transverse
entries, uniformly in the interval scale `a`. -/
theorem dirichlet_rounding (eigenvalues : ι → ℝ) (E : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (dirichletCount eigenvalues E a : ℝ) ≤ a * halfOrder eigenvalues E ∧
      a * halfOrder eigenvalues E ≤ (dirichletCount eigenvalues E a : ℝ) + Fintype.card ι := by
  simp only [dirichletCount, dirichletModes, Nat.card_Ico, Nat.add_sub_cancel,
    Nat.cast_sum, halfOrder, mul_sum]
  constructor
  · exact sum_le_sum (fun _ _ ↦ Nat.floor_le (by positivity))
  · have hc : (∑ _ : ι, (1 : ℝ)) = (Fintype.card ι : ℝ) := by simp
    rw [← hc, ← sum_add_distrib]
    exact sum_le_sum (fun _ _ ↦ (Nat.lt_floor_add_one _).le)

theorem neumann_rounding (eigenvalues : ι → ℝ) (E : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    a * halfOrder eigenvalues E ≤ (neumannCount eigenvalues E a : ℝ) ∧
      (neumannCount eigenvalues E a : ℝ) ≤ a * halfOrder eigenvalues E + Fintype.card ι := by
  simp only [neumannCount, neumannModes, card_range, Nat.cast_sum, halfOrder, mul_sum]
  constructor
  · exact sum_le_sum (fun _ _ ↦ Nat.le_ceil _)
  · have hc : (∑ _ : ι, (1 : ℝ)) = (Fintype.card ι : ℝ) := by simp
    rw [← hc, ← sum_add_distrib]
    exact sum_le_sum (fun _ _ ↦ (Nat.ceil_lt_add_one (by positivity)).le)

/-- For a fixed transverse spectrum the half-order upper bound is equivalent
to the inclusive Dirichlet count bound for every positive interval scale. -/
theorem dirichletCount_all_scales_iff (eigenvalues : ι → ℝ) (E W : ℝ) :
    (∀ a : ℝ, 0 < a → (dirichletCount eigenvalues E a : ℝ) ≤ a * W) ↔
      halfOrder eigenvalues E ≤ W := by
  constructor
  · intro h
    by_contra! hbad
    let a := ((Fintype.card ι : ℝ) + 1) / (halfOrder eigenvalues E - W)
    have ha : 0 < a := div_pos (by positivity) (sub_pos.mpr hbad)
    have hg : a * (halfOrder eigenvalues E - W) = (Fintype.card ι : ℝ) + 1 :=
      div_mul_cancel₀ _ (sub_pos.mpr hbad).ne'
    have hb := (dirichlet_rounding eigenvalues E ha.le).2
    linarith [h a ha]
  · intro h a ha
    exact (dirichlet_rounding eigenvalues E ha.le).1.trans (mul_le_mul_of_nonneg_left h ha.le)

/-- The strict Neumann cutoff gives the corresponding lower-count equivalence. -/
theorem neumannCount_all_scales_iff (eigenvalues : ι → ℝ) (E W : ℝ) :
    (∀ a : ℝ, 0 < a → a * W ≤ (neumannCount eigenvalues E a : ℝ)) ↔
      W ≤ halfOrder eigenvalues E := by
  constructor
  · intro h
    by_contra! hbad
    let a := ((Fintype.card ι : ℝ) + 1) / (W - halfOrder eigenvalues E)
    have ha : 0 < a := div_pos (by positivity) (sub_pos.mpr hbad)
    have hg : a * (W - halfOrder eigenvalues E) = (Fintype.card ι : ℝ) + 1 :=
      div_mul_cancel₀ _ (sub_pos.mpr hbad).ne'
    have hb := (neumann_rounding eigenvalues E ha.le).2
    linarith [h a ha]
  · intro h a ha
    exact (mul_le_mul_of_nonneg_left h ha.le).trans (neumann_rounding eigenvalues E ha.le).1

theorem dirichletCount_lt (eigenvalues : ι → ℝ) (E W : ℝ) {a : ℝ} (ha : 0 < a)
    (h : halfOrder eigenvalues E < W) :
    (dirichletCount eigenvalues E a : ℝ) < a * W :=
  (dirichlet_rounding eigenvalues E ha.le).1.trans_lt (mul_lt_mul_of_pos_left h ha)

theorem lt_neumannCount (eigenvalues : ι → ℝ) (E W : ℝ) {a : ℝ} (ha : 0 < a)
    (h : W < halfOrder eigenvalues E) :
    a * W < (neumannCount eigenvalues E a : ℝ) :=
  (mul_lt_mul_of_pos_left h ha).trans_le (neumann_rounding eigenvalues E ha.le).1

end Polya
