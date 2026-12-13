module

public import Filliman.Deficit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

open Finset MeasureTheory

public section

namespace Filliman

variable {ι : Type*} [Fintype ι]

/-- Cone integral in an orthonormal basis indexed by the blocks, whose
coordinates of the lifted all-ones vector are square roots of the block sizes. -/
noncomputable def blockIntegral (m : ι → ℕ) : ℝ :=
  ∫ x : ι → ℝ in Set.univ.pi (fun _ ↦ Set.Ici 0),
    Real.exp (-∑ i, Real.sqrt (m i : ℝ) * x i)

theorem block_integral_formula (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    blockIntegral m = 1 / Real.sqrt (↑(∏ i, m i) : ℝ) := by
  classical
  unfold blockIntegral
  simp_rw [← sum_neg_distrib, ← neg_mul, Real.exp_sum]
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ici 0))
    (fun i x ↦ Real.exp (-Real.sqrt (m i : ℝ) * x))]
  push_cast
  rw [Real.sqrt_prod univ (fun i _ ↦ Nat.cast_nonneg' (α := ℝ) (m i))]
  simp_rw [one_div, ← prod_inv_distrib]
  apply prod_congr rfl
  intro i _
  have h : (0 : ℝ) < Real.sqrt (m i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm i)
  change (∫ x : ℝ in Set.Ici 0, Real.exp (-Real.sqrt (m i : ℝ) * x)) = _
  rw [← restrict_Ioi_eq_restrict_Ici, integral_exp_mul_Ioi (neg_lt_zero.mpr h)]
  simp

/-- The cone integral over block models equals the proposed minimum exactly
for balanced sizes. The statement covers all positive block sizes. -/
theorem balanced_block_integral (m : ι → ℕ) (q r : ℕ)
    (hq : 0 < q) (hr : r ≤ Fintype.card ι) (hm : ∀ i, 0 < m i)
    (hs : ∑ i, m i = q * Fintype.card ι + r) :
    1 / Real.sqrt (balancedConstant q (Fintype.card ι) r : ℝ) ≤ blockIntegral m ∧
    (blockIntegral m = 1 / Real.sqrt (balancedConstant q (Fintype.card ι) r : ℝ) ↔
      ∀ i, m i = q ∨ m i = q + 1) := by
  let M := balancedConstant q (Fintype.card ι) r
  have hM : 0 < M := by unfold M balancedConstant; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hmp : 0 < ∏ i, m i := prod_pos fun i _ ↦ hm i
  have hmp' : (0 : ℝ) < (↑(∏ i, m i) : ℝ) := by exact_mod_cast hmp
  obtain ⟨hb, he⟩ := balanced_product m q r hq hr hm hs
  change (∏ i, m i) ≤ M at hb
  change ((∏ i, m i) = M ↔ _) at he
  have hb' : (↑(∏ i, m i) : ℝ) ≤ M := by exact_mod_cast hb
  have hsqrt := Real.sqrt_pos.mpr hmp'
  rw [block_integral_formula m hm]
  refine ⟨one_div_le_one_div_of_le hsqrt (Real.sqrt_le_sqrt hb'), ?_⟩
  rw [← he, one_div, one_div]
  constructor
  · intro H
    have H' := congrArg (fun x : ℝ ↦ (x⁻¹)^2) H
    change ((Real.sqrt (↑(∏ i, m i) : ℝ))⁻¹⁻¹)^2 = ((Real.sqrt (M : ℝ))⁻¹⁻¹)^2 at H'
    simp only [inv_inv, Real.sq_sqrt hmp'.le, Real.sq_sqrt hM'.le] at H'
    exact_mod_cast H'
  · intro H
    rw [H]

end Filliman
