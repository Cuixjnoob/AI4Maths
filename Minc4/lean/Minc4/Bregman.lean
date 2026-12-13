module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Fin

public section

open Equiv Finset
open scoped BigOperators

namespace Minc4

variable {n : ℕ}

/-- At column `j`, sum the entries in the rows still available under the matching `σ` and
the reveal order `π`. The order assigns a rank to each column. -/
def availableWeight (A : Matrix (Fin n) (Fin n) ℕ) (σ π : Perm (Fin n)) (j : Fin n) : ℕ :=
  ∑ k, if π j ≤ π k then A (σ k) j else 0

/-- The weight of a full matching in the process that selects each available row with
probability proportional to its entry in the current column. A zero denominator gives weight zero. -/
noncomputable def matchingWeight (A : Matrix (Fin n) (Fin n) ℕ) (σ π : Perm (Fin n)) : ℝ :=
  ∏ j, (A (σ j) j : ℝ) / (availableWeight A σ π j : ℝ)

theorem matchingWeight_nonneg (A : Matrix (Fin n) (Fin n) ℕ) (σ π : Perm (Fin n)) :
    0 ≤ matchingWeight A σ π := by
  unfold matchingWeight
  exact Finset.prod_nonneg fun _ _ => div_nonneg (by positivity) (by positivity)

private theorem availableWeight_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (σ : Perm (Fin (n + 1))) :
    availableWeight A σ (Equiv.refl _) 0 = ∑ i, A i 0 := by
  unfold availableWeight
  simp only [Equiv.refl_apply, Fin.zero_le, ite_true]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

private theorem availableWeight_succ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ)
    (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    availableWeight A (Perm.decomposeFin'Symm i σ) (Equiv.refl _) j.succ =
      availableWeight (A.submatrix i.succAbove Fin.succ) σ (Equiv.refl _) j := by
  rw [availableWeight, Fin.sum_univ_succ]
  simp [availableWeight, Matrix.submatrix_apply]
  rfl

private theorem matchingWeight_head_tail (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ)
    (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    matchingWeight A (Perm.decomposeFin'Symm i σ) (Equiv.refl _) =
      (A i 0 : ℝ) / ((∑ k, A k 0 : ℕ) : ℝ) *
        matchingWeight (A.submatrix i.succAbove Fin.succ) σ (Equiv.refl _) := by
  rw [matchingWeight, Fin.prod_univ_succ, availableWeight_zero, Perm.decomposeFin'Symm_zero]
  simp only [matchingWeight, Perm.decomposeFin'Symm_succ, availableWeight_succ,
    Matrix.submatrix_apply]

private theorem sum_matchingWeight_identity_le_one (A : Matrix (Fin n) (Fin n) ℕ) :
    (∑ σ, matchingWeight A σ (Equiv.refl _)) ≤ 1 := by
  induction n with
  | zero => simp [matchingWeight]
  | succ n ih =>
    cases n with
    | zero => simpa [matchingWeight, availableWeight] using div_self_le_one (A 0 0 : ℝ)
    | succ n =>
      calc
        (∑ σ, matchingWeight A σ (Equiv.refl _)) =
            ∑ i, ∑ σ, matchingWeight A (Perm.decomposeFin'Symm i σ) (Equiv.refl _) := by
          have h := Fintype.sum_equiv Perm.decomposeFin'
            (fun σ => matchingWeight A σ (Equiv.refl _))
            (fun p => matchingWeight A (Perm.decomposeFin'.symm p) (Equiv.refl _))
            (fun σ => by rw [Equiv.symm_apply_apply])
          simpa only [Fintype.sum_prod_type, Perm.decomposeFin'_symm] using h
        _ = ∑ i, (A i 0 : ℝ) / ((∑ k, A k 0 : ℕ) : ℝ) *
              ∑ σ, matchingWeight (A.submatrix i.succAbove Fin.succ) σ (Equiv.refl _) := by
          simp only [matchingWeight_head_tail, Finset.mul_sum]
        _ ≤ ∑ i, (A i 0 : ℝ) / ((∑ k, A k 0 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (by positivity)
            (ih (A.submatrix i.succAbove Fin.succ))
        _ ≤ 1 := by
          rw [← Finset.sum_div, ← Nat.cast_sum]
          exact div_self_le_one _

private theorem matchingWeight_relabel_order (A : Matrix (Fin n) (Fin n) ℕ)
    (σ π : Perm (Fin n)) :
    matchingWeight A σ π = matchingWeight (A.submatrix id π.symm) (π.symm.trans σ) (Equiv.refl _) := by
  unfold matchingWeight
  refine Fintype.prod_equiv π _ _ (fun j => ?_)
  have h : availableWeight A σ π j =
      availableWeight (A.submatrix id π.symm) (π.symm.trans σ) (Equiv.refl _) (π j) := by
    unfold availableWeight
    exact Fintype.sum_equiv π _ _ (fun k => by simp [Matrix.submatrix_apply])
  simp [h, Matrix.submatrix_apply]

/-- The total mass of completed matchings is at most one. This also covers zero columns
and unsuccessful partial matchings. -/
theorem sum_matchingWeight_le_one (A : Matrix (Fin n) (Fin n) ℕ) (π : Perm (Fin n)) :
    (∑ σ, matchingWeight A σ π) ≤ 1 := by
  calc
    (∑ σ, matchingWeight A σ π) =
        ∑ σ, matchingWeight (A.submatrix id π.symm) σ (Equiv.refl _) :=
      Fintype.sum_equiv (Equiv.mulRight π.symm) _ _ (matchingWeight_relabel_order A · π)
    _ ≤ 1 := sum_matchingWeight_identity_le_one _

private def remainingCount (s : Finset (Fin n)) (π : Perm (Fin n)) (x : Fin n) : ℕ :=
  (s.filter fun y => π x ≤ π y).card

private theorem card_filter_eq_sum {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 :=
  (Finset.sum_boole (R := ℕ) p s).symm

private theorem remainingCount_pos {s : Finset (Fin n)} (π : Perm (Fin n)) {x : Fin n}
    (hx : x ∈ s) : 0 < remainingCount s π x :=
  Finset.card_pos.mpr ⟨x, by simp [hx]⟩

private theorem sum_log_remainingCount_eq {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∈ s) :
    (∑ π, Real.log (remainingCount s π x : ℝ)) = ∑ π, Real.log (remainingCount s π y : ℝ) := by
  let τ := Equiv.swap x y
  have hmem (k : Fin n) : τ k ∈ s ↔ k ∈ s := by
    simp only [τ, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hyx : τ y = x := Equiv.swap_apply_right x y
  have hxx (k : Fin n) : τ (τ k) = k := (Equiv.swap x y).left_inv k
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun π => ?_)
  have h : remainingCount s π x = remainingCount s (π * τ) y := by
    apply Finset.card_equiv τ
    intro k
    simp only [Finset.mem_filter, Perm.mul_apply, hmem, hyx, hxx]
  rw [Equiv.coe_mulRight, h]

private theorem sum_log_remainingCount (s : Finset (Fin n)) (π : Perm (Fin n)) :
    (∑ x ∈ s, Real.log (remainingCount s π x : ℝ)) = Real.log (s.card.factorial : ℝ) := by
  let image := s.map π.toEmbedding
  have hCard : image.card = s.card := Finset.card_map π.toEmbedding
  let imageOrder := image.orderIsoOfFin hCard
  let orderIndex : s ≃ Fin s.card := (s.equivMap π.toEmbedding).trans imageOrder.symm.toEquiv
  have hOrder (x y : s) : orderIndex x ≤ orderIndex y ↔ π x ≤ π y := by
    exact imageOrder.symm.le_iff_le
  have hCount (x : s) : remainingCount s π x = s.card - (orderIndex x).val := by
    calc
      remainingCount s π x = ∑ y ∈ s, if π x ≤ π y then 1 else 0 := card_filter_eq_sum _ _
      _ = ∑ y : s, if π x ≤ π y then 1 else 0 := Finset.sum_subtype s (fun _ => Iff.rfl) _
      _ = ∑ i : Fin s.card, if orderIndex x ≤ i then 1 else 0 :=
        Fintype.sum_equiv orderIndex _ _ (fun y => by simp only [hOrder])
      _ = (Ici (orderIndex x)).card := by
        have h : Finset.univ.filter (fun i : Fin s.card => orderIndex x ≤ i) =
            Ici (orderIndex x) := by ext i; simp
        rw [← card_filter_eq_sum, h]
      _ = s.card - (orderIndex x).val := Fin.card_Ici (orderIndex x)
  calc
    (∑ x ∈ s, Real.log (remainingCount s π x : ℝ)) =
        ∑ x : s, Real.log (remainingCount s π x : ℝ) := Finset.sum_subtype s (fun _ => Iff.rfl) _
    _ = ∑ i : Fin s.card, Real.log ((s.card - i.val : ℕ) : ℝ) :=
      Fintype.sum_equiv orderIndex _ _ (fun x => by rw [hCount])
    _ = ∑ i : Fin s.card, Real.log ((i.val + 1 : ℕ) : ℝ) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
      congr 2
      simp [Fin.revPerm, Fin.rev]
      omega
    _ = Real.log (s.card.factorial : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => Real.log ((i + 1 : ℕ) : ℝ))]
      simpa only [Nat.cast_add, Nat.cast_one] using Real.sum_log_add_one_eq_log_factorial s.card

private theorem average_log_remainingCount {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    (∑ π, Real.log (remainingCount s π x : ℝ)) =
      (Fintype.card (Perm (Fin n)) : ℝ) * Real.log (s.card.factorial : ℝ) / s.card := by
  have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  apply (eq_div_iff hs).mpr
  calc
    (∑ π, Real.log (remainingCount s π x : ℝ)) * s.card =
        ∑ y ∈ s, ∑ π, Real.log (remainingCount s π x : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ y ∈ s, ∑ π, Real.log (remainingCount s π y : ℝ) :=
      Finset.sum_congr rfl (fun _ hy => sum_log_remainingCount_eq hx hy)
    _ = ∑ π, ∑ y ∈ s, Real.log (remainingCount s π y : ℝ) := Finset.sum_comm
    _ = (Fintype.card (Perm (Fin n)) : ℝ) * Real.log (s.card.factorial : ℝ) := by
      simp [sum_log_remainingCount, nsmul_eq_mul]

/-- The matchings supported on the entries equal to one. -/
def perfectMatchings (A : Matrix (Fin n) (Fin n) ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ j, A (σ j) j = 1

@[simp] theorem mem_perfectMatchings {A : Matrix (Fin n) (Fin n) ℕ} {σ : Perm (Fin n)} :
    σ ∈ perfectMatchings A ↔ ∀ j, A (σ j) j = 1 := by simp [perfectMatchings]

theorem permanent_eq_card_perfectMatchings (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1) :
    A.permanent = (perfectMatchings A).card := by
  rw [Matrix.permanent, perfectMatchings, card_filter_eq_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hσ : ∀ j, A (σ j) j = 1
  · simp [hσ]
  · obtain ⟨j, hj⟩ := not_forall.mp hσ
    have hEntry := hA (σ j) j
    have hz : A (σ j) j = 0 := by omega
    rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ j) hz, ite_eq_right hσ]

/-- The columns matched to neighbors of `j`. -/
private def adjacentColumns (A : Matrix (Fin n) (Fin n) ℕ) (σ : Perm (Fin n)) (j : Fin n) :
    Finset (Fin n) := Finset.univ.filter fun k => A (σ k) j = 1

private theorem availableWeight_eq_remainingCount (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ 1) (σ π : Perm (Fin n)) (j : Fin n) :
    availableWeight A σ π j = remainingCount (adjacentColumns A σ j) π j := by
  rw [availableWeight, remainingCount, adjacentColumns, Finset.filter_filter, card_filter_eq_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : A (σ k) j = 1
  · simp [hk]
  · have hEntry := hA (σ k) j
    have hz : A (σ k) j = 0 := by omega
    simp [hz]

private theorem adjacentColumns_card (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1)
    (σ : Perm (Fin n)) (j : Fin n) : (adjacentColumns A σ j).card = ∑ i, A i j := by
  rw [adjacentColumns, card_filter_eq_sum]
  refine Fintype.sum_equiv σ _ _ (fun k => ?_)
  by_cases hk : A (σ k) j = 1
  · simp [hk]
  · have hEntry := hA (σ k) j
    have hz : A (σ k) j = 0 := by omega
    simp [hz]

private theorem remainingCount_pos_of_matching (A : Matrix (Fin n) (Fin n) ℕ)
    {σ : Perm (Fin n)} (hσ : σ ∈ perfectMatchings A) (π : Perm (Fin n)) (j : Fin n) :
    0 < remainingCount (adjacentColumns A σ j) π j :=
  remainingCount_pos π (by simp [adjacentColumns, mem_perfectMatchings.mp hσ j])

private theorem matchingWeight_eq_prod_inv (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ 1) {σ : Perm (Fin n)} (hσ : σ ∈ perfectMatchings A) (π : Perm (Fin n)) :
    matchingWeight A σ π = ∏ j, (remainingCount (adjacentColumns A σ j) π j : ℝ)⁻¹ := by
  simp only [matchingWeight, mem_perfectMatchings.mp hσ, Nat.cast_one, one_div,
    availableWeight_eq_remainingCount A hA]

private theorem matchingWeight_pos (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1)
    {σ : Perm (Fin n)} (hσ : σ ∈ perfectMatchings A) (π : Perm (Fin n)) :
    0 < matchingWeight A σ π := by
  rw [matchingWeight_eq_prod_inv A hA hσ]
  exact Finset.prod_pos (fun j _ => inv_pos.mpr (by exact_mod_cast remainingCount_pos_of_matching A hσ π j))

private theorem log_matchingWeight (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1)
    {σ : Perm (Fin n)} (hσ : σ ∈ perfectMatchings A) (π : Perm (Fin n)) :
    Real.log (matchingWeight A σ π) = -∑ j, Real.log (remainingCount (adjacentColumns A σ j) π j : ℝ) := by
  rw [matchingWeight_eq_prod_inv A hA hσ, Real.log_prod]
  · simp only [Real.log_inv, Finset.sum_neg_distrib]
  · exact fun j _ => inv_ne_zero (by exact_mod_cast (remainingCount_pos_of_matching A hσ π j).ne')

/-- The factor contributed by a column of degree `d` in Brégman's bound. -/
@[expose] noncomputable def bregmanFactor (d : ℕ) : ℝ := (d.factorial : ℝ) ^ (d : ℝ)⁻¹

theorem bregmanFactor_pos (d : ℕ) : 0 < bregmanFactor d :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos d) _

private theorem sum_log_matchingWeight (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1)
    {σ : Perm (Fin n)} (hσ : σ ∈ perfectMatchings A) :
    (∑ π, Real.log (matchingWeight A σ π)) =
      -((Fintype.card (Perm (Fin n)) : ℝ) * Real.log (∏ j, bregmanFactor (∑ i, A i j))) := by
  simp_rw [log_matchingWeight A hA hσ, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm, Real.log_prod (fun j _ => (bregmanFactor_pos (∑ i, A i j)).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [average_log_remainingCount (by simp [adjacentColumns, mem_perfectMatchings.mp hσ j]),
    adjacentColumns_card A hA, bregmanFactor, Real.log_rpow (by positivity)]
  rw [div_eq_mul_inv]
  ac_rfl

private theorem sum_matchingWeight_ge (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1)
    {σ : Perm (Fin n)} (hσ : σ ∈ perfectMatchings A) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (∏ j, bregmanFactor (∑ i, A i j))⁻¹ ≤
      ∑ π, matchingWeight A σ π := by
  let m : ℝ := Fintype.card (Perm (Fin n))
  let bound := ∏ j, bregmanFactor (∑ i, A i j)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hBound : 0 < bound := Finset.prod_pos (fun _ _ => bregmanFactor_pos _)
  have hProd : 0 < ∏ π, matchingWeight A σ π := Finset.prod_pos (fun π _ => matchingWeight_pos A hA hσ π)
  have hGeom : (∏ π, matchingWeight A σ π) ^ m⁻¹ = bound⁻¹ := by
    apply Real.log_injOn_pos (Real.rpow_pos_of_pos hProd _) (inv_pos.mpr hBound)
    rw [Real.log_rpow hProd, Real.log_prod (fun π _ => (matchingWeight_pos A hA hσ π).ne'),
      sum_log_matchingWeight A hA hσ, Real.log_inv]
    change m⁻¹ * -(m * Real.log bound) = -Real.log bound
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  have hArith : (∏ π, matchingWeight A σ π) ^ m⁻¹ ≤ (∑ π, matchingWeight A σ π) / m := by
    have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Perm (Fin n))) (fun _ => 1)
      (matchingWeight A σ) (fun _ _ => zero_le_one) (by simpa [m] using hm : 0 < ∑ _ : Perm (Fin n), (1 : ℝ))
      (fun π _ => matchingWeight_nonneg A σ π)
    simpa [m] using h
  rw [hGeom] at hArith
  simpa only [mul_comm bound⁻¹ m] using (le_div_iff₀ hm).mp hArith

/-- Brégman's bound for a square zero-one matrix, using its column degrees. The proof
averages the greedy matching weights over the column orders. -/
theorem permanent_le_bregman (A : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1) :
    (A.permanent : ℝ) ≤ ∏ j, bregmanFactor (∑ i, A i j) := by
  let m : ℝ := Fintype.card (Perm (Fin n))
  let bound := ∏ j, bregmanFactor (∑ i, A i j)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hBound : 0 < bound := Finset.prod_pos (fun _ _ => bregmanFactor_pos _)
  have hMass : ((perfectMatchings A).card : ℝ) * (m * bound⁻¹) ≤ m := by
    calc
      ((perfectMatchings A).card : ℝ) * (m * bound⁻¹) =
          ∑ _ ∈ perfectMatchings A, m * bound⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ ∑ σ ∈ perfectMatchings A, ∑ π, matchingWeight A σ π :=
        Finset.sum_le_sum (fun _ hσ => sum_matchingWeight_ge A hA hσ)
      _ = ∑ π, ∑ σ ∈ perfectMatchings A, matchingWeight A σ π := Finset.sum_comm
      _ ≤ ∑ _ : Perm (Fin n), (1 : ℝ) := by
        refine Finset.sum_le_sum (fun π _ => ?_)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun σ _ _ =>
          matchingWeight_nonneg A σ π)).trans (sum_matchingWeight_le_one A π)
      _ = m := by simp [m]
  have hRatio : ((perfectMatchings A).card : ℝ) / bound ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hm).mp
    simpa only [one_mul, div_eq_mul_inv, mul_assoc, mul_comm m bound⁻¹] using hMass
  rw [permanent_eq_card_perfectMatchings A hA]
  simpa only [one_mul] using (div_le_iff₀ hBound).mp hRatio

end Minc4
