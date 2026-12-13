module

public import Minc4.OptimalBlocks

import Mathlib.Tactic.Ring

@[expose] public section

namespace Minc4

/-- Labels distinguish the two types of seven-by-seven extremal blocks. -/
inductive Kind
  | j | d | e | f | g
  deriving DecidableEq

def Kind.counts : Kind → Counts
  | .j => ⟨1, 0, 0, 0⟩
  | .d => ⟨0, 1, 0, 0⟩
  | .e => ⟨0, 0, 1, 0⟩
  | .f | .g => ⟨0, 0, 0, 1⟩

/-- The information taken from a connected component. An ideal block has one of the
five classified types. Any other block carries its order and permanent. -/
inductive Block
  | ideal (kind : Kind)
  | other (order value : ℕ)

namespace Block

def order : Block → ℕ
  | .ideal k => k.counts.order
  | .other n _ => n

def value : Block → ℕ
  | .ideal k => k.counts.value
  | .other _ p => p

def completion : Block → Counts
  | .ideal k => k.counts
  | .other n _ => canonical n

def IsIdeal : Block → Prop
  | .ideal _ => True
  | .other _ _ => False

/-- The input required of connected components. The strict inequality excludes
these components from the equality case of the uniform gap. -/
def Valid : Block → Prop
  | .ideal _ => True
  | .other n p => 4 ≤ n ∧ 451 * p < 444 * optimum n

theorem completion_order {b : Block} (hb : b.Valid) : b.completion.order = b.order := by
  cases b with
  | ideal _ => rfl
  | other _ _ => exact canonical_order (.inr hb.1)

theorem value_le {b : Block} (hb : b.Valid) : b.value ≤ b.completion.value := by
  cases b with
  | ideal _ => rfl
  | other n p =>
    change 4 ≤ n ∧ 451 * p < 444 * optimum n at hb
    change p ≤ optimum n
    have := optimum_pos n
    omega

theorem value_eq {b : Block} (hb : b.IsIdeal) : b.value = b.completion.value := by
  cases b <;> first | rfl | exact hb.elim

theorem gap_of_not_ideal {b : Block} (hb : b.Valid) (hi : ¬ b.IsIdeal) :
    451 * b.value < 444 * b.completion.value := by
  cases b with
  | ideal _ => exact (hi trivial).elim
  | other _ _ => exact hb.2

end Block

def totalOrder (blocks : List Block) : ℕ := (blocks.map Block.order).sum

def totalValue (blocks : List Block) : ℕ := (blocks.map Block.value).prod

def complete (blocks : List Block) : Counts :=
  blocks.foldr (fun b c => b.completion.add c) ⟨0, 0, 0, 0⟩

def AllIdeal (blocks : List Block) : Prop := ∀ b ∈ blocks, b.IsIdeal

def AllValid (blocks : List Block) : Prop := ∀ b ∈ blocks, b.Valid

@[simp] theorem totalOrder_cons (b : Block) (bs : List Block) :
    totalOrder (b :: bs) = b.order + totalOrder bs := rfl

@[simp] theorem totalValue_cons (b : Block) (bs : List Block) :
    totalValue (b :: bs) = b.value * totalValue bs := rfl

@[simp] theorem complete_cons (b : Block) (bs : List Block) :
    complete (b :: bs) = b.completion.add (complete bs) := rfl

@[simp] theorem allIdeal_cons {b : Block} {bs : List Block} :
    AllIdeal (b :: bs) ↔ b.IsIdeal ∧ AllIdeal bs := by
  simp only [AllIdeal, List.mem_cons, forall_eq_or_imp]

@[simp] theorem allValid_cons {b : Block} {bs : List Block} :
    AllValid (b :: bs) ↔ b.Valid ∧ AllValid bs := by
  simp only [AllValid, List.mem_cons, forall_eq_or_imp]

theorem complete_order (bs : List Block) (hv : AllValid bs) :
    (complete bs).order = totalOrder bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb, ht⟩ := allValid_cons.mp hv
    simp [b.completion_order hb, ih ht]

private theorem total_le_completion (bs : List Block) (hv : AllValid bs) :
    totalValue bs ≤ (complete bs).value := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb, ht⟩ := allValid_cons.mp hv
    simpa using Nat.mul_le_mul (b.value_le hb) (ih ht)

private theorem total_eq_completion (bs : List Block) (hi : AllIdeal bs) :
    totalValue bs = (complete bs).value := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb, ht⟩ := allIdeal_cons.mp hi
    simp [b.value_eq hb, ih ht]

private theorem strict_of_other (bs : List Block) (hv : AllValid bs) (hi : ¬ AllIdeal bs) :
    451 * totalValue bs < 444 * (complete bs).value := by
  induction bs with
  | nil => exact (hi (by simp [AllIdeal])).elim
  | cons b bs ih =>
    obtain ⟨hb, ht⟩ := allValid_cons.mp hv
    simp only [allIdeal_cons] at hi
    simp only [totalValue_cons, complete_cons, Counts.value_add]
    by_cases h : b.IsIdeal
    · have htail := ih ht (fun ht' => hi ⟨h, ht'⟩)
      rw [b.value_eq h]
      calc
        451 * (b.completion.value * totalValue bs) =
            b.completion.value * (451 * totalValue bs) := by ring
        _ < b.completion.value * (444 * (complete bs).value) :=
          Nat.mul_lt_mul_of_pos_left htail b.completion.value_pos
        _ = _ := by ring
    · calc
        451 * (b.value * totalValue bs) = (451 * b.value) * totalValue bs := by ring
        _ ≤ (451 * b.value) * (complete bs).value :=
          Nat.mul_le_mul_left _ (total_le_completion bs ht)
        _ < (444 * b.completion.value) * (complete bs).value :=
          Nat.mul_lt_mul_of_pos_right (b.gap_of_not_ideal hb h) (complete bs).value_pos
        _ = _ := by ring

private theorem complete_le_optimum (bs : List Block) (hv : AllValid bs) :
    (complete bs).value ≤ optimum (totalOrder bs) := by
  simpa [complete_order bs hv] using value_le_optimum (complete bs)

/-- Maximum for block products with the connected-component input `AllValid`. -/
theorem component_value_le (bs : List Block) (hv : AllValid bs) :
    totalValue bs ≤ optimum (totalOrder bs) :=
  (total_le_completion bs hv).trans (complete_le_optimum bs hv)

theorem component_value_eq_iff (bs : List Block) (hv : AllValid bs) :
    totalValue bs = optimum (totalOrder bs) ↔ AllIdeal bs ∧ (complete bs).Normal := by
  by_cases hi : AllIdeal bs
  · rw [total_eq_completion bs hi, ← complete_order bs hv, value_eq_optimum_iff]
    exact ⟨fun h => ⟨hi, h⟩, And.right⟩
  · have h := (strict_of_other bs hv hi).trans_le
      (Nat.mul_le_mul_left 444 (complete_le_optimum bs hv))
    have := optimum_pos (totalOrder bs)
    simp [hi, show totalValue bs ≠ optimum (totalOrder bs) by omega]

theorem component_gap_le (bs : List Block) (hv : AllValid bs)
    (hn : totalValue bs ≠ optimum (totalOrder bs)) :
    451 * totalValue bs ≤ 444 * optimum (totalOrder bs) := by
  by_cases hi : AllIdeal bs
  · rw [total_eq_completion bs hi, ← complete_order bs hv] at hn ⊢
    exact gap_le_of_not_normal ((value_eq_optimum_iff (complete bs)).not.mp hn)
  · exact (strict_of_other bs hv hi).le.trans
      (Nat.mul_le_mul_left 444 (complete_le_optimum bs hv))

/-- The uniform gap ratio is attained exactly by one F or G and at least one J. -/
theorem component_gap_eq_iff (bs : List Block) (hv : AllValid bs) :
    451 * totalValue bs = 444 * optimum (totalOrder bs) ↔
      AllIdeal bs ∧ (complete bs).Near := by
  by_cases hi : AllIdeal bs
  · rw [total_eq_completion bs hi, ← complete_order bs hv, gap_eq_iff]
    exact ⟨fun h => ⟨hi, h⟩, And.right⟩
  · have h := (strict_of_other bs hv hi).trans_le
      (Nat.mul_le_mul_left 444 (complete_le_optimum bs hv))
    simp [hi, h.ne]

end Minc4
