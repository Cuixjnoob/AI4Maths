module

public import Minc4.Components

@[expose] public section

namespace Minc4

/-- A specific list of extremal blocks with the indicated counts. F represents
the seven-by-seven slot and can be replaced by G without changing the value. -/
def realize (c : Counts) : List Block :=
  (List.replicate c.j Kind.j ++ List.replicate c.d Kind.d ++
    List.replicate c.e Kind.e ++ List.replicate c.h Kind.f).map Block.ideal

private theorem allIdeal_realize (c : Counts) : AllIdeal (realize c) := by
  intro b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  trivial

private theorem allValid_realize (c : Counts) : AllValid (realize c) := by
  intro b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  trivial

private theorem complete_append (xs ys : List Block) :
    complete (xs ++ ys) = (complete xs).add (complete ys) := by
  induction xs with
  | nil => simp [complete, Counts.add]
  | cons x xs ih => simp [ih, Counts.add, Nat.add_assoc]

private theorem complete_replicate (k : Kind) (m : ℕ) :
    complete (List.replicate m (.ideal k)) =
      ⟨m * k.counts.j, m * k.counts.d, m * k.counts.e, m * k.counts.h⟩ := by
  induction m with
  | zero => simp [complete]
  | succ m ih =>
    simp [List.replicate_succ, Block.completion, ih, Counts.add, Nat.succ_mul, Nat.add_comm]

theorem complete_realize (c : Counts) : complete (realize c) = c := by
  cases c
  simp [realize, List.map_append, List.map_replicate, complete_append, complete_replicate,
    Kind.counts, Counts.add]

theorem component_maximum_attained (n : ℕ) (hn : 4 ≤ n) :
    ∃ bs : List Block, AllIdeal bs ∧ totalOrder bs = n ∧ totalValue bs = optimum n := by
  let bs := realize (canonical n)
  have hi := allIdeal_realize (canonical n)
  have hv := allValid_realize (canonical n)
  have hc := complete_realize (canonical n)
  have hn' : totalOrder bs = n :=
    (complete_order bs hv).symm.trans (congrArg Counts.order hc |>.trans (canonical_order (.inr hn)))
  refine ⟨bs, hi, hn', ?_⟩
  rw [← hn', component_value_eq_iff bs hv, hc]
  exact ⟨hi, canonical_normal n⟩

theorem component_sharp_gap_attained (j : ℕ) (hj : 1 ≤ j) :
    ∃ bs : List Block, AllIdeal bs ∧ totalOrder bs = 4 * j + 7 ∧
      451 * totalValue bs = 444 * optimum (totalOrder bs) := by
  let c : Counts := ⟨j, 0, 0, 1⟩
  let bs := realize c
  have hi := allIdeal_realize c
  have hv := allValid_realize c
  have hc := complete_realize c
  have hn' : totalOrder bs = 4 * j + 7 := by
    rw [← complete_order bs hv, hc]
    simp [c, Counts.order]
  refine ⟨bs, hi, hn', (component_gap_eq_iff bs hv).2 ⟨hi, ?_⟩⟩
  rw [hc]
  simp [c, Counts.Near, hj]

end Minc4
