module

public import Mathlib.Data.Nat.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace Minc4

/-- Counts of the four block orders. The seventh-order types F and G have the same value. -/
structure Counts where
  j : ℕ
  d : ℕ
  e : ℕ
  h : ℕ

namespace Counts

def order (c : Counts) : ℕ := 4 * c.j + 5 * c.d + 6 * c.e + 7 * c.h

def value (c : Counts) : ℕ := 24 ^ c.j * 44 ^ c.d * 82 ^ c.e * 148 ^ c.h

theorem value_pos (c : Counts) : 0 < c.value := by
  unfold value
  positivity

def add (a b : Counts) : Counts := ⟨a.j + b.j, a.d + b.d, a.e + b.e, a.h + b.h⟩

@[simp] theorem order_add (a b : Counts) : (a.add b).order = a.order + b.order := by
  simp only [add, order]
  omega

@[simp] theorem value_add (a b : Counts) : (a.add b).value = a.value * b.value := by
  simp only [add, value, pow_add]
  ring

/-- The extremal multisets. The second alternative is the single block F or G. -/
def Normal (c : Counts) : Prop :=
  (c.h = 0 ∧ c.d ≤ 1 ∧ c.e ≤ 1) ∨ (c.h = 1 ∧ c.j = 0 ∧ c.d = 0 ∧ c.e = 0)

/-- The multisets attaining equality in the sharp uniform gap. -/
def Near (c : Counts) : Prop := c.h = 1 ∧ 1 ≤ c.j ∧ c.d = 0 ∧ c.e = 0

theorem not_normal_of_near {c : Counts} (h : c.Near) : ¬ c.Normal := by
  unfold Near at h
  unfold Normal
  omega

def measure (c : Counts) : ℕ := c.d + c.e + 3 * c.h

end Counts

/-- The candidate multiset at total order n (including the empty matrix at n = 0). -/
def canonical (n : ℕ) : Counts :=
  let q := n / 4
  match n % 4 with
  | 0 => ⟨q, 0, 0, 0⟩
  | 1 => ⟨q - 1, 1, 0, 0⟩
  | 2 => ⟨q - 1, 0, 1, 0⟩
  | _ => if n = 7 then ⟨0, 0, 0, 1⟩ else ⟨q - 2, 1, 1, 0⟩

/-- The value in the manuscript's formula for M_n. -/
def optimum (n : ℕ) : ℕ := (canonical n).value

theorem optimum_pos (n : ℕ) : 0 < optimum n := Counts.value_pos _

theorem canonical_order {n : ℕ} (hn : n = 0 ∨ 4 ≤ n) : (canonical n).order = n := by
  have hr := Nat.mod_lt n (show 0 < 4 by decide)
  interval_cases r : n % 4 <;> simp [canonical, r, Counts.order]
  all_goals first | omega | (split_ifs <;> simp <;> omega)

theorem canonical_normal (n : ℕ) : (canonical n).Normal := by
  have hr := Nat.mod_lt n (show 0 < 4 by decide)
  interval_cases r : n % 4 <;> simp [canonical, r, Counts.Normal]
  split_ifs <;> simp

theorem canonical_of_normal (c : Counts) (hc : c.Normal) : canonical c.order = c := by
  rcases c with ⟨j, d, e, h⟩
  simp only [Counts.Normal] at hc
  rcases hc with ⟨rfl, hd, he⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hcases_d : d = 0 ∨ d = 1 := by omega
    have hcases_e : e = 0 ∨ e = 1 := by omega
    rcases hcases_d with rfl | rfl <;> rcases hcases_e with rfl | rfl
    all_goals
      have ht : 4 * j + 11 ≠ 7 := by omega
      simp [Counts.order, canonical, Nat.add_mod, ht]
    all_goals omega
  · rfl

theorem value_of_normal {c : Counts} (hc : c.Normal) : c.value = optimum c.order := by
  rw [optimum, canonical_of_normal c hc]

theorem gap_eq_of_near {c : Counts} (hc : c.Near) :
    451 * c.value = 444 * optimum c.order := by
  rcases c with ⟨j, d, e, h⟩
  simp only [Counts.Near] at hc
  rcases hc with ⟨rfl, hj, rfl, rfl⟩
  have hj' : j = j - 1 + 1 := by omega
  let next : Counts := ⟨j - 1, 1, 1, 0⟩
  have horder : next.order = (⟨j, 0, 0, 1⟩ : Counts).order := by
    simp [next, Counts.order]
    omega
  have hnormal : next.Normal := by simp [next, Counts.Normal]
  rw [← horder, ← value_of_normal hnormal]
  simp only [Counts.value, next, pow_zero, mul_one, pow_one]
  conv_lhs => rw [hj', pow_succ]
  ring

/-- Local replacements that have ratio strictly below 444/451. The remaining replacement,
HJ → DE, is handled as an equality case or by a further replacement. -/
inductive Move
  | dd | ee | hh | hd | he | hj
  deriving DecidableEq

namespace Move

def before : Move → Counts
  | .dd => ⟨0, 2, 0, 0⟩
  | .ee => ⟨0, 0, 2, 0⟩
  | .hh => ⟨0, 0, 0, 2⟩
  | .hd => ⟨0, 1, 0, 1⟩
  | .he => ⟨0, 0, 1, 1⟩
  | .hj => ⟨1, 0, 0, 1⟩

def after : Move → Counts
  | .dd => ⟨1, 0, 1, 0⟩
  | .ee => ⟨3, 0, 0, 0⟩
  | .hh => ⟨2, 0, 1, 0⟩
  | .hd => ⟨3, 0, 0, 0⟩
  | .he => ⟨2, 1, 0, 0⟩
  | .hj => ⟨0, 1, 1, 0⟩

theorem order_eq (m : Move) : m.after.order = m.before.order := by
  cases m <;> decide

theorem measure_lt (base : Counts) (m : Move) :
    (base.add m.after).measure < (base.add m.before).measure := by
  cases m <;> simp [Counts.measure, Counts.add, before, after] <;> omega

theorem strict_ratio (base : Counts) {m : Move} (hm : m ≠ .hj) :
    451 * (base.add m.before).value < 444 * (base.add m.after).value := by
  simp only [Counts.value_add]
  calc
    451 * (base.value * m.before.value) = base.value * (451 * m.before.value) := by ring
    _ < base.value * (444 * m.after.value) := by
      apply Nat.mul_lt_mul_of_pos_left _ base.value_pos
      cases m <;> first | decide | exact (hm rfl).elim
    _ = _ := by ring

end Move

private theorem exists_strict_move (c : Counts) (hn : ¬ c.Normal) (hg : ¬ c.Near) :
    ∃ m : Move, ∃ base : Counts, m ≠ .hj ∧ c = base.add m.before := by
  rcases c with ⟨j, d, e, h⟩
  by_cases hd : 2 ≤ d
  · exact ⟨.dd, ⟨j, d - 2, e, h⟩, by decide, by simp [Counts.add, Move.before]; omega⟩
  by_cases he : 2 ≤ e
  · exact ⟨.ee, ⟨j, d, e - 2, h⟩, by decide, by simp [Counts.add, Move.before]; omega⟩
  by_cases hh : 2 ≤ h
  · exact ⟨.hh, ⟨j, d, e, h - 2⟩, by decide, by simp [Counts.add, Move.before]; omega⟩
  simp only [Counts.Normal, Counts.Near] at hn hg
  have h1 : h = 1 := by omega
  by_cases hd' : d = 1
  · exact ⟨.hd, ⟨j, 0, e, 0⟩, by decide, by simp [Counts.add, Move.before, hd', h1]⟩
  have he' : e = 1 := by omega
  exact ⟨.he, ⟨j, 0, 0, 0⟩, by decide, by simp [Counts.add, Move.before, he', h1]; omega⟩

private theorem lt_of_gap_le {p b : ℕ} (hb : 0 < b) (h : 451 * p ≤ 444 * b) :
    p < b := by omega

/-- The replacement argument at arbitrarily large orders, including the strict cases
of the gap. -/
private theorem bounds (c : Counts) :
    c.value ≤ optimum c.order ∧
      (¬ c.Normal → ¬ c.Near → 451 * c.value < 444 * optimum c.order) := by
  induction k : c.measure using Nat.strong_induction_on generalizing c with
  | ind k ih =>
    by_cases hn : c.Normal
    · exact ⟨(value_of_normal hn).le, fun h => (h hn).elim⟩
    by_cases hg : c.Near
    · exact ⟨(lt_of_gap_le (optimum_pos _) (gap_eq_of_near hg).le).le, fun _ h => (h hg).elim⟩
    obtain ⟨move, base, hmove, rfl⟩ := exists_strict_move c hn hg
    have hdec := move.measure_lt base
    rw [k] at hdec
    have hbound := (ih _ hdec _ rfl).1
    have horder : (base.add move.after).order = (base.add move.before).order := by
      simp [move.order_eq]
    rw [horder] at hbound
    have hstrict := (Move.strict_ratio base hmove).trans_le (Nat.mul_le_mul_left _ hbound)
    exact ⟨(lt_of_gap_le (optimum_pos _) hstrict.le).le, fun _ _ => hstrict⟩

/-- The block product never exceeds the tabulated candidate. -/
theorem value_le_optimum (c : Counts) : c.value ≤ optimum c.order := (bounds c).1

theorem gap_le_of_not_normal {c : Counts} (hc : ¬ c.Normal) :
    451 * c.value ≤ 444 * optimum c.order := by
  by_cases h : c.Near
  · exact (gap_eq_of_near h).le
  · exact ((bounds c).2 hc h).le

theorem value_eq_optimum_iff (c : Counts) : c.value = optimum c.order ↔ c.Normal := by
  constructor
  · intro hv
    by_contra hn
    exact (lt_of_gap_le (optimum_pos _) (gap_le_of_not_normal hn)).ne hv
  · exact value_of_normal

theorem gap_eq_iff (c : Counts) : 451 * c.value = 444 * optimum c.order ↔ c.Near := by
  constructor
  · intro he
    by_contra hn
    by_cases hc : c.Normal
    · rw [value_of_normal hc] at he
      have := optimum_pos c.order
      omega
    · exact ((bounds c).2 hc hn).ne he
  · exact gap_eq_of_near

end Minc4
