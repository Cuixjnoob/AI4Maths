module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

open Finset Set

@[expose] public section

namespace Filliman

/-- The exact minimum of the weighted two-entry square in the determinant remainder. -/
theorem determinant_pair_minimum (p b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    (∃ x : ℝ, (p - b * x)^2 / b + (p - c * x)^2 / c =
      p^2 * (1 / b + 1 / c - 4 / (b + c))) ∧
    (∀ x : ℝ, p^2 * (1 / b + 1 / c - 4 / (b + c)) ≤
      (p - b * x)^2 / b + (p - c * x)^2 / c) := by
  have hbc : 0 < b + c := add_pos hb hc
  have square (x : ℝ) :
      (p - b * x)^2 / b + (p - c * x)^2 / c =
        p^2 * (1 / b + 1 / c - 4 / (b + c)) +
          (b + c) * (x - 2 * p / (b + c))^2 := by
    field_simp
    ring
  refine ⟨⟨2 * p / (b + c), by rw [square]; ring⟩, fun x ↦ ?_⟩
  rw [square]
  exact le_add_of_nonneg_right (by positivity)

/-- The affine continuation of the chord of the real logarithm from `q` to `q + 1`. -/
noncomputable def logChord (q x : ℝ) : ℝ :=
  Real.log q + (x - q) * Real.log (1 + 1 / q)

theorem logChord_right {q : ℝ} (hq : 0 < q) :
    logChord q (q + 1) = Real.log (q + 1) := by
  rw [logChord, show q + 1 - q = 1 by ring, one_mul,
    show 1 + 1 / q = (q + 1) / q by field_simp, Real.log_div (by positivity) hq.ne']
  ring

/-- Off the chord interval, the extended chord lies strictly above the logarithm. -/
theorem log_lt_logChord {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (h : x < q ∨ q + 1 < x) : Real.log x < logChord q x := by
  rcases h with h | h
  · let a := 1 / (q + 1 - x)
    have hd : 0 < q + 1 - x := by linarith
    have ha : 0 < a := by positivity
    have ha' : 0 < 1 - a := by
      dsimp [a]
      apply sub_pos.mpr
      rw [div_lt_iff₀ hd]
      linarith
    have he : a * x + (1 - a) * (q + 1) = q := by
      dsimp [a]
      field_simp
      ring
    have H := strictConcaveOn_log_Ioi.2 hx (show 0 < q + 1 by positivity)
      (show x ≠ q + 1 by linarith) ha ha' (show a + (1 - a) = 1 by ring)
    simp only [smul_eq_mul, he] at H
    have hright := logChord_right hq
    have hch : a * logChord q x + (1 - a) * logChord q (q + 1) = Real.log q := by
      unfold logChord
      linear_combination he * Real.log (1 + 1 / q)
    by_contra! nh
    have := mul_le_mul_of_nonneg_left nh ha.le
    rw [← hright] at H
    linarith
  · let a := 1 / (x - q)
    have hd : 0 < x - q := by linarith
    have ha : 0 < a := by positivity
    have ha' : 0 < 1 - a := by
      dsimp [a]
      apply sub_pos.mpr
      rw [div_lt_iff₀ hd]
      linarith
    have he : a * x + (1 - a) * q = q + 1 := by
      dsimp [a]
      field_simp
      ring
    have H := strictConcaveOn_log_Ioi.2 hx hq (show x ≠ q by linarith)
      ha ha' (show a + (1 - a) = 1 by ring)
    simp only [smul_eq_mul, he] at H
    have hch : a * logChord q x + (1 - a) * Real.log q = Real.log (q + 1) := by
      rw [← logChord_right hq]
      unfold logChord
      linear_combination he * Real.log (1 + 1 / q)
    by_contra! nh
    have := mul_le_mul_of_nonneg_left nh ha.le
    linarith

theorem log_nat_le_logChord {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    Real.log (m : ℝ) ≤ logChord q m ∧
      (Real.log (m : ℝ) = logChord q m ↔ m = q ∨ m = q + 1) := by
  by_cases h : m = q ∨ m = q + 1
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    obtain h' | h' := h
    · subst m
      simp [logChord]
    · subst m
      rw [Nat.cast_add, Nat.cast_one, logChord_right hq']
      simp
  · have hlt : (m : ℝ) < q ∨ (q : ℝ) + 1 < m := by
      have : m < q ∨ q + 1 < m := by omega
      exact_mod_cast this
    have hstrict := log_lt_logChord (by exact_mod_cast hq) (by exact_mod_cast hm) hlt
    exact ⟨hstrict.le, by simp [hstrict.ne, h]⟩

/-- The product bound for positive group sizes, with its full equality criterion. -/
theorem balanced_product {ι : Type*} [Fintype ι] (m : ι → ℕ) (q r : ℕ)
    (hq : 0 < q) (hr : r ≤ Fintype.card ι) (hm : ∀ i, 0 < m i)
    (hs : ∑ i, m i = q * Fintype.card ι + r) :
    (∏ i, m i) ≤ q ^ (Fintype.card ι - r) * (q + 1) ^ r ∧
    ((∏ i, m i) = q ^ (Fintype.card ι - r) * (q + 1) ^ r ↔
      ∀ i, m i = q ∨ m i = q + 1) := by
  let d := Fintype.card ι
  let M := q ^ (d - r) * (q + 1) ^ r
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsub : ((d - r : ℕ) : ℝ) = (d : ℝ) - r := Nat.cast_sub hr
  have hs' : ∑ i, (m i : ℝ) = (q : ℝ) * d + r := by exact_mod_cast hs
  have hprod : 0 < ∏ i, m i := prod_pos fun i _ ↦ hm i
  have hM : 0 < M := by dsimp [M]; positivity
  have hm' (i : ι) : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hprod' : (0 : ℝ) < (↑(∏ i, m i) : ℝ) := by exact_mod_cast hprod
  have hlogs :
      ∑ i, logChord q (m i) = Real.log (M : ℝ) := by
    unfold logChord
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, hs']
    rw [show (1 + 1 / (q : ℝ)) = ((q : ℝ) + 1) / q by field_simp,
      Real.log_div hqr'.ne' hq'.ne']
    dsimp [M]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ hq'.ne') (pow_ne_zero _ hqr'.ne'),
      Real.log_pow, Real.log_pow, hsub]
    ring
  have hlogprod : Real.log (↑(∏ i, m i) : ℝ) = ∑ i, Real.log (m i : ℝ) := by
    push_cast
    exact Real.log_prod fun i _ ↦ (hm' i).ne'
  have hh (i : ι) := (log_nat_le_logChord hq (hm i)).1
  change (∏ i, m i) ≤ M ∧ ((∏ i, m i) = M ↔ ∀ i, m i = q ∨ m i = q + 1)
  constructor
  · exact_mod_cast ((Real.log_le_log_iff hprod' hM').mp <|
      hlogprod.trans_le ((sum_le_sum fun i _ ↦ hh i).trans_eq hlogs))
  constructor
  · intro he i
    apply (log_nat_le_logChord hq (hm i)).2.mp
    by_contra! hh'
    have hlt := lt_of_le_of_ne (hh i) hh'
    have H := Finset.sum_lt_sum (fun j _ ↦ hh j) ⟨i, mem_univ i, hlt⟩
    rw [← hlogprod, hlogs, he] at H
    exact (lt_irrefl _ H)
  · intro he
    have H : Real.log (↑(∏ i, m i) : ℝ) = Real.log (M : ℝ) := by
      rw [hlogprod, ← hlogs]
      exact sum_congr rfl fun i _ ↦ (log_nat_le_logChord hq (hm i)).2.mpr (he i)
    exact_mod_cast (Real.strictMonoOn_log.injOn hprod' hM' H)

end Filliman
