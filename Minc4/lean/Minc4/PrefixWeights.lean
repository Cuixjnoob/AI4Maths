module

public import Minc4.LargeComponents

import Mathlib.Tactic.Linarith

@[expose] public section

namespace Minc4.Prefix

def scale : ℕ := 100000

def roundUp (v a : ℕ) : ℕ := (v * a + scale - 1) / scale

def roundDown (v a : ℕ) : ℕ :=
  (v / scale) * a + (v % scale) * a / scale

private theorem roundUp_bound (v a : ℕ) : (v : ℝ) * (a / (scale : ℝ)) ≤ roundUp v a := by
  have hdiv := Nat.div_add_mod (v * a + scale - 1) scale
  have hmod := Nat.mod_lt (v * a + scale - 1) (show 0 < scale by decide)
  have hn : v * a ≤ roundUp v a * scale := by
    change v * a ≤ ((v * a + scale - 1) / scale) * scale
    simp only [scale] at *
    omega
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by norm_num [scale])).2
  exact_mod_cast hn

private theorem roundDown_bound (v a : ℕ) :
    (roundDown v a : ℝ) ≤ (v : ℝ) * (a / (scale : ℝ)) := by
  have hdiv := Nat.div_add_mod v scale
  have hsplit :
      ((v % scale) * a + ((v / scale) * a) * scale) / scale = (v * a) / scale := by
    congr 1
    calc
      _ = (scale * (v / scale) + v % scale) * a := by ring
      _ = v * a := by rw [hdiv]
  have he : roundDown v a = (v * a) / scale := by
    rw [← hsplit, Nat.mul_comm ((v / scale) * a) scale,
      Nat.add_mul_div_left _ _ (show 0 < scale by decide)]
    exact Nat.add_comm _ _
  rw [he, ← mul_div_assoc]
  apply (le_div_iff₀ (by norm_num [scale])).2
  exact_mod_cast Nat.div_mul_le_self (v * a) scale

noncomputable def bThree : ℝ := (6 : ℝ) ^ (1 / 3 : ℝ)

noncomputable def bTwo : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)

private theorem bThree_nonneg : 0 ≤ bThree := by unfold bThree; positivity

private theorem bTwo_nonneg : 0 ≤ bTwo := by unfold bTwo; positivity

private theorem bThree_le : bThree ≤ (181713 : ℝ) / scale := by
  apply (pow_le_pow_iff_left₀ bThree_nonneg (by norm_num [scale]) (by decide : (3 : ℕ) ≠ 0)).1
  unfold bThree
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [scale]

private theorem bTwo_le : bTwo ≤ (141422 : ℝ) / scale := by
  apply (pow_le_pow_iff_left₀ bTwo_nonneg (by norm_num [scale]) (by decide : (2 : ℕ) ≠ 0)).1
  unfold bTwo
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [scale]

private theorem rho_ge : (221336 : ℝ) / scale ≤ rho := by
  apply (pow_le_pow_iff_left₀ (by norm_num [scale]) rho_pos.le (by decide : (4 : ℕ) ≠ 0)).1
  rw [rho_pow_four]
  norm_num [scale]

def upperThree : ℕ → ℕ
  | 0 => scale
  | a + 1 => roundUp (upperThree a) 181713

/-- The integer weight used by the prefix search for one local matching. -/
def upperWeight (a : ℕ) : ℕ → ℕ
  | 0 => upperThree a
  | b + 1 => roundUp (upperWeight a b) 141422

private theorem upperThree_bound (a : ℕ) :
    (scale : ℝ) * bThree ^ a ≤ upperThree a := by
  induction a with
  | zero => simp [upperThree]
  | succ a ih =>
    simp only [upperThree, pow_succ, ← mul_assoc]
    calc
      _ ≤ (upperThree a : ℝ) * ((181713 : ℝ) / scale) :=
        mul_le_mul ih bThree_le bThree_nonneg (by positivity)
      _ ≤ _ := roundUp_bound _ _

theorem upperWeight_bound (a b : ℕ) :
    (scale : ℝ) * (bThree ^ a * bTwo ^ b) ≤ upperWeight a b := by
  induction b with
  | zero => simpa [upperWeight] using upperThree_bound a
  | succ b ih =>
    rw [upperWeight, pow_succ, ← mul_assoc, ← mul_assoc]
    calc
      _ ≤ (upperWeight a b : ℝ) * ((141422 : ℝ) / scale) :=
        mul_le_mul (by simpa [mul_assoc] using ih) bTwo_le bTwo_nonneg (by positivity)
      _ ≤ _ := roundUp_bound _ _

/-- At a prefix with c≥7 touched columns, the threshold index is c−7. -/
def lowerThreshold : ℕ → ℕ
  | 0 => 148 * scale
  | k + 1 => roundDown (lowerThreshold k) 221336

theorem lowerThreshold_bound (k : ℕ) :
    (lowerThreshold k : ℝ) ≤ (scale : ℝ) * (148 * rho ^ k) := by
  induction k with
  | zero => norm_num [lowerThreshold, scale]
  | succ k ih =>
    simp only [lowerThreshold, pow_succ, ← mul_assoc]
    calc
      _ ≤ (lowerThreshold k : ℝ) * ((221336 : ℝ) / scale) := roundDown_bound _ _
      _ ≤ _ := mul_le_mul (by simpa [mul_assoc] using ih) rho_ge (by norm_num [scale])
        (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (pow_nonneg rho_pos.le _))

/-- One group of local matchings using the same set of columns. -/
structure WeightTerm where
  count : ℕ
  degreeThree : ℕ
  degreeTwo : ℕ

def integerUpper (terms : List WeightTerm) : ℕ :=
  (terms.map fun t => t.count * upperWeight t.degreeThree t.degreeTwo).sum

noncomputable def exactUpper (terms : List WeightTerm) : ℝ :=
  (terms.map fun t => (t.count : ℝ) * (bThree ^ t.degreeThree * bTwo ^ t.degreeTwo)).sum

theorem integerUpper_bound (terms : List WeightTerm) :
    (scale : ℝ) * exactUpper terms ≤ integerUpper terms := by
  induction terms with
  | nil => simp [exactUpper, integerUpper]
  | cons t ts ih =>
    have h := mul_le_mul_of_nonneg_left
      (upperWeight_bound t.degreeThree t.degreeTwo) (show 0 ≤ (t.count : ℝ) by positivity)
    simp only [exactUpper, integerUpper, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    simp only [exactUpper, integerUpper] at ih
    linarith only [ih, h, show (scale : ℝ) *
      ((t.count : ℝ) * (bThree ^ t.degreeThree * bTwo ^ t.degreeTwo) +
        (List.map (fun t => (t.count : ℝ) * (bThree ^ t.degreeThree * bTwo ^ t.degreeTwo)) ts).sum) =
        t.count * ((scale : ℝ) * (bThree ^ t.degreeThree * bTwo ^ t.degreeTwo)) +
        (scale : ℝ) *
          (List.map (fun t => (t.count : ℝ) * (bThree ^ t.degreeThree * bTwo ^ t.degreeTwo)) ts).sum
      by ring]

/-- Every prefix pruned by the integer comparison satisfies the strict real bound. -/
theorem integer_prune_sound (terms : List WeightTerm) (k : ℕ)
    (h : integerUpper terms < lowerThreshold k) :
    exactUpper terms < 148 * rho ^ k := by
  have h' : (integerUpper terms : ℝ) < (lowerThreshold k : ℝ) := by exact_mod_cast h
  have hscaled := (integerUpper_bound terms).trans_lt (h'.trans_le (lowerThreshold_bound k))
  exact lt_of_mul_lt_mul_left hscaled (show (0 : ℝ) ≤ scale by positivity)

private theorem roundUp_le_double (v a : ℕ) (ha : a ≤ 2 * scale) :
    roundUp v a ≤ v * 2 := by
  have hmul := Nat.mul_le_mul_left v ha
  unfold roundUp
  apply (Nat.div_le_iff_le_mul (show 0 < scale by decide)).mpr
  simp only [scale] at *
  omega

private theorem upperThree_nat_bound (a : ℕ) : upperThree a ≤ scale * 2 ^ a := by
  induction a with
  | zero => simp [upperThree]
  | succ a ih =>
    rw [upperThree]
    exact (roundUp_le_double _ _ (by decide)).trans
      (by simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right 2 ih)

private theorem upperWeight_nat_bound (a b : ℕ) : upperWeight a b ≤ scale * 2 ^ (a + b) := by
  induction b with
  | zero => simpa [upperWeight] using upperThree_nat_bound a
  | succ b ih =>
    rw [upperWeight]
    apply (roundUp_le_double _ _ (by decide)).trans
    rw [Nat.add_succ, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right 2 ih

private theorem integerUpper_nat_bound (terms : List WeightTerm)
    (hw : ∀ t ∈ terms, t.degreeThree + t.degreeTwo ≤ 19) :
    integerUpper terms ≤ (terms.map WeightTerm.count).sum * (scale * 2 ^ 19) := by
  induction terms with
  | nil => simp [integerUpper]
  | cons t ts ih =>
    have hweight := (upperWeight_nat_bound t.degreeThree t.degreeTwo).trans
      (Nat.mul_le_mul_left scale
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hw t List.mem_cons_self)))
    have htail := ih fun u hu => hw u (List.mem_cons_of_mem _ hu)
    simp only [integerUpper, List.map_cons, List.sum_cons]
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left t.count hweight) htail

/-- The upper sum fits in a signed 64-bit integer at the search's stated
maximum number of unused columns and local injections. -/
theorem integerUpper_fits_int64 (terms : List WeightTerm)
    (hw : ∀ t ∈ terms, t.degreeThree + t.degreeTwo ≤ 19)
    (hm : (terms.map WeightTerm.count).sum ≤ 4 ^ 9) :
    integerUpper terms < 2 ^ 63 :=
  (integerUpper_nat_bound terms hw).trans_lt
    ((Nat.mul_le_mul_right _ hm).trans_lt (by decide))

end Minc4.Prefix
