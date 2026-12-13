module

public import Filliman.Scalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv

open Finset Set MeasureTheory

@[expose] public section

namespace Filliman

/-- Scalar damping in the frame-row bound for `q ≥ 2`. -/
noncomputable def damp (x : ℝ) : ℝ := x * Real.exp ((11 / 50 : ℝ) * (x - 1))

private theorem convex_damp : ConvexOn ℝ (Set.Icc 0 1) damp := by
  let k : ℝ := 11 / 50
  have hk : 0 < k := by norm_num [k]
  have h₁ (x : ℝ) :
      HasDerivAt damp (Real.exp (k * (x - 1)) * (1 + k * x)) x := by
    have h := ((hasDerivAt_id x).mul
      (((hasDerivAt_id x).sub_const 1).const_mul k).exp)
    convert h using 1
    · rfl
    · simp only [id_eq]
      ring
  have h₂ (x : ℝ) :
      HasDerivAt (fun y ↦ Real.exp (k * (y - 1)) * (1 + k * y))
        (Real.exp (k * (x - 1)) * k * (2 + k * x)) x := by
    have h := (((hasDerivAt_id x).sub_const 1).const_mul k).exp.mul
      (((hasDerivAt_id x).const_mul k).const_add 1)
    convert h using 1
    · rfl
    · simp only [id_eq]
      ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (by unfold damp; fun_prop)
    (fun x _ ↦ (h₁ x).hasDerivWithinAt) (fun x _ ↦ (h₂ x).hasDerivWithinAt) (fun x hx ↦ ?_)
  have hx' : 0 ≤ x := (interior_subset hx).1
  positivity

private theorem convex_pair_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    {l r x y : ℝ} (hl : l ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hlx : l ≤ x) (hxr : x ≤ r) (hs : x + y = l + r) :
    f x + f y ≤ f l + f r := by
  by_cases h : l = r
  · have hx : x = l := le_antisymm (h ▸ hxr) hlx
    have hy : y = l := by linarith
    simp [hx, hy, h]
  have hpos : 0 < r - l := by
    have := lt_of_le_of_ne (hlx.trans hxr) h
    linarith
  let a := (r - x) / (r - l)
  have ha : 0 ≤ a := div_nonneg (by linarith) hpos.le
  have ha' : 0 ≤ 1 - a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hpos).mpr (by linarith)
  have hsum : a + (1 - a) = 1 := by ring
  have hx : a * l + (1 - a) * r = x := by
    dsimp [a]
    field_simp
    ring
  have hy : (1 - a) * l + a * r = y := by linarith
  have H₁ := hf.2 hl hr ha ha' hsum
  have H₂ := hf.2 hl hr ha' ha (by linarith only [hsum])
  simp only [smul_eq_mul, hx] at H₁
  simp only [smul_eq_mul, hy] at H₂
  nlinarith

private theorem damp_zero : damp 0 = 0 := by simp [damp]
private theorem damp_one : damp 1 = 1 := by simp [damp]

/-- In a row of weights in `[0,1]`, maximal damping sum is attained by
packing all but the fractional remainder at the endpoints. -/
theorem damp_sum_le_floor {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) :
    let z := ∑ i ∈ s, b i
    (∑ i ∈ s, damp (b i)) ≤ (⌊z⌋₊ : ℝ) + damp (z - ⌊z⌋₊) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp [damp_zero]
  | @insert i s his ih =>
    have hbi := hb i (mem_insert_self _ _)
    have hbs : ∀ j ∈ s, b j ∈ Set.Icc 0 1 := fun j hj ↦ hb j (mem_insert_of_mem hj)
    specialize ih hbs
    rw [sum_insert his, sum_insert his]
    let z := ∑ j ∈ s, b j
    let n := ⌊z⌋₊
    let y := z - (n : ℝ)
    have hz : 0 ≤ z := sum_nonneg fun j hj ↦ (hbs j hj).1
    have hy₀ : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hz)
    have hy₁ : y < 1 := by
      have := Nat.lt_floor_add_one z
      dsimp [y, n]
      linarith
    have hz' : (n : ℝ) + y = z := by dsimp [y]; ring
    change (∑ j ∈ s, damp (b j)) ≤ n + damp y at ih
    have hxy : b i + z = b i + y + (n : ℝ) := by linarith
    by_cases h : b i + y < 1
    · have hxy₀ : 0 ≤ b i + y := add_nonneg hbi.1 hy₀
      have hf : ⌊b i + y⌋₊ = 0 := Nat.floor_eq_zero.mpr h
      have hf' : ⌊b i + z⌋₊ = n := by rw [hxy, Nat.floor_add_natCast hxy₀, hf, zero_add]
      have he : b i + z - (n : ℝ) = b i + y := by linarith
      have H := convex_pair_le convex_damp (l := 0) (r := b i + y) (x := b i) (y := y)
        (by norm_num) ⟨hxy₀, h.le⟩ hbi.1 (by linarith) (by ring)
      rw [damp_zero, zero_add] at H
      rw [hf', he]
      linarith
    · have h' : 1 ≤ b i + y := le_of_not_gt h
      have hxy₀ : 0 ≤ b i + y - 1 := by linarith
      have hxy₁ : b i + y - 1 < 1 := by linarith [hbi.2]
      have hf : ⌊b i + y - 1⌋₊ = 0 := Nat.floor_eq_zero.mpr hxy₁
      have he : b i + z = b i + y - 1 + ((n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hf' : ⌊b i + z⌋₊ = n + 1 := by
        rw [he, Nat.floor_add_natCast hxy₀, hf, zero_add]
      have hres : b i + z - ((n + 1 : ℕ) : ℝ) = b i + y - 1 := by rw [he]; ring
      have H := convex_pair_le convex_damp (l := b i + y - 1) (r := 1) (x := b i) (y := y)
        ⟨hxy₀, hxy₁.le⟩ (by norm_num) (by linarith) hbi.2 (by ring)
      rw [damp_one] at H
      rw [hf', hres, Nat.cast_add, Nat.cast_one]
      linarith

private theorem log_slope_le (q : ℝ) (hq : 2 ≤ q) :
    (q + 1) * Real.log (1 + 1 / q) - 1 ≤ 11 / 50 := by
  let f (x : ℝ) := (x + 1) * Real.log (1 + 1 / x) - 1
  have H (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (Real.log (1 + 1 / x) - 1 / x) x := by
    have hpos : 0 < 1 + x⁻¹ := by positivity
    have hh := (((((hasDerivAt_id x).add_const 1).mul
      ((((hasDerivAt_id x).inv hx.ne').const_add (1 : ℝ)).log hpos.ne')).sub_const 1))
    convert hh using 1
    · ext t
      simp [f, one_div]
    · simp only [id_eq, one_div, Pi.inv_apply]
      field_simp
      ring
  have Hmono : AntitoneOn f (Set.Ici (2 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun x hx ↦ (H x (by have := mem_Ici.mp hx; linarith)).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (H x (by have := mem_Ici.mp (interior_subset hx); linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by have := mem_Ici.mp (interior_subset hx); linarith
      rw [(H x hx').deriv]
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/x by positivity)
      linarith
  have h₂ : f 2 ≤ 11 / 50 := by
    unfold f
    norm_num
    rw [show (3 / 2 : ℝ) = 3 / (2 : ℝ) by ring, Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  exact (Hmono (show (2 : ℝ) ∈ Set.Ici 2 from le_rfl) hq hq).trans h₂

/-- Comparison of the packed row with the affine logarithm. -/
private theorem damp_chord_between (q a : ℝ) (hq : 2 ≤ q) (ha₀ : 0 ≤ a) (ha : a ≤ 1) :
    q + damp a ≤ Real.exp (logChord q (q + a)) := by
  have hq₀ : 0 < q := by linarith
  let L := Real.log (1 + 1 / q)
  let T := (q + 1) * L - 1
  let R := Real.exp ((a - 1) * T)
  have hL : 0 < L := Real.log_pos <| by have : 0 < 1/q := div_pos zero_lt_one hq₀; linarith
  have hEL : Real.exp L = 1 + 1 / q := Real.exp_log (by positivity)
  have hpos : 0 < R := Real.exp_pos _
  have hT : T ≤ 11 / 50 := log_slope_le q hq
  have hRd : Real.exp ((11 / 50 : ℝ) * (a - 1)) ≤ R := by
    rw [Real.exp_le_exp]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) (sub_nonpos.mpr ha)]
  have hpt (t : ℝ) :
      R * ((1 + (a - 1) * (t - T)) * Real.exp t) ≤ Real.exp (a * t) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((a - 1) * (t - T)))
      (Real.exp_pos t).le
    have H := mul_le_mul_of_nonneg_left h hpos.le
    convert H using 1
    · ring
    · dsimp [R]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
  have hi := intervalIntegral.integral_mono_on hL.le
    (show IntervalIntegrable (fun t ↦ R * ((1 + (a - 1) * (t - T)) * Real.exp t))
      volume 0 L from (show Continuous _ by fun_prop).intervalIntegrable _ _)
    (show IntervalIntegrable (fun t ↦ Real.exp (a * t)) volume 0 L from
      (show Continuous _ by fun_prop).intervalIntegrable _ _)
    (fun t _ ↦ hpt t)
  have hval : (∫ t in (0 : ℝ)..L, (1 + (a - 1) * (t - T)) * Real.exp t) = 1 / q := by
    let F (t : ℝ) := (1 + (a - 1) * (t - T - 1)) * Real.exp t
    have hF (t : ℝ) : HasDerivAt F ((1 + (a - 1) * (t - T)) * Real.exp t) t := by
      have H := (((((hasDerivAt_id t).sub_const T).sub_const 1).const_mul (a - 1)).const_add 1).mul (Real.hasDerivAt_exp t)
      convert H using 1
      · rfl
      · simp only [id_eq]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      ((show Continuous _ by fun_prop).intervalIntegrable _ _)]
    dsimp [F, T]
    rw [hEL, Real.exp_zero]
    field_simp
    ring
  rw [intervalIntegral.integral_const_mul, hval] at hi
  have hint : a * (∫ t in (0 : ℝ)..L, Real.exp (a * t)) = Real.exp (a * L) - 1 := by
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_exp, mul_zero, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left hi ha₀
  rw [hint] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hq₀.le
  rw [logChord, show q + a - q = a by ring, Real.exp_add, Real.exp_log hq₀]
  change q + damp a ≤ q * Real.exp (a * L)
  have hstep := mul_le_mul_of_nonneg_left hRd ha₀
  unfold damp
  field_simp [hq₀.ne'] at hh'
  nlinarith

/-- The row-rounding inequality of Lemma 5. -/
theorem round_row {ι : Type*} (s : Finset ι) (b : ι → ℝ) (q : ℕ) (hq : 2 ≤ q)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) :
    (∑ i ∈ s, damp (b i)) ≤ Real.exp (logChord q (∑ i ∈ s, b i)) := by
  let z := ∑ i ∈ s, b i
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hz : 0 ≤ z := sum_nonneg fun i hi ↦ (hb i hi).1
  by_cases h : (q : ℝ) ≤ z ∧ z < (q : ℝ) + 1
  · have hf : ⌊z⌋₊ = q := (Nat.floor_eq_iff hz).mpr h
    have hd := damp_sum_le_floor s b hb
    dsimp only at hd
    change (∑ i ∈ s, damp (b i)) ≤ (⌊z⌋₊ : ℝ) + damp (z - ⌊z⌋₊) at hd
    rw [hf] at hd
    have hcomp := damp_chord_between (q : ℝ) (z - q) hq' (sub_nonneg.mpr h.1) (by linarith [h.2])
    rw [show (q : ℝ) + (z - q) = z by ring] at hcomp
    exact hd.trans hcomp
  · have hd : (∑ i ∈ s, damp (b i)) ≤ z := by
      apply sum_le_sum
      intro i hi
      have Hex : Real.exp ((11 / 50 : ℝ) * (b i - 1)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        linarith [(hb i hi).2]
      unfold damp
      simpa using mul_le_mul_of_nonneg_left Hex (hb i hi).1
    refine hd.trans ?_
    rcases eq_or_lt_of_le hz with h₀ | hz'
    · rw [← h₀]
      exact (Real.exp_pos _).le
    · have H : Real.log z ≤ logChord q z := by
        by_cases h' : z = (q : ℝ) + 1
        · rw [h', logChord_right hq₀]
        apply (log_lt_logChord hq₀ hz' ?_).le
        push Not at h
        by_cases hle : (q : ℝ) ≤ z
        · exact Or.inr (lt_of_le_of_ne (h hle) (Ne.symm h'))
        · exact Or.inl (lt_of_not_ge hle)
      exact (Real.log_le_iff_le_exp hz').mp H

end Filliman
