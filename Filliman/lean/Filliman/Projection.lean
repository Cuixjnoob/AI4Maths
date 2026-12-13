module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

open Finset

@[expose] public section

namespace Filliman

/-- A projection onto a subspace containing the all-ones vector. -/
structure LiftedProjection (ι : Type*) [Fintype ι] where
  P : Matrix ι ι ℝ
  symmetric : P.IsSymm
  idempotent : P * P = P
  row_one : ∀ i, ∑ j, P i j = 1

variable {ι : Type*} [Fintype ι]

private theorem projection_row_dot {P : Matrix ι ι ℝ} (hs : P.IsSymm) (hp : P * P = P) (i j : ι) :
    ∑ t, P i t * P j t = P i j := calc
  _ = (P * P) i j := by simp_rw [Matrix.mul_apply, hs.apply j]
  _ = _ := by rw [hp]

private theorem projection_entry_sq {P : Matrix ι ι ℝ} (hs : P.IsSymm) (hp : P * P = P) (i j : ι) :
    P i j ^ 2 ≤ P i i * P j j := by
  simpa only [← pow_two, projection_row_dot hs hp, pow_two] using
    sum_mul_sq_le_sq_mul_sq univ (P i) (P j)

namespace LiftedProjection

def c (A : LiftedProjection ι) (i : ι) : ℝ := A.P i i

/-- The Gram matrix of orthonormal lifted rows, expressed as a projection. -/
def of_orthonormalRows {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℝ) (hV : V * V.transpose = 1)
    (hone : ∀ i, ∑ j, (V.transpose * V) i j = 1) : LiftedProjection ι where
  P := V.transpose * V
  symmetric := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  idempotent := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
  row_one := hone

theorem trace_of_orthonormalRows {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℝ) (hV : V * V.transpose = 1)
    (hone : ∀ i, ∑ j, (V.transpose * V) i j = 1) :
    (∑ i, (of_orthonormalRows V hV hone).c i) = (Fintype.card κ : ℝ) := by
  change Matrix.trace (V.transpose * V) = _
  rw [Matrix.trace_mul_comm, hV, Matrix.trace_one]

variable (A : LiftedProjection ι)

noncomputable def rho (i j : ι) : ℝ := A.P i j / Real.sqrt (A.c i * A.c j)

theorem row_dot (i j : ι) : ∑ t, A.P i t * A.P j t = A.P i j :=
  projection_row_dot A.symmetric A.idempotent i j

theorem row_sq (i : ι) : ∑ j, A.P i j ^ 2 = A.c i := by simp_rw [pow_two, A.row_dot, c]

theorem c_pos (i : ι) : 0 < A.c i := by
  have hs := sum_mul_sq_le_sq_mul_sq univ (A.P i) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, A.row_one, A.row_sq, one_pow, sum_const, card_univ, nsmul_eq_mul] at hs
  by_contra! h
  have hh := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg' (α := ℝ) (Fintype.card ι))
  linarith

theorem rho_symm (i j : ι) : A.rho i j = A.rho j i := by
  rw [rho, rho, A.symmetric.apply i j, mul_comm]

theorem rho_diag (i : ι) : A.rho i i = 1 := by
  have h : 0 < A.c i := A.c_pos i
  rw [rho, ← pow_two, Real.sqrt_sq h.le]
  exact div_self h.ne'

theorem rho_sq_mul (i j : ι) : A.c i * A.c j * A.rho i j ^ 2 = A.P i j ^ 2 := by
  have h : 0 < A.c i * A.c j := mul_pos (A.c_pos i) (A.c_pos j)
  rw [rho, div_pow, Real.sq_sqrt h.le]
  rw [mul_comm (A.c i * A.c j), div_mul_cancel₀ _ h.ne']

theorem rho_sq_le (i j : ι) : A.rho i j ^ 2 ≤ 1 := by
  have h : 0 < A.c i * A.c j := mul_pos (A.c_pos i) (A.c_pos j)
  rw [rho, div_pow, Real.sq_sqrt h.le, div_le_iff₀ h, one_mul]
  exact projection_entry_sq A.symmetric A.idempotent i j

theorem rho_abs_le (i j : ι) : |A.rho i j| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp (A.rho_sq_le i j)

theorem row_normalized (i : ι) : ∑ j, A.c j * A.rho i j ^ 2 = 1 := by
  apply (mul_right_inj' (A.c_pos i).ne').mp
  rw [mul_sum, mul_one]
  calc
    _ = ∑ j, A.P i j ^ 2 := sum_congr rfl fun j _ ↦ by rw [← mul_assoc, A.rho_sq_mul]
    _ = _ := A.row_sq i

theorem c_le_one (i : ι) : A.c i ≤ 1 := by
  have H := single_le_sum (s := univ) (f := fun j ↦ A.P i j ^ 2)
    (fun j _ ↦ sq_nonneg _) (mem_univ i)
  rw [A.row_sq] at H
  have hx := A.c_pos i
  by_contra! h
  have hn := mul_pos hx (sub_pos.mpr h)
  change A.c i ^ 2 ≤ A.c i at H
  nlinarith

theorem complementary_sq (i j : ι) (hij : i ≠ j) :
    A.rho i j ^ 2 ≤ (1 / A.c i - 1) * (1 / A.c j - 1) := by
  classical
  let Q : Matrix ι ι ℝ := 1 - A.P
  have hQs : Q.IsSymm := by
    unfold Matrix.IsSymm Q
    ext x y
    simp [Matrix.one_apply, eq_comm, A.symmetric.apply x y]
  have hQp : Q * Q = Q := by
    dsimp [Q]
    noncomm_ring [A.idempotent]
  have hQ := projection_entry_sq hQs hQp i j
  simp only [Q, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.one_apply_eq, zero_sub, neg_sq] at hQ
  have h : 0 < A.c i * A.c j := mul_pos (A.c_pos i) (A.c_pos j)
  apply (mul_le_mul_iff_of_pos_left h).mp
  rw [A.rho_sq_mul]
  convert hQ using 1
  unfold c
  field_simp [show A.P i i ≠ 0 from (A.c_pos i).ne', show A.P j j ≠ 0 from (A.c_pos j).ne']

noncomputable def entropy : ℝ := ∑ i, A.c i * Real.log (1 / A.c i)

noncomputable def angularSum (K : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, A.P i j ^ 2 * K (A.rho i j)

noncomputable def angularDefect : ℝ := A.angularSum (fun r ↦ 1 - r)

theorem angularDefect_nonneg : 0 ≤ A.angularDefect := by
  unfold angularDefect angularSum
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_trans (le_abs_self _) (A.rho_abs_le i j)))

theorem angular_split (K : ℝ → ℝ) :
    A.angularSum K = A.angularSum (fun r ↦ K r - (1 - r) / 1000) + A.angularDefect / 1000 := by
  unfold angularDefect angularSum
  simp_rw [sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

private theorem row_eq_of_rho_one (i j : ι) (hρ : A.rho i j = 1) : A.P i = A.P j := by
  let x := Real.sqrt (A.c i)
  let y := Real.sqrt (A.c j)
  have hx : 0 < x := Real.sqrt_pos.mpr (A.c_pos i)
  have hy : 0 < y := Real.sqrt_pos.mpr (A.c_pos j)
  have hxx : x^2 = A.c i := Real.sq_sqrt (A.c_pos i).le
  have hyy : y^2 = A.c j := Real.sq_sqrt (A.c_pos j).le
  have hP : A.P i j = x * y := by
    unfold rho at hρ
    rw [Real.sqrt_mul (A.c_pos i).le] at hρ
    exact (div_eq_one_iff_eq (mul_pos hx hy).ne').mp hρ
  have H : ∑ t, (y * A.P i t - x * A.P j t)^2 = 0 := by
    calc
      _ = y^2 * (∑ t, A.P i t ^ 2) + x^2 * (∑ t, A.P j t ^ 2) -
          2*x*y*(∑ t, A.P i t * A.P j t) := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ ↦ by ring
      _ = _ := by rw [A.row_sq, A.row_sq, A.row_dot, hP, ← hxx, ← hyy]; ring
  have he (t : ι) : y * A.P i t = x * A.P j t := by
    have h := single_le_sum (s := univ) (f := fun t ↦ (y * A.P i t - x * A.P j t)^2)
      (fun t _ ↦ sq_nonneg _) (mem_univ t)
    rw [H] at h
    have hh := pow_eq_zero_iff (n := 2) (by decide) |>.mp (le_antisymm h (sq_nonneg _))
    exact sub_eq_zero.mp hh
  have hyx : y = x := by
    have hh : (∑ t, y * A.P i t) = ∑ t, x * A.P j t := sum_congr rfl (fun t _ ↦ he t)
    simpa only [← mul_sum, A.row_one, mul_one] using hh
  funext t
  exact (mul_right_inj' hx.ne').mp (by simpa only [hyx] using he t)

/-- The row-equivalence class of a vertex. -/
noncomputable def rowClass (i : ι) : Finset ι := by
  classical
  exact univ.filter (fun t ↦ A.P i = A.P t)

/-- The matrix entry obtained by averaging on a row-equivalence class. -/
noncomputable def blockEntry (i j : ι) : ℝ := by
  classical
  exact if A.P i = A.P j then 1 / (A.rowClass i).card else 0

/-- At zero angular defect the projection averages over the equivalence classes of equal rows. -/
theorem block_average_of_zero_defect (hD : A.angularDefect = 0) (i j : ι) :
    A.P i j = A.blockEntry i j := by
  classical
  have hnon (x y : ι) : 0 ≤ A.P x y ^ 2 * (1 - A.rho x y) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_trans (le_abs_self _) (A.rho_abs_le x y)))
  have hzero (t : ι) : A.P i t ^ 2 * (1 - A.rho i t) = 0 := by
    have Ht := single_le_sum (s := univ) (f := fun t ↦ A.P i t ^ 2 * (1 - A.rho i t))
      (fun t _ ↦ hnon i t) (mem_univ t)
    have Hi := single_le_sum (s := univ) (f := fun i ↦ ∑ t, A.P i t ^ 2 * (1 - A.rho i t))
      (fun i _ ↦ sum_nonneg fun t _ ↦ hnon i t) (mem_univ i)
    exact le_antisymm (Ht.trans (Hi.trans_eq hD)) (hnon i t)
  have he (t : ι) : A.P i t = if A.P i = A.P t then A.c i else 0 := by
    by_cases h : A.P i = A.P t
    · rw [ite_eq_left h, ← A.symmetric.apply i t]
      exact (congrFun h i).symm
    · rw [ite_eq_right h]
      rcases mul_eq_zero.mp (hzero t) with hh | hh
      · exact (pow_eq_zero_iff (n := 2) (by decide)).mp hh
      · exact (h (A.row_eq_of_rho_one i t (eq_comm.mp (sub_eq_zero.mp hh)))).elim
  have hcard : ((A.rowClass i).card : ℝ) * A.c i = 1 := calc
    _ = ∑ t ∈ A.rowClass i, A.c i := by simp [nsmul_eq_mul]
    _ = ∑ t, A.P i t := by
      rw [rowClass, sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases H : A.P i = A.P t <;> simpa [H] using (he t).symm
    _ = 1 := A.row_one i
  rw [he, blockEntry]
  by_cases h : A.P i = A.P j
  · simp only [h, ↓reduceIte]
    exact (eq_div_iff (show ((A.rowClass i).card : ℝ) ≠ 0 by
      intro H; rw [H, zero_mul] at hcard; norm_num at hcard)).mpr (by linarith [hcard])
  · simp [h]

end LiftedProjection
end Filliman
