module

public import Filliman.Projection
public import Filliman.Scalar

open Finset

public section

namespace Filliman

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite matrix estimate under the resolvent integral. Here `X` is
the compression of the inverse back into the row space. -/
theorem determinant_resolvent_bound (P : Matrix ι ι ℝ) (hPs : P.IsSymm) (hPp : P * P = P)
    (b : ι → ℝ) (X : Matrix ι ι ℝ) (hb : ∀ i, 0 < b i) (hXs : X.IsSymm)
    (hPX : P * X = X) (hXBX : (X * Matrix.diagonal b) * X = X) :
    (∑ i, ∑ j, P i j ^ 2 * (1 / b i + 1 / b j - 4 / (b i + b j))) / 2 ≤
      (∑ i, P i i / b i) - Matrix.trace X := by
  let W (i j : ι) := (P i j - b i * X i j) ^ 2 / b i
  have hpair (i j : ι) :
      P i j ^ 2 * (1 / b i + 1 / b j - 4 / (b i + b j)) ≤ W i j + W j i := by
    unfold W
    rw [hPs.apply i j, hXs.apply i j]
    exact (determinant_pair_minimum _ _ _ (hb i) (hb j)).2 _
  have hp := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hpair i j
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f := fun i j ↦ W j i)] at hp
  have hrow_sq (i : ι) : ∑ j, P i j ^ 2 = P i i := calc
    _ = (P * P) i i := by simp_rw [Matrix.mul_apply, hPs.apply i, pow_two]
    _ = _ := by rw [hPp]
  have hcross (i : ι) :
      ∑ j, P i j * X i j = X i i := by
    conv_rhs => rw [← hPX, Matrix.mul_apply]
    exact sum_congr rfl fun j _ ↦ by rw [hXs.apply i j]
  have hdiag (i : ι) :
      ∑ j, b j * X j i ^ 2 = X i i := by
    conv_rhs => rw [← hXBX, Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, ← hXs.apply i j]
    ring
  have hsum : ∑ i, ∑ j, W i j = (∑ i, P i i / b i) - Matrix.trace X := by
    have hterm (i j : ι) : W i j =
        P i j ^ 2 / b i - 2 * (P i j * X i j) + b i * X i j ^ 2 := by
      unfold W
      field_simp [(hb i).ne']
      ring
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hrow_sq, hcross]
    have hh : (∑ i, b i * ∑ j, X i j ^ 2) = ∑ i, X i i := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [hdiag]
    rw [hh]
    simp only [Matrix.trace, Matrix.diag]
    ring
  rw [hsum] at hp
  linarith


/-- The resolvent bound for the Gram projection and a symmetric inverse of its
positive diagonal compression. -/
theorem determinant_resolvent_of_compression {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℝ) (hV : V * V.transpose = 1)
    (b : ι → ℝ) (hb : ∀ i, 0 < b i) (C : Matrix κ κ ℝ) (hCs : C.IsSymm)
    (hInv : ((V * Matrix.diagonal b) * V.transpose) * C = 1) :
    let P := V.transpose * V
    (∑ i, ∑ j, P i j ^ 2 * (1 / b i + 1 / b j - 4 / (b i + b j))) / 2 ≤
      (∑ i, P i i / b i) - Matrix.trace C := by
  intro P
  have hPs : P.IsSymm := by
    unfold P Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
  let X := (V.transpose * C) * V
  have hX : X.IsSymm := by
    change C.transpose = C at hCs
    unfold X Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCs,
      Matrix.mul_assoc]
  have hPX : P * X = X := calc
    _ = ((V.transpose * (V * V.transpose)) * C) * V := by
      change (V.transpose * V) * ((V.transpose * C) * V) = _
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one]
  have hXBX : X * Matrix.diagonal b * X = X := calc
    _ = ((V.transpose * C) * (((V * Matrix.diagonal b) * V.transpose) * C)) * V := by
      unfold X
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hInv, Matrix.mul_one]
  have htrace : Matrix.trace X = Matrix.trace C := by
    unfold X
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have H := determinant_resolvent_bound P hPs hPp b X hb hX hPX hXBX
  rwa [htrace] at H

end Filliman
