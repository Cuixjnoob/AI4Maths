module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic

open Finset
open scoped BigOperators

public section

namespace PolyaSquare

/-- One fourth of the integral of a monomial over the centered square frame. -/
@[expose] def moment (r : ℚ) (a b : ℕ) : ℚ :=
  if a % 2 = 1 ∨ b % 2 = 1 then 0
  else (1 - r ^ (a + b + 2)) / ((a + 1) * (b + 1) : ℕ)

@[expose] def monomials (degree : ℕ) : List (ℕ × ℕ) :=
  (List.range (degree + 1)).flatMap fun a ↦ (List.range (degree + 1 - a)).map (a, ·)

@[expose] def ritzEntry (r threshold : ℚ) (row col : ℕ × ℕ) : ℚ :=
  let (a, b) := row
  let (c, d) := col
  threshold * moment r (a + c) (b + d) -
    (a * c : ℕ) * moment 0 (a + c - 2) (b + d) -
    (b * d : ℕ) * moment 0 (a + c) (b + d - 2)

@[expose] def ritzMatrix (r threshold : ℚ) (degree : ℕ) :
    Matrix (Fin (monomials degree).length) (Fin (monomials degree).length) ℚ :=
  fun i j ↦ ritzEntry r threshold ((monomials degree).get i) ((monomials degree).get j)

@[expose] def schurComplement {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j ↦ M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0

/-- Symmetric elimination without row exchanges. A zero pivot invalidates
the certificate. Each Schur complement is stored before continuing. -/
@[expose] def pivots : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Option (List ℚ)
  | 0, _ => some []
  | n + 1, M =>
      let p := M 0 0
      if p = 0 then none
      else
        let S := schurComplement M
        let entries : Vector (Vector ℚ n) n := Vector.ofFn fun i ↦
          Vector.ofFn fun j ↦ S i j
        (pivots n (fun i j ↦ (entries.get i).get j)).map (p :: ·)

@[expose] def positivePivots (r threshold : ℚ) (degree : ℕ) : Option ℕ :=
  (pivots _ (ritzMatrix r threshold degree)).map fun ps ↦ (ps.filter (0 < ·)).length

/-- The five rational elimination certificates in the order of the Ritz table.
A value of `some` certifies that every pivot was nonzero. -/
theorem ritz_pivot_counts :
    positivePivots (7 / 10) 17 7 = some 7 ∧
    positivePivots (3 / 5) 36 7 = some 12 ∧
    positivePivots (2 / 3) 59 10 = some 16 ∧
    positivePivots (1 / 2) 59 7 = some 18 ∧
    positivePivots (5 / 8) 118 10 = some 29 := by
  native_decide

@[expose] def squareLevels : List ℕ :=
  let levels := (List.range 9).flatMap fun i ↦ (List.range 9).map fun j ↦ i ^ 2 + j ^ 2
  (List.range 41).flatMap fun q ↦ levels.filter (· == q)

/-- The `k`th level in the range `2 ≤ k ≤ 39`, with zero-based `i = k-2`. -/
@[expose] def lowLevel (i : Fin 38) : ℕ :=
  squareLevels[i.val + 1]?.getD 0

@[expose] def lowSigma (i : Fin 38) : ℚ :=
  (lowLevel i : ℚ) / (1 - (9 / 2500 : ℚ) * (i.val + 2 : ℕ))

theorem low_levels_cover (i j : ℕ) (h : i ^ 2 + j ^ 2 ≤ 40) : i < 9 ∧ j < 9 := by
  constructor
  · by_contra! hi
    have hh := Nat.pow_le_pow_left hi 2
    omega
  · by_contra! hj
    have hh := Nat.pow_le_pow_left hj 2
    omega

/-- The exact tests for the first 39 Neumann modes. The constant mode uses no
comparison, leaving 38 squared-gap inequalities. -/
theorem low_neumann_certificate :
    squareLevels[38]? = some 40 ∧ ∀ i : Fin 38,
      let σ := lowSigma i
      let gap := ((i.val + 1 : ℕ) : ℚ) - (3141592654 / 10 ^ 9 : ℚ) * σ / 4
      0 ≤ σ ∧ 0 < gap ∧ σ / 2500 < gap ^ 2 := by
  decide +kernel

/-- The rational squared-gap test implies the required strict inequality
with the square root, for every upper enclosure of the chosen phase constant. -/
theorem low_neumann_gap (i : Fin 38) (p : ℝ) (hp : p ≤ 3141592654 / 10 ^ 9) :
    p * (lowSigma i : ℝ) / 4 + Real.sqrt (lowSigma i : ℝ) / 50 < i.val + 1 := by
  obtain ⟨hσ, hg, hsq⟩ := low_neumann_certificate.2 i
  let σ : ℝ := lowSigma i
  let gap : ℝ := (i.val : ℝ) + 1 - (3141592654 / 10 ^ 9 : ℝ) * σ / 4
  have hσ' : 0 ≤ σ := Rat.cast_nonneg.mpr hσ
  have hg' : 0 < gap := by
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hg
    push_cast at hcast
    exact hcast
  have hsq' : σ / 2500 < gap ^ 2 := by
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hsq
    push_cast at hcast
    exact hcast
  have hs : Real.sqrt σ / 50 < gap := by
    have hroot := Real.sq_sqrt hσ'
    have hsnonneg : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg _
    apply (sq_lt_sq₀ (by positivity) hg'.le).mp
    nlinarith
  have hb : p * σ ≤ (3141592654 / 10 ^ 9 : ℝ) * σ :=
    mul_le_mul_of_nonneg_right hp hσ'
  change p * σ / 4 + Real.sqrt σ / 50 < (i.val : ℝ) + 1
  dsimp [gap] at hs
  linarith

theorem low_neumann_gap_pi (i : Fin 38) :
    Real.pi * (lowSigma i : ℝ) / 4 + Real.sqrt (lowSigma i : ℝ) / 50 < i.val + 1 :=
  low_neumann_gap i Real.pi (le_trans Real.pi_lt_d20.le (by norm_num))

/-- Quadratic form in the monomial coordinates. -/
@[expose] def quadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, M i j * x j

/-- The elimination step is a real congruence: it separates a single
diagonal square and the quadratic form of the Schur complement. -/
theorem quadratic_schur {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hM : M.IsSymm) (hp : M 0 0 ≠ 0) (x : ℝ) (v : Fin n → ℝ) :
    quadratic M (Fin.cons x v) =
      M 0 0 * (x + (∑ i, M 0 i.succ * v i) / M 0 0) ^ 2 +
        quadratic (schurComplement M) v := by
  let p := M 0 0
  let S := ∑ i, M 0 i.succ * v i
  let tail : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ M i.succ j.succ
  have hcol (i : Fin n) : M i.succ 0 = M 0 i.succ := (hM.apply i.succ 0).symm
  have hsplit : quadratic M (Fin.cons x v) = p * x ^ 2 + 2 * x * S + quadratic tail v := by
    simp only [quadratic, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add,
      sum_add_distrib, tail, p, S]
    have hcross :
        (∑ i, v i * (M i.succ 0 * x)) = x * ∑ i, M 0 i.succ * v i := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _ ↦ by rw [hcol]; ring)
    rw [hcross]
    ring
  have hreduce : quadratic (schurComplement M) v = quadratic tail v - S ^ 2 / p := by
    simp only [quadratic, schurComplement, sub_mul, sum_sub_distrib, mul_sub, tail]
    congr 1
    calc
      (∑ i, v i * ∑ j, M i.succ 0 * M 0 j.succ / p * v j)
          = ∑ i, v i * ((M 0 i.succ / p) * S) := by
        apply sum_congr rfl
        intro i _
        congr 1
        dsimp only [S]
        rw [mul_sum]
        exact sum_congr rfl (fun j _ ↦ by rw [hcol]; ring)
      _ = _ := by
        calc
          (∑ i, v i * ((M 0 i.succ / p) * S))
              = ∑ i, (M 0 i.succ * v i) * (S / p) :=
            sum_congr rfl (fun i _ ↦ by ring)
          _ = _ := by
            rw [← sum_mul]
            change S * (S / p) = S ^ 2 / p
            ring
  rw [hsplit, hreduce]
  change p * x ^ 2 + 2 * x * S + quadratic tail v =
    p * (x + S / p) ^ 2 + (quadratic tail v - S ^ 2 / p)
  have hp' : p ≠ 0 := hp
  field_simp
  ring

end PolyaSquare
