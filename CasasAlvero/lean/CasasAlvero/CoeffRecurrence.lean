module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

@[expose] public section

namespace CasasAlvero

open Finset Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

/-- Clear the denominators in the logarithmic derivative of a split
polynomial. Each root occurs in the clearing factor only once. -/
theorem cleared_derivative_product {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (root : ι → K) (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i) :
    let L := fun i => X - C (root i)
    let H := ∏ i ∈ s, L i ^ m i
    let D := ∏ i ∈ s, L i
    let G := ∑ i ∈ s, C (m i : K) * ∏ j ∈ s.erase i, L j
    D * H.derivative = G * H := by
  dsimp only
  rw [derivative_prod_finset, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  let L : ι → K[X] := fun i => X - C (root i)
  have hD := Finset.mul_prod_erase s L hi
  have hH := Finset.mul_prod_erase s (fun j => L j ^ m j) hi
  change (∏ j ∈ s, L j) *
      ((∏ j ∈ s.erase i, L j ^ m j) * (L i ^ m i).derivative) =
    (C (m i : K) * ∏ j ∈ s.erase i, L j) * ∏ j ∈ s, L j ^ m j
  rw [← hD, ← hH, derivative_pow]
  have hL : (L i).derivative = 1 := by simp [L]
  rw [hL, mul_one]
  calc
    _ = (C (m i : K) * ∏ j ∈ s.erase i, L j) *
        ((L i ^ (m i - 1) * L i) * ∏ j ∈ s.erase i, L j ^ m j) := by ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (hm i hi)]

variable [CharZero K]

/-- In `D H' = G H`, the preceding `d` coefficients determine the next one
when `D(0) ≠ 0` and the degrees of `D, G` are at most `d, d-1`. -/
theorem coeff_window_step {D G H : K[X]} {d j : ℕ}
    (hD : D.natDegree ≤ d) (hG : G.natDegree < d) (hD0 : D.coeff 0 ≠ 0)
    (heq : D * H.derivative = G * H)
    (hwindow : ∀ k ≤ j, j < k + d → H.coeff k = 0) : H.coeff (j + 1) = 0 := by
  have hcoeff := congrArg (fun P : K[X] => P.coeff j) heq
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hright : ∑ i ∈ range (j + 1), G.coeff i * H.coeff (j - i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hij := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hid : i < d
    · rw [hwindow (j - i) (Nat.sub_le _ _) (by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < i), zero_mul]
  rw [hright, Finset.sum_eq_single 0] at hcoeff
  · rw [Nat.sub_zero, coeff_derivative, ← mul_assoc] at hcoeff
    have hj : (j + 1 : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    exact ((mul_eq_zero.mp hcoeff).resolve_right hj |> mul_eq_zero.mp).resolve_left hD0
  · intro i hi hine
    have hij := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hid : i ≤ d
    · rw [coeff_derivative, hwindow (j - i + 1) (by omega) (by omega), zero_mul, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < i), zero_mul]
  · intro h
    exact (h (mem_range.mpr (Nat.succ_pos j))).elim

/-- A block of `d` zero coefficients below the top would force all the
subsequent coefficients, including the leading one, to vanish. -/
theorem no_coeff_zero_window {D G H : K[X]} {d k : ℕ} (hH : H ≠ 0)
    (hD : D.natDegree ≤ d) (hG : G.natDegree < d) (hD0 : D.coeff 0 ≠ 0)
    (heq : D * H.derivative = G * H) (hk : k ≤ H.natDegree) :
    ¬ ∀ i < d, H.coeff (k + i) = 0 := by
  intro hwindow
  have hz : ∀ j, k ≤ j → H.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hkj
      by_cases hj : j < k + d
      · have hw := hwindow (j - k) (by omega)
        rwa [Nat.add_sub_of_le hkj] at hw
      · have hjpos : 0 < j := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
        exact coeff_window_step hD hG hD0 heq (fun i hi hi' => ih i (by omega) (by omega))
  exact leadingCoeff_ne_zero.mpr hH (hz _ hk)

/-- The coefficient-window obstruction for a product of powers of nonzero
linear factors, with window size the number of factors. -/
theorem split_product_no_coeff_zero_window {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (root : ι → K) (m : ι → ℕ)
    (hroot : ∀ i ∈ s, root i ≠ 0) (hm : ∀ i ∈ s, 0 < m i) (k : ℕ)
    (hk : k ≤ (∏ i ∈ s, (X - C (root i)) ^ m i).natDegree) :
    ¬ ∀ l < s.card, (∏ i ∈ s, (X - C (root i)) ^ m i).coeff (k + l) = 0 := by
  let L : ι → K[X] := fun i => X - C (root i)
  let H := ∏ i ∈ s, L i ^ m i
  let D := ∏ i ∈ s, L i
  let G := ∑ i ∈ s, C (m i : K) * ∏ j ∈ s.erase i, L j
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    pow_ne_zero _ (X_sub_C_ne_zero _))
  have hD : D.natDegree ≤ s.card := by
    refine (natDegree_prod_le s L).trans ?_
    simp [L]
  have hG : G.natDegree < s.card := by
    have hb : G.natDegree ≤ s.card - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      refine (natDegree_mul_le.trans ?_)
      simp only [natDegree_C, zero_add]
      exact (natDegree_prod_le (s.erase i) L).trans (by simp [L, card_erase_of_mem hi])
    have hpos := card_pos.mpr hs
    omega
  have hD0 : D.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    simpa [L, Finset.prod_ne_zero_iff] using hroot
  exact no_coeff_zero_window hH hD hG hD0 (cleared_derivative_product s root m hm) hk

/-- A root of multiplicity `mult` cannot be a witness for a consecutive
window of derivative orders of length equal to the number of other roots. -/
theorem split_product_no_repeated_hasse_witness_window {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (root : ι → K) (m : ι → ℕ)
    (w : K) (mult k : ℕ) (hroot : ∀ i ∈ s, root i ≠ w) (hm : ∀ i ∈ s, 0 < m i)
    (hk : k ≤ (∏ i ∈ s, (X - C (root i - w)) ^ m i).natDegree) :
    let f := (X - C w) ^ mult * ∏ i ∈ s, (X - C (root i)) ^ m i
    ¬ ∀ l < s.card, (hasseDeriv (k + l + mult) f).IsRoot w := by
  let H : K[X] := ∏ i ∈ s, (X - C (root i - w)) ^ m i
  let f : K[X] := (X - C w) ^ mult * ∏ i ∈ s, (X - C (root i)) ^ m i
  have hw : taylor w f = X ^ mult * H := by
    have hshift (z : K) : taylor w (X - C z) = X - C (z - w) := by
      simp only [map_sub, taylor_X, taylor_C]
      ring
    rw [show f = (X - C w) ^ mult * ∏ i ∈ s, (X - C (root i)) ^ m i from rfl,
      taylor_mul, taylor_pow, taylor_X_sub_C]
    congr 1
    change (taylorAlgHom w) (∏ i ∈ s, (X - C (root i)) ^ m i) = H
    simp [H, map_prod, hshift]
  change ¬ ∀ l < s.card, (hasseDeriv (k + l + mult) f).IsRoot w
  intro h
  apply split_product_no_coeff_zero_window s hs (fun i => root i - w) m
    (fun i hi => sub_ne_zero.mpr (hroot i hi)) hm k hk
  intro l hl
  have hc := taylor_coeff w f (k + l + mult)
  rw [hw, coeff_X_pow_mul] at hc
  exact hc.trans (h l hl)

end CasasAlvero
