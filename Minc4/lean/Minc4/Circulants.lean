module

public import Minc4.Witnesses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Minc4

open Finset

/-- The circulant whose first row is supported on `S`. -/
def circulant {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if j - i ∈ S then 1 else 0

private def maskedCirculant (n mask : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => (mask.testBit (j - i).val).toNat

private def encodeSupport {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j ∈ S))).toNat

private theorem encodeSupport_lt {n : ℕ} (S : Finset (Fin n)) : encodeSupport S < 2 ^ n := by
  simpa [encodeSupport] using
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j ∈ S))).isLt

private theorem encodeSupport_bit {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (encodeSupport S).testBit j.val = decide (j ∈ S) := by
  change (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j ∈ S))).getLsbD j.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, j.isLt]

private theorem decision_toNat (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem maskedCirculant_encodeSupport {n : ℕ} (S : Finset (Fin n)) :
    maskedCirculant n (encodeSupport S) = circulant S := by
  ext i j
  change ((encodeSupport S).testBit (j - i).val).toNat = _
  rw [encodeSupport_bit]
  simp [circulant, decision_toNat]

/-- The number of set bits of a mask in the first `n` positions. -/
def supportSize (n mask : ℕ) : ℕ :=
  (List.ofFn fun j : Fin n => (mask.testBit j.val).toNat).sum

private theorem supportSize_encodeSupport {n : ℕ} (S : Finset (Fin n)) :
    supportSize n (encodeSupport S) = S.card := by
  simp [supportSize, List.sum_ofFn, encodeSupport_bit, decision_toNat]

/-- The seven-bit masks with exactly four set bits. -/
def supportsSeven : List (Fin 128) :=
  (List.finRange 128).filter fun mask => supportSize 7 mask.val == 4

theorem circulant_order_seven_support_count : supportsSeven.length = 35 := by
  decide +kernel

/-- The list sum and explicit index map let the compiler evaluate this
closed calculation without precompiling the imported matrix library. -/
private def executablePermanent : (n : ℕ) → Matrix (Fin n) (Fin n) ℕ → ℕ
  | 0, _ => 1
  | n + 1, A => (List.ofFn fun i : Fin (n + 1) =>
      if A i 0 = 0 then 0
      else A i 0 * executablePermanent n
        (fun j k => A (if j.castSucc < i then j.castSucc else j.succ) k.succ)).sum

private theorem executablePermanent_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    executablePermanent n A = A.permanent := by
  induction n with
  | zero => exact Matrix.permanent_isEmpty.symm
  | succ n ih =>
    rw [executablePermanent, List.sum_ofFn, permanent_expand]
    apply Finset.sum_congr rfl
    intro i _
    change (if A i 0 = 0 then 0 else A i 0 *
      executablePermanent n (A.submatrix i.succAbove Fin.succ)) = _
    rw [ih]
    split <;> simp_all

/-- The exhaustive order-seven verdict is the only compiler-backed check. -/
private theorem checked_seven :
    supportsSeven.all (fun mask => executablePermanent 7 (maskedCirculant 7 mask.val) == 144) =
      true := by
  decide +native

/-- Every four-element support on the cycle of order seven gives permanent 144. -/
theorem circulant_order_seven (S : Finset (Fin 7)) (hS : S.card = 4) :
    (circulant S).permanent = 144 := by
  let mask : Fin 128 := ⟨encodeSupport S, encodeSupport_lt S⟩
  have hm : mask ∈ supportsSeven := by
    simp [supportsSeven, mask, supportSize_encodeSupport, hS]
  have hcheck := beq_iff_eq.mp (List.all_eq_true.mp checked_seven mask hm)
  rw [← maskedCirculant_encodeSupport, ← executablePermanent_correct]
  exact hcheck

/-- The support with the zero difference omitted attains 44 at order five. -/
theorem circulant_order_five_witness :
    RegularFour (circulant ({0}ᶜ : Finset (Fin 5))) ∧
      (circulant ({0}ᶜ : Finset (Fin 5))).permanent = 44 := by
  have hm : encodeSupport ({0}ᶜ : Finset (Fin 5)) = 30 := by decide +kernel
  rw [← maskedCirculant_encodeSupport, hm]
  constructor
  · refine ⟨fun i j => Bool.toNat_le _, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro j
      fin_cases j <;> decide +kernel
  · rw [← permanentRecursive_correct]
    decide +kernel

/-- Removing differences zero and two gives a circulant attaining 82 at
order six. -/
theorem circulant_order_six_witness :
    RegularFour (circulant ({0, 2}ᶜ : Finset (Fin 6))) ∧
      (circulant ({0, 2}ᶜ : Finset (Fin 6))).permanent = 82 := by
  have hm : encodeSupport ({0, 2}ᶜ : Finset (Fin 6)) = 58 := by decide +kernel
  rw [← maskedCirculant_encodeSupport, hm]
  constructor
  · refine ⟨fun i j => Bool.toNat_le _, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro j
      fin_cases j <;> decide +kernel
  · rw [← permanentRecursive_correct]
    decide +kernel

end Minc4
