module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Ring.Subring.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public section

namespace CasasAlvero

open Finset Polynomial
open scoped Polynomial

/-- The normalized degree-indexed derivatives in the manuscript. -/
noncomputable def appell {R : Type*} [CommSemiring R] (a : ℕ → R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), monomial (n - k) ((n.choose k : R) * a k)

section CommSemiring

variable {R : Type*} [CommSemiring R] (a : ℕ → R)

theorem coeff_appell_of_le {n k : ℕ} (hk : k ≤ n) :
    (appell a n).coeff k = (n.choose (n - k) : R) * a (n - k) := by
  rw [appell, finsetSum_coeff, Finset.sum_eq_single (n - k), Nat.sub_sub_self hk,
    coeff_monomial_same]
  · intro i hi hne
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have h : n - i ≠ k := by
      intro he
      apply hne
      omega
    exact coeff_monomial_of_ne _ h.symm
  · intro hn
    exact (hn (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k)))).elim

theorem coeff_appell_of_lt {n k : ℕ} (hk : n < k) : (appell a n).coeff k = 0 := by
  rw [appell, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_monomial_of_ne _ (by omega)

theorem eval_appell (n : ℕ) (x : R) :
    (appell a n).eval x = ∑ k ∈ range (n + 1), (n.choose k : R) * a k * x ^ (n - k) := by
  simp [appell, eval_finsetSum, eval_monomial]

theorem map_appell {S : Type*} [CommSemiring S] (φ : R →+* S) (n : ℕ) :
    (appell a n).map φ = appell (φ ∘ a) n := by
  simp [appell, Polynomial.map_sum]

/-- The factor converting the normalized polynomial of degree `d` into the
ordinary Hasse derivative of order `n - d`. -/
theorem hasseDeriv_appell {n d : ℕ} (hd : d ≤ n) :
    hasseDeriv (n - d) (appell a n) = C (n.choose d : R) * appell a d := by
  ext k
  rw [hasseDeriv_coeff, coeff_C_mul]
  by_cases hk : k ≤ d
  · have hkd : k + (n - d) ≤ n := by omega
    have hdif : n - (k + (n - d)) = d - k := by omega
    have hb :
        n.choose (n - (k + (n - d))) * (k + (n - d)).choose (n - d) =
          n.choose d * d.choose (d - k) := by
      rw [Nat.choose_symm hkd, Nat.choose_mul (Nat.le_add_left _ _), Nat.choose_symm hd,
        Nat.sub_sub_self hd, Nat.add_sub_cancel, Nat.choose_symm hk]
    rw [coeff_appell_of_le a hkd, coeff_appell_of_le a hk, ← mul_assoc, mul_comm
      ((k + (n - d)).choose (n - d) : R), ← Nat.cast_mul, hb, Nat.cast_mul, hdif, mul_assoc]
  · rw [coeff_appell_of_lt a (by omega : n < k + (n - d)),
      coeff_appell_of_lt a (Nat.lt_of_not_ge hk), mul_zero, mul_zero]

theorem derivative_appell (n : ℕ) :
    derivative (appell a (n + 1)) = C (n + 1 : R) * appell a n := by
  simpa using hasseDeriv_appell a (Nat.le_succ n)

theorem natDegree_appell_le (n : ℕ) : (appell a n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => coeff_appell_of_lt a h)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] (a : ℕ → R)

/-- Evaluating the degree-`n` normalized polynomial at a witness determines its
constant coefficient from the preceding ones. -/
theorem witness_coefficient (n : ℕ) (w : R) (h : (appell a n).IsRoot w) :
    a n = -(∑ k ∈ range n, (n.choose k : R) * a k * w ^ (n - k)) := by
  unfold IsRoot at h
  rw [eval_appell, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    pow_zero, mul_one] at h
  exact eq_neg_of_add_eq_zero_right h

/-- If the witnesses lie in a subring, the normalized coefficients through
the last witness lie there as well. -/
theorem coeff_mem_subring_of_witnesses (S : Subring R) (a0 : a 0 = 1) (n : ℕ)
    (w : ℕ → R)
    (hw : ∀ k, 0 < k → k ≤ n → w k ∈ S ∧ (appell a k).IsRoot (w k)) :
    ∀ k ≤ n, a k ∈ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [a0]
      exact S.one_mem
    · obtain ⟨hwm, hwroot⟩ := hw k hpos hk
      rw [witness_coefficient a k _ hwroot]
      refine S.neg_mem (S.sum_mem (fun j hj => ?_))
      have hjk := mem_range.mp hj
      exact S.mul_mem (S.mul_mem (natCast_mem S _) (ih j hjk (hjk.le.trans hk))) (S.pow_mem hwm _)

/-- If every normalized derivative and the original polynomial have the
same witness, the polynomial is the corresponding pure power. -/
theorem pure_power_of_common_witness (a0 : a 0 = 1) (n : ℕ) (w : R)
    (h : ∀ d, 0 < d → d ≤ n → (appell a d).IsRoot w) :
    appell a n = (X - C w) ^ n := by
  apply taylor_injective w
  rw [taylor_pow, taylor_X_sub_C]
  ext k
  rcases lt_trichotomy k n with hk | he | hk
  · have hh := hasseDeriv_appell a (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk.le] at hh
    rw [taylor_coeff, coeff_X_pow, ite_eq_right hk.ne, hh, eval_mul,
      h _ (Nat.sub_pos_of_lt hk) (Nat.sub_le n k), mul_zero]
  · subst k
    have hh := hasseDeriv_appell a (Nat.zero_le n)
    rw [Nat.sub_zero] at hh
    rw [taylor_coeff, hh, coeff_X_pow_self, eval_mul, eval_C]
    simp [appell, a0]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor _ _).le.trans_lt
      ((natDegree_appell_le a n).trans_lt hk)), coeff_X_pow, ite_eq_right hk.ne']

end CommRing

section CharacteristicZero

variable {K : Type*} [Field K] [CharZero K] (a : ℕ → K)

/-- Recover the manuscript's normalized coefficients from a polynomial. -/
noncomputable def normalizedCoefficients (f : K[X]) (k : ℕ) : K :=
  f.coeff (f.natDegree - k) / (f.natDegree.choose k : K)

theorem appell_normalizedCoefficients (f : K[X]) :
    appell (normalizedCoefficients f) f.natDegree = f := by
  ext k
  by_cases hk : k ≤ f.natDegree
  · rw [coeff_appell_of_le _ hk, normalizedCoefficients, Nat.sub_sub_self hk]
    have hc : (f.natDegree.choose (f.natDegree - k) : K) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.sub_le f.natDegree k)).ne'
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hc
  · rw [coeff_appell_of_lt _ (Nat.lt_of_not_ge hk), coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)]

/-- In characteristic zero the normalized witness equation is equivalent
to the actual iterated-derivative witness equation. -/
theorem iteratedDerivative_isRoot_iff {n d : ℕ} (hd : d ≤ n) (w : K) :
    (((derivative : K[X] → K[X])^[n - d]) (appell a n)).IsRoot w ↔
      (appell a d).IsRoot w := by
  have hi := congrFun (factorial_smul_hasseDeriv (R := K) (k := n - d)) (appell a n)
  rw [← hi]
  change evalRingHom w ((n - d).factorial • (hasseDeriv (n - d) (appell a n))) = 0 ↔ _
  have hfact : ((n - d).factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have hchoose : (n.choose d : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  rw [map_nsmul, nsmul_eq_mul, mul_eq_zero, or_iff_right hfact, hasseDeriv_appell a hd]
  simp [IsRoot, eval_mul, hchoose]

end CharacteristicZero

section PrimePower

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem choose_primePower_eq_zero (e k : ℕ) (hk : 0 < k) (hkn : k < p ^ e) :
    ((p ^ e).choose k : K) = 0 := by
  have h := add_pow_char_pow (X : K[X]) 1 p e
  exact (coeff_X_add_one_pow K (p ^ e) k).symm.trans
    (by simpa only [coeff_add, coeff_X_pow, one_pow, coeff_one, ite_eq_right hkn.ne,
      ite_eq_right hk.ne', add_zero] using congrArg (fun f : K[X] => f.coeff k) h)

/-- In characteristic `p`, all interior binomial coefficients disappear
from the degree-`p^e` member of the normalized family. -/
theorem appell_primePower (a : ℕ → K) (a0 : a 0 = 1) (e : ℕ) :
    appell a (p ^ e) = X ^ (p ^ e) + C (a (p ^ e)) := by
  have hn : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  ext k
  rcases lt_trichotomy k (p ^ e) with hk | rfl | hk
  · rw [coeff_appell_of_le a hk.le, coeff_add, coeff_X_pow, ite_eq_right hk.ne, zero_add]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have h₁ : 0 < p ^ e - k := Nat.sub_pos_of_lt hk
      have h₂ : p ^ e - k < p ^ e := by omega
      rw [choose_primePower_eq_zero e _ h₁ h₂, zero_mul]
      simp [coeff_C, hpos.ne']
  · rw [coeff_appell_of_le a le_rfl, coeff_add]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, a0, mul_one, coeff_X_pow_self,
      coeff_C, ite_eq_right hn.ne', add_zero]
  · rw [coeff_appell_of_lt a hk, coeff_add, coeff_X_pow, ite_eq_right hk.ne', zero_add]
    simp [coeff_C, (hn.trans hk).ne']

/-- Every root in the integral model of a centered prime-power member reduces
to zero. A root with nonzero reduction therefore rules out that normalization. -/
theorem primePower_witness_reduces_to_zero {R : Type*} [CommRing R] (φ : R →+* K)
    (a : ℕ → R) (a0 : a 0 = 1) (e : ℕ) (acenter : a (p ^ e) = 0)
    (r : R) (hr : (appell a (p ^ e)).IsRoot r) : φ r = 0 := by
  have hmap := map_appell a φ (p ^ e)
  have hbar : (appell (φ ∘ a) (p ^ e)).IsRoot (φ r) := hmap ▸ (IsRoot.map φ hr)
  rw [appell_primePower _ (by simp [a0]) e] at hbar
  have hpow : φ r ^ (p ^ e) = 0 := by simpa [IsRoot, acenter] using hbar
  exact eq_zero_of_pow_eq_zero hpow

/-- Witness equations descend the coefficients to the integral subring.
Every integral root then has zero reduction in prime-power degree. -/
theorem primePower_reduction_of_witnesses {R : Type*} [CommRing R] (S : Subring R)
    (φ : S →+* K) (a : ℕ → R) (a0 : a 0 = 1) (e : ℕ) (acenter : a (p ^ e) = 0)
    (w : ℕ → R)
    (hw : ∀ k, 0 < k → k ≤ p ^ e → w k ∈ S ∧ (appell a k).IsRoot (w k))
    (r : S) (hr : (appell a (p ^ e)).IsRoot (r : R)) : φ r = 0 := by
  let n := p ^ e
  have ha := coeff_mem_subring_of_witnesses a S a0 n w hw
  let b (k : ℕ) : S := if hk : k ≤ n then ⟨a k, ha k hk⟩ else 0
  have hb (k : ℕ) (hk : k ≤ n) : (b k : R) = a k := by simp [b, hk]
  have hb0 : b 0 = 1 := Subtype.ext ((hb 0 (Nat.zero_le _)).trans a0)
  have hbcenter : b n = 0 := Subtype.ext ((hb n le_rfl).trans acenter)
  have hmap : (appell b n).map S.subtype = appell a n := by
    rw [map_appell]
    unfold appell
    apply Finset.sum_congr rfl
    intro k hk
    have hle := Nat.le_of_lt_succ (mem_range.mp hk)
    change monomial _ (_ * (b k : R)) = _
    rw [hb k hle]
  have hroot : (appell b n).IsRoot r :=
    IsRoot.of_map (f := S.subtype) (hmap.symm ▸ hr) Subtype.val_injective
  exact primePower_witness_reduces_to_zero φ b hb0 e hbcenter r hroot

/-- Prime-power reduction for an ordinary monic polynomial with actual
iterated-derivative witnesses in the chosen integral subring. -/
theorem monic_primePower_reduction {F : Type*} [Field F] [CharZero F] (S : Subring F)
    (φ : S →+* K) (e : ℕ) (f : F[X]) (hmonic : f.Monic) (hdegree : f.natDegree = p ^ e)
    (hzero : f.IsRoot 0)
    (hw : ∀ d, 0 < d → d < f.natDegree →
      ∃ u : S, (((derivative : F[X] → F[X])^[f.natDegree - d]) f).IsRoot (u : F))
    (r : S) (hr : f.IsRoot (r : F)) : φ r = 0 := by
  let a := normalizedCoefficients f
  let n := f.natDegree
  have hpol : appell a n = f := appell_normalizedCoefficients f
  have ha0 : a 0 = 1 := by simp [a, normalizedCoefficients, coeff_natDegree, hmonic]
  have han : a n = 0 := by simp [a, n, normalizedCoefficients, coeff_zero_eq_eval_zero, hzero.eq_zero]
  have hchoose : ∀ d, ∃ u : S, 0 < d → d ≤ n → (appell a d).IsRoot (u : F) := by
    intro d
    by_cases hd : 0 < d ∧ d < n
    · obtain ⟨u, hu⟩ := hw d hd.1 hd.2
      refine ⟨u, fun _ hdn => (iteratedDerivative_isRoot_iff a hdn (u : F)).mp ?_⟩
      rwa [hpol]
    · refine ⟨0, fun hpos hdn => ?_⟩
      have hd' : d = n := by omega
      rw [hd', hpol]
      exact hzero
  choose w hwroot using hchoose
  change n = p ^ e at hdegree
  have hpol' : appell a (p ^ e) = f := by rw [← hdegree, hpol]
  apply primePower_reduction_of_witnesses S φ a ha0 e (hdegree ▸ han) (fun d => (w d : F))
    (fun d hd hdn => ⟨(w d).property, hwroot d hd (hdegree.symm ▸ hdn)⟩) r
  rwa [hpol']

end PrimePower

end CasasAlvero
