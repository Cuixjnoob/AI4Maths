/-
  AI-generated proof. The mathematical result is by ChatGPT 6.2 Sol.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace ThomasFermi

/-- The transcendence degree of a pair drops by at most one when the base gains
at most one transcendental generator. The caller supplies the compositum of
its two finitely generated fields in the common ambient extension. -/
theorem degree_drop_le_one {K F P Q : Type u}
    [Field K] [Field F] [Field P] [Field Q]
    [Algebra K F] [Algebra K P] [Algebra K Q] [Algebra F Q] [Algebra P Q]
    [IsScalarTower K F Q] [IsScalarTower K P Q] (hF : Algebra.trdeg K F ≤ 1) :
    Algebra.trdeg K P ≤ 1 + Algebra.trdeg F Q := by
  calc
    Algebra.trdeg K P ≤ Algebra.trdeg K Q := by
      exact trdeg_le_of_injective (IsScalarTower.toAlgHom K P Q) (RingHom.injective _)
    _ = Algebra.trdeg K F + Algebra.trdeg F Q := (trdeg_add_eq K F (A := Q)).symm
    _ ≤ 1 + Algebra.trdeg F Q := add_le_add_left hF _

/-- A chain with stepwise drop at most one cannot go from two to zero without visiting one. -/
theorem tower_visits_one (d : ℕ → ℕ) (N : ℕ) (d₀ : d 0 = 2) (dN : d N = 0)
    (hstep : ∀ i < N, d i ≤ d (i+1) + 1) : ∃ i ≤ N, d i = 1 := by
  by_contra! h
  have h₂ : ∀ i ≤ N, 2 ≤ d i := by
    intro i
    induction i with
    | zero => simp [d₀]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hbound := hstep i (by omega)
      have hnot := h (i+1) hi
      omega
  have hlast := h₂ N le_rfl
  omega

end ThomasFermi
