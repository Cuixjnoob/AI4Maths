module

public import Filliman.Determinant
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic

open Finset Filter Set
open scoped Topology

public section

namespace Filliman

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem compression_posDef (V : Matrix κ ι ℝ) (hV : V * V.transpose = 1)
    (b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    (V * Matrix.diagonal b * V.transpose).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply (Matrix.PosDef.diagonal hb).mul_mul_conjTranspose_same
  intro x y hxy
  have h := congrArg (fun z ↦ Matrix.vecMul z V.transpose) hxy
  simpa only [Matrix.vecMul_vecMul, hV, Matrix.vecMul_one] using h

omit [Fintype κ] in
private theorem compression_add (V : Matrix κ ι ℝ) (hV : V * V.transpose = 1)
    (b : ι → ℝ) (s : ℝ) :
    V * Matrix.diagonal (fun i ↦ b i + s) * V.transpose =
      V * Matrix.diagonal b * V.transpose + s • (1 : Matrix κ κ ℝ) := by
  rw [← Matrix.diagonal_add, ← Matrix.smul_one_eq_diagonal, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV]

/-- The same eigenbasis diagonalizes the shifted matrix, which lets the
reciprocal eigenvalue sum be evaluated with the existing finite resolvent bound. -/
private theorem spectral_resolvent (A : Matrix κ κ ℝ) (hA : A.PosDef) :
    ∃ a : κ → ℝ, (∀ k, 0 < a k) ∧ Real.log A.det = ∑ k, Real.log (a k) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ C : Matrix κ κ ℝ, C.IsSymm ∧
        (A + s • (1 : Matrix κ κ ℝ)) * C = 1 ∧ C.trace = ∑ k, 1 / (a k + s) := by
  let a := hA.isHermitian.eigenvalues
  have ha : ∀ k, 0 < a k := hA.eigenvalues_pos
  have hdet : Real.log A.det = ∑ k, Real.log (a k) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simpa using (Real.log_prod (s := univ) fun k _ ↦ (ha k).ne')
  refine ⟨a, ha, hdet, fun s hs ↦ ?_⟩
  let U := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix κ κ ℝ) U
  have hAdiag : A = e (Matrix.diagonal a) := by simpa [e, U, a] using hA.isHermitian.spectral_theorem
  let d (k : κ) := 1 / (a k + s)
  let C := e (Matrix.diagonal d)
  refine ⟨C, ?_, ?_, ?_⟩
  · have hh : (Matrix.diagonal d).IsHermitian := by simp
    exact Matrix.isHermitian_iff_isSymm.mp <| by
      change (e (Matrix.diagonal d)).IsHermitian
      change star (Matrix.diagonal d) = Matrix.diagonal d at hh
      change star (e (Matrix.diagonal d)) = e (Matrix.diagonal d)
      rw [← map_star, hh]
  · have hshift : A + s • (1 : Matrix κ κ ℝ) = e (Matrix.diagonal (fun k ↦ a k + s)) := by
      conv_lhs => rw [hAdiag, ← map_one e, ← map_smul, ← map_add,
        Matrix.smul_one_eq_diagonal, Matrix.diagonal_add]
    change (A + s • (1 : Matrix κ κ ℝ)) * e (Matrix.diagonal d) = 1
    rw [hshift, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hdd : (fun k ↦ (a k + s) * d k) = fun _ ↦ 1 := by
      funext k
      simp [d, (add_pos_of_pos_of_nonneg (ha k) hs).ne']
    rw [hdd, Matrix.diagonal_one, map_one]
  · change (e (Matrix.diagonal d)).trace = _
    rw [show e (Matrix.diagonal d) = (U : Matrix κ κ ℝ) * Matrix.diagonal d *
        star (U : Matrix κ κ ℝ) from rfl,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

private noncomputable def logShift (a s : ℝ) : ℝ :=
  Real.log (a + s) - Real.log (1 + s)

private theorem hasDerivAt_logShift {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (logShift a) (1 / (a + s) - 1 / (1 + s)) s := by
  have h₁ := ((hasDerivAt_id s).const_add a).log (add_pos_of_pos_of_nonneg ha hs).ne'
  have h₂ := ((hasDerivAt_id s).const_add 1).log (add_pos_of_pos_of_nonneg zero_lt_one hs).ne'
  exact h₁.sub h₂

private theorem tendsto_logShift (a : ℝ) (ha : 0 < a) :
    Tendsto (logShift a) atTop (𝓝 0) := by
  have hdenom : Tendsto (fun s : ℝ ↦ 1 + s) atTop atTop :=
    tendsto_atTop.2 fun x ↦ (eventually_ge_atTop x).mono fun s hs ↦ by linarith
  have hdiv : Tendsto (fun s : ℝ ↦ (a - 1) / (1 + s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have hsum : Tendsto (fun s : ℝ ↦ 1 + (a - 1) / (1 + s)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hsum
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Function.comp_apply, logShift, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  have h : (1 : ℝ) + s ≠ 0 := by positivity
  field_simp
  ring

private theorem log_cosh_half_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (Real.cosh ((Real.log a - Real.log b) / 2)) =
      Real.log ((a + b) / 2) - (Real.log a + Real.log b) / 2 := by
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  rw [show (Real.log a - Real.log b) / 2 =
      Real.log (Real.sqrt a) - Real.log (Real.sqrt b) by
    rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le]
    ring]
  rw [Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub, Real.exp_log hsa, Real.exp_log hsb,
    show (Real.sqrt a / Real.sqrt b + Real.sqrt b / Real.sqrt a) / 2 =
      ((a + b) / 2) / (Real.sqrt a * Real.sqrt b) by
        calc
          _ = ((Real.sqrt a ^ 2 + Real.sqrt b ^ 2) / 2) / (Real.sqrt a * Real.sqrt b) := by
            field_simp [hsa.ne', hsb.ne']
          _ = _ := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le],
    Real.log_div (by positivity) (by positivity), Real.log_mul hsa.ne' hsb.ne',
    Real.log_sqrt ha.le, Real.log_sqrt hb.le]
  ring

/-- The determinant remainder in the manuscript, for arbitrary positive
multipliers on the columns of a matrix with orthonormal rows. -/
theorem log_det_compression (V : Matrix κ ι ℝ) (hV : V * V.transpose = 1)
    (b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    let P := V.transpose * V
    (∑ i, ∑ j, P i j ^ 2 * Real.log (Real.cosh ((Real.log (b i) - Real.log (b j)) / 2))) ≤
      Real.log (V * Matrix.diagonal b * V.transpose).det - ∑ i, P i i * Real.log (b i) := by
  intro P
  let A := V * Matrix.diagonal b * V.transpose
  have hA : A.PosDef := compression_posDef V hV b hb
  obtain ⟨a, ha, hdet, hInv⟩ := spectral_resolvent A hA
  let m (i j : ι) := (b i + b j) / 2
  have hm (i j : ι) : 0 < m i j := div_pos (add_pos (hb i) (hb j)) (by norm_num)
  have htrace : (∑ i, P i i) = (Fintype.card κ : ℝ) := by
    change Matrix.trace (V.transpose * V) = _
    rw [Matrix.trace_mul_comm, hV, Matrix.trace_one]
  -- Subtract the reference logarithm in every summand to obtain a finite limit at infinity.
  let F (s : ℝ) :=
    (∑ k, logShift (a k) s) - (∑ i, P i i * logShift (b i) s) +
    ∑ i, ∑ j, P i j ^ 2 * ((logShift (b i) s + logShift (b j) s) / 2 - logShift (m i j) s)
  let f (s : ℝ) :=
    (∑ k, 1 / (a k + s)) - (∑ i, P i i / (b i + s)) +
    (∑ i, ∑ j, P i j ^ 2 * (1 / (b i + s) + 1 / (b j + s) - 4 / ((b i + s) + (b j + s)))) / 2
  have hF (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F (f s) s := by
    let L (x : ℝ) := 1 / (x + s) - 1 / (1 + s)
    have hmean (i j : ι) : 1 / (m i j + s) = 2 / ((b i + s) + (b j + s)) := by
      dsimp [m]
      rw [show (b i + b j) / 2 + s = ((b i + s) + (b j + s)) / 2 by ring,
        div_div_eq_mul_div, one_mul]
    have h₁ : HasDerivAt (fun t ↦ ∑ k, logShift (a k) t) (∑ k, L (a k)) s :=
      HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_logShift (ha k) hs
    have h₂ : HasDerivAt (fun t ↦ ∑ i, P i i * logShift (b i) t) (∑ i, P i i * L (b i)) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_logShift (hb i) hs).const_mul _
    have h₃ : HasDerivAt
        (fun t ↦ ∑ i, ∑ j, P i j ^ 2 * ((logShift (b i) t + logShift (b j) t) / 2 - logShift (m i j) t))
        (∑ i, ∑ j, P i j ^ 2 * ((L (b i) + L (b j)) / 2 - L (m i j))) s :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((((hasDerivAt_logShift (hb i) hs).add (hasDerivAt_logShift (hb j) hs)).div_const 2).sub
          (hasDerivAt_logShift (hm i j) hs)).const_mul _
    have hweights :
        (∑ k, L (a k)) - (∑ i, P i i * L (b i)) =
        (∑ k, 1 / (a k + s)) - (∑ i, P i i / (b i + s)) := by
      simp only [L, div_eq_mul_inv, one_mul, mul_sub, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, ← sum_mul, htrace]
      ring
    have hpair' :
        (∑ i, ∑ j, P i j ^ 2 * ((L (b i) + L (b j)) / 2 - L (m i j))) =
        (∑ i, ∑ j, P i j ^ 2 * (1 / (b i + s) + 1 / (b j + s) - 4 / ((b i + s) + (b j + s)))) / 2 := by
      simp only [sum_div]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp [L]
      rw [hmean]
      ring
    unfold F f
    rw [← hweights, ← hpair']
    exact (h₁.fun_sub h₂).fun_add h₃
  have hf (s : ℝ) (hs : 0 ≤ s) : f s ≤ 0 := by
    obtain ⟨C, hCs, hC, hCtrace⟩ := hInv s hs
    have H := determinant_resolvent_of_compression V hV (fun i ↦ b i + s)
      (fun i ↦ add_pos_of_pos_of_nonneg (hb i) hs) C hCs
      (by simpa only [compression_add V hV] using hC)
    change (∑ i, ∑ j, P i j ^ 2 * (1 / (b i + s) + 1 / (b j + s) - 4 / ((b i + s) + (b j + s)))) / 2 ≤
      (∑ i, P i i / (b i + s)) - C.trace at H
    rw [hCtrace] at H
    dsimp [f]
    linarith only [H]
  -- The pointwise resolvent comparison makes the shifted remainder antitone.
  have hmono : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f) (convex_Ici (0 : ℝ))
    · exact fun s hs ↦ (hF s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hF s (interior_subset hs)).hasDerivWithinAt
    · exact fun s hs ↦ hf s (interior_subset hs)
  have ht₁ : Tendsto (fun s : ℝ ↦ ∑ k, logShift (a k) s) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      tendsto_finsetSum univ (fun k _ ↦ tendsto_logShift (a k) (ha k))
  have ht₂ : Tendsto (fun s : ℝ ↦ ∑ i, P i i * logShift (b i) s) atTop (𝓝 0) := by
    apply (show 𝓝 (∑ _ : ι, (0 : ℝ)) = 𝓝 0 by simp) ▸ tendsto_finsetSum univ _
    intro i _
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_logShift (b i) (hb i))
  have ht₃ : Tendsto
      (fun s : ℝ ↦ ∑ i, ∑ j, P i j ^ 2 * ((logShift (b i) s + logShift (b j) s) / 2 - logShift (m i j) s))
      atTop (𝓝 0) := by
    have ht (i j : ι) : Tendsto
        (fun s ↦ P i j ^ 2 * ((logShift (b i) s + logShift (b j) s) / 2 - logShift (m i j) s))
        atTop (𝓝 0) := by
      simpa only [add_zero, zero_div, sub_zero, mul_zero] using
        tendsto_const_nhds.mul ((((tendsto_logShift (b i) (hb i)).add
          (tendsto_logShift (b j) (hb j))).div_const 2).sub (tendsto_logShift (m i j) (hm i j)))
    apply (show 𝓝 (∑ _ : ι, ∑ _ : ι, (0 : ℝ)) = 𝓝 0 by simp) ▸ tendsto_finsetSum univ _
    intro i _
    exact tendsto_finsetSum univ fun j _ ↦ ht i j
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [F, sub_zero, add_zero] using (ht₁.sub ht₂).add ht₃
  have h0 := le_of_tendsto hlim <| (eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦
    hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
  have hL0 (x : ℝ) : logShift x 0 = Real.log x := by simp [logShift]
  have hPair (i j : ι) :
      ((Real.log (b i) + Real.log (b j)) / 2 - Real.log (m i j)) =
        -Real.log (Real.cosh ((Real.log (b i) - Real.log (b j)) / 2)) := by
    rw [log_cosh_half_sub (hb i) (hb j)]
    dsimp [m]
    ring
  simp only [F, hL0, hPair, mul_neg, sum_neg_distrib, ← hdet] at h0
  change _ ≤ Real.log A.det - _
  linarith only [h0]

end Filliman
