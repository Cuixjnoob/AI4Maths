module

public import PolyaSquare.RitzTrialSpace
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set
open scoped ContDiff Distributions

public noncomputable section

namespace PolyaSquare

/-- The weak directional derivative in `L²(s)`, tested against ambient smooth
functions with compact support contained in `s`. -/
@[expose] def HasWeakPartial (s : Set (ℝ × ℝ)) (u g : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : Prop :=
  MemLp g 2 (volume.restrict s) ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ x in s, u x * fderiv ℝ φ x v) = -(∫ x in s, g x * φ x)

/-- The weak directional derivative on an open set is unique almost everywhere. -/
theorem HasWeakPartial.ae_eq {s : Set (ℝ × ℝ)} (ho : IsOpen s)
    {u g g' : ℝ × ℝ → ℝ} {v : ℝ × ℝ} (hg : HasWeakPartial s u g v)
    (hg' : HasWeakPartial s u g' v) : g =ᵐ[volume.restrict s] g' := by
  rw [← sub_ae_eq_zero]
  apply (ae_restrict_iff' ho.measurableSet).mpr
  have hgl := locallyIntegrableOn_of_locallyIntegrable_restrict (hg.1.locallyIntegrable (by norm_num))
  have hgl' := locallyIntegrableOn_of_locallyIntegrable_restrict (hg'.1.locallyIntegrable (by norm_num))
  refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgl.sub hgl') fun φ hφ hc hs ↦ ?_
  let test : 𝓓^{⊤}((⟨s, ho⟩ : TopologicalSpace.Opens (ℝ × ℝ)), ℝ) := ⟨φ, hφ, hc, hs⟩
  have htest (a : ℝ × ℝ → ℝ) : (∫ x, φ x • a x) = ∫ x in s, a x * φ x := by
    have hrestrict : (∫ x in s, φ x • a x) = ∫ x, φ x • a x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hzero : φ x = 0 := Function.notMem_support.mp (fun h ↦ hx (hs (subset_tsupport _ h)))
      simp [hzero]
    rw [← hrestrict]
    simp only [smul_eq_mul, mul_comm (φ _) (a _)]
  have hweak := neg_inj.mp ((hg.2 φ hφ hc hs).symm.trans (hg'.2 φ hφ hc hs))
  have hi : Integrable (fun x ↦ φ x • g x) volume := test.integrable_smul hgl
  have hi' : Integrable (fun x ↦ φ x • g' x) volume := test.integrable_smul hgl'
  simp_rw [Pi.sub_apply, smul_sub]
  rw [integral_sub hi hi', htest g, htest g', hweak, sub_self]

/-- The two weak coordinate derivatives in the first-order Sobolev form domain
on the open set `s`. The argument `u` is a square-integrable function class. -/
@[expose] def HasWeakGradient (s : Set (ℝ × ℝ)) (u : Lp ℝ 2 (volume.restrict s))
    (gx gy : ℝ × ℝ → ℝ) : Prop :=
  HasWeakPartial s u gx (1, 0) ∧ HasWeakPartial s u gy (0, 1)

/-- A dimension-`k` witness for the strict Neumann variational count at `energy`.
The subspace lies in `L²(s)` and every member has an `L²` weak gradient.
On nonzero members, the gradient energy is strictly below `energy` times the mass. -/
@[expose] def HasNeumannTrialSpace (s : Set (ℝ × ℝ)) (k : ℕ) (energy : ℝ) : Prop :=
  ∃ W : Submodule ℝ (Lp ℝ 2 (volume.restrict s)), Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧
    ∀ u ∈ W, ∃ gx gy, HasWeakGradient s u gx gy ∧
      (u ≠ 0 → (∫ x in s, gx x ^ 2) + (∫ x in s, gy x ^ 2) < energy * trialMass s u)

/-- The strict variational counting function of the weak Neumann form. -/
def neumannVariationalCount (s : Set (ℝ × ℝ)) (energy : ℝ) : ℕ∞ :=
  sSup {d | ∃ k : ℕ, d = (k : ℕ∞) ∧ HasNeumannTrialSpace s k energy}

theorem HasNeumannTrialSpace.le_neumannVariationalCount {s : Set (ℝ × ℝ)} {k : ℕ}
    {energy : ℝ} (h : HasNeumannTrialSpace s k energy) :
    (k : ℕ∞) ≤ neumannVariationalCount s energy :=
  le_sSup ⟨k, rfl, h⟩

private theorem continuous_memLp_two {s : Set (ℝ × ℝ)} (ho : IsOpen s) (hs : s ⊆ centeredSquare 1)
    {u : ℝ × ℝ → ℝ} (hu : Continuous u) : MemLp u 2 (volume.restrict s) := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : s ⊆ K := hs.trans (by
    rw [centeredSquare.eq_def]
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hfinite : (volume : Measure (ℝ × ℝ)) s < ⊤ :=
    (measure_mono hsub).trans_lt hK.measure_lt_top
  let : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C
    ((ae_restrict_mem ho.measurableSet).mono (fun x hx ↦ hC x (hsub hx)))

private theorem continuous_partial {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (v : ℝ × ℝ) :
    Continuous (fun x ↦ fderiv ℝ u x v) :=
  (hu.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem product_volume_isAddHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  refine
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsOpenPosMeasure := inferInstance
      map_add_left_eq_self := ?_ }
  intro z
  change Measure.map (Prod.map (z.1 + ·) (z.2 + ·)) ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]
  rfl

private theorem smooth_hasWeakPartial {s : Set (ℝ × ℝ)} (ho : IsOpen s)
    (hs : s ⊆ centeredSquare 1) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (v : ℝ × ℝ) :
    HasWeakPartial s u (fun x ↦ fderiv ℝ u x v) v := by
  refine ⟨continuous_memLp_two ho hs (continuous_partial hu v), ?_⟩
  intro φ hφ hcomp hsupport
  have hi₁ : Integrable (fun x ↦ fderiv ℝ u x v * φ x) volume :=
    ((continuous_partial hu v).mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left
  have hi₂ : Integrable (fun x ↦ u x * fderiv ℝ φ x v) volume :=
    (hu.continuous.mul (continuous_partial (hφ.of_le (by simp)) v)).integrable_of_hasCompactSupport
      (hcomp.fderiv_apply ℝ v).mul_left
  have hi₃ : Integrable (fun x ↦ u x * φ x) volume :=
    (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left
  have hleft : (∫ x in s, u x * fderiv ℝ φ x v) = ∫ x, u x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hsupport h))]
  have hright : (∫ x in s, fderiv ℝ u x v * φ x) = ∫ x, fderiv ℝ u x v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : φ x = 0 := Function.notMem_support.mp (fun h ↦ hx (hsupport (subset_tsupport _ h)))
    simp [hz]
  rw [hleft, hright]
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := product_volume_isAddHaar
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃
    (fun x _ ↦ (hu.differentiable (by simp)).differentiableAt)
    (fun x _ ↦ (hφ.differentiable (by simp)).differentiableAt)

private theorem HasWeakPartial.congr {s : Set (ℝ × ℝ)} {u u' g : ℝ × ℝ → ℝ} {v : ℝ × ℝ}
    (hg : HasWeakPartial s u g v) (h : u =ᵐ[volume.restrict s] u') :
    HasWeakPartial s u' g v := by
  refine ⟨hg.1, fun φ hφ hc hs ↦ ?_⟩
  rw [← integral_congr_ae (h.mono (fun x hx ↦
    show u x * fderiv ℝ φ x v = u' x * fderiv ℝ φ x v by rw [hx]))]
  exact hg.2 φ hφ hc hs

private theorem partial_fst_eq {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (z : ℝ × ℝ) :
    deriv (fun x ↦ u (x, z.2)) z.1 = fderiv ℝ u z (1, 0) :=
  (HasFDerivAt.comp_hasDerivAt_of_eq z.1 (hu z).hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2)) rfl).deriv

private theorem partial_snd_eq {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (z : ℝ × ℝ) :
    deriv (fun y ↦ u (z.1, y)) z.2 = fderiv ℝ u z (0, 1) :=
  (HasFDerivAt.comp_hasDerivAt_of_eq z.2 (hu z).hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2)) rfl).deriv

/-- Restriction of the smooth Ritz trial space to the physical domain is an
injective linear map into `L²(s)` and gives a trial space for the weak Neumann
form. Integration by parts identifies the weak gradient with the derivatives
in the certified stiffness integral. -/
theorem HasSmoothTrialSpace.hasNeumannTrialSpace {s : Set (ℝ × ℝ)} (ho : IsOpen s)
    (hs : s ⊆ centeredSquare 1) {k : ℕ} {energy : ℝ} (h : HasSmoothTrialSpace s k energy) :
    HasNeumannTrialSpace s k energy := by
  obtain ⟨V, hfinite, hdim, hAE, hV⟩ := h
  let : Module.Finite ℝ V := hfinite
  have hmem (x : V) : MemLp (x.val : ℝ × ℝ → ℝ) 2 (volume.restrict s) :=
    continuous_memLp_two ho hs (hV x.val x.property).1.continuous
  let T : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict s) :=
    { toFun := fun x ↦ (hmem x).toLp x.val
      map_add' := fun x y ↦ (hmem x).toLp_add (hmem y)
      map_smul' := fun c x ↦ (hmem x).toLp_const_smul c }
  have hT (x : V) : T x =ᵐ[volume.restrict s] x.val := (hmem x).coeFn_toLp
  have hinj : Function.Injective T := fun x y hxy ↦
    hAE x y ((hmem x).toLp_eq_toLp_iff (hmem y) |>.mp hxy)
  refine ⟨LinearMap.range T, inferInstance, (LinearMap.finrank_range_of_inj hinj).trans hdim, ?_⟩
  intro u hu
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
  have hx := (hV x.val x.property).1
  have hx₁ : ContDiff ℝ 1 x.val := hx.of_le (by simp)
  refine ⟨(fderiv ℝ x.val · (1, 0)), (fderiv ℝ x.val · (0, 1)),
    ⟨(smooth_hasWeakPartial ho hs hx₁ _).congr (hT x).symm,
      (smooth_hasWeakPartial ho hs hx₁ _).congr (hT x).symm⟩, ?_⟩
  intro hne
  have hxne : x.val ≠ 0 := fun hzero ↦ hne (by rw [show x = 0 from Subtype.ext hzero, map_zero])
  obtain ⟨hmass, hquot⟩ := (hV x.val x.property).2 hxne
  have hm : trialMass s (T x) = trialMass s x.val :=
    integral_congr_ae ((hT x).mono (fun _ hval ↦ congrArg (fun t : ℝ ↦ t ^ 2) hval))
  have hdiff := hx.differentiable (by simp)
  simp_rw [← partial_fst_eq hdiff, ← partial_snd_eq hdiff, hm]
  exact (div_lt_iff₀ hmass).mp hquot

/-- The five Ritz rows give lower bounds on the strict Neumann variational
count at energy `π² zSquared / 4` on an open normalized physical domain. -/
theorem ritz_table_neumann_trial_spaces {s : Set (ℝ × ℝ)} (ho : IsOpen s)
    (hs : s ⊆ centeredSquare 1) {zSquared : ℝ} :
    let energy := Real.pi ^ 2 * zSquared / 4
    (centeredFrame (↑(7 / 10 : ℚ)) ⊆ s → 7 ≤ zSquared → HasNeumannTrialSpace s 7 energy) ∧
    (centeredFrame (↑(3 / 5 : ℚ)) ⊆ s → 15 ≤ zSquared → HasNeumannTrialSpace s 12 energy) ∧
    (centeredFrame (↑(2 / 3 : ℚ)) ⊆ s → 24 ≤ zSquared → HasNeumannTrialSpace s 16 energy) ∧
    (centeredFrame (↑(1 / 2 : ℚ)) ⊆ s → 24 ≤ zSquared → HasNeumannTrialSpace s 18 energy) ∧
    (centeredFrame (↑(5 / 8 : ℚ)) ⊆ s → 48 ≤ zSquared → HasNeumannTrialSpace s 29 energy) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ritz_table_trial_spaces hs (zSquared := zSquared)
  exact ⟨fun hf hz ↦ (h₁ hf hz).hasNeumannTrialSpace ho hs,
    fun hf hz ↦ (h₂ hf hz).hasNeumannTrialSpace ho hs,
    fun hf hz ↦ (h₃ hf hz).hasNeumannTrialSpace ho hs,
    fun hf hz ↦ (h₄ hf hz).hasNeumannTrialSpace ho hs,
    fun hf hz ↦ (h₅ hf hz).hasNeumannTrialSpace ho hs⟩

/-- The five lower bounds for the strict variational counting function on
the open normalized physical domain. -/
theorem ritz_table_neumann_count_lower_bounds {s : Set (ℝ × ℝ)} (ho : IsOpen s)
    (hs : s ⊆ centeredSquare 1) {zSquared : ℝ} :
    let count := neumannVariationalCount s (Real.pi ^ 2 * zSquared / 4)
    (centeredFrame (↑(7 / 10 : ℚ)) ⊆ s → 7 ≤ zSquared → 7 ≤ count) ∧
    (centeredFrame (↑(3 / 5 : ℚ)) ⊆ s → 15 ≤ zSquared → 12 ≤ count) ∧
    (centeredFrame (↑(2 / 3 : ℚ)) ⊆ s → 24 ≤ zSquared → 16 ≤ count) ∧
    (centeredFrame (↑(1 / 2 : ℚ)) ⊆ s → 24 ≤ zSquared → 18 ≤ count) ∧
    (centeredFrame (↑(5 / 8 : ℚ)) ⊆ s → 48 ≤ zSquared → 29 ≤ count) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ritz_table_neumann_trial_spaces ho hs (zSquared := zSquared)
  exact ⟨fun hf hz ↦ (h₁ hf hz).le_neumannVariationalCount,
    fun hf hz ↦ (h₂ hf hz).le_neumannVariationalCount,
    fun hf hz ↦ (h₃ hf hz).le_neumannVariationalCount,
    fun hf hz ↦ (h₄ hf hz).le_neumannVariationalCount,
    fun hf hz ↦ (h₅ hf hz).le_neumannVariationalCount⟩

end PolyaSquare
