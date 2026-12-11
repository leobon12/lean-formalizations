import LBMHigherDim.ConeLBM.Good
import LBMHigherDim.Field.GMCScaling
import GMCTilings.Cone.ConeLaw

/-!
# Versions of the cone's GMC (blueprint L6, Lemma L6.6 last paragraph, Lemma L6.8a; L5 Lemma L5.20a "uniqueness"; bridge (B1))

* `coneLaw d β κ`: the law of every `β`-quantum cone (GMCTilings `map_eq_image`: the image of
  `coneRadialLaw d κ ⊗ sphericalLaw d` under `(S, g) ↦ R[S] + g`); `map_eq_coneLaw`.
* Transfer along the law (no measurability of the events needed, `Measure.le_map_apply`, `ae_of_ae_map`):
  `isGMCOf_comp_of_map_eq` (a canonical version `m` of the GMC of the canonical cone gives the version `m ∘ h` of every cone).
* `originCut j`: continuous cutoffs `0` on `B(0,1/j)`, `1` off `B(0,2/j)`, increasing to `1_{x ≠ 0}`.
* `eq_of_integral_originCut_eq` (deterministic): two measures without atom at `0`, finite against the cutoffs on balls, with
  the same integrals of the countable family `vagueFam n k · originCut j ⊂ C_c(ℝ^d ∖ {0})`, are equal.
* `ae_eq_of_isGMCOf` (B1): two versions `M`, `M'` of the GMC of a field on `ℝ^d ∖ {0}`, without atom at `0`, agree a.s. if
  `M'` is a.s. finite on the compact subsets of `ℝ^d ∖ {0}` and charges its nonempty open subsets (the Bochner integrals of an
  arbitrary version are junk `0` off integrability; positivity of `M'` excludes that).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The law of the cone and transfer along it -/

/-- The law of every `β`-quantum cone (`κ = Q − β`): the image of `P⋆ ⊗ Sph_d` under `(S, g) ↦ R[S] + g` (Lemma L5.16(a)). -/
noncomputable def coneLaw (d : ℕ) (β κ : ℝ) : Measure (DistRd d) :=
  ((GMCTilings.coneRadialLaw d κ).prod (GMCTilings.sphericalLaw d)).map (GMCTilings.Cone.coneMap β)

/-- Every `β`-quantum cone has the law `coneLaw d β κ` (Lemma L5.16(a),(b); GMCTilings `map_eq_image`). -/
theorem map_eq_coneLaw (hd : 1 ≤ d) {β κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {hs : Ω → DistRd d} (hcone : GMCTilings.IsAlphaQuantumCone d β κ hs P) : P.map hs = coneLaw d β κ :=
  GMCTilings.Cone.IsAlphaQuantumCone.map_eq_image hd hcone

/-- Convergence in measure is inherited from the law: if `f_t ∘ id → g` in `Q`-measure and `Q = P.map h`, then
`f_t ∘ h → g ∘ h` in `P`-measure (no measurability of `f_t`, `g` needed). -/
theorem tendstoInMeasure_comp_of_map_eq {Ω X E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [EDist E]
    {P : Measure Ω} {Q : Measure X} {h : Ω → X} (hh : AEMeasurable h P) (hQ : P.map h = Q) {l : Filter ι}
    {f : ι → X → E} {g : X → E} (hfg : TendstoInMeasure Q f l g) :
    TendstoInMeasure P (fun i ω => f i (h ω)) l (fun ω => g (h ω)) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfg ε hε) (fun _ => bot_le) fun i => ?_
  rw [← hQ]
  exact Measure.le_map_apply hh {x | ε ≤ edist (f i x) (g x)}

/-- A version of the GMC of the canonical field transfers to every field with the same law. -/
theorem isGMCOf_comp_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure (DistRd d)}
    {h : Ω → DistRd d} (hh : AEMeasurable h P) (hQ : P.map h = Q) {α : ℝ} {U : Set (Rd d)}
    {m : DistRd d → Measure (Rd d)} (hm : IsGMCOf Q α id U m) : IsGMCOf P α h U fun ω => m (h ω) := by
  intro ψ hψ hψc hψU
  exact tendstoInMeasure_comp_of_map_eq hh hQ (hm ψ hψ hψc hψU)

/-! ### Cutoffs at the origin and a countable determining family on `ℝ^d ∖ {0}` -/

/-- `χ_j(x) = min(1, max(0, j|x| − 1))`: `0` on `B̄(0,1/j)`, `1` off `B(0,2/j)`. -/
noncomputable def originCut (j : ℕ) (x : Rd d) : ℝ := min 1 (max 0 ((j : ℝ) * ‖x‖ - 1))

theorem continuous_originCut (j : ℕ) : Continuous (originCut (d := d) j) := by
  unfold originCut; fun_prop

theorem originCut_nonneg (j : ℕ) (x : Rd d) : 0 ≤ originCut j x :=
  le_min zero_le_one (le_max_left _ _)

theorem originCut_le_one (j : ℕ) (x : Rd d) : originCut j x ≤ 1 := min_le_left _ _

theorem originCut_zero (j : ℕ) : originCut j (0 : Rd d) = 0 := by
  simp [originCut]

theorem tsupport_originCut_subset (j : ℕ) : tsupport (originCut (d := d) j) ⊆ {0}ᶜ := by
  have hsub : Function.support (originCut (d := d) j) ⊆ {x | 1 ≤ (j : ℝ) * ‖x‖} := by
    intro x hx
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    apply hx
    simp [originCut, max_eq_left (by linarith : (j : ℝ) * ‖x‖ - 1 ≤ 0)]
  have hcl : IsClosed {x : Rd d | 1 ≤ (j : ℝ) * ‖x‖} :=
    isClosed_le continuous_const (continuous_const.mul continuous_norm)
  intro x hx hx0
  have h := closure_minimal hsub hcl hx
  rw [mem_singleton_iff] at hx0
  simp [hx0] at h
  linarith

theorem originCut_mono (x : Rd d) : Monotone fun j : ℕ => originCut j x := by
  intro i j hij
  show min 1 (max 0 ((i : ℝ) * ‖x‖ - 1)) ≤ min 1 (max 0 ((j : ℝ) * ‖x‖ - 1))
  have : (i : ℝ) * ‖x‖ ≤ (j : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (norm_nonneg x)
  gcongr

theorem tendsto_originCut {x : Rd d} (hx : x ≠ 0) : ∀ᶠ j : ℕ in atTop, originCut j x = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / ‖x‖)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' : (2 : ℝ) ≤ (j : ℝ) * ‖x‖ := by
    have : 2 / ‖x‖ ≤ (j : ℝ) := hN.trans (by exact_mod_cast hj)
    rwa [div_le_iff₀ hpos] at this
  simp only [originCut]
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- `⨆_j χ_j = 1_{x ≠ 0}`. -/
theorem iSup_originCut (x : Rd d) :
    ⨆ j : ℕ, ENNReal.ofReal (originCut j x) = ({0}ᶜ : Set (Rd d)).indicator 1 x := by
  by_cases hx : x = 0
  · subst hx; simp [originCut_zero]
  · rw [indicator_of_mem (by simpa using hx), Pi.one_apply]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (originCut_le_one j x)
    · obtain ⟨j, hj⟩ := (tendsto_originCut hx).exists
      exact le_iSup_of_le j (by rw [hj, ENNReal.ofReal_one])

theorem measurable_originCut (j : ℕ) : Measurable (originCut (d := d) j) := (continuous_originCut j).measurable

/-- The measure `χ_j µ`. -/
noncomputable def cutMeasure (j : ℕ) (μ : Measure (Rd d)) : Measure (Rd d) :=
  μ.withDensity fun x => ENNReal.ofReal (originCut j x)

theorem isLocallyFiniteMeasure_cutMeasure {j : ℕ} {μ : Measure (Rd d)}
    (h : ∀ N : ℕ, ∫⁻ x in ball 0 N, ENNReal.ofReal (originCut j x) ∂μ < ⊤) :
    IsLocallyFiniteMeasure (cutMeasure j μ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  refine ⟨ball 0 N, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hN), ?_⟩
  rw [cutMeasure, withDensity_apply _ measurableSet_ball]
  exact h N

theorem integral_cutMeasure (j : ℕ) (μ : Measure (Rd d)) (f : Rd d → ℝ) :
    ∫ x, f x ∂(cutMeasure j μ) = ∫ x, f x * originCut j x ∂μ := by
  have hm : Measurable fun x => (originCut (d := d) j x).toNNReal := (measurable_originCut j).real_toNNReal
  have e := integral_withDensity_eq_integral_smul (μ := μ) hm f
  have e2 : cutMeasure j μ = μ.withDensity fun x => ((originCut (d := d) j x).toNNReal : ℝ≥0∞) := rfl
  rw [e2, e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (originCut_nonneg j x)]
  ring

/-- `ρ(A) = sup_j (χ_j ρ)(A)` when `ρ{0} = 0`. -/
theorem measure_eq_iSup_cutMeasure {ρ : Measure (Rd d)} (hρ : ρ {0} = 0) {A : Set (Rd d)} (hA : MeasurableSet A) :
    ρ A = ⨆ j : ℕ, cutMeasure j ρ A := by
  simp_rw [cutMeasure, withDensity_apply _ hA]
  rw [← lintegral_iSup (fun j => (measurable_originCut j).ennreal_ofReal)
    (fun i j hij x => ENNReal.ofReal_le_ofReal (originCut_mono x hij))]
  simp_rw [iSup_originCut]
  rw [lintegral_indicator_one (measurableSet_singleton (0 : Rd d)).compl,
    Measure.restrict_apply (measurableSet_singleton (0 : Rd d)).compl, inter_comm, ← diff_eq,
    measure_diff_null hρ]

/-- **A countable determining family on `ℝ^d ∖ {0}`**: two measures without atom at `0`, with `χ_j µ` locally finite for every
`j`, and the same integrals of `vagueFam n k · χ_j`, are equal. -/
theorem eq_of_integral_originCut_eq {μ ν : Measure (Rd d)} (hμ0 : μ {0} = 0) (hν0 : ν {0} = 0)
    (hμ : ∀ j N : ℕ, ∫⁻ x in ball 0 N, ENNReal.ofReal (originCut j x) ∂μ < ⊤)
    (hν : ∀ j N : ℕ, ∫⁻ x in ball 0 N, ENNReal.ofReal (originCut j x) ∂ν < ⊤)
    (h : ∀ j n k : ℕ, ∫ x, GMCTilings.vagueFam d n k x * originCut j x ∂μ =
      ∫ x, GMCTilings.vagueFam d n k x * originCut j x ∂ν) : μ = ν := by
  have hj : ∀ j, cutMeasure j μ = cutMeasure j ν := fun j => by
    haveI := isLocallyFiniteMeasure_cutMeasure (hμ j)
    haveI := isLocallyFiniteMeasure_cutMeasure (hν j)
    exact ext_of_integral_vagueFam_eq fun n k => by rw [integral_cutMeasure, integral_cutMeasure, h]
  ext A hA
  rw [measure_eq_iSup_cutMeasure hμ0 hA, measure_eq_iSup_cutMeasure hν0 hA]
  simp_rw [hj]

/-! ### Uniqueness of versions (bridge (B1)) -/

theorem lintegral_ofReal_le_measure_tsupport {μ : Measure (Rd d)} {φ : Rd d → ℝ} (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ μ (tsupport φ) := by
  rw [← lintegral_indicator_one (isClosed_tsupport φ).measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hφ1 x)
  · rw [image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero]
    exact bot_le

/-- If `∫ φ dµ = ∫ φ dµ'` (Bochner), `φ ≥ 0` continuous, `∫⁻ φ dµ' < ∞` and `µ'` charges `{φ > 0}` when it is nonempty, then
`∫⁻ φ dµ < ∞` (the Bochner integral of a non-integrable function is `0`). -/
theorem lintegral_lt_top_of_integral_eq {μ μ' : Measure (Rd d)} {φ : Rd d → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hfin : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ' < ⊤)
    (hpos : (∃ x, φ x ≠ 0) → 0 < μ' {x | 0 < φ x}) (heq : ∫ x, φ x ∂μ = ∫ x, φ x ∂μ') :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂μ < ⊤ := by
  by_cases hz : ∃ x, φ x ≠ 0
  · have hp := hpos hz
    have hlpos : 0 < ∫⁻ x, ENNReal.ofReal (φ x) ∂μ' := by
      rw [lintegral_pos_iff_support hφc.measurable.ennreal_ofReal]
      have e : Function.support (fun x => ENNReal.ofReal (φ x)) = {x | 0 < φ x} := by
        ext x; simp [Function.mem_support, ENNReal.ofReal_eq_zero, not_le]
      rwa [e]
    have hI' : 0 < ∫ x, φ x ∂μ' := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0) hφc.aestronglyMeasurable]
      exact ENNReal.toReal_pos hlpos.ne' hfin.ne
    have hint : Integrable φ μ := by
      by_contra hni
      rw [integral_undef hni] at heq
      linarith
    exact (lintegral_ofReal_le_lintegral_enorm φ).trans_lt hint.hasFiniteIntegral
  · push Not at hz
    simp [hz]

/-- **Bridge (B1)** (blueprint L6, notes #03; L5 Lemma L5.20a "uniqueness"): two versions of the GMC of a field on
`ℝ^d ∖ {0}`, without atom at `0`, agree almost surely, provided the second is a.s. finite on the compact subsets of `ℝ^d ∖ {0}`
and charges its nonempty open subsets. -/
theorem ae_eq_of_isGMCOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → DistRd d} {α : ℝ}
    {M M' : Ω → Measure (Rd d)} (hM : IsGMCOf P α g {0}ᶜ M) (hM' : IsGMCOf P α g {0}ᶜ M')
    (hM0 : ∀ᵐ ω ∂P, M ω {0} = 0) (hM'0 : ∀ᵐ ω ∂P, M' ω {0} = 0)
    (hfin : ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ {0}ᶜ → M' ω K < ⊤)
    (hpos : ∀ᵐ ω ∂P, ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < M' ω O) :
    ∀ᵐ ω ∂P, M ω = M' ω := by
  have hint : ∀ ψ : Rd d → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ {0}ᶜ →
      ∀ᵐ ω ∂P, ∫ x, ψ x ∂(M ω) = ∫ x, ψ x ∂(M' ω) := fun ψ h1 h2 h3 =>
    tendstoInMeasure_ae_unique (hM ψ h1 h2 h3) (hM' ψ h1 h2 h3)
  have h1 : ∀ᵐ ω ∂P, ∀ j n k : ℕ, ∫ x, GMCTilings.vagueFam d n k x * originCut j x ∂(M ω) =
      ∫ x, GMCTilings.vagueFam d n k x * originCut j x ∂(M' ω) := by
    simp only [ae_all_iff]
    exact fun j n k => hint _ ((GMCTilings.continuous_vagueFam n k).mul (continuous_originCut j))
      (GMCTilings.hasCompactSupport_vagueFam n k).mul_right
      (tsupport_mul_subset_right.trans (tsupport_originCut_subset j))
  have hc2 : ∀ j N : ℕ, Continuous fun x => GMCTilings.cutoffBall d N x * originCut j x := fun j N =>
    (GMCTilings.continuous_cutoffBall N).mul (continuous_originCut j)
  have hs2 : ∀ j N : ℕ, HasCompactSupport fun x => GMCTilings.cutoffBall d N x * originCut j x := fun j N =>
    (GMCTilings.hasCompactSupport_cutoffBall N).mul_right
  have ht2 : ∀ j N : ℕ, tsupport (fun x => GMCTilings.cutoffBall d N x * originCut j x) ⊆ {0}ᶜ := fun j N =>
    tsupport_mul_subset_right.trans (tsupport_originCut_subset j)
  have hn2 : ∀ j N : ℕ, ∀ x, 0 ≤ GMCTilings.cutoffBall d N x * originCut j x := fun j N x =>
    mul_nonneg (GMCTilings.cutoffBall_nonneg N x) (originCut_nonneg j x)
  have hl2 : ∀ j N : ℕ, ∀ x, GMCTilings.cutoffBall d N x * originCut j x ≤ 1 := fun j N x =>
    mul_le_one₀ (GMCTilings.cutoffBall_le_one N x) (originCut_nonneg j x) (originCut_le_one j x)
  have h2 : ∀ᵐ ω ∂P, ∀ j N : ℕ, ∫ x, GMCTilings.cutoffBall d N x * originCut j x ∂(M ω) =
      ∫ x, GMCTilings.cutoffBall d N x * originCut j x ∂(M' ω) := by
    simp only [ae_all_iff]
    exact fun j N => hint _ (hc2 j N) (hs2 j N) (ht2 j N)
  have hball : ∀ (ρ : Measure (Rd d)) (j N : ℕ), ∫⁻ x in ball 0 N, ENNReal.ofReal (originCut j x) ∂ρ ≤
      ∫⁻ x, ENNReal.ofReal (GMCTilings.cutoffBall d N x * originCut j x) ∂ρ := by
    intro ρ j N
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ ball (0 : Rd d) N
    · rw [indicator_of_mem hx, GMCTilings.cutoffBall_eq_one (ball_subset_closedBall hx), one_mul]
    · rw [indicator_of_notMem hx]; exact bot_le
  filter_upwards [h1, h2, hM0, hM'0, hfin, hpos] with ω e1 e2 z z' f p
  have hfin2 : ∀ j N : ℕ, ∫⁻ x, ENNReal.ofReal (GMCTilings.cutoffBall d N x * originCut j x) ∂(M' ω) < ⊤ :=
    fun j N => (lintegral_ofReal_le_measure_tsupport (hl2 j N)).trans_lt (f _ (hs2 j N) (ht2 j N))
  have hfin2M : ∀ j N : ℕ, ∫⁻ x, ENNReal.ofReal (GMCTilings.cutoffBall d N x * originCut j x) ∂(M ω) < ⊤ := by
    intro j N
    refine lintegral_lt_top_of_integral_eq (hc2 j N) (hn2 j N) (hfin2 j N) (fun hz => ?_) (e2 j N)
    obtain ⟨x, hx⟩ := hz
    refine p _ (isOpen_lt continuous_const (hc2 j N)) ⟨x, lt_of_le_of_ne (hn2 j N x) (Ne.symm hx)⟩ ?_
    intro y hy
    exact ht2 j N (subset_tsupport _ (ne_of_gt hy))
  exact eq_of_integral_originCut_eq z z' (fun j N => (hball _ j N).trans_lt (hfin2M j N))
    (fun j N => (hball _ j N).trans_lt (hfin2 j N)) e1

end LBMHigherDim
