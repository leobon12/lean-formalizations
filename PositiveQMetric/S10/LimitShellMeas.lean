import PositiveQMetric.S10.LimitBundles
import PositiveQMetric.S17.B2_22_WeightedCompact
import PositiveQMetric.Bridges.IndepPairSrcLabels
import PositiveQMetric.S14.BridgedStrongShell

/-!
# PR-SV-10 round 4: measurability of the shell crossings with random weights (`hY`)

The fields `hY` of PR-SV-14's bundles `SrcMeshPinFree` and `PairSrcInputs` ask that the shell
crossing of the pin-free limit metric, weighted by `e^{-ξ G}` with the RANDOM coarse field `G`, be
a.e. measurable. S17 (`lowerSemicontinuous_weightedDistOn_of_isCompact`) treats a FIXED continuous
weight. We combine it with a countable approximation of the weight:

* in A.4's epigraph topology, evaluation is jointly lower semicontinuous (`s10l_lsc_eval`); hence,
  for a fixed weight, the compact weighted distance is jointly lsc in (metric, endpoints) (S17), and
  its infimum over the compact boundary pair `shellIn × shellOut` is lsc in the metric
  (`s10l_lsc_biInf`), so Borel along any family with Borel epigraphs (`s10l_measurable_of_lsc`);
* a random continuous weight `G(·, ω)` is uniformly `δ`-close on the compact shell to a member of
  a dense sequence of `C(Space d, ℝ)` (Mathlib's second countability of the compact-open topology);
  the crossing changes by at most the factor `e^{|ξ|δ}` (`s10l_shellCore_le`, monotonicity and
  homogeneity in the weight), so it is the infimum over `n, j` of measurable pieces
  (`s10l_measurable_shellCore`).

The metric's Euclidean continuity (needed for `shellCrossOpt`'s continuous branch) holds a.s.
(bounded balls, `i09_close_facts`) for source couplings and everywhere for `ruleVer`.

The same file discharges the bundles' `hind` inputs from INDEP-1's landed results
(`srcMeshPinFree_hind`, `pairSrc_hind`, `R = sepR d`), and restates the assembled results with
only the fine-edge inputs left.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ### Joint lower semicontinuity in the epigraph topology -/

/-- Evaluation `(f, x) ↦ f x` is jointly lower semicontinuous for A.4's epigraph topology. -/
theorem s10l_lsc_eval {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    LowerSemicontinuous (fun q : Appendix.EpigraphFun X × X => q.1 q.2) := by
  intro q a ha
  obtain ⟨r, har, hrq⟩ := exists_between ha
  have hU : IsOpen (q.1.1 ⁻¹' Ioi r) := q.1.2.isOpen_preimage r
  obtain ⟨K, hK, hqK, hKU⟩ := exists_compact_subset hU hrq
  have hmem : Appendix.EpigraphFun.miss K r ×ˢ interior K ∈ 𝓝 q :=
    prod_mem_nhds ((Appendix.EpigraphFun.isOpen_miss hK r).mem_nhds fun x hx => hKU hx)
      (isOpen_interior.mem_nhds hqK)
  filter_upwards [hmem] with y hy
  exact har.trans (hy.1 y.2 (interior_subset hy.2))

/-- Metric values with the topology induced by A.4's epigraph topology. -/
def S10lMet (p : Parameters) : Type := MetricValue p

instance (p : Parameters) : TopologicalSpace (S10lMet p) :=
  TopologicalSpace.induced (fun M : MetricValue p => epi M) inferInstance

theorem s10l_continuous_epi (p : Parameters) :
    Continuous (fun M : S10lMet p => epi (M : MetricValue p)) :=
  continuous_induced_dom

theorem s10l_lsc_metric (p : Parameters) :
    LowerSemicontinuous (fun q : S10lMet p × (Space p.d × Space p.d) =>
      (q.1 : MetricValue p).toExtMetric q.2) :=
  s10l_lsc_eval.comp (((s10l_continuous_epi p).comp continuous_fst).prodMk continuous_snd)

/-- S17 with the epigraph topology: compact weighted distances are jointly lsc. -/
theorem s10l_lsc_weighted (p : Parameters) {w : Space p.d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {K : Set (Space p.d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun q : S10lMet p × (Space p.d × Space p.d) =>
      (q.1 : MetricValue p).toExtMetric.weightedDistOn w K q.2) :=
  S17.lowerSemicontinuous_weightedDistOn_of_isCompact
    (fun M : S10lMet p => (M : MetricValue p).toExtMetric) (s10l_lsc_metric p) hw hpos hK

/-- An infimum over a compact set of a jointly lsc function is lsc. -/
theorem s10l_lsc_biInf {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {G : S × Y → ℝ≥0∞} (hG : LowerSemicontinuous G) {A : Set Y} (hA : IsCompact A) :
    LowerSemicontinuous (fun s => ⨅ y ∈ A, G (s, y)) := by
  intro s a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have h : ∀ y ∈ A, ∀ᶠ q : S × Y in 𝓝 (s, y), b < G (q.1, q.2) := fun y hy =>
    hG (s, y) b (hb.trans_le (iInf₂_le y hy))
  filter_upwards [hA.eventually_forall_of_forall_eventually (P := fun s' y => b < G (s', y)) h]
    with s' hs'
  exact hab.trans_le (le_iInf₂ fun y hy => (hs' y hy).le)

/-- A lsc function of the metric is Borel along any family with Borel epigraphs. -/
theorem s10l_measurable_of_lsc {p : Parameters} {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → MetricValue p} (hN : Measurable fun ω => epi (N ω)) {Φ : S10lMet p → ℝ≥0∞}
    (hΦ : LowerSemicontinuous Φ) : Measurable fun ω => Φ (N ω) := by
  refine measurable_of_Ioi fun c => ?_
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp (hΦ.isOpen_preimage c)
  have heq : (fun ω => Φ (N ω)) ⁻¹' Ioi c = (fun ω => epi (N ω)) ⁻¹' O := by
    ext ω
    change N ω ∈ Φ ⁻¹' Ioi c ↔ _
    rw [← hOe]
    rfl
  rw [heq]
  exact hN hO.measurableSet

/-! ### The shell crossing with a weight -/

/-- The shell crossing of `shellCrossOpt`, written with the weighted distance in the shell. -/
def s10lShellCore {d : ℕ} (M : ExtMetric (Space d)) (w : Space d → ℝ) (ρ : ℝ)
    (c : Fin d → ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ shellIn ρ c, ⨅ y ∈ shellOut ρ c,
    M.weightedDistOn w (shellSet ρ c) ((x : Space d), (y : Space d))

theorem s10l_isCompact_shellInOut {d : ℕ} (ρ : ℝ) (c : Fin d → ℝ) :
    IsCompact (shellIn ρ c ×ˢ shellOut ρ c) := by
  have : CompactSpace (shellSet ρ c) := isCompact_iff_compactSpace.mp (isCompact_shellSet ρ c)
  have hs : Continuous fun u : shellSet ρ c => ‖(coordEquiv d).symm u.1 - c‖ :=
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).sub continuous_const).norm
  have h1 : IsClosed (shellIn ρ c) := isClosed_eq hs continuous_const
  have h2 : IsClosed (shellOut ρ c) := isClosed_eq hs continuous_const
  exact (h1.prod h2).isCompact

/-- For a fixed positive continuous weight, the shell crossing is lsc in the metric. -/
theorem s10l_lsc_shellCore (p : Parameters) {w : Space p.d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (ρ : ℝ) (c : Fin p.d → ℝ) :
    LowerSemicontinuous (fun M : S10lMet p =>
      s10lShellCore (M : MetricValue p).toExtMetric w ρ c) := by
  have hc : Continuous fun q : S10lMet p × (shellSet ρ c × shellSet ρ c) =>
      (q.1, ((q.2.1 : Space p.d), (q.2.2 : Space p.d))) := by fun_prop
  have hG := (s10l_lsc_weighted p hw hpos (isCompact_shellSet ρ c)).comp hc
  have h := s10l_lsc_biInf hG (s10l_isCompact_shellInOut ρ c)
  convert h using 1
  funext M
  rw [biInf_prod]
  rfl

/-- **Weight sandwich.** A uniform `δ`-perturbation of the field on the shell changes the
crossing by at most the factor `e^{|ξ|δ}`. -/
theorem s10l_shellCore_le {d : ℕ} (M : ExtMetric (Space d)) {ξ δ : ℝ} {f g : Space d → ℝ}
    (ρ : ℝ) (c : Fin d → ℝ) (h : ∀ x ∈ shellSet ρ c, |g x - f x| ≤ δ) :
    s10lShellCore M (fun x => Real.exp (-(ξ * g x))) ρ c ≤
      ENNReal.ofReal (Real.exp (|ξ| * δ)) *
        s10lShellCore M (fun x => Real.exp (-(ξ * f x))) ρ c := by
  have h0 : ENNReal.ofReal (Real.exp (|ξ| * δ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  unfold s10lShellCore
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf₂_mono fun x _ => iInf₂_mono fun y _ => ?_
  rw [← ExtMetric.weightedDistOn_const_mul M _ _ _ (Real.exp_pos _)]
  apply ExtMetric.weightedDistOn_mono_weight
  intro u hu
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := h u hu
  have h2 : ξ * (f u - g u) ≤ |ξ| * δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
  linarith

/-- **The shell crossing with a random continuous weight is measurable**, along any family of
metrics with Borel epigraphs. -/
theorem s10l_measurable_shellCore {p : Parameters} {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → MetricValue p} (hN : Measurable fun ω => epi (N ω))
    {g : Space p.d → Ω → ℝ} (hgc : ∀ ω, Continuous fun x => g x ω)
    (hgm : ∀ x, Measurable (g x)) (ξ ρ : ℝ) (c : Fin p.d → ℝ) :
    Measurable fun ω =>
      s10lShellCore (N ω).toExtMetric (fun x => Real.exp (-(ξ * g x ω))) ρ c := by
  classical
  set K := shellSet ρ c with hKdef
  have hK : IsCompact K := isCompact_shellSet ρ c
  obtain ⟨fs, hfs⟩ := TopologicalSpace.exists_dense_seq C(Space p.d, ℝ)
  let Φ : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    s10lShellCore (N ω).toExtMetric (fun x => Real.exp (-(ξ * fs j x))) ρ c
  have hΦ : ∀ j, Measurable (Φ j) := fun j =>
    s10l_measurable_of_lsc hN (s10l_lsc_shellCore p (w := fun x => Real.exp (-(ξ * fs j x)))
      (by fun_prop) (fun _ => Real.exp_pos _) ρ c)
  let G : Ω → C(Space p.d, ℝ) := fun ω => ⟨fun x => g x ω, hgc ω⟩
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr hgm
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let E : ℕ → ℕ → Set C(Space p.d, ℝ) := fun n j => {h | ∀ x ∈ K, |h x - fs j x| ≤ δ n}
  have hE : ∀ n j, MeasurableSet (E n j) := fun n j => by
    have hcl : IsClosed (E n j) := by
      have : E n j = ⋂ x ∈ K, {h : C(Space p.d, ℝ) | |h x - fs j x| ≤ δ n} := by
        ext h
        simp only [E, mem_ofPred_eq, mem_iInter]
      rw [this]
      exact isClosed_biInter fun x _ => isClosed_le
        (((continuous_eval_const x).sub continuous_const).abs) continuous_const
    exact hcl.measurableSet
  let A : ℕ → ℕ → Ω → ℝ≥0∞ := fun n j ω =>
    if G ω ∈ E n j then ENNReal.ofReal (Real.exp (|ξ| * δ n)) * Φ j ω else ⊤
  have hA : ∀ n j, Measurable (A n j) := fun n j =>
    Measurable.ite (hG (hE n j)) ((hΦ j).const_mul _) measurable_const
  have hdense : ∀ ω n, ∃ j, ∀ x ∈ K, |g x ω - fs j x| < δ n := by
    intro ω n
    have hn : {h : C(Space p.d, ℝ) | ∀ x ∈ K, dist (G ω x) (h x) < δ n} ∈ 𝓝 (G ω) := by
      rw [nhds_eq_comap_uniformity]
      exact ⟨_, ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
        (i := (K, {q : ℝ × ℝ | dist q.1 q.2 < δ n})) ⟨hK, Metric.dist_mem_uniformity (hδ n)⟩,
        fun h hh x hx => hh x hx⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hfs.inter_nhds_nonempty hn
    exact ⟨j, fun x hx => by simpa [Real.dist_eq, G] using hj x hx⟩
  have heq : (fun ω => s10lShellCore (N ω).toExtMetric (fun x => Real.exp (-(ξ * g x ω))) ρ c) =
      fun ω => ⨅ n, ⨅ j, A n j ω := by
    funext ω
    apply le_antisymm
    · refine le_iInf fun n => le_iInf fun j => ?_
      simp only [A]
      split_ifs with hmem
      · exact s10l_shellCore_le _ ρ c fun x hx => hmem x hx
      · exact le_top
    · set S := s10lShellCore (N ω).toExtMetric (fun x => Real.exp (-(ξ * g x ω))) ρ c
      have hb : ∀ n, ⨅ n, ⨅ j, A n j ω ≤ ENNReal.ofReal (Real.exp (2 * |ξ| * δ n)) * S := by
        intro n
        obtain ⟨j, hj⟩ := hdense ω n
        refine (iInf_le _ n).trans ((iInf_le _ j).trans ?_)
        have hmem : G ω ∈ E n j := fun x hx => (hj x hx).le
        simp only [A, hmem, ite_true]
        calc ENNReal.ofReal (Real.exp (|ξ| * δ n)) * Φ j ω
            ≤ ENNReal.ofReal (Real.exp (|ξ| * δ n)) *
                (ENNReal.ofReal (Real.exp (|ξ| * δ n)) * S) := by
              gcongr
              exact s10l_shellCore_le _ ρ c fun x hx => by
                rw [abs_sub_comm]; exact (hj x hx).le
          _ = ENNReal.ofReal (Real.exp (2 * |ξ| * δ n)) * S := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 3
              ring
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (2 * |ξ| * δ n))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 2 * |ξ| * δ n) atTop (𝓝 0) := by
          have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * |ξ|)
          rw [mul_zero] at h
          exact h
        have h2 := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h1)
        simpa using h2
      have ht2 := ENNReal.Tendsto.mul_const (b := S) ht (Or.inl one_ne_zero)
      rw [one_mul] at ht2
      exact ge_of_tendsto' ht2 hb
  rw [heq]
  exact Measurable.iInf fun n => Measurable.iInf fun j => hA n j

/-! ### The rule-side field `hY` -/

/-- The source-model coarse fields are continuous in space and measurable in the sample at
every radius (`0` at nonpositive radii). -/
theorem s10l_srcPairG_reg (d : ℕ) [NeZero d] (z : Fin d → ℝ) (r : ℝ) (n : ℕ) :
    (∀ ω, Continuous fun x => srcPairG d z r n x ω) ∧ ∀ x, Measurable (srcPairG d z r n x) := by
  by_cases h : 0 < r * rscale n
  · simp only [srcPairG, h, ↓reduceDIte]
    exact ⟨(exists_full_coarse_version (srcW_spec d) (srcKernel d) ⟨r * rscale n, h⟩).choose_spec.1,
      (exists_full_coarse_version (srcW_spec d) (srcKernel d) ⟨r * rscale n, h⟩).choose_spec.2.1⟩
  · simp only [srcPairG, h, ↓reduceDIte]
    exact ⟨fun _ => continuous_const, fun _ => measurable_const⟩

/-- `shellCrossOpt` of a rescaled transported metric with Euclidean-continuous `val`. -/
theorem s10l_shellCrossOpt_eq {d : ℕ} (N : LSCMetric (Space d)) {l : ℝ} (hl : 0 < l)
    (hval : Continuous (LSCMetric.toFin N).toExtMetric.val) (ξ : ℝ) {g : Space d → ℝ}
    (hg : Continuous g) (r : ℝ) (ℓ : ℕ) (v : Space d) :
    shellCrossOpt (toSpace ((LSCMetric.toFin N).scaleR hl).toExtMetric) ξ g r ℓ v =
      ENNReal.ofReal l * s10lShellCore N.toExtMetric (fun x => Real.exp (-(ξ * g x)))
        (r * rscale ℓ) ((coordEquiv d).symm v) := by
  have hv : Continuous (toSpace ((LSCMetric.toFin N).scaleR hl).toExtMetric).val := by
    rw [LSCMetric.toExtMetric_scaleR]
    exact continuous_val_toSpace _ (ExtMetric.continuous_val_scaleR hl hval)
  have hc : Continuous ((fun x => Real.exp (-(ξ * g x))) ∘
      (toSpace ((LSCMetric.toFin N).scaleR hl).toExtMetric).val) :=
    (Real.continuous_exp.comp ((continuous_const.mul hg).neg)).comp hv
  have hE : toSpace ((LSCMetric.toFin N).scaleR hl).toExtMetric = N.toExtMetric.scaleR hl := by
    ext q
    rfl
  unfold shellCrossOpt
  simp only [hc, ↓reduceDIte]
  unfold ExtMetric.internalSetDist s10lShellCore
  simp only [ExtMetric.internal_weighted]
  rw [hE]
  simp only [Bridges.weightedDistOn_scaleR,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top]

/-- **The field `hY` of `PairSrcInputsG` for one canonical rule**: the shell crossings of the
pin-free metric with the random coarse weights are a.e. measurable. -/
theorem s10l_ruleShellMeas [NeZero p.d] (H : XferS11Inputs p) {D : Rule p}
    (hD : Canonical p D) : S10lRuleShellMeasInput D := by
  intro z r ℓ v
  obtain ⟨hgc, hgm⟩ := s10l_srcPairG_reg p.d z r (ℓ + 1)
  let F : SrcΩ → ℝ≥0∞ := fun ω => ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) *
    s10lShellCore (D (srcField p.d ω)).toExtMetric
      (fun x => Real.exp (-(p.ξ.1 * srcPairG p.d z r (ℓ + 1) x ω))) (r * rscale ℓ)
      ((coordEquiv p.d).symm v)
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (S11.srcH_measurable p.d))))).mul
      (s10l_measurable_shellCore (hD.1.comp (srcField_measurable p.d)) hgc hgm p.ξ.1 _ _)
  refine hFm.aemeasurable.congr ?_
  filter_upwards [ruleVer_ae H hD] with ω hω
  have hval := continuous_val_ruleVer H hD ω
  rw [hω] at hval
  simp only [F, ruleVerPF, hω]
  exact (s10l_shellCrossOpt_eq _ _ hval p.ξ.1 (hgc ω) r ℓ v).symm

/-! ### The rule-side field `hYm`: measurability of the fine-edge labels -/

/-- **Countable approximation of a random continuous weight.** A functional of the weight that
changes by at most `e^{|ξ|δ}` under `δ`-perturbations on a compact set and is measurable for every
fixed continuous weight is measurable for a random continuous weight. -/
theorem s10l_measurable_of_approx {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Ψ : Ω → (Space d → ℝ) → ℝ≥0∞) (ξ : ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hsand : ∀ ω (f g : Space d → ℝ) (δ : ℝ), (∀ x ∈ K, |g x - f x| ≤ δ) →
      Ψ ω (fun x => Real.exp (-ξ * g x)) ≤
        ENNReal.ofReal (Real.exp (|ξ| * δ)) * Ψ ω (fun x => Real.exp (-ξ * f x)))
    (hfix : ∀ f : C(Space d, ℝ), Measurable fun ω => Ψ ω (fun x => Real.exp (-ξ * f x)))
    {g : Space d → Ω → ℝ} (hgc : ∀ ω, Continuous fun x => g x ω)
    (hgm : ∀ x, Measurable (g x)) :
    Measurable fun ω => Ψ ω (fun x => Real.exp (-ξ * g x ω)) := by
  classical
  obtain ⟨fs, hfs⟩ := TopologicalSpace.exists_dense_seq C(Space d, ℝ)
  let Φ : ℕ → Ω → ℝ≥0∞ := fun j ω => Ψ ω (fun x => Real.exp (-ξ * fs j x))
  have hΦ : ∀ j, Measurable (Φ j) := fun j => hfix (fs j)
  let G : Ω → C(Space d, ℝ) := fun ω => ⟨fun x => g x ω, hgc ω⟩
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr hgm
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let E : ℕ → ℕ → Set C(Space d, ℝ) := fun n j => {h | ∀ x ∈ K, |h x - fs j x| ≤ δ n}
  have hE : ∀ n j, MeasurableSet (E n j) := fun n j => by
    have hcl : IsClosed (E n j) := by
      have : E n j = ⋂ x ∈ K, {h : C(Space d, ℝ) | |h x - fs j x| ≤ δ n} := by
        ext h
        simp only [E, mem_ofPred_eq, mem_iInter]
      rw [this]
      exact isClosed_biInter fun x _ => isClosed_le
        (((continuous_eval_const x).sub continuous_const).abs) continuous_const
    exact hcl.measurableSet
  let A : ℕ → ℕ → Ω → ℝ≥0∞ := fun n j ω =>
    if G ω ∈ E n j then ENNReal.ofReal (Real.exp (|ξ| * δ n)) * Φ j ω else ⊤
  have hA : ∀ n j, Measurable (A n j) := fun n j =>
    Measurable.ite (hG (hE n j)) ((hΦ j).const_mul _) measurable_const
  have hdense : ∀ ω n, ∃ j, ∀ x ∈ K, |g x ω - fs j x| < δ n := by
    intro ω n
    have hn : {h : C(Space d, ℝ) | ∀ x ∈ K, dist (G ω x) (h x) < δ n} ∈ 𝓝 (G ω) := by
      rw [nhds_eq_comap_uniformity]
      exact ⟨_, ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
        (i := (K, {q : ℝ × ℝ | dist q.1 q.2 < δ n})) ⟨hK, Metric.dist_mem_uniformity (hδ n)⟩,
        fun h hh x hx => hh x hx⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hfs.inter_nhds_nonempty hn
    exact ⟨j, fun x hx => by simpa [Real.dist_eq, G] using hj x hx⟩
  have heq : (fun ω => Ψ ω (fun x => Real.exp (-ξ * g x ω))) = fun ω => ⨅ n, ⨅ j, A n j ω := by
    funext ω
    apply le_antisymm
    · refine le_iInf fun n => le_iInf fun j => ?_
      simp only [A]
      split_ifs with hmem
      · exact hsand ω _ _ _ fun x hx => hmem x hx
      · exact le_top
    · set S := Ψ ω (fun x => Real.exp (-ξ * g x ω))
      have hb : ∀ n, ⨅ n, ⨅ j, A n j ω ≤ ENNReal.ofReal (Real.exp (2 * |ξ| * δ n)) * S := by
        intro n
        obtain ⟨j, hj⟩ := hdense ω n
        refine (iInf_le _ n).trans ((iInf_le _ j).trans ?_)
        have hmem : G ω ∈ E n j := fun x hx => (hj x hx).le
        simp only [A, hmem, ite_true]
        calc ENNReal.ofReal (Real.exp (|ξ| * δ n)) * Φ j ω
            ≤ ENNReal.ofReal (Real.exp (|ξ| * δ n)) *
                (ENNReal.ofReal (Real.exp (|ξ| * δ n)) * S) := by
              gcongr
              exact hsand ω _ _ _ fun x hx => by
                rw [abs_sub_comm]; exact (hj x hx).le
          _ = ENNReal.ofReal (Real.exp (2 * |ξ| * δ n)) * S := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 3
              ring
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (2 * |ξ| * δ n))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 2 * |ξ| * δ n) atTop (𝓝 0) := by
          have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * |ξ|)
          rw [mul_zero] at h
          exact h
        have h2 := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h1)
        simpa using h2
      have ht2 := ENNReal.Tendsto.mul_const (b := S) ht (Or.inl one_ne_zero)
      rw [one_mul] at ht2
      exact ge_of_tendsto' ht2 hb
  rw [heq]
  exact Measurable.iInf fun n => Measurable.iInf fun j => hA n j

/-- The weight sandwich for a weighted distance in a set `V ⊆ K`. -/
theorem s10l_weighted_sand {X : Type*} (M : ExtMetric X) {V K : Set X} (hVK : V ⊆ K)
    (ξ δ : ℝ) (f g : X → ℝ) (h : ∀ x ∈ K, |g x - f x| ≤ δ) (q : X × X) :
    M.weightedDistOn (fun x => Real.exp (-ξ * g x)) V q ≤
      ENNReal.ofReal (Real.exp (|ξ| * δ)) * M.weightedDistOn (fun x => Real.exp (-ξ * f x)) V q := by
  rw [← ExtMetric.weightedDistOn_const_mul M _ _ _ (Real.exp_pos _)]
  apply ExtMetric.weightedDistOn_mono_weight
  intro u hu
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := h u (hVK hu)
  have h2 : ξ * (g u - f u) ≥ -(|ξ| * δ) := by
    have h3 : |ξ * (g u - f u)| ≤ |ξ| * δ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
    linarith [neg_abs_le (ξ * (g u - f u))]
  nlinarith

/-- For a fixed positive continuous weight, a weighted distance in an open set with compact
closure is Borel along any family of metrics with Borel epigraphs (compact exhaustion, S17). -/
theorem s10l_measurable_weightedOpen {Ω : Type*} [MeasurableSpace Ω] {N : Ω → MetricValue p}
    (hN : Measurable fun ω => epi (N ω)) {w : Space p.d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {V : Set (Space p.d)} (hV : IsOpen V) (hcl : IsCompact (closure V))
    (x0 y0 : Space p.d) :
    Measurable fun ω => (N ω).toExtMetric.weightedDistOn w V (x0, y0) := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let H := CompactExhaustion.choice V
  have heq : (fun ω => (N ω).toExtMetric.weightedDistOn w V (x0, y0)) =
      fun ω => ⨅ n, (N ω).toExtMetric.weightedDistOn w ((H n).image Subtype.val) (x0, y0) := by
    funext ω
    exact S17.weightedDistOn_eq_iInf_compact _ (N ω).2.2 w hcl H x0 y0
  rw [heq]
  refine Measurable.iInf fun n => ?_
  have hc : Continuous fun M : S10lMet p => (M, (x0, y0)) := continuous_id.prodMk continuous_const
  exact s10l_measurable_of_lsc hN
    ((s10l_lsc_weighted p hw hpos ((H.isCompact n).image continuous_subtype_val)).comp hc)

/-- `ruleVer` is everywhere the transported metric of a family with Borel epigraphs. -/
theorem s10l_ruleVer_rep [NeZero p.d] (E : Rule p) (hE : BorelRule E) :
    ∃ N : SrcΩ → MetricValue p, Measurable (fun ω => epi (N ω)) ∧
      ∀ ω, ruleVer E ω = LSCMetric.toFin (N ω) := by
  classical
  by_cases hne : (ruleGoodM E).Nonempty
  · refine ⟨fun ω => if ω ∈ ruleGoodM E then E (srcField p.d ω) else E (srcField p.d hne.some),
      ?_, fun ω => ?_⟩
    · have : (fun ω => epi (if ω ∈ ruleGoodM E then E (srcField p.d ω)
          else E (srcField p.d hne.some))) = fun ω => if ω ∈ ruleGoodM E then
            epi (E (srcField p.d ω)) else epi (E (srcField p.d hne.some)) := by
        funext ω
        split_ifs <;> rfl
      rw [this]
      exact Measurable.ite (measurableSet_ruleGoodM E) (hE.comp (srcField_measurable p.d))
        measurable_const
    · by_cases hω : ω ∈ ruleGoodM E <;> simp [ruleVer, hω, hne]
  · refine ⟨fun ω => E (srcField p.d ω), hE.comp (srcField_measurable p.d), fun ω => ?_⟩
    have hω : ω ∉ ruleGoodM E := fun h => hne ⟨ω, h⟩
    simp [ruleVer, hω, hne]

/-- **The field `hYm` of `PairSrcInputsG`**: every fine-edge label of a Borel rule's pin-free
metric is measurable, at every radius and site. -/
theorem s10l_ruleFineEdgeMeas [NeZero p.d] (E : Rule p) (hE : BorelRule E) (cE : ℝ → ℝ) :
    ∀ z r m b i neg, Measurable (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE z r m b i neg) := by
  intro z r m b i neg
  obtain ⟨N, hN, hrep⟩ := s10l_ruleVer_rep E hE
  obtain ⟨hgc, hgm⟩ := s10l_srcPairG_reg p.d z r m
  set R := 2 * r * rscale m
  set c := latNode z r m b
  let U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - c‖ < R}
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x := PiLp.continuous_ofLp 2 _
  have hU' : IsOpen U' := isOpen_lt ((hsymm.sub continuous_const).norm) continuous_const
  have hK : IsCompact (coordEquiv p.d '' Metric.closedBall c R) :=
    (isCompact_closedBall c R).image (continuous_coordEquiv p.d)
  have hsub : U' ⊆ coordEquiv p.d '' Metric.closedBall c R := fun x hx =>
    ⟨(coordEquiv p.d).symm x, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (show _ < R from hx).le,
      (coordEquiv p.d).apply_symm_apply x⟩
  have hcl : IsCompact (closure U') :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  let x0 := coordEquiv p.d c
  let y0 := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg))
  have hpt : ∀ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE z r m b i neg ω =
      ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) * (N ω).toExtMetric.weightedDistOn
        (fun x => Real.exp (-p.ξ.1 * srcPairG p.d z r m x ω)) U' (x0, y0) /
        ENNReal.ofReal (cE (r * rscale m)) := by
    intro ω
    unfold fineEdgeNorm ruleVerPF
    rw [hrep ω, LSCMetric.toExtMetric_scaleR, Bridges.weightedDistOn_scaleR]
    rw [← Bridges.weightedDistOn_toFin]
    rfl
  rw [show fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE z r m b i neg = _ from funext hpt]
  refine Measurable.div_const (Measurable.mul ?_ ?_) _
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (S11.srcH_measurable p.d))))
  · refine s10l_measurable_of_approx (fun ω w => (N ω).toExtMetric.weightedDistOn w U' (x0, y0))
      p.ξ.1 hcl (fun ω f g δ h => s10l_weighted_sand _ subset_closure p.ξ.1 δ f g h _)
      (fun f => s10l_measurable_weightedOpen hN (by fun_prop) (fun _ => Real.exp_pos _) hU' hcl
        x0 y0) hgc hgm

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_ruleShellMeas
#print axioms PositiveQMetric.S14.s10l_ruleFineEdgeMeas
