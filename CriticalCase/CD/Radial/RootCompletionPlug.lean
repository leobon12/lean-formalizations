import CriticalCase.CD.Radial.RootCompletion
import CriticalCase.CD.Radial.EnvField
import CriticalCase.CD.Radial.Lemma71Plug
import CriticalCase.CD.Radial.ReverseACPlug
import CriticalCase.CD.Rooting.RootedField
import ConformalDimension.Rooting.LocalComparisonTranslate
import ConformalDimension.Field.Env

/-!
# RCB: root completion under `P_*` (packet P-CD-E-RCB)

Plan `planning/PLAN-CD-ENDGAME.md`, step RCB (ruling CR28); normative statement `-- STEP RCB` of
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean`. Source: CD §5.1, l. 814–832 (node `cd.s5.1.root-completion`).

**Early start** (rule D-6). The predecessors TR (`ae_ae_rooted_of_ae`) and ID (`exists_rootSampler`) are not landed;
their probe statements are the hypotheses `hTR`, `hID` of `critRootCont_of` (with `d`, `ξ`, `D` those of the
conclusion). REV is landed and used directly (`critLaw_null_of_barrierEnvLaw_null`, `ReverseACPlug.lean`). RLW is not
used. Once TR and ID land, the unconditional step is
`critRootCont hd hξ hD := critRootCont_of hd hξ hD (fun hd hW => ae_ae_rooted_of_ae hd hW)
  (fun hd hξ hD hW => exists_rootSampler hd hξ hD hW)` (rehearsed in `planning/drafts/P-CD-E-RCB/PlugCheck.lean`).

Proof.
* **Deterministic metric facts.** A Weyl scaling `e^{ξ g}·D₁` of a local Weyl model `D₁` of `φ` at `x` is a local Weyl
  model of `φ + g` (`isLocalWeylModel_of_weylScale`: composition `weylScale_of_eq_weylScale` and locality
  `internal_weyl_eq_of_internal_eq` of HigherDimLQGMetric); translation commutes with Weyl scaling
  (`ofReal_transl_eq_weylScale`, from `weylScale_affine`).
* **Pointwise root continuity** (`rootCont_of_localWeylModel`): RC's `rootCont_of_completion` at one environment of
  `critGood`: every cut-off metric is dominated by a length local Weyl model of the singular weight.
* **The event is measurable** (`rootContModSet`, `measurableSet_rootContModSet`): rational `ε, r`, a dense sequence of
  points `u`, the measurable modification `critCutWMod`; on `critGood` it is the root-continuity event
  (`mem_rootContModSet_of`, `rootCont_of_mem_rootContModSet`).
* **(7.3) gives `Q_L`-environments `≪ P_*`** (`barrierEnvLaw_absolutelyContinuous_critLaw`), so `critGood` and Weyl at
  `h(βe)` hold at the sampled environments.
* **Weyl at the rooted field** (`ae_ae_weyl_rootedField`): TR applied to the measurable event "`h ∉ N`",
  `N = toMeasurable (law h̄) {Weyl fails}`.
* **Main.** For `L ≥ 1`, `Q_L` and the standard white noise, fix a root `x` good for ID and for the rooted Weyl property.
  At a sample `q`, with `e = S x q`, `h' = rootedField x q.1`, `c = cc x …`: `D₁ = τ_x D(h' + g)`,
  `g = (f − f₀ − c)(· − x)`, is a length metric and a local Weyl model of `critSingW e f` over `D(h(βe))`; so the
  cut-offs at `e` are root continuous and `e` lies in the measurable event. The law of `S x` is `barrierEnvLaw`, so the
  complement of the event is `barrierEnvLaw`-null for every `L`, and REV (landed) makes it `P_*`-null.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Rooting (rootedField rootedBand)

/-! ### Deterministic metric facts -/

section Det

variable {d : ℕ}

/-- **Weyl scaling of a local Weyl model**: if `D₁` is a local Weyl model of `φ` at `x` over `M` and
`D₂ = e^{ξ g}·D₁`, then `D₂` is a local Weyl model of `φ' = φ + g` (off `x`) over `M`. -/
theorem isLocalWeylModel_of_weylScale {ξ : ℝ} {φ φ' : Rd d → ℝ} {x : Rd d} {M D₁ D₂ : ContMetric d}
    {g : C(Rd d, ℝ)} (hloc : ConformalDimension.Rooting.IsLocalWeylModel ξ φ x M D₁)
    (hD₂ : ∀ a b, ENNReal.ofReal (D₂.1 (a, b)) = weylScale ξ g D₁ a b)
    (hφ : ∀ z, z ≠ x → φ' z = φ z + g z) :
    ConformalDimension.Rooting.IsLocalWeylModel ξ φ' x M D₂ := by
  intro y hy
  obtain ⟨U, ψ, E, hU, hyU, hxU, hψ, hE, hint⟩ := hloc y hy
  have hEl : E.IsLength := isLength_of_eq_weylScale E hE
  refine ⟨U, ψ + g, weylMetric ξ g E hEl, hU, hyU, hxU, fun u hu => ?_, fun a b => ?_, fun a _ b _ => ?_⟩
  · have hux : u ≠ x := fun h => hxU (h ▸ hu)
    rw [ContinuousMap.add_apply, hψ u hu, hφ u hux]
  · rw [weylMetric_spec hEl, weylScale_of_eq_weylScale hE g, add_comm g ψ]
  · exact internal_weyl_eq_of_internal_eq hU hD₂ (weylMetric_spec hEl) hint (fun _ _ => rfl) a b

/-- **Translation commutes with Weyl scaling**: if `M₂ = e^{ξ g}·M₁` then `τ_x M₂ = e^{ξ g(· + x)}·τ_x M₁`. -/
theorem ofReal_transl_eq_weylScale {ξ : ℝ} {g : C(Rd d, ℝ)} {M₁ M₂ : ContMetric d}
    (hM : ∀ a b, ENNReal.ofReal (M₂.1 (a, b)) = weylScale ξ g M₁ a b) (x a b : Rd d) :
    ENNReal.ofReal ((ConformalDimension.Rooting.transl x M₂).1 (a, b)) =
      weylScale ξ (g.comp (ContMetric.affineMap 1 x)) (ConformalDimension.Rooting.transl x M₁) a b := by
  rw [ConformalDimension.Rooting.transl_apply, hM, weylScale_affine one_ne_zero x M₁ a b,
    ContMetric.affineMap_apply, ContMetric.affineMap_apply, one_smul, one_smul]

end Det

/-! ### Root continuity at one environment from a length local Weyl model -/

section Pointwise

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **Pointwise root continuity** (RC's `rootCont_of_completion` at one environment): at `ω ∈ critGood` where (III)
holds at `h(βω)`, a length local Weyl model `D₁` of the singular weight dominates every cut-off metric, so the cut-offs
are uniformly continuous at the root. -/
theorem rootCont_of_localWeylModel (hd : 2 ≤ d) (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hW : ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ g (D (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))) z w =
        ENNReal.ofReal ((D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω)) g)).1 (z, w)))
    (f : C(Rd d, ℝ)) {D₁ : ContMetric d} (hlen : D₁.IsLength)
    (hloc : ConformalDimension.Rooting.IsLocalWeylModel ξ (RootCompletion.critSingW (Real.sqrt (2 * d)) ξ ω f) 0
      (D (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))) D₁) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r →
      (D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))
        (RootCompletion.Local.critCutW (Real.sqrt (2 * d)) ξ n ω + f))).1 (u, 0) ≤ ε := by
  have hγ : 0 < Real.sqrt (2 * (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.sqrt_pos.2 (by linarith)
  set γ := Real.sqrt (2 * (d : ℝ)) with hγdef
  have hbdd : ∃ b r, 0 < r ∧ ∀ y : Rd d, y ≠ 0 → dist y 0 < r →
      b ≤ ξ * RootCompletion.critSingW γ ξ ω f y := by
    obtain ⟨δ, hδ, hT⟩ := RootCompletion.exists_le_sing hγ hξ hω 0
    have hf := f.continuous.continuousAt (x := (0 : Rd d))
    rw [Metric.continuousAt_iff] at hf
    obtain ⟨r₁, hr₁, hf1⟩ := hf 1 one_pos
    refine ⟨ξ * (-(ξ⁻¹ * Real.log (jInt ξ ω 0)) + (f 0 - 1)), min δ r₁, lt_min hδ hr₁, fun y hy hyr => ?_⟩
    have h1 := hT y hy (by rw [← dist_zero_right]; exact hyr.trans_le (min_le_left _ _))
    have h2 := hf1 (hyr.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h2
    have h3 : f 0 - 1 ≤ f y := by linarith [(abs_lt.1 h2).1]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    simp only [RootCompletion.critSingW]
    linarith
  refine RootCompletion.rootCont_of_le (L := D₁) fun n u => RootCompletion.le_of_isLocalWeylModel hloc hlen hbdd
    (fun z w => (hW (RootCompletion.Local.critCutW γ ξ n ω + f) z w).symm) (fun y hy => ?_) u 0
  refine mul_le_mul_of_nonneg_left ?_ hξ.le
  rw [ContinuousMap.add_apply, RootCompletion.critCutW_apply (RootCompletion.continuous_cutF hγ hξ hω n)]
  simp only [RootCompletion.cutF, hy, ↓reduceIte, RootCompletion.critSingW]
  linarith [min_le_left (-γ * Real.log ‖y‖ + RootCompletion.Local.radCorr ξ ω y) (γ * Real.log ((n : ℝ) + 1))]

end Pointwise

/-! ### The root-continuity event is measurable (on `critGood`) -/

section Event

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- The measurable root-continuity event: rational `ε = 1/(k+1)`, `r = 1/(m+1)`, the points of a dense sequence, and
the measurable modification `critCutWMod` of the cut-off weights. -/
def rootContModSet (D : DistRd d → ContMetric d) (ξ : ℝ) (f : C(Rd d, ℝ)) : Set (envSpace d) :=
  {ω | ∀ k : ℕ, ∃ m : ℕ, ∀ n i : ℕ, ‖TopologicalSpace.denseSeq (Rd d) i‖ < 1 / ((m : ℝ) + 1) →
    (D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))
      (RootCompletion.critCutWMod (Real.sqrt (2 * d)) ξ n ω + f))).1
        (TopologicalSpace.denseSeq (Rd d) i, 0) ≤ 1 / ((k : ℝ) + 1)}

theorem measurableSet_rootContModSet (hd : 2 ≤ d) (hξ : 0 < ξ) (hDm : Measurable D) (f : C(Rd d, ℝ)) :
    MeasurableSet (rootContModSet D ξ f) := by
  have hγ : 0 < Real.sqrt (2 * (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.sqrt_pos.2 (by linarith)
  have hF : ∀ (n : ℕ) (u : Rd d), Measurable fun ω : envSpace d =>
      (D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))
        (RootCompletion.critCutWMod (Real.sqrt (2 * d)) ξ n ω + f))).1 (u, 0) := fun n u =>
    (ContinuousMap.measurable_eval (u, (0 : Rd d))).comp
      (measurable_subtype_coe.comp (RootCompletion.measurable_envCutMetricCritMod hDm hγ hξ n f))
  unfold rootContModSet
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (hF n _) measurable_const

omit [NeZero d] in
/-- Root continuity on `critGood` gives the measurable event. -/
theorem mem_rootContModSet_of {f : C(Rd d, ℝ)} {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r →
      (D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))
        (RootCompletion.Local.critCutW (Real.sqrt (2 * d)) ξ n ω + f))).1 (u, 0) ≤ ε) :
    ω ∈ rootContModSet D ξ f := by
  intro k
  obtain ⟨r, hr, hb⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  refine ⟨m, fun n i hi => ?_⟩
  rw [RootCompletion.critCutWMod_of_mem hω]
  exact hb n _ (hi.trans hm).le

omit [NeZero d] in
/-- On `critGood`, the measurable event gives root continuity (density of the sequence, continuity of the metric). -/
theorem rootCont_of_mem_rootContModSet {f : C(Rd d, ℝ)} {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (h : ω ∈ rootContModSet D ξ f) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : Rd d), ‖u‖ ≤ r →
      (D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))
        (RootCompletion.Local.critCutW (Real.sqrt (2 * d)) ξ n ω + f))).1 (u, 0) ≤ ε := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h k
  refine ⟨1 / ((m : ℝ) + 2), by positivity, fun n u hu => ?_⟩
  set M := D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ ω))
    (RootCompletion.Local.critCutW (Real.sqrt (2 * d)) ξ n ω + f)) with hM
  have hcl : IsClosed {v : Rd d | M.1 (v, 0) ≤ 1 / ((k : ℝ) + 1)} :=
    isClosed_le (M.continuous_apply.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hsub : Metric.ball (0 : Rd d) (1 / ((m : ℝ) + 1)) ∩ range (TopologicalSpace.denseSeq (Rd d)) ⊆
      {v : Rd d | M.1 (v, 0) ≤ 1 / ((k : ℝ) + 1)} := by
    rintro v ⟨hv, i, rfl⟩
    rw [mem_ball_zero_iff] at hv
    have := hm n i hv
    rw [RootCompletion.critCutWMod_of_mem hω] at this
    exact this
  have hu' : u ∈ Metric.ball (0 : Rd d) (1 / ((m : ℝ) + 1)) := by
    rw [mem_ball_zero_iff]
    refine hu.trans_lt ?_
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hmem := closure_minimal hsub hcl
    ((TopologicalSpace.denseRange_denseSeq (Rd d)).open_subset_closure_inter isOpen_ball hu')
  exact hmem.trans hk.le

end Event

/-! ### The barrier environment laws are absolutely continuous with respect to `P_*` -/

section AbsCont

variable {d : ℕ} [NeZero d] {ξ : ℝ}

/-- **`Q_L`-environments `≪ P_*`**, from (7.3) (`exists_isQL_barrierEnvLaw_le`, any `T > 0`) and the uniqueness of
`Q_L` (`IsQL.unique`). -/
theorem barrierEnvLaw_absolutelyContinuous_critLaw (hξ : 0 < ξ) {L : ℝ} (hL : 0 < L)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) :
    barrierEnvLaw d Q (Field.residualLaw d) ≪ critLaw d ξ (Field.residualLaw d) := by
  obtain ⟨Q', hQ', h73⟩ := exists_isQL_barrierEnvLaw_le (d := d) (μG := Field.residualLaw d) hξ
    Field.isDilationInvariant_residualLaw hL
  obtain rfl : Q' = Q := hQ'.unique hQ
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  have hT : ∀ n : ℕ, barrierEnvLaw d Q' (Field.residualLaw d) (s ∩ {ω | jInt ξ ω 0 ≤ (n : ℝ) + 1}) = 0 := by
    intro n
    obtain ⟨C, hC⟩ := h73 ((n : ℝ) + 1) (by positivity)
    have h := hC (s.indicator 1) (measurable_one.indicator hs)
    rw [lintegral_indicator_one hs, hs0, mul_zero] at h
    have e : (fun ω => (Iic ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * s.indicator 1 ω) =
        (s ∩ {ω | jInt ξ ω 0 ≤ (n : ℝ) + 1}).indicator 1 := by
      funext ω
      by_cases h1 : ω ∈ s <;> by_cases h2 : jInt ξ ω 0 ≤ (n : ℝ) + 1 <;>
        simp [Set.indicator, h1, h2]
    rw [e, lintegral_indicator_one (hs.inter (measurableSet_le (measurable_jInt ξ 0) measurable_const))] at h
    have hL' : ENNReal.ofReal L ≠ 0 := by simpa using hL
    exact (mul_eq_zero.1 (le_zero_iff.1 h)).resolve_left hL'
  have hU : s = ⋃ n : ℕ, s ∩ {ω | jInt ξ ω 0 ≤ (n : ℝ) + 1} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_ge (jInt ξ ω 0)
      exact ⟨n, hω, by linarith⟩
    · rintro ⟨_, hω, _⟩
      exact hω
  rw [hU]
  exact measure_iUnion_null hT

end AbsCont

/-! ### Weyl scaling at the rooted field (TR on a measurable event) -/

section RootedWeyl

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **(III) at the rooted field**, from TR (hypothesis `hTR`, TR's probe statement at this white-noise space), applied
to the measurable event `h ∉ N`, `N = toMeasurable (law h̄) {(III) fails at h}`. -/
theorem ae_ae_weyl_rootedField {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {Q : Measure C(ℝ≥0, ℝ)}
    (hTR : ∀ {E : Rd d → (ℝ × Rd d → ℝ) → DistRd d → Prop},
      MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) × DistRd d | E p.1 p.2.1 p.2.2} →
      (∀ᵐ ω ∂P, ∀ x, E x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
        (ConformalDimension.Chaos.hbar P W ω)) →
      ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), E x (rootedBand P W x q) (rootedField P W x q)) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ g (D (rootedField P W x q)) z w =
        ENNReal.ofReal ((D (addFun (rootedField P W x q) g)).1 (z, w)) := by
  have hh := Chaos.isNormalizedLGF_hbar hd hW
  have hm : Measurable (Chaos.hbar P W) := hh.1.measurable
  set pW : DistRd d → Prop := fun h => ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
    weylScale ξ g (D h) z w = ENNReal.ofReal ((D (addFun h g)).1 (z, w)) with hpW
  have hlaw : ∀ᵐ h ∂(P.map (Chaos.hbar P W)), pW h := hD.weyl _ id hh.map_id.1.isLGFPlusCont
  set N := toMeasurable (P.map (Chaos.hbar P W)) {h | ¬ pW h} with hN
  have hN0 : P.map (Chaos.hbar P W) N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hlaw
  have hNc : ∀ᵐ h ∂(P.map (Chaos.hbar P W)), h ∈ Nᶜ := compl_mem_ae_iff.2 hN0
  have hEP : ∀ᵐ ω ∂P, ∀ _x : Rd d, Chaos.hbar P W ω ∉ N := by
    filter_upwards [ae_of_ae_map hm.aemeasurable hNc] with ω hω _ using hω
  have hE : MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) × DistRd d | p.2.2 ∉ N} :=
    (measurable_snd.comp measurable_snd) (measurableSet_toMeasurable _ _).compl
  filter_upwards [hTR (E := fun _ _ h => h ∉ N) hE hEP] with x hx
  filter_upwards [hx] with q hq
  by_contra hc
  exact hq (subset_toMeasurable _ _ hc)

end RootedWeyl

/-! ### RCB -/

section Main

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **RCB, early-start form** (rule D-6): root completion under `P_*` in RC's measurable form
(`CritRootContStatement`), from the probe statements of TR (`hTR`) and ID (`hID`); REV is the landed
`critLaw_null_of_barrierEnvLaw_null`. -/
theorem critRootCont_of (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hTR : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P],
      2 ≤ d → IsWhiteNoise P W → ∀ {L : ℝ}, 0 < L → ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ {E : Rd d → (ℝ × Rd d → ℝ) → DistRd d → Prop},
      MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) × DistRd d | E p.1 p.2.1 p.2.2} →
      (∀ᵐ ω ∂P, ∀ x, E x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
        (ConformalDimension.Chaos.hbar P W ω)) →
      ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), E x (rootedBand P W x q) (rootedField P W x q))
    (hID : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P],
      2 ≤ d → 0 < ξ → IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∃ (S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d) (f₀ : C(Rd d, ℝ))
        (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ),
        (∀ x, Measurable (S x)) ∧
        (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) ∧
        (∀ᵐ ω ∂P, Continuous fun x => cc x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω)) ∧
        ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
          (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
          (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
          ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
            ConformalDimension.Rooting.IsLocalWeylModel ξ
              (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
                cc x (rootedBand P W x q.1) (rootedField P W x q.1))
              0 (D (Field.envField 0 (brownianPart ξ (S x q))))
              (ConformalDimension.Rooting.transl x (D (rootedField P W x q.1)))) :
    RootCompletion.CritRootContStatement d ξ D := by
  intro f
  set G := rootContModSet D ξ f ∩ critGood d ξ with hG
  have hGm : MeasurableSet G :=
    (measurableSet_rootContModSet hd hξ hD.measurable f).inter (measurableSet_critGood ξ)
  -- P_*-a.s. facts at the environment: `critGood` and (III) at `h(βe)`
  have hgoodW : ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), e ∈ critGood d ξ ∧
      ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
        weylScale ξ g (D (Field.envField 0 (RootCompletion.Local.brownianPart ξ e))) z w =
          ENNReal.ofReal ((D (addFun (Field.envField 0 (RootCompletion.Local.brownianPart ξ e)) g)).1 (z, w)) :=
    (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2.and
      (RootCompletion.ae_weyl_brownianPart hD (map_brownianPart_critLaw hξ))
  -- the complement of the event is null under every barrier law
  have hnull : critLaw d ξ (Field.residualLaw d) Gᶜ = 0 := by
    refine critLaw_null_of_barrierEnvLaw_null hξ fun L hL1 Q hQ => ?_
    have hL : (0 : ℝ) < L := by exact_mod_cast hL1
    have hW := Field.isWhiteNoise_stdWN (d := d)
    have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
    obtain ⟨S, f₀, cc, hSm, -, -, hlaw⟩ := hID hd hξ hD hW
    obtain ⟨hmap, -, hmodel⟩ := hlaw L hL Q hQ
    have hWr := ae_ae_weyl_rootedField (ξ := ξ) (D := D) (Q := Q) hd hD hW
      (fun hE hEP => hTR hd hW hL hQ hE hEP)
    obtain ⟨x, hx1, hx2⟩ := (hmodel.and hWr).exists
    have hac := barrierEnvLaw_absolutelyContinuous_critLaw (d := d) hξ hL hQ
    rw [← hmap x, Measure.map_apply (hSm x) hGm.compl]
    have hS1 := ae_of_ae_map (hSm x).aemeasurable ((hmap x).symm ▸ hac.ae_le hgoodW)
    have hS2 := (Measure.quasiMeasurePreserving_fst (ν := circleLaw)).ae hx2
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hS1, hS2, hx1] with q hq1 hq2 hq3
    obtain ⟨hgood, hWe⟩ := hq1
    -- the dominating metric at the sample `q`
    set c := cc x (rootedBand LQGDimension.ExistAsm.stdP (Field.stdWN d) x q.1)
      (rootedField LQGDimension.ExistAsm.stdP (Field.stdWN d) x q.1) with hc
    set g' : C(Rd d, ℝ) := f - f₀ - ContinuousMap.const (Rd d) c with hg'
    set g : C(Rd d, ℝ) := g'.comp (ContMetric.affineMap 1 (-x)) with hg
    set h' := rootedField LQGDimension.ExistAsm.stdP (Field.stdWN d) x q.1 with hh'
    have hM₂ : ∀ a b, ENNReal.ofReal ((D (addFun h' g)).1 (a, b)) = weylScale ξ g (D h') a b :=
      fun a b => (hq2 g a b).symm
    have hD₁ := ofReal_transl_eq_weylScale hM₂ x
    have hlen := isLength_of_eq_weylScale _ hD₁
    have hloc := isLocalWeylModel_of_weylScale (φ' := RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f)
      hq3 hD₁ fun z _ => by
        simp only [hg, hg', ContinuousMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
          ContMetric.affineMap_apply, one_smul, add_neg_cancel_right, RootCompletion.critSingW]
        ring
    exact fun hn => hn ⟨mem_rootContModSet_of hgood (rootCont_of_localWeylModel hd hξ hgood hWe f hlen hloc), hgood⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  have hω' : ω ∈ G := not_not.1 hω
  exact rootCont_of_mem_rootContModSet hω'.2 hω'.1

end Main

end CriticalCase.CD.Radial
