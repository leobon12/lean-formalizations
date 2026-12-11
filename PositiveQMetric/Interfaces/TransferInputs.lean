import PositiveQMetric.Interfaces.TransferProjection
import PositiveQMetric.S12.BridgedOriginal
import PositiveQMetric.S12.BridgedLFPPProbability
import PositiveQMetric.Interfaces.I10Inputs
import PositiveQMetric.Interfaces.I13Inputs

/-!
# XFER-1: the transfer inputs of I10 and I13, discharged from §§12.1–12.4 and SV-12.18

The enhanced-limit projection (`TransferProjection.lean`) moves every property of the limit of a
§§12.1–12.4 realization (PR-SV-11, `S11.S11Realization`) to every canonical rule
(`xfer_canonical_of_realization`), and identifies the joint law of `(h, epi D)` of the enhanced
coupling with that of the raw coupled limit (`xfer_projection_law`). Here:

* `I13CanonicalBoundedBallsInput_holds` (I13): Proposition 12.7's Euclidean boundedness of
  finite metric balls for every canonical rule (SV-11.15, `S11Realization.metricBallsBoundedInput`).
* `xfer_ae_enhancedLimitCodeGood` : for every canonical rule, `normLGFLaw`-a.e. the code of `D h`
  satisfies every conclusion of Propositions 12.3, 12.7, (12.4) and Lemma 12.10
  (`EnhancedLimitCodeGood`, `enhancedLimitCodeGood_of_realization`).
* `I10OriginalSpaceGoodInput_holds` (I10): SV-12.18's original-space good event
  (`OriginalSpaceGoodField`) for every canonical rule. The pinned field `h` itself carries the
  convergence of its own normalized LFPP metrics along a deterministic subsequence: the joint law
  of `(h, normalized LFPP code of h)` along the enhanced subsequence converges to the law of the
  graph `(h, code of D h)` (the enhanced coupling converges almost surely, and its limit is
  `D` of its limiting field by the projection), so Lemma A.7 gives convergence in probability on
  the original space and a deterministic a.s. subsequence
  (`exists_originalSpace_good_event_of_noise_graph`, PR-SV-12, applied with the field itself as
  the conditioning variable).

Named hypotheses (bundled in `XferS11Inputs`): the standing `0 < Q p`, and the five §§8, 10–11
inputs of `S11.s11_lfpp_construction`: Theorem 11.1(1), 11.1(2), (12.1) = Theorem 11.1(3)
(owner §10, PR-SV-10), Proposition 11.2 and Proposition 8.2 along every cutoff sequence tending
to zero (owners §10 / §8, PR-SV-10 and PR-SV-08).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly S11

attribute [local instance] epigraphBorel

/-- The named §§8, 10–11 inputs of `S11.s11_lfpp_construction`, for every cutoff sequence. -/
structure XferS11Inputs (p : Parameters) : Prop where
  /-- Theorem 1.2's standing hypothesis. -/
  hQ : 0 < Assembly.Q p
  /-- Theorem 11.1(1) (owner §10, PR-SV-10). -/
  I1 : S11NormalizerRatioLFPP p
  /-- Theorem 11.1(2) (owner §10, PR-SV-10). -/
  I2c : S11InverseCrossingLFPP p
  /-- (12.1) = Theorem 11.1(3) in its source form, for internal distances in every connected
  open set (owner §10, PR-SV-10; S11's `S11InternalPointMomentLFPP`, which implies the global
  form `S11PointMomentLFPP` by `pointMoment_of_internal`). -/
  I3 : S11InternalPointMomentLFPP p
  /-- Proposition 11.2 along every cutoff sequence (owner §10, PR-SV-10). -/
  I2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε)
  /-- Proposition 8.2 / Theorem 11.1(4) along every cutoff sequence (owners §8, §10). -/
  I8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)

variable {p : Parameters}

/-- A metric value with the distances of a realization's limit is that limit. -/
theorem xfer_eq_realization_metric (ρ : S11Realization p.d) {M : MetricValue p}
    (hM : ∀ z, M z = ρ.metric (xfer_dim_pos p) z) : M = ρ.metric (xfer_dim_pos p) :=
  Subtype.ext (funext hM)

/-- Realization properties of canonical rules, with the bundled inputs. -/
theorem xfer_canonical_of_realization' (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D)
    {Q : Distribution p.d → MetricValue p → Prop}
    (hQ' : ∀ (h : Distribution p.d) (ρ : S11Realization p.d), Q h (ρ.metric (xfer_dim_pos p))) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, Q h (D h) :=
  xfer_canonical_of_realization H.hQ H.I1 H.I2c (pointMoment_of_internal H.I3) H.I2 H.I8 hD
    fun h ρ M hM => by
    rw [xfer_eq_realization_metric ρ hM]
    exact hQ' h ρ

/-- **The enhanced subsequence of a raw coupled limit (assembly note 7).** Every raw coupled
LFPP limit `C` along `ε` has an enhanced subsequence: the SV-11.2 coupling `S` of the actual
normalized LFPP arrays along `ε ∘ S.φ` (Lemma A.6 on tight retained coordinates), on a standard
Borel space, whose limit has the same joint law of `(h, epi D)` as `C` and which almost surely
carries a §§12.1–12.4 realization with limit `S.epiLim` (`S.Good`, `S.realizationAt`). -/
theorem xfer_enhanced_subsequence (H : XferS11Inputs p) {ε : ℕ → Scale} {C : Coupling p}
    (hC : IsCoupledLimit p ε C) :
    ∃ (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (S : S11LFPPCoupling p ε I2 I8),
      StandardBorelSpace S.Ω ∧
      S.P.map (fun ω => (S.hlim ω, S.epiLim ω)) =
        C.P.map (fun ω => (C.field ω, epi (C.metric ω))) ∧
      ∃ k₀ : ℕ, ∀ᵐ ω ∂S.P, S.Good k₀ ω := by
  obtain ⟨I2⟩ := H.I2 ε hC.1
  obtain ⟨I8⟩ := H.I8 ε hC.1
  obtain ⟨S, hsb⟩ := xfer_exists_lfppCoupling_sb I2 I8
  exact ⟨I2, I8, S, hsb, xfer_projection_law S hC,
    S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)⟩

/-! ## I13: Proposition 12.7's bounded balls for every canonical rule -/

/-- **I13's input, discharged.** Every finite closed metric ball of a canonical rule is
Euclidean bounded, `normLGFLaw`-a.e. (SV-11.15 / Proposition 12.7 on every realization,
transferred by the projection). -/
theorem I13CanonicalBoundedBallsInput_holds (H : XferS11Inputs p) :
    I13CanonicalBoundedBallsInput p := fun _ hD =>
  xfer_canonical_of_realization' H hD (Q := fun _ M => MetricBallsBoundedInput M.toExtMetric)
    fun _ ρ => ρ.metricBallsBoundedInput (xfer_dim_pos p)

/-! ## The joint code of a canonical rule -/

/-- The joint code (A.4 epigraph, rational array) of a metric value. -/
def xferCode (M : MetricValue p) : JointMetricCode p.d :=
  (epi M, fun pq => M (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))

theorem measurable_xferCode {D : Rule p} (hD : BorelRule D) :
    Measurable fun h => xferCode (D h) := by
  refine Measurable.prodMk (by exact hD) (measurable_pi_iff.mpr fun pq => ?_)
  have hev : Measurable fun f : Appendix.EpigraphFun (Space p.d × Space p.d) =>
      f (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) :=
    (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space p.d × Space p.d)).measurable.comp
      (measurable_id.prodMk measurable_const)
  exact hev.comp (by exact hD)

/-- Every conclusion of Propositions 12.3, 12.7, (12.4) and Lemma 12.10 holds for the joint code
of `D h`, `normLGFLaw`-a.e., for every canonical rule `D`. -/
theorem xfer_ae_enhancedLimitCodeGood (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, EnhancedLimitCodeGood (xferCode (D h)) :=
  xfer_canonical_of_realization' H hD (Q := fun _ M => EnhancedLimitCodeGood (xferCode M))
    fun _ ρ => enhancedLimitCodeGood_of_realization p.dimension ρ _ rfl fun _ => rfl

/-! ## I10: SV-12.18's original-space good event for every canonical rule -/

/-- The prelimit joint code at the pinned normalizer is the A.4 code of the normalized LFPP. -/
theorem xfer_prelimitJointCode_fst (ε : Scale) (h : Distribution p.d) :
    (prelimitJointCode p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h).1 = epiVal p ε h := by
  ext z
  change normalizedApproximation p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h z = epiVal p ε h z
  rw [xfer_epiVal_apply, normalizedApproximation_apply]
  rfl

theorem xfer_prelimitJointCode_snd (ε : Scale) (h : Distribution p.d)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) :
    (prelimitJointCode p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h).2 pq =
      normalizedLFPP p ε h (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) := by
  change normalizedApproximation p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h _ = _
  rw [normalizedApproximation_apply]
  rfl

/-- **I10's original-space input, discharged.** For every canonical rule `D` there are a
deterministic cutoff sequence `ε → 0` and the pinned normalizers `b n = a_(ε n)` such that, for
`normLGFLaw`-a.e. `h`, the normalized LFPP metrics of `h` itself converge to `D h` (epigraph and
every rational pair), and `D h` is a length metric with bounded balls, local intrinsic rational
density and germ access (`OriginalSpaceGoodField`). The I09 premise is not used. -/
theorem I10OriginalSpaceGoodInput_holds (H : XferS11Inputs p) : I10OriginalSpaceGoodInput p := by
  intro _ D hD
  have hgood := xfer_ae_enhancedLimitCodeGood H hD
  obtain ⟨hDB, ε, C, hC, hDC⟩ := hD
  obtain ⟨I2⟩ := H.I2 ε hC.1
  obtain ⟨I8⟩ := H.I8 ε hC.1
  obtain ⟨S, hsb⟩ := xfer_exists_lfppCoupling_sb I2 I8
  obtain ⟨k₀, hSgood⟩ := S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  -- in the enhanced coupling, the limit metric is `D` of the limiting field
  have hSD : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (D (S.hlim ω)) := by
    let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
      {x | x.2 = epi (D x.1)}
    have hG : MeasurableSet G :=
      measurableSet_eq_fun measurable_snd ((by exact hDB : Measurable fun h => epi (D h)).comp
        measurable_fst)
    have hCG : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
      filter_upwards [hDC] with ω hω
      change epi (C.metric ω) = epi (D (C.field ω))
      rw [hω]
    have h1 := xfer_transfer_measurable S hC (G := G) (by exact hG)
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk (by exact S.measurable_epiLim)
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk (by exact hC.2.2.2.2.2.1)
    have h2 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_law S hC] at h2
    exact (ae_map_iff hmS.aemeasurable hG).mp h2
  -- the cutoffs, normalizers, field carrier and graph map
  set μ := HigherDimLQGMetric.normLGFLaw p.d with hμ
  have hμP : IsProbabilityMeasure μ := fieldLaw_probability p
  let ε' : ℕ → Scale := fun k => ε (S.φ k)
  let b : ℕ → Scale := fun k => ⟨a p (ε' k), a_pos p (ε' k)⟩
  let W : Distribution p.d → S11FieldModel p.d := fun h => h
  have hW : Measurable W := measurable_id
  let F : S11FieldModel p.d → JointMetricCode p.d := fun h => xferCode (D h)
  have hF : Measurable F := measurable_xferCode hDB
  let ν : Measure (S11FieldModel p.d × JointMetricCode p.d) :=
    (μ.map W).map (fun w => (w, F w))
  have hνP : IsProbabilityMeasure ν := inferInstance
  have hgraph : NoiseGraphInput ν (μ.map W) F := ⟨hF, rfl⟩
  -- almost-sure joint convergence in the enhanced coupling
  let Xs : ℕ → S.Ω → S11FieldModel p.d × JointMetricCode p.d := fun k ω =>
    ((S.hk k ω : S11FieldModel p.d), prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (S.hk k ω))
  let Zs : S.Ω → S11FieldModel p.d × JointMetricCode p.d := fun ω =>
    ((S.hlim ω : S11FieldModel p.d), F (S.hlim ω))
  have hXs : ∀ k, Measurable (Xs k) := fun k =>
    (by exact S.measurable_hk k : Measurable fun ω => (S.hk k ω : S11FieldModel p.d)).prodMk
      ((measurable_prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k)).comp (S.measurable_hk k))
  have hZs : Measurable Zs :=
    (by exact S.measurable_hlim : Measurable fun ω => (S.hlim ω : S11FieldModel p.d)).prodMk
      (hF.comp S.measurable_hlim)
  have hconvS : ∀ᵐ ω ∂S.P, Tendsto (fun k => Xs k ω) atTop (𝓝 (Zs ω)) := by
    filter_upwards [hSgood, hSD] with ω hω hωD
    let ρ := S.realizationAt k₀ ω hω
    have hfield : Tendsto (fun k => W (S.hk k ω)) atTop (𝓝 (W (S.hlim ω))) := by
      exact hω.2.1 (.inl ())
    have hepi : Tendsto (fun k => (prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (S.hk k ω)).1)
        atTop (𝓝 (epi (D (S.hlim ω)))) := by
      have hconvE : Tendsto (fun k => S.epik k ω) atTop (𝓝 (S.epiLim ω)) := by
        exact hω.2.1 (.inr (.inr (.inr ())))
      rw [← hωD]
      refine hconvE.congr fun k => ?_
      rw [S.epik_eq_of_graph hω.1 k]
      exact (xfer_prelimitJointCode_fst (ε' k) (S.hk k ω)).symm
    have harr : Tendsto (fun k => (prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (S.hk k ω)).2) atTop
        (𝓝 (F (S.hlim ω)).2) := by
      refine tendsto_pi_nhds.mpr fun pq => ?_
      have hrat := (ρ.rational_pairs (xfer_dim_pos p) pq.1 pq.2).2
      have hlimv : ρ.limit (xfer_dim_pos p) (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) =
          (F (S.hlim ω)).2 pq := by
        change ρ.metric (xfer_dim_pos p) _ = D (S.hlim ω) _
        rw [S.realizationAt_metric k₀ ω hω (xfer_dim_pos p)]
        exact congrArg (fun e : Appendix.EpigraphFun (Space p.d × Space p.d) =>
          e (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) hωD
      rw [← hlimv]
      refine hrat.congr fun k => ?_
      rw [xfer_prelimitJointCode_snd]
      change ENNReal.ofReal ((prelimitMetric p (ε (S.φ k)) (S.hk k ω)).1 _) = _
      exact ofReal_prelimitMetric p _ _ _
    exact hfield.prodMk_nhds (hepi.prodMk_nhds harr)
  have hTDS : TendstoInDistribution Xs atTop Zs (fun _ => S.P) S.P :=
    tendstoInDistribution_of_ae_tendsto (fun k => (hXs k).aemeasurable) hZs.aemeasurable hconvS
  -- the same convergence in law on the original space of the pinned field
  have hlawX : ∀ k, μ.map (fun h => (W h, prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (id h))) =
      S.P.map (Xs k) := by
    intro k
    have hm : Measurable fun h : Distribution p.d =>
        (W h, prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (id h)) :=
      hW.prodMk (measurable_prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k))
    have : Xs k = (fun h : Distribution p.d =>
        (W h, prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (id h))) ∘ S.hk k := rfl
    rw [this, ← Measure.map_map hm (S.measurable_hk k), S.hk_law k]
    rfl
  have hlawZ : ν.map id = S.P.map Zs := by
    rw [Measure.map_id]
    have hZ' : Zs = (fun w : S11FieldModel p.d => (w, F w)) ∘ (fun ω => W (S.hlim ω)) := rfl
    have hmF : Measurable fun w : S11FieldModel p.d => (w, F w) := measurable_id.prodMk hF
    rw [hZ', ← Measure.map_map hmF
      (by exact hW.comp S.measurable_hlim : Measurable fun ω => W (S.hlim ω))]
    have hl : S.P.map (fun ω => W (S.hlim ω)) = μ.map W := by
      change S.P.map (W ∘ S.hlim) = μ.map W
      rw [← Measure.map_map hW S.measurable_hlim, S.hlim_law]
      rfl
    rw [hl]
  have hTD : TendstoInDistribution
      (fun k h => (W h, prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (id h))) atTop id
      (fun _ => μ) ν := by
    refine ⟨fun k => (hW.prodMk (measurable_prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k))).aemeasurable,
      aemeasurable_id, ?_⟩
    have e1 : (fun k => (⟨μ.map (fun h => (W h, prelimitJointCode p.ξ.1 p.ρ (ε' k) (b k) (id h))),
        inferInstance⟩ : ProbabilityMeasure (S11FieldModel p.d × JointMetricCode p.d))) =
        fun k => ⟨S.P.map (Xs k), inferInstance⟩ :=
      funext fun k => Subtype.ext (hlawX k)
    have e2 : (⟨ν.map id, inferInstance⟩ :
        ProbabilityMeasure (S11FieldModel p.d × JointMetricCode p.d)) =
        ⟨S.P.map Zs, inferInstance⟩ := Subtype.ext hlawZ
    rw [e1, e2]
    exact hTDS.tendsto
  -- the conditional law premise holds a.e. under the law of the conditioning field
  have hlimit : ∀ᵐ w ∂(μ.map W), EnhancedLimitCodeGood (F w) := by
    have : μ.map W = μ := Measure.map_id
    rw [this]
    exact hgood
  obtain ⟨ns, hns, G, -, hFG, hgoodΩ⟩ := exists_originalSpace_good_event_of_noise_graph
    p.ξ.1 p.ρ ε' b μ W hW id measurable_id ν F hgraph hTD hlimit
  refine ⟨ε' ∘ ns, b ∘ ns, (hC.1.comp S.mono.tendsto_atTop).comp hns.tendsto_atTop, ?_⟩
  filter_upwards [hgoodΩ, hFG] with h hh hFh
  obtain ⟨D', hD', hgoodh⟩ := hh
  change F (W h) = G (id h) at hFh
  have hDD : D' = D h := by
    apply Subtype.ext
    change (D' : Space p.d × Space p.d → ℝ≥0∞) = (epi (D h) : Space p.d × Space p.d → ℝ≥0∞)
    rw [hD', ← hFh]
    rfl
  rw [← hDD]
  exact hgoodh

/-! ## Corollary 12.12 and Proposition 12.7's density for every canonical rule -/

/-- **I10's point-finiteness input, discharged** (Corollary 12.12, SV-12.5). For every canonical
rule, every deterministic connected open `U` and deterministic `x, y ∈ U`, the actual internal
distance `D_h(x, y; U)` is finite for `normLGFLaw`-a.e. `h`. Enhanced form: PR-SV-12's
`lfpp_ae_intrinsic_lt_top` on the SV-11.2 coupling, for its Borel limit metric, which is the
§§12.1–12.4 limit on the good event (`lfppBorelMetric_eq`). -/
theorem I10DeterministicPointFinitenessInput_holds (H : XferS11Inputs p) :
    I10DeterministicPointFinitenessInput p := by
  intro D hD U hUc x y hx hy
  obtain ⟨hDB, ε, C, hC, hDC⟩ := hD
  obtain ⟨I2⟩ := H.I2 ε hC.1
  obtain ⟨I8⟩ := H.I8 ε hC.1
  obtain ⟨S, hsb⟩ := xfer_exists_lfppCoupling_sb I2 I8
  obtain ⟨k₀, hSgood⟩ := S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  refine xfer_canonical_ae S hDB hC hDC (Q := fun _ M => internal M U x y < ∞) ?_
  filter_upwards [hSgood, lfpp_ae_intrinsic_lt_top S H.hQ hC.1 H.I1 H.I2c H.I3 U.isOpen hUc
    ⟨x, hx⟩ ⟨y, hy⟩] with ω hω hfin M hM
  have hMeq : M = S.lfppBorelMetric ω := by
    rw [S.lfppBorelMetric_eq hω (xfer_dim_pos p)]
    exact Subtype.ext (funext fun z => (hM z).trans
      (S.realizationAt_metric k₀ ω hω (xfer_dim_pos p) z).symm)
  rw [hMeq]
  exact hfin

/-- **(1.5) for every canonical rule** (SV-12.5): finite set-to-set internal infima between two
nonempty deterministic subsets of a deterministic connected open set, `normLGFLaw`-a.e. -/
theorem xfer_ae_internalSetDist_lt_top (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D)
    (U : TopologicalSpace.Opens (Space p.d)) (hUc : IsConnected (U : Set (Space p.d)))
    {K₁ K₂ : Set (Space p.d)} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hK₁U : K₁ ⊆ U) (hK₂U : K₂ ⊆ U) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, internalSetDist (D h) U K₁ K₂ < ∞ := by
  obtain ⟨x, hx⟩ := hK₁
  obtain ⟨y, hy⟩ := hK₂
  filter_upwards [I10DeterministicPointFinitenessInput_holds H D hD U hUc x y (hK₁U hx)
    (hK₂U hy)] with h hh
  exact (iInf₂_le_of_le x hx (iInf₂_le y hy)).trans_lt hh

/-- **Proposition 12.7's local intrinsic rational density for every canonical rule**
(SV-11.16): the per-field clause of I15's `I15RationalDensityInput` (for a canonical rule) and
I16's `I16CanonicalRationalDensityInput`, which are this statement verbatim. -/
theorem xfer_ae_localIntrinsicRationalDensity (H : XferS11Inputs p) {D : Rule p}
    (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      LocalIntrinsicRationalDensityInput (D h).toExtMetric :=
  xfer_canonical_of_realization' H hD
    (Q := fun _ M => LocalIntrinsicRationalDensityInput M.toExtMetric)
    fun _ ρ => ρ.localIntrinsicRationalDensityInput (xfer_dim_pos p)

/-- **Proposition 12.7's length property for every canonical rule** (SV-11.14). -/
theorem xfer_ae_isLength (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, (D h).toExtMetric.IsLength :=
  xfer_canonical_of_realization' H hD (Q := fun _ M => M.toExtMetric.IsLength)
    fun _ ρ => ρ.lengthMetricInput (xfer_dim_pos p)

/-- **Proposition 12.7's complete finite components for every canonical rule** (SV-11.15). -/
theorem xfer_ae_finiteComponentComplete (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, FiniteComponentCompleteInput (D h).toExtMetric :=
  xfer_canonical_of_realization' H hD (Q := fun _ M => FiniteComponentCompleteInput M.toExtMetric)
    fun _ ρ => ρ.finiteComponentCompleteInput (xfer_dim_pos p)

/-- **Lemma 12.10's germ access for every canonical rule** (SV-11.23). -/
theorem xfer_ae_boundedPathGermAccess (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, BoundedPathGermAccessInput (D h).toExtMetric :=
  xfer_canonical_of_realization' H hD (Q := fun _ M => BoundedPathGermAccessInput M.toExtMetric)
    fun _ ρ => ρ.boundedPathGermAccessInput p.dimension

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.xfer_enhanced_subsequence
#print axioms PositiveQMetric.Interfaces.I10DeterministicPointFinitenessInput_holds
#print axioms PositiveQMetric.Interfaces.xfer_ae_internalSetDist_lt_top
#print axioms PositiveQMetric.Interfaces.xfer_ae_localIntrinsicRationalDensity
#print axioms PositiveQMetric.Interfaces.xfer_ae_isLength
#print axioms PositiveQMetric.Interfaces.xfer_ae_finiteComponentComplete
#print axioms PositiveQMetric.Interfaces.xfer_ae_boundedPathGermAccess
#print axioms PositiveQMetric.Interfaces.I13CanonicalBoundedBallsInput_holds
#print axioms PositiveQMetric.Interfaces.xfer_ae_enhancedLimitCodeGood
#print axioms PositiveQMetric.Interfaces.I10OriginalSpaceGoodInput_holds
