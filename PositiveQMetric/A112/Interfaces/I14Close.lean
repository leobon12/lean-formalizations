import PositiveQMetric.Interfaces.I14Close
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.I14Close` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly S11

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- **I14's SV-12.18 input, discharged from the §§12.1–12.4 inputs.** For every coupled limit `C`
along `ε` and every Borel version `E` of its metric there is a further subsequence `φ` such that
`normLGFLaw`-a.e. pinned field `h` is good on the original space for `E h`, along `ε ∘ φ` with the
normalizer `a_ε`. -/
theorem I14OriginalSpaceGoodInput_holdsA (H : XferS11InputsA p) : I14OriginalSpaceGoodInput p := by
  intro ε C hC D hDB hDC
  have hD : Canonical p D := ⟨hDB, ε, C, hC, hDC⟩
  have hgood := xfer_ae_enhancedLimitCodeGoodA H hD
  obtain ⟨I2⟩ := H.I2 ε hC.1
  obtain ⟨I8⟩ := H.I8 ε hC.1
  obtain ⟨S, hsb⟩ := xfer_exists_lfppCoupling_sbA I2 I8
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
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk (by exact S.measurable_epiLim)
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk (by exact hC.2.2.2.2.2.1)
    have h2 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hC] at h2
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
  -- the further subsequence of the given cutoffs, with the pinned normalizer
  refine ⟨S.φ ∘ ns, S.mono.comp hns, ?_⟩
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

end PositiveQMetric.Interfaces

