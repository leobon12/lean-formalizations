import PositiveQMetric.Interfaces.TransferProjection
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.TransferProjection` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal symmDiff

namespace PositiveQMetric.Interfaces

open Assembly S11

/-- The Borel σ-field on A.4's epigraph carrier, as in `Assembly.Vocab` and `S11` (`borel _`). -/
local instance xferEpiMeasurableSpaceA112 {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance xferEpiBorelSpaceA112 {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

variable {p : Parameters} {ε : ℕ → Scale}

/-- **SV-11.2 on a standard Borel space.** The enhanced coupling of the actual normalized LFPP
arrays exists along every cutoff sequence with a standard Borel coupling space (same data as
`S11.exists_lfppCouplingA`, which forgets this property). -/
theorem xfer_exists_lfppCoupling_sbA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) :
    ∃ S : S11LFPPCouplingA p ε I2 I8, StandardBorelSpace S.Ω := by
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112A_block I2
  let law : ProbabilityMeasure (S11FieldModel p.d) :=
    ⟨fieldLaw p, fieldLaw_probability p⟩
  obtain ⟨φ, hφ, Ω, mΩ, hsb, P, hP, Zk, Z, hZk, hZ, hfield, hgraph, hconv⟩ :=
    xfer_extraction_from_field_sb law (lfppArrayA p ε I2 I8 θ M)
      (measurable_lfppArrayA p ε I2 I8 θ M) (lfppArray_fieldA p ε I2 I8 θ M)
  exact ⟨⟨θ, M, L, hL, hblock, φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hfield, hgraph, hconv⟩, hsb⟩

/-- **Projection (assembly note 7).** For every raw coupled LFPP limit `C` along `ε` and every
enhanced coupling `S` of SV-11.2 along the same `ε`, the joint law of the limiting field and the
A.4 code of the limiting metric are the same. No input is used. -/
theorem xfer_projection_lawA {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCouplingA p ε I2 I8) {C : Coupling p} (hC : IsCoupledLimit p ε C) :
    S.P.map (fun ω => (S.hlim ω, S.epiLim ω)) =
      C.P.map (fun ω => (C.field ω, epi (C.metric ω))) := by
  obtain ⟨-, hCP, hfields, hfm, hflaw, hepim, hae⟩ := hC
  have := hCP
  have hpol : PolishSpace (S11FieldModel p.d) := inferInstance
  have : PseudoMetrizableSpace (S11FieldModel p.d) := inferInstance
  -- the S11 field coordinate is field-stable (A.1's Polish model, fixed law)
  have hstab₁ : ∀ A : Set (Distribution p.d), MeasurableSet A →
      Tendsto (fun k => S.P ((S.hk k ⁻¹' A) ∆ (S.hlim ⁻¹' A))) atTop (𝓝 0) := by
    intro A hA
    exact xfer_tendsto_symmDiff_of_ae_tendsto (Y := S11FieldModel p.d) S.P
      (fun k ω => (S.Zk k ω (.inl ()) : S11FieldModel p.d))
      (fun ω => (S.Z ω (.inl ()) : S11FieldModel p.d)) (fun k => by exact S.measurable_hk k)
      (by exact S.measurable_hlim) (fun k => by exact (S.hk_law k).trans S.hlim_law.symm)
      (by exact S.conv.mono fun _ h => h (.inl ())) (by exact hA)
  -- the raw field coordinate is field-stable (a.s. convergence of all test pairings)
  have hstab₂ : ∀ A : Set (Distribution p.d), MeasurableSet A →
      Tendsto (fun k => C.P ((C.fields (S.φ k) ⁻¹' A) ∆ (C.field ⁻¹' A))) atTop (𝓝 0) := by
    intro A hA
    exact xfer_tendsto_symmDiff_of_pairings C.P (fun k => C.fields (S.φ k)) C.field
      (fun k => (hfields (S.φ k)).1) hfm (fun k => (hfields (S.φ k)).2.trans hflaw.symm)
      (hae.mono fun ω hω ψ => (hω.1 ψ).comp S.mono.tendsto_atTop) hA
  have hconv₁ : ∀ᵐ ω ∂S.P, Tendsto (fun k => S.epik k ω) atTop (𝓝 (S.epiLim ω)) :=
    S.conv.mono fun _ h => h (.inr (.inr (.inr ())))
  have hconv₂ : ∀ᵐ ω ∂C.P, Tendsto (fun k => epiVal p (ε (S.φ k)) (C.fields (S.φ k) ω)) atTop
      (𝓝 (epi (C.metric ω))) :=
    hae.mono fun ω hω => (xfer_tendsto_epi_of_epiConverges hω.2).comp S.mono.tendsto_atTop
  have hmeasEpik : ∀ k, Measurable (S.epik k) := fun k =>
    (measurable_pi_apply (.inr (.inr (.inr ())) : S11Coordinate p.d I8.Core)).comp
      (S.measurable_Zk k)
  have hlaw : ∀ k, S.P.map (fun ω => (S.hk k ω, S.epik k ω)) =
      C.P.map (fun ω => (C.fields (S.φ k) ω, epiVal p (ε (S.φ k)) (C.fields (S.φ k) ω))) := by
    intro k
    have hg : Measurable fun h : Distribution p.d => (h, epiVal p (ε (S.φ k)) h) :=
      measurable_id.prodMk (measurable_epiVal p _)
    have h1 : S.P.map (fun ω => (S.hk k ω, S.epik k ω)) =
        (S.P.map (S.hk k)).map (fun h => (h, epiVal p (ε (S.φ k)) h)) := by
      rw [Measure.map_map hg (S.measurable_hk k)]
      apply Measure.map_congr
      filter_upwards [S.ae_graph] with ω hω
      simp only [Function.comp_apply, S.epik_eq_of_graph hω k]
    have h2 : C.P.map (fun ω => (C.fields (S.φ k) ω, epiVal p (ε (S.φ k)) (C.fields (S.φ k) ω))) =
        (C.P.map (C.fields (S.φ k))).map (fun h => (h, epiVal p (ε (S.φ k)) h)) := by
      rw [Measure.map_map hg (hfields (S.φ k)).1]
      rfl
    rw [h1, h2, S.hk_law k, (hfields (S.φ k)).2]
    rfl
  exact xfer_map_prod_eq_of_stable S.P C.P S.hk S.hlim S.epik S.epiLim
    (fun k => C.fields (S.φ k)) C.field (fun k ω => epiVal p (ε (S.φ k)) (C.fields (S.φ k) ω))
    (fun ω => epi (C.metric ω)) S.measurable_hk S.measurable_hlim hmeasEpik S.measurable_epiLim
    (fun k => (hfields (S.φ k)).1) hfm (fun k => (measurable_epiVal p _).comp (hfields (S.φ k)).1)
    hepim hstab₁ hstab₂ hconv₁ hconv₂ hlaw

/-- **Transfer, measurable form.** An almost-sure property of the enhanced `(h, epi D)` that is
a measurable set of `Distribution × EpigraphFun` holds almost surely for the raw limit. -/
theorem xfer_transfer_measurableA {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCouplingA p ε I2 I8) {C : Coupling p} (hC : IsCoupledLimit p ε C)
    {G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d))}
    (hG : MeasurableSet G) (hS : ∀ᵐ ω ∂S.P, (S.hlim ω, S.epiLim ω) ∈ G) :
    ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
  have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) := hC.2.2.2.1.prodMk hC.2.2.2.2.2.1
  have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) := S.measurable_hlim.prodMk S.measurable_epiLim
  have h1 : ∀ᵐ x ∂S.P.map (fun ω => (S.hlim ω, S.epiLim ω)), x ∈ G :=
    (ae_map_iff hmS.aemeasurable hG).mpr hS
  rw [xfer_projection_lawA S hC] at h1
  exact (ae_map_iff hm.aemeasurable hG).mp h1

/-- **Transfer to a canonical rule, arbitrary properties.** Let `D` be a Borel rule agreeing a.s.
with a raw coupled limit `C` along `ε`, and `S` an enhanced coupling along the same `ε` on a
standard Borel space. If every metric value with the code of `S.epiLim ω` has a property `Q` at
the field `S.hlim ω`, almost surely, then `Q h (D h)` holds for `normLGFLaw`-a.e. `h`. -/
theorem xfer_canonical_aeA {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCouplingA p ε I2 I8) [StandardBorelSpace S.Ω]
    {D : Rule p} (hD : BorelRule D) {C : Coupling p} (hC : IsCoupledLimit p ε C)
    (hDC : ∀ᵐ ω ∂C.P, D (C.field ω) = C.metric ω)
    {Q : Distribution p.d → MetricValue p → Prop}
    (hS : ∀ᵐ ω ∂S.P, ∀ M : MetricValue p, (∀ z, M z = S.epiLim ω z) → Q (S.hlim ω) M) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, Q h (D h) := by
  let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
    {x | x.2 = epi (D x.1)}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hD.comp measurable_fst)
  have hCG : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
    filter_upwards [hDC] with ω hω
    change epi (C.metric ω) = epi (D (C.field ω))
    rw [hω]
  -- the enhanced limit metric is `D` of the enhanced limiting field
  have hSG : ∀ᵐ ω ∂S.P, (S.hlim ω, S.epiLim ω) ∈ G := by
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk S.measurable_epiLim
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk hC.2.2.2.2.2.1
    have h1 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hC] at h1
    exact (ae_map_iff hmS.aemeasurable hG).mp h1
  have hQS : ∀ᵐ ω ∂S.P, Q (S.hlim ω) (D (S.hlim ω)) := by
    filter_upwards [hSG, hS] with ω hω hQ
    exact hQ _ fun z => (congrArg (fun e : Appendix.EpigraphFun (Space p.d × Space p.d) => e z)
      hω).symm
  have : Nonempty S.Ω := nonempty_of_isProbabilityMeasure S.P
  have hmap := xfer_ae_map_of_standardBorel S.P S.measurable_hlim
    (Q := fun h => Q h (D h)) hQS
  rw [S.hlim_law] at hmap
  exact hmap

/-- **Realization properties of canonical rules.** Under `Q > 0` and the five §§8, 10–11 inputs
of `s11_lfpp_constructionA` (Theorem 11.1(1)–(3); Proposition 11.2 and Proposition 8.2 along
every cutoff sequence tending to zero), every property `Q h M` that holds for every metric
value `M` equal to the limit of a §§12.1–12.4 realization (`S11.S11Realization`) holds for
`(h, D h)`, `normLGFLaw`-a.e., for every canonical rule `D`. -/
theorem xfer_canonical_of_realizationA (hQ : 0 < Assembly.Q p)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε))
    {D : Rule p} (hD : Canonical p D) {Q : Distribution p.d → MetricValue p → Prop}
    (hQ' : ∀ (h : Distribution p.d) (ρ : S11Realization p.d) (M : MetricValue p),
      (∀ z, M z = ρ.metric (xfer_dim_pos p) z) → Q h M) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, Q h (D h) := by
  obtain ⟨hDB, ε, C, hC, hDC⟩ := hD
  obtain ⟨I2⟩ := hI2 ε hC.1
  obtain ⟨I8⟩ := hI8 ε hC.1
  obtain ⟨S, hsb⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hgood⟩ := S.ae_good hQ hC.1 I1 I2c I3
  refine xfer_canonical_aeA S hDB hC hDC ?_
  filter_upwards [hgood] with ω hω M hM
  refine hQ' (S.hlim ω) (S.realizationAt k₀ ω hω) M fun z => ?_
  rw [hM z, S.realizationAt_metric k₀ ω hω (xfer_dim_pos p) z]

end PositiveQMetric.Interfaces

