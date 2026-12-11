import PositiveQMetric.Interfaces.TransferLaw
import PositiveQMetric.S11.LFPPRealization
import PositiveQMetric.Assembly.Interfaces

/-!
# XFER-1: the enhanced-limit projection adapter (assembly note 7)

Assembly note 7: "lift a raw joint metric limit to an enhanced subsequence with the same `(h, D)`
law, use the enhanced results, and transfer the result back. Lemma A.6, tight retained
coordinates and uniqueness of the epigraph limit provide the intended route."

* `xfer_exists_lfppCoupling_sb`: §§12.1–12.4's enhanced extraction (SV-11.2,
  `S11.S11LFPPCoupling`) for the actual LFPP, built by Lemma A.6 (Prokhorov + Skorokhod) on a
  **standard Borel** probability space (the retained coordinates are tight: the field law is
  fixed, every other carrier is compact).
* `xfer_projection_law` (**projection**): for EVERY raw coupled limit `C` along `ε`
  (`Assembly.IsCoupledLimit`) and EVERY enhanced coupling `S` along the same `ε`, the limit
  laws of `(h, epi D)` coincide: `law(S.hlim, S.epiLim) = law(C.field, epi C.metric)`. Both are
  limits of the laws of `(h, normalized LFPP of h)` along `S.φ`; uniqueness is
  `xfer_map_prod_eq_of_stable` (the field coordinate is stable in measure because its law is
  fixed; the epigraph coordinate converges a.s. in A.4's metrizable space). No input is used.
* `xfer_transfer_measurable` (**transfer**, measurable form): an almost-sure property of the
  enhanced `(h, epi D)` that is a measurable set in `Distribution × EpigraphFun` holds almost
  surely for the raw limit.
* `xfer_canonical_ae` (**transfer to a canonical rule**, arbitrary properties): if a property
  of `(h, D)` holds almost surely for the enhanced limit `(S.hlim, S.epiLim)`, it holds for
  `(h, D h)` for `normLGFLaw`-a.e. `h`, for every canonical rule `D` whose witness coupling runs
  along the same `ε`. No measurability of the property is needed: the canonical `D` is Borel, so
  `S.epiLim = epi (D S.hlim)` a.s. (a measurable relation, transported by the projection), and
  the disintegration of the standard Borel `S.P` along `S.hlim` moves the property to the field
  law (`xfer_ae_map_of_standardBorel`).
* `xfer_canonical_of_realization`: every property enjoyed by the limit metric of EVERY
  §§12.1–12.4 realization (`S11.S11Realization`) holds for `D h`, `normLGFLaw`-a.e., for every
  canonical `D`. Hypotheses: `Q > 0` and the five §§8, 10–11 inputs of `s11_lfpp_construction`
  (Theorem 11.1(1)–(3) for all cutoffs, Proposition 11.2 and Proposition 8.2 along every cutoff
  sequence tending to zero).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal symmDiff

namespace PositiveQMetric.Interfaces

open Assembly S11

/-- The Borel σ-field on A.4's epigraph carrier, as in `Assembly.Vocab` and `S11` (`borel _`). -/
local instance xferEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance xferEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-! ## Lemma A.6 on a standard Borel space -/

/-- Lemma A.6 for a countable product of Polish spaces, retaining that the coupling space is
standard Borel (Skorokhod's representation `exists_skorokhod_representation_sb`). -/
theorem xfer_lemmaA6_pi_sb {ι : Type} [Countable ι] {S : ι → Type}
    [∀ i, TopologicalSpace (S i)] [∀ i, PolishSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    (μ : ℕ → ProbabilityMeasure (∀ i, S i))
    (hμ : ∀ i, IsTightMeasureSet
      (range fun n => (μ n : Measure (∀ i, S i)).map (fun x => x i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧
        ∃ (Zk : ℕ → Ω → ∀ i, S i) (Z : Ω → ∀ i, S i),
          (∀ k, Measurable (Zk k)) ∧ Measurable Z ∧
          (∀ k, P.map (Zk k) = (μ (φ k) : Measure (∀ i, S i))) ∧
          ∀ ω, Tendsto (fun k => Zk k ω) atTop (𝓝 (Z ω)) := by
  have ht : IsTightMeasureSet (range fun n => (μ n : Measure (∀ i, S i))) := by
    apply InteractingSLE.Prokhorov.isTightMeasureSet_pi
    intro i
    refine (hμ i).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, φ, hφ, hlim⟩ :=
    InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet μ ht
  obtain ⟨Ω, mΩ, hsb, P, hP, Zk, Z, hZk, hZ, hlaw, -, hconv⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hlim
  exact ⟨φ, hφ, Ω, mΩ, hsb, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩

/-- SV-11.2's extraction for arrays that are measurable functions of their own field
(`s11_enhanced_extraction_from_field`), on a standard Borel coupling space. -/
theorem xfer_extraction_from_field_sb {d : ℕ} {Core : Type} [Countable Core]
    (law : ProbabilityMeasure (S11FieldModel d))
    (build : ℕ → S11FieldModel d → S11EnhancedArray d Core)
    (hbuild : ∀ n, Measurable (build n))
    (hfield : ∀ n h, build n h (.inl ()) = h) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧
        ∃ (Zk : ℕ → Ω → S11EnhancedArray d Core) (Z : Ω → S11EnhancedArray d Core),
          (∀ k, Measurable (Zk k)) ∧ Measurable Z ∧
          (∀ k, P.map (fun ω => Zk k ω (.inl ())) = (law : Measure (S11FieldModel d))) ∧
          (∀ k, ∀ᵐ ω ∂P, Zk k ω = build (φ k) (Zk k ω (.inl ()))) ∧
          ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => Zk k ω i) atTop (𝓝 (Z ω i)) := by
  let μ : ℕ → ProbabilityMeasure (S11EnhancedArray d Core) := fun n => law.map (build n)
  have hfieldLaw (n : ℕ) : (μ n : Measure (S11EnhancedArray d Core)).map
      (fun x => x (.inl ())) = (law : Measure (S11FieldModel d)) := by
    change ((law : Measure (S11FieldModel d)).map (build n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply _) (hbuild n)]
    have he : (fun x : S11FieldModel d => build n x (.inl ())) = id := funext (hfield n)
    simp only [Function.comp_def, he]
    exact Measure.map_id
  have ht : ∀ i : S11Coordinate d Core, IsTightMeasureSet
      (range fun n => (μ n : Measure (S11EnhancedArray d Core)).map (fun x => x i)) := by
    rintro (⟨⟩ | (i | (i | ⟨⟩)))
    · apply (isTightMeasureSet_singleton (μ := (law : Measure (S11FieldModel d)))).subset
      rintro _ ⟨n, rfl⟩
      exact Set.mem_singleton_iff.mpr (hfieldLaw n)
    · have : CompactSpace (S11CoordinateValue d Core (.inr (.inl i))) := by
        change CompactSpace ℝ≥0∞
        infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace (S11CoordinateValue d Core (.inr (.inr (.inl i)))) := by
        change CompactSpace Bool
        infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace (S11CoordinateValue d Core (.inr (.inr (.inr ())))) := by
        change CompactSpace (Appendix.EpigraphFun (Space d × Space d))
        infer_instance
      exact IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, hφ, Ω, mΩ, hsb, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ := xfer_lemmaA6_pi_sb μ ht
  refine ⟨φ, hφ, Ω, mΩ, hsb, P, hP, Zk, Z, hZk, hZ, ?_, ?_,
    Eventually.of_forall fun ω => tendsto_pi_nhds.mp (hconv ω)⟩
  · intro k
    exact (s11_projection_law P (Zk k) _ (hZk k) (hlaw k) (.inl ())).trans (hfieldLaw _)
  · intro k
    apply s11_graph_persistence P (Zk k) _ (hZk k) (hlaw k) (build (φ k))
    change ∀ᵐ x ∂(law : Measure (S11FieldModel d)).map (build (φ k)),
      x = build (φ k) (x (.inl ()))
    apply (ae_map_iff (hbuild (φ k)).aemeasurable ?_).mpr
    · exact ae_of_all _ fun h => by rw [hfield]
    · exact measurableSet_eq_fun measurable_id
        ((hbuild (φ k)).comp (measurable_pi_apply _))

variable {p : Parameters} {ε : ℕ → Scale}

/-- **SV-11.2 on a standard Borel space.** The enhanced coupling of the actual normalized LFPP
arrays exists along every cutoff sequence with a standard Borel coupling space (same data as
`S11.exists_lfppCoupling`, which forgets this property). -/
theorem xfer_exists_lfppCoupling_sb (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    ∃ S : S11LFPPCoupling p ε I2 I8, StandardBorelSpace S.Ω := by
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112_block I2
  let law : ProbabilityMeasure (S11FieldModel p.d) :=
    ⟨fieldLaw p, fieldLaw_probability p⟩
  obtain ⟨φ, hφ, Ω, mΩ, hsb, P, hP, Zk, Z, hZk, hZ, hfield, hgraph, hconv⟩ :=
    xfer_extraction_from_field_sb law (lfppArray p ε I2 I8 θ M)
      (measurable_lfppArray p ε I2 I8 θ M) (lfppArray_field p ε I2 I8 θ M)
  exact ⟨⟨θ, M, L, hL, hblock, φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hfield, hgraph, hconv⟩, hsb⟩

/-! ## The projection: uniqueness of the joint `(h, epi D)` limit law -/

/-- The A.4 code of the prelimit metric is the normalized LFPP distance, pointwise. -/
theorem xfer_epiVal_apply (ε : Scale) (h : Distribution p.d) (z : Space p.d × Space p.d) :
    epiVal p ε h z = normalizedLFPP p ε h z :=
  ofReal_prelimitMetric p ε h z

/-- The raw epigraph clauses (1.1)–(1.2) of a coupled limit are A.4 convergence of the codes. -/
theorem xfer_tendsto_epi_of_epiConverges {F : ℕ → Distribution p.d} {M : MetricValue p}
    (h : Assembly.EpiConverges (fun n => normalizedLFPP p (ε n) (F n)) M) :
    Tendsto (fun n => epiVal p (ε n) (F n)) atTop (𝓝 (epi M)) := by
  apply Appendix.EpigraphFun.tendsto_of_epiConverges
  have hfun : ∀ n, ((epiVal p (ε n) (F n) : Appendix.EpigraphFun (Space p.d × Space p.d)) :
      Space p.d × Space p.d → ℝ≥0∞) = normalizedLFPP p (ε n) (F n) :=
    fun n => funext (xfer_epiVal_apply (ε n) (F n))
  refine ⟨fun z q hz => ?_, fun q => ?_⟩
  · have := h.1 z q hz
    simp only [hfun]
    exact this
  · obtain ⟨z, hz, hlim⟩ := h.2 q
    refine ⟨z, hz, ?_⟩
    simp only [hfun]
    exact hlim

/-- **Projection (assembly note 7).** For every raw coupled LFPP limit `C` along `ε` and every
enhanced coupling `S` of SV-11.2 along the same `ε`, the joint law of the limiting field and the
A.4 code of the limiting metric are the same. No input is used. -/
theorem xfer_projection_law {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCoupling p ε I2 I8) {C : Coupling p} (hC : IsCoupledLimit p ε C) :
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
theorem xfer_transfer_measurable {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCoupling p ε I2 I8) {C : Coupling p} (hC : IsCoupledLimit p ε C)
    {G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d))}
    (hG : MeasurableSet G) (hS : ∀ᵐ ω ∂S.P, (S.hlim ω, S.epiLim ω) ∈ G) :
    ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
  have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) := hC.2.2.2.1.prodMk hC.2.2.2.2.2.1
  have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) := S.measurable_hlim.prodMk S.measurable_epiLim
  have h1 : ∀ᵐ x ∂S.P.map (fun ω => (S.hlim ω, S.epiLim ω)), x ∈ G :=
    (ae_map_iff hmS.aemeasurable hG).mpr hS
  rw [xfer_projection_law S hC] at h1
  exact (ae_map_iff hm.aemeasurable hG).mp h1

/-- **Transfer to a canonical rule, arbitrary properties.** Let `D` be a Borel rule agreeing a.s.
with a raw coupled limit `C` along `ε`, and `S` an enhanced coupling along the same `ε` on a
standard Borel space. If every metric value with the code of `S.epiLim ω` has a property `Q` at
the field `S.hlim ω`, almost surely, then `Q h (D h)` holds for `normLGFLaw`-a.e. `h`. -/
theorem xfer_canonical_ae {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCoupling p ε I2 I8) [StandardBorelSpace S.Ω]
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
    rw [← xfer_projection_law S hC] at h1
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

/-! ## Every realization property passes to every canonical rule -/

theorem xfer_dim_pos (p : Parameters) : 0 < p.d := by have := p.dimension; omega

/-- **Realization properties of canonical rules.** Under `Q > 0` and the five §§8, 10–11 inputs
of `s11_lfpp_construction` (Theorem 11.1(1)–(3); Proposition 11.2 and Proposition 8.2 along
every cutoff sequence tending to zero), every property `Q h M` that holds for every metric
value `M` equal to the limit of a §§12.1–12.4 realization (`S11.S11Realization`) holds for
`(h, D h)`, `normLGFLaw`-a.e., for every canonical rule `D`. -/
theorem xfer_canonical_of_realization (hQ : 0 < Assembly.Q p)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε))
    {D : Rule p} (hD : Canonical p D) {Q : Distribution p.d → MetricValue p → Prop}
    (hQ' : ∀ (h : Distribution p.d) (ρ : S11Realization p.d) (M : MetricValue p),
      (∀ z, M z = ρ.metric (xfer_dim_pos p) z) → Q h M) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, Q h (D h) := by
  obtain ⟨hDB, ε, C, hC, hDC⟩ := hD
  obtain ⟨I2⟩ := hI2 ε hC.1
  obtain ⟨I8⟩ := hI8 ε hC.1
  obtain ⟨S, hsb⟩ := xfer_exists_lfppCoupling_sb I2 I8
  obtain ⟨k₀, hgood⟩ := S.ae_good hQ hC.1 I1 I2c I3
  refine xfer_canonical_ae S hDB hC hDC ?_
  filter_upwards [hgood] with ω hω M hM
  refine hQ' (S.hlim ω) (S.realizationAt k₀ ω hω) M fun z => ?_
  rw [hM z, S.realizationAt_metric k₀ ω hω (xfer_dim_pos p) z]

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.xfer_lemmaA6_pi_sb
#print axioms PositiveQMetric.Interfaces.xfer_extraction_from_field_sb
#print axioms PositiveQMetric.Interfaces.xfer_exists_lfppCoupling_sb
#print axioms PositiveQMetric.Interfaces.xfer_projection_law
#print axioms PositiveQMetric.Interfaces.xfer_transfer_measurable
#print axioms PositiveQMetric.Interfaces.xfer_canonical_ae
#print axioms PositiveQMetric.Interfaces.xfer_canonical_of_realization
