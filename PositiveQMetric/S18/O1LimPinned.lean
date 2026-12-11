import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.Appendix.A78
import PositiveQMetric.Appendix.A34
import PositiveQMetric.S15.Closure
import PositiveQMetric.S12.EnvelopePair

/-!
# O1-Lim, part 1: a canonical rule is the in-probability limit, on the pinned field, of its own LFPP
# in code × rational evaluations (QAUDIT-9 §N, N4.3 step (i); ruling Q72)

Proposition 13.11's proof (paper 3335–3341) uses, for each member of a sequence of canonical rules, "its defining
LFPP subsequence", with convergence in the enhanced topology: the A.4 epigraph code **and** the rational-pair
evaluations. §N lists as *not verified* "that the landed A.7 route gives rational evaluations on the pinned field".
This file proves it.

* `O1LimVal d`: the value space, `EpigraphFun (Space d × Space d) × RationalPairArray d` (compact × countable
  product of `ℝ≥0∞`; Polish, Borel). `o1limMetric` is a compatible metric (`metrizableSpaceMetric`), used only to
  speak of convergence in probability; every conclusion exported later is topological.
* `o1limCode M`: the code of a metric value (`epi M` and `M` at all rational pairs); `o1limLFPP p ε h`: the same for
  the normalized LFPP at cutoff `ε`.
* `o1lim_pinned` (**N4.3(i)**): for a Borel rule `E` agreeing with a coupled LFPP limit `C` along `ε`, under the
  §§8, 10–11 inputs of `s11_lfpp_constructionA` (Theorem 11.1(1)–(3), Propositions 11.2 and 8.2 along every cutoff
  sequence), some subsequence `ψ` has `o1limLFPP p (ε (ψ n)) h → o1limCode (E h)` in probability under the field law.

Route: SV-11.2's enhanced coupling `S` along `ε` (`xfer_exists_lfppCoupling_sbA`); on its good event the
§§12.1–12.4 realization gives the epigraph convergence and Proposition 12.3's rational-pair convergence
(`S11Realization.prop_12_3`) to the retained epigraph coordinate, which is `epi (E hlim)` almost surely (the
projection `xfer_projection_lawA`). Almost-sure convergence on `S.P` is convergence in distribution
(`tendstoInDistribution_of_ae_tendsto`); the laws are those of `(h, o1limLFPP h)` under the field law (the coupled
field copies have the field law); Lemma A.7 (`lemmaA7_graph_limit`) turns joint convergence in law to the graph of the
Borel map `o1limCode ∘ E` into convergence in probability on the pinned field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- The Borel σ-field on A.4's epigraph carrier, as in `Assembly.Vocab` and `S11` (`borel _`). -/
local instance o1limEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance o1limEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-! ## The value space -/

/-- The value space of N4.3: the A.4 code and the array of values at all rational pairs. -/
abbrev O1LimVal (d : ℕ) := Appendix.EpigraphFun (Space d × Space d) × S12.RationalPairArray d

instance o1limVal_polish (d : ℕ) : PolishSpace (O1LimVal d) := inferInstance

instance o1limVal_borel (d : ℕ) : BorelSpace (O1LimVal d) := inferInstance

instance o1limVal_metrizable (d : ℕ) : MetrizableSpace (O1LimVal d) := inferInstance

/-- A metric compatible with the product topology (only used for convergence in probability). -/
abbrev o1limMetric (d : ℕ) : MetricSpace (O1LimVal d) := metrizableSpaceMetric (O1LimVal d)

/-- The code of a metric value: its A.4 epigraph code and its values at all rational pairs. -/
def o1limCode {p : Parameters} (M : MetricValue p) : O1LimVal p.d :=
  (epi M, fun q => M (HigherDimLFPP.ratPt q.1, HigherDimLFPP.ratPt q.2))

/-- The code of the normalized LFPP metric at cutoff `ε`. -/
def o1limLFPP (p : Parameters) (ε : Scale) (h : Distribution p.d) : O1LimVal p.d :=
  (epiVal p ε h, fun q => normalizedLFPP p ε h (HigherDimLFPP.ratPt q.1, HigherDimLFPP.ratPt q.2))

/-- Evaluation of an epigraph code at a fixed pair is Borel (Lemma A.4). -/
theorem o1lim_measurable_eval {d : ℕ} (z : Space d × Space d) :
    Measurable (fun f : Appendix.EpigraphFun (Space d × Space d) => f z) :=
  (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space d × Space d)).measurable.comp
    (measurable_id.prodMk measurable_const)

/-- The code of a Borel rule is a Borel function of the field. -/
theorem o1lim_measurable_code {p : Parameters} {E : Rule p} (hE : BorelRule E) :
    Measurable (fun h => o1limCode (E h)) := by
  refine Measurable.prodMk hE (measurable_pi_iff.mpr fun q => ?_)
  exact (o1lim_measurable_eval _).comp hE

/-- The LFPP code is a Borel function of the field. -/
theorem o1lim_measurable_lfpp (p : Parameters) (ε : Scale) :
    Measurable (o1limLFPP p ε) := by
  refine Measurable.prodMk (measurable_epiVal p ε) (measurable_pi_iff.mpr fun q => ?_)
  have h := (o1lim_measurable_eval (HigherDimLFPP.ratPt q.1, HigherDimLFPP.ratPt q.2)).comp
    (measurable_epiVal p ε)
  convert h using 1
  funext g
  exact (xfer_epiVal_apply ε g _).symm

/-- Convergence of codes is epigraph convergence together with convergence at every rational pair. -/
theorem o1lim_tendsto_code_iff {p : Parameters} {M : ℕ → MetricValue p} {M' : MetricValue p} :
    Tendsto (fun k => o1limCode (M k)) atTop (𝓝 (o1limCode M')) ↔
      Tendsto (fun k => epi (M k)) atTop (𝓝 (epi M')) ∧
        ∀ q q' : Fin p.d → ℚ, Tendsto (fun k => M k (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))
          atTop (𝓝 (M' (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))) := by
  unfold o1limCode
  rw [nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  exact and_congr Iff.rfl ⟨fun h q q' => h (q, q'), fun h qq => h qq.1 qq.2⟩

/-! ## N4.3 (i): the pinned convergence of a canonical rule's own LFPP -/

section Pinned

variable {p : Parameters}

/-- On the good event of SV-11.2's coupling, the LFPP codes of the coupled copies converge to the code of the
retained epigraph coordinate (epigraph: the retained coordinate; rational pairs: Proposition 12.3). -/
theorem o1lim_good_tendsto {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
    (S : S11LFPPCouplingA p ε I2 I8) (k₀ : ℕ) (ω : S.Ω) (hω : S.Good k₀ ω) :
    Tendsto (fun k => o1limLFPP p (ε (S.φ k)) (S.hk k ω)) atTop
      (𝓝 (S.epiLim ω, fun q => S.epiLim ω (HigherDimLFPP.ratPt q.1, HigherDimLFPP.ratPt q.2))) := by
  have hd : 0 < p.d := xfer_dim_pos p
  set ρ := S.realizationAt k₀ ω hω
  unfold o1limLFPP
  rw [nhds_prod_eq]
  refine Tendsto.prodMk ?_ ?_
  · have ht : Tendsto (fun k => S.epik k ω) atTop (𝓝 (S.epiLim ω)) :=
      hω.2.1 (.inr (.inr (.inr ())))
    refine ht.congr fun k => ?_
    exact S.epik_eq_of_graph hω.1 k
  · rw [tendsto_pi_nhds]
    intro q
    have hr := ((ρ.prop_12_3 hd).2.2.2.2 q.1 q.2).1
    rw [S.realizationAt_metric k₀ ω hω hd] at hr
    refine hr.congr fun k => ?_
    change contExtMetric (prelimitMetric p (ε (S.φ k)) (S.hk k ω)) _ = _
    rw [contExtMetric_apply, ofReal_prelimitMetric]

/-- **N4.3 (i).** A Borel rule agreeing with a coupled LFPP limit along `ε` is, along a subsequence of `ε`, the
in-probability limit on the pinned field of its LFPP codes (epigraph code and all rational pairs). -/
theorem o1lim_pinned (hQ : 0 < Q p)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε))
    {E : Rule p} (hEB : BorelRule E) {ε : ℕ → Scale} {C : Coupling p} (hC : IsCoupledLimit p ε C)
    (hEC : ∀ᵐ ω ∂C.P, E (C.field ω) = C.metric ω) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      letI := o1limMetric p.d
      TendstoInMeasure (HigherDimLQGMetric.normLGFLaw p.d)
        (fun n h => o1limLFPP p (ε (ψ n)) h) atTop (fun h => o1limCode (E h)) := by
  letI := o1limMetric p.d
  obtain ⟨I2⟩ := hI2 ε hC.1
  obtain ⟨I8⟩ := hI8 ε hC.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hgood⟩ := S.ae_good hQ hC.1 I1 I2c I3
  -- the retained epigraph coordinate is the canonical rule at the limiting field
  let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
    {x | x.2 = epi (E x.1)}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hEB.comp measurable_fst)
  have hSG : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (E (S.hlim ω)) := by
    have hCG : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
      filter_upwards [hEC] with ω hω
      change epi (C.metric ω) = epi (E (C.field ω))
      rw [hω]
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk S.measurable_epiLim
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk hC.2.2.2.2.2.1
    have h1 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hC] at h1
    exact (ae_map_iff hmS.aemeasurable hG).mp h1
  -- almost sure convergence of the field copies and their codes on the coupling space
  let V : ℕ → Distribution p.d → O1LimVal p.d := fun n h => o1limLFPP p (ε (S.φ n)) h
  let F : Distribution p.d → O1LimVal p.d := fun h => o1limCode (E h)
  have hF : Measurable F := o1lim_measurable_code hEB
  have hV : ∀ n, Measurable (V n) := fun n => o1lim_measurable_lfpp p _
  let W : Distribution p.d → S11FieldModel p.d := fun h => h
  have hWm : Measurable W := measurable_id
  have hae : ∀ᵐ ω ∂S.P, Tendsto (fun n => (W (S.hk n ω), V n (S.hk n ω))) atTop
      (𝓝 (W (S.hlim ω), F (S.hlim ω))) := by
    filter_upwards [hgood, hSG] with ω hω hS
    rw [nhds_prod_eq]
    refine Tendsto.prodMk ?_ ?_
    · exact hω.2.1 (.inl ())
    · have h := o1lim_good_tendsto S k₀ ω hω
      rw [hS] at h
      exact h
  have hmk : ∀ n, Measurable fun ω => (W (S.hk n ω), V n (S.hk n ω)) := fun n =>
    (hWm.comp (S.measurable_hk n)).prodMk ((hV n).comp (S.measurable_hk n))
  have hml : Measurable fun ω => (W (S.hlim ω), F (S.hlim ω)) :=
    (hWm.comp S.measurable_hlim).prodMk (hF.comp S.measurable_hlim)
  have hTS := tendstoInDistribution_of_ae_tendsto (μ' := S.P)
    (fun n => (hmk n).aemeasurable) hml.aemeasurable hae
  -- the same laws on the pinned field
  have hgraph : ∀ n, Measurable fun h : Distribution p.d => (W h, V n h) := fun n =>
    hWm.prodMk (hV n)
  have hgraphF : Measurable fun h : Distribution p.d => (W h, F h) := hWm.prodMk hF
  have hlawk : ∀ n, (fieldLaw p).map (fun h => (W h, V n h)) =
      S.P.map (fun ω => (W (S.hk n ω), V n (S.hk n ω))) := by
    intro n
    rw [← S.hk_law n, Measure.map_map (hgraph n) (S.measurable_hk n)]
    rfl
  have hlaw : (fieldLaw p).map (fun h => (W h, F h)) =
      S.P.map (fun ω => (W (S.hlim ω), F (S.hlim ω))) := by
    rw [← S.hlim_law, Measure.map_map hgraphF S.measurable_hlim]
    rfl
  have hTP : TendstoInDistribution (fun n (h : Distribution p.d) => (W h, V n h)) atTop
      (fun h => (W h, F (W h))) (fun _ => fieldLaw p) (fieldLaw p) := by
    refine ⟨fun n => (hgraph n).aemeasurable, hgraphF.aemeasurable, ?_⟩
    have ht := hTS.tendsto
    have e1 : (fun n => (⟨(fieldLaw p).map (fun h => (W h, V n h)), inferInstance⟩ :
        ProbabilityMeasure (S11FieldModel p.d × O1LimVal p.d))) =
        fun n => ⟨S.P.map (fun ω => (W (S.hk n ω), V n (S.hk n ω))), inferInstance⟩ := by
      funext n
      exact Subtype.ext (hlawk n)
    have e2 : (⟨(fieldLaw p).map (fun h => (W h, F (W h))), inferInstance⟩ :
        ProbabilityMeasure (S11FieldModel p.d × O1LimVal p.d)) =
        ⟨S.P.map (fun ω => (W (S.hlim ω), F (S.hlim ω))), inferInstance⟩ :=
      Subtype.ext hlaw
    rw [e1, e2]
    exact ht
  have hA7 := Appendix.lemmaA7_graph_limit (fieldLaw p) W V hF hTP
  exact ⟨S.φ, S.mono, hA7⟩

end Pinned

end PositiveQMetric

#print axioms PositiveQMetric.o1lim_measurable_code
#print axioms PositiveQMetric.o1lim_measurable_lfpp
#print axioms PositiveQMetric.o1lim_tendsto_code_iff
#print axioms PositiveQMetric.o1lim_good_tendsto
#print axioms PositiveQMetric.o1lim_pinned
