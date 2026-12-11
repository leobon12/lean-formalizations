import PositiveQMetric.Interfaces.I09Inputs
import PositiveQMetric.Appendix.A34
import PositiveQMetric.S12.GraphLimits
import PositiveQMetric.S15.FiberVariance
import PositiveQMetric.S15.Selection
import PositiveQMetric.S15.Bridges
import LQGMetric.Prob.PolishContinuousMap

/-!
# I09: field determination (Proposition 13.10)

From the enhanced limit of `I09EnhancedLimitInput`:

* SV-15.1–SV-15.5 (`S15.noise_fibers_rational_constant`, with SV-15.2's
  measurable geodesics `S15.exists_measurable_geodesic`, existence from SV-13.10
  through `S15.geodesicExistenceInput_of_length`, and SV-15.3's cell products
  `S15.translated_cells_conditional_product`): on almost every white-noise
  fiber, the rational array of the limit metric is almost surely constant;
* `S15.compProd_map_eq_graph`: the joint law of the noise and that array is a
  noise graph (`NoiseGraphInput`, the premise of SV-12.18 under ruling Q6);
* SV-12.18 (`exists_field_borel_version_of_noise_graph_limit`): a Borel
  function `G` of the field with array `= G(h)` almost surely;
* transfer through the common joint `(h, D)` law to the given coupling, and the
  Borel rational-envelope decoder of SV-12.20 (`S12.borelMetricOfArray`)
  recovering the entire metric, including infinite distances.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

local instance i09EpiMeasurableSpace' {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance i09EpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-- Every prelimit array coordinate is a Borel function of the actual field. -/
theorem measurable_i09LFPPArray (p : Parameters) (ε : Scale) :
    Measurable (i09LFPPArray p ε) := by
  apply measurable_pi_iff.mpr
  intro q
  exact measurable_const.mul
    (measurable_lfppDistanceIn p.ξ.1 p.ρ ε isOpen_univ
      (HigherDimLFPP.ratPt q.1) (HigherDimLFPP.ratPt q.2))

/-- Joint evaluation of a Borel family of lsc metrics is Borel (Lemma A.4's
joint lower semicontinuity of evaluation). -/
theorem measurable_eval_of_measurable_epi {p : Parameters} {Z : Type*} [MeasurableSpace Z]
    (D : Z → MetricValue p) (hD : Measurable fun z => epi (D z)) :
    Measurable (fun zxy : Z × (Space p.d × Space p.d) => (D zxy.1).toExtMetric zxy.2) :=
  (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space p.d × Space p.d)).measurable.comp
    ((hD.comp measurable_fst).prodMk measurable_snd)

/-- The rational array read from an epigraph code. -/
def i09ArrayOfCode {p : Parameters} (f : I09Code p) : S12.RationalPairArray p.d :=
  fun ab => f (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)

theorem measurable_i09ArrayOfCode (p : Parameters) :
    Measurable (i09ArrayOfCode (p := p)) := by
  apply measurable_pi_iff.mpr
  intro ab
  exact (Appendix.EpigraphFun.lowerSemicontinuous_eval
    (X := Space p.d × Space p.d)).measurable.comp (measurable_id.prodMk measurable_const)

/-- Rational-envelope recovery makes the total Borel decoder equal to the
given metric on every endpoint pair, including pairs at infinite distance. -/
private theorem metricOfArray_eq {p : Parameters} (A : S12.RationalPairArray p.d)
    (D : MetricValue p)
    (hA : S12.rationalEnvelope A = (D : Space p.d × Space p.d → ℝ≥0∞)) :
    S12.borelMetricOfArray A = D := by
  have hvalid : SupercriticalLQGUniqueness.IsExtMetric (S12.rationalEnvelope A) :=
    hA.symm ▸ D.2.1
  exact Subtype.ext ((S12.borelMetricOfArray_eq_of_tests A
    ((S12.rationalEnvelope_isExtMetric_iff A).mp hvalid)).trans hA)

private theorem continuous_val_of_balls {d : ℕ} (D : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric) : Continuous D.toExtMetric.val := by
  apply D.continuous_val_of_bounded_balls
  intro x
  convert hDb x 1 (by norm_num) using 1
  ext y
  change D.toExtMetric (y, x) ≤ 1 ↔ D.toExtMetric (x, y) ≤ 1
  rw [D.toExtMetric.comm y x]

namespace I09EnhancedLimit

variable {p : Parameters} {ε : ℕ → Scale} {C : Coupling p}

/-- The joint law of the noise and the limiting rational array. -/
def arrayLaw (E : I09EnhancedLimit p ε C) :
    Measure ((ℕ → ℝ) × S12.RationalPairArray p.d) :=
  (LQGDimension.ExistAsm.stdP ⊗ₘ E.κ).map fun x => (x.1, i09RationalArray (E.metric x.2))

theorem measurable_pair (E : I09EnhancedLimit p ε C) (a b : Fin p.d → ℚ) :
    Measurable fun m => (E.metric m).toExtMetric
      (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) :=
  (measurable_eval_of_measurable_epi E.metric E.measurable_metric).comp
    (measurable_id.prodMk measurable_const)

theorem measurable_rationalArray (E : I09EnhancedLimit p ε C) :
    Measurable fun m => i09RationalArray (E.metric m) :=
  measurable_pi_iff.mpr fun ab => E.measurable_pair ab.1 ab.2

/-- SV-15.1–SV-15.5 on the enhanced limit, then `S15.compProd_map_eq_graph`:
the joint law of the white noise and the limiting rational array is the graph of
a Borel function of the noise (`NoiseGraphInput`, ruling Q6). -/
theorem noiseGraph (E : I09EnhancedLimit p ε C) :
    ∃ F : (ℕ → ℝ) → S12.RationalPairArray p.d,
      NoiseGraphInput E.arrayLaw LQGDimension.ExistAsm.stdP F := by
  classical
  have := E.markov
  set μ : Measure (ℕ → ℝ) := LQGDimension.ExistAsm.stdP with hμ
  set lawCode : Measure (I09Code p) := (μ ⊗ₘ E.κ).map Prod.snd with hlawCode
  have hD := measurable_eval_of_measurable_epi E.metric E.measurable_metric
  have hpair := E.measurable_pair
  -- the §12 sample properties on almost every fiber
  have hfib := Measure.ae_ae_of_ae_compProd
    (ae_of_ae_map measurable_snd.aemeasurable E.geometry)
  -- enumeration of the cells and the meshes
  have : Nonempty (Fin p.d) := ⟨⟨0, by have := p.dimension; omega⟩⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (Fin p.d → ℤ)) := nonempty_equiv_of_countable
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc, hcopy⟩ := E.replica
  have hcellMeas : ∀ (δ' : ℝ) (θ : Fin p.d → ℝ) i,
      Measurable fun m => S15.cellArray (E.metric m).toExtMetric δ' θ i := fun δ' θ i =>
    (measurable_pi_apply i).comp
      ((S15.measurable_cellArray _ δ' E.intrinsicMeasurable).comp
        (measurable_id.prodMk measurable_const))
  have hcont : ∀ᵐ w ∂μ, ∀ᵐ m ∂E.κ w, Continuous (E.metric m).toExtMetric.val := by
    filter_upwards [hfib] with w hw
    filter_upwards [hw] with m hm
    exact continuous_val_of_balls _ hm.2.1
  have hprod : ∀ n (θ : Fin p.d → ℝ), ∀ᵐ w ∂μ,
      iIndepFun (fun i m => S15.cellArray (E.metric m).toExtMetric (δ n) θ i) (E.κ w) :=
    fun n θ => S15.translated_cells_conditional_product μ E.κ E.metric E.product hcont
      (hδ n) θ
  have hgeom : ∀ᵐ w ∂μ, ∀ᵐ m ∂E.κ w, MetricBallsBoundedInput (E.metric m).toExtMetric ∧
      BoundedPathGermAccessInput (E.metric m).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (E.metric m).toExtMetric := by
    filter_upwards [hfib] with w hw
    filter_upwards [hw] with m hm
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  have hrec : ∀ᵐ w ∂μ, ∀ᵐ m ∂E.κ w, ∀ x, (E.metric m).toExtMetric x = S12.rationalEnvelope
      (fun pq => (E.metric m).toExtMetric
        (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) x := by
    filter_upwards [hfib] with w hw
    filter_upwards [hw] with m hm
    exact hm.2.2.2.2.1
  have hposfin : ∀ᵐ w ∂μ, ∀ a b : Fin p.d → ℚ, a ≠ b → ∀ᵐ m ∂E.κ w,
      0 < (E.metric m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
        (E.metric m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞ := by
    filter_upwards [hfib] with w hw a b hab
    filter_upwards [hw] with m hm
    exact hm.2.2.2.2.2 a b hab
  -- SV-15.2: measurable constant-speed geodesics between rational points
  let : MeasurableSpace C(unitInterval, Space p.d) := borel _
  have : BorelSpace C(unitInterval, Space p.d) := ⟨rfl⟩
  have : PolishSpace C(unitInterval, Space p.d) :=
    LQGMetric.polishSpace_continuousMap unitInterval (Space p.d)
  have : Nonempty C(unitInterval, Space p.d) := ⟨ContinuousMap.const _ 0⟩
  let len : (Fin p.d → ℚ) → (Fin p.d → ℚ) → I09Code p → ℝ≥0 := fun a b m =>
    ((E.metric m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toNNReal
  have hlenm : ∀ a b, Measurable (len a b) := fun a b => (hpair a b).ennreal_toNNReal
  have hsel0 : ∀ a b : Fin p.d → ℚ, ∃ P : I09Code p → C(unitInterval, Space p.d),
      Measurable P ∧ (a ≠ b → ∀ᵐ m ∂lawCode, S15.IsConstantSpeedGeodesic
        (E.metric m).toExtMetric (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) (P m)
        (len a b m)) := by
    intro a b
    by_cases hab : a = b
    · exact ⟨fun _ => ContinuousMap.const _ 0, measurable_const, fun h => absurd hab h⟩
    · have hex := S15.geodesicExistenceInput_of_length lawCode E.metric
        (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) (len a b) (by
          filter_upwards [E.geometry] with m hm
          obtain ⟨hpos, hfin⟩ := hm.2.2.2.2.2 a b hab
          refine ⟨hm.1, hm.2.1, ENNReal.toNNReal_pos hpos.ne' hfin.ne, ?_⟩
          exact (ENNReal.coe_toNNReal hfin.ne).symm)
      obtain ⟨P, hP, hgeo⟩ := S15.exists_measurable_geodesic lawCode E.metric
        (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b) (len a b) hD (hlenm a b) hex
      exact ⟨P, hP, fun _ => hgeo⟩
  choose sel hselP hselG using hsel0
  have hselm : ∀ a b, Measurable fun zt : I09Code p × unitInterval => sel a b zt.1 zt.2 :=
    fun a b => continuous_eval.measurable.comp ((hselP a b).prodMap measurable_id)
  have hsel : ∀ a b : Fin p.d → ℚ, a ≠ b → ∀ᵐ w ∂μ, ∀ᵐ m ∂E.κ w,
      S15.IsConstantSpeedGeodesic (E.metric m).toExtMetric (HigherDimLFPP.ratPt a)
        (HigherDimLFPP.ratPt b) (sel a b m) (len a b m) := fun a b hab =>
    Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_snd.aemeasurable (hselG a b hab))
  have : Nonempty (I09Code p) := ⟨⟨fun _ => 0, lowerSemicontinuous_const⟩⟩
  -- SV-15.5: almost sure constancy of the rational array on almost every fiber
  have hconst := S15.noise_fibers_rational_constant μ E.κ E.metric e δ hδ hδlim c hc
    hcellMeas hpair hprod hgeom hrec hposfin hcopy sel len hselm hlenm hsel
  -- the noise graph
  let F : (ℕ → ℝ) → S12.RationalPairArray p.d := fun w ab => ENNReal.ofReal
    (∫ m', ((E.metric m').toExtMetric
      (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)).toReal ∂E.κ w)
  have hF : Measurable F := measurable_pi_iff.mpr fun ab => ENNReal.measurable_ofReal.comp
    ((hpair ab.1 ab.2).ennreal_toReal.stronglyMeasurable.integral_kernel (κ := E.κ)).measurable
  have hconst' : ∀ᵐ w ∂μ, ∀ᵐ m ∂E.κ w, i09RationalArray (E.metric m) = F w := by
    filter_upwards [hconst, hfib] with w hw hgw
    filter_upwards [hw, hgw] with m hm hgm
    funext ab
    have hfin : (E.metric m).toExtMetric
        (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2) ≠ ∞ := by
      by_cases hab : ab.1 = ab.2
      · rw [hab, (E.metric m).toExtMetric.self]
        exact ENNReal.zero_ne_top
      · exact (hgm.2.2.2.2.2 ab.1 ab.2 hab).2.ne
    change (E.metric m).toExtMetric (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2) =
      ENNReal.ofReal _
    rw [← hm ab.1 ab.2, ENNReal.ofReal_toReal hfin]
  exact ⟨F, hF, S15.compProd_map_eq_graph μ E.κ _ E.measurable_rationalArray F hF hconst'⟩

end I09EnhancedLimit

/-- I09, Proposition 13.10, conditional only on the enhanced limit of SV-11.2
with the §12/§13 facts it carries (`I09EnhancedLimitInput`). SV-15.1–SV-15.6 are
proved here from the §15 and §12 theorems. -/
theorem i09_holds (p : Parameters) (hEnh : I09EnhancedLimitInput p) :
    FieldDeterminationStatement p := by
  intro ε C hC
  obtain ⟨E⟩ := hEnh ε C hC
  obtain ⟨F, hgraph⟩ := E.noiseGraph
  have := E.markov
  set μ : Measure (ℕ → ℝ) := LQGDimension.ExistAsm.stdP with hμ
  let : MetricSpace (S12.RationalPairArray p.d) :=
    TopologicalSpace.metrizableSpaceMetric (S12.RationalPairArray p.d)
  have hmapArr : Measurable fun x : (ℕ → ℝ) × I09Code p =>
      (x.1, i09RationalArray (E.metric x.2)) :=
    measurable_fst.prodMk (E.measurable_rationalArray.comp measurable_snd)
  have : IsProbabilityMeasure E.arrayLaw := by
    unfold I09EnhancedLimit.arrayLaw; infer_instance
  -- SV-12.18: a Borel function of the field
  obtain ⟨_, G, hG, hFG, _⟩ := exists_field_borel_version_of_noise_graph_limit
    μ E.arrayLaw id measurable_id E.field E.measurable_field
    (fun n => i09LFPPArray p (ε (E.φ n)))
    (fun n => measurable_i09LFPPArray p (ε (E.φ n)))
    F (by simpa only [Measure.map_id] using hgraph) E.tendsto
  have htest : MeasurableSet {z : Distribution p.d × S12.RationalPairArray p.d |
      z.2 = G z.1} :=
    measurableSet_eq_fun measurable_snd (hG.comp measurable_fst)
  have hνgraph : ∀ᵐ z ∂E.arrayLaw, z.2 = G (E.field z.1) := by
    rw [hgraph.2]
    exact (ae_map_iff (measurable_id.prodMk hgraph.1).aemeasurable
      (htest.preimage ((E.measurable_field.comp measurable_fst).prodMk measurable_snd))).mpr
      hFG
  have hκgraph : ∀ᵐ x ∂(μ ⊗ₘ E.κ), i09RationalArray (E.metric x.2) = G (E.field x.1) :=
    ae_of_ae_map hmapArr.aemeasurable hνgraph
  -- reconstruction of the enhanced limit metric from its rational array
  have hrecκ : ∀ᵐ x ∂(μ ⊗ₘ E.κ),
      S12.rationalEnvelopeAsEpigraph (i09RationalArray (E.metric x.2)) = epi (E.metric x.2) := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable E.geometry] with x hx
    exact Subtype.ext (funext fun z => (hx.2.2.2.2.1 z).symm)
  -- the Borel test set on (field, epigraph metric) and its transfer to `C`
  let S : Set (Distribution p.d × I09Code p) :=
    {z | i09ArrayOfCode z.2 = G z.1 ∧
      S12.rationalEnvelopeAsEpigraph (i09ArrayOfCode z.2) = z.2}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun ((measurable_i09ArrayOfCode p).comp measurable_snd)
      (hG.comp measurable_fst)).inter
    (measurableSet_eq_fun (S12.measurable_rationalEnvelope.comp
      ((measurable_i09ArrayOfCode p).comp measurable_snd)) measurable_snd)
  have hmapE : Measurable fun x : (ℕ → ℝ) × I09Code p =>
      (E.field x.1, epi (E.metric x.2)) :=
    (E.measurable_field.comp measurable_fst).prodMk (E.measurable_metric.comp measurable_snd)
  have hSκ : ∀ᵐ z ∂(μ ⊗ₘ E.κ).map (fun x => (E.field x.1, epi (E.metric x.2))), z ∈ S := by
    refine (ae_map_iff hmapE.aemeasurable hS).mpr ?_
    filter_upwards [hκgraph, hrecκ] with x h1 h2
    exact ⟨h1, h2⟩
  rw [E.projection] at hSκ
  have hfield : Measurable C.field := hC.2.2.2.1
  have hmetric : Measurable fun ω => epi (C.metric ω) := hC.2.2.2.2.2.1
  have hSC : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ S :=
    ae_of_ae_map (hfield.prodMk hmetric).aemeasurable hSκ
  refine ⟨fun g => S12.borelMetricOfArray (G g), ?_, ?_⟩
  · exact S12.measurable_borelMetricOfArray.comp hG
  · filter_upwards [hSC] with ω hω
    obtain ⟨h1, h2⟩ := hω
    change S12.borelMetricOfArray (G (C.field ω)) = C.metric ω
    rw [← h1]
    exact metricOfArray_eq _ (C.metric ω) (congrArg Subtype.val h2)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.measurable_i09LFPPArray
#print axioms PositiveQMetric.Interfaces.I09EnhancedLimit.noiseGraph
#print axioms PositiveQMetric.Interfaces.i09_holds
