import PositiveQMetric.S12.BridgedLFPP
import PositiveQMetric.S12.BridgedRealization
import PositiveQMetric.S12.BoundaryLinks
import PositiveQMetric.S12.FineConditionalIndependence
import PositiveQMetric.S12.IntrinsicConnections
import PositiveQMetric.S11.CubeCoordinates
import PositiveQMetric.Appendix.A12

/-!
# Corollary 12.12, Proposition 12.11 and Proposition 12.17 for the actual LFPP limit

On the SV-11.2 coupling `C` of the actual normalized LFPP (PR-SV-11 rounds 2–3:
`s11_lfpp_construction`, `S11/CubeCoordinates.lean`):

* `lfppBorelMetric C ω`: the Borel version of the limiting metric, read from the retained
  epigraph coordinate's rational array through the 12.18 decoder `S12.borelMetricOfArray`.
  It is a measurable map into `LSCMetric` (A.4 epigraph topology), and almost surely it **is**
  the §§12.1–12.4 limit metric (`lfppBorelMetric_eq`, through Proposition 12.11 in envelope
  form, `rationalEnvelope_rationalArray_eq`);
* `measurable_internal_bounded`: **Appendix A.2** (`lemmaA2_euclidean_bounded_open_measurable`)
  for actual intrinsic distances of an `LSCMetric` on a bounded open domain (XR-F07);
* `lfpp_ae_nonsingular`, `lfpp_ae_intrinsic_lt_top`, `lfpp_ae_internalSetDist_lt_top`:
  **SV-12.5 (Corollary 12.12) for the actual LFPP limit**, with no input beyond the §§12.1–12.4
  construction's own (§8/§10): the fixed-point moment comes from S11's source form of (12.1),
  `S11InternalPointMomentLFPP`, by Fatou, the cube coordinates from `S11LFPPCoupling.cubeCoordinates`;
* `lfpp_ae_intrinsic_lt_top_of_nonsingular`: **SV-12.2** for the actual LFPP limit, on one
  probability-one event for every connected open `U`;
* `lfpp_intrinsic_iCondIndepFun`: **SV-12.17** for the actual LFPP limit with the measurability
  hypotheses discharged (A.2 on bounded stage buffers; the open-set codes are a.e. their
  decreasing limits). The finite-stage conditional products `hstage` remain: the coupling retains
  the field copies, not the white-noise blocks of SV-12.16.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open S11 Assembly

attribute [local instance] epigraphBorel

section Measurability

variable {d : ℕ}

/-- The A.4 epigraph topology on V-0's metric carrier (as in SV-19.2). -/
@[instance_reducible] def lscMetricTopology (d : ℕ) : TopologicalSpace (LSCMetric (Space d)) :=
  TopologicalSpace.induced S12.Backward.metricAsEpigraph inferInstance

/-- Its Borel σ-field. -/
@[instance_reducible] def lscMetricMeasurable (d : ℕ) : MeasurableSpace (LSCMetric (Space d)) :=
  @borel _ (lscMetricTopology d)

attribute [local instance] lscMetricTopology lscMetricMeasurable

local instance lscMetricBorel (d : ℕ) : BorelSpace (LSCMetric (Space d)) := ⟨rfl⟩

local instance lscMetricSecondCountable (d : ℕ) :
    SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-- The extended metric structure of an `LSCMetric` on the ambient points. -/
@[reducible] def lscEMetric (D : LSCMetric (Space d)) : EMetricSpace (Space d) :=
  (inferInstance : EMetricSpace D.toExtMetric.Space)

theorem internal_eq_testedInternalDistance (D : LSCMetric (Space d)) (U : Set (Space d))
    (x y : U) :
    D.toExtMetric.internal U (x, y) =
      Appendix.testedInternalDistance (lscEMetric D) U (x : Space d) y := by
  unfold ExtMetric.internal Appendix.testedInternalDistance
  have hset : (D.toExtMetric.pt '' U : Set D.toExtMetric.Space) =
      (Appendix.ambientPoint ⁻¹' U : Set (Appendix.TestedMetricSpace (lscEMetric D))) :=
    Set.image_id U
  rw [hset]
  rfl

theorem lowerSemicontinuous_lscMetric_eval :
    LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) => p.1 p.2) := by
  have he : Continuous (S12.Backward.metricAsEpigraph (X := Space d)) := continuous_induced_dom
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (he.prodMap continuous_id)

/-- **Appendix A.2** for actual intrinsic distances of a random `LSCMetric` on a bounded open
domain (XR-F07: compact closure). -/
theorem measurable_internal_bounded {U : Set (Space d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (x y : U) :
    Measurable fun D : LSCMetric (Space d) => D.toExtMetric.internal U (x, y) := by
  have hR : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) =>
      p.1.toExtMetric p.2) := lowerSemicontinuous_lscMetric_eval
  have hm : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) =>
      Appendix.testedDistance (lscEMetric p.1) p.2.1 p.2.2) := hR.comp continuous_id
  have h := Appendix.lemmaA2_euclidean_bounded_open_measurable (S := LSCMetric (Space d))
    (fun D => lscEMetric D) hm hU hb
  have heq : (fun D : LSCMetric (Space d) => D.toExtMetric.internal U (x, y)) =
      (fun p : LSCMetric (Space d) × (Space d × Space d) =>
        Appendix.testedInternalDistance (lscEMetric p.1) U p.2.1 p.2.2) ∘
        (fun D => (D, ((x : Space d), (y : Space d)))) := by
    funext D
    exact internal_eq_testedInternalDistance D U x y
  rw [heq]
  exact h.comp (measurable_id.prodMk measurable_const)

/-- Global evaluations of a random `LSCMetric` are measurable. -/
theorem measurable_lscMetric_eval (z : Space d × Space d) :
    Measurable fun D : LSCMetric (Space d) => D z :=
  lowerSemicontinuous_lscMetric_eval.measurable.comp (measurable_id.prodMk measurable_const)

/-- The intrinsic rational code on a bounded open domain is measurable (A.2). -/
theorem measurable_intrinsicRationalArray_bounded {U : Set (Space d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) :
    Measurable fun D : LSCMetric (Space d) =>
      S12.Backward.intrinsicRationalArray D.toExtMetric U := by
  apply Measurable.of_eval
  intro pq
  by_cases hp : HigherDimLFPP.ratPt pq.1 ∈ U
  · by_cases hq : HigherDimLFPP.ratPt pq.2 ∈ U
    · simp_rw [S12.Backward.intrinsicRationalArray_apply _ U pq hp hq]
      exact measurable_internal_bounded hU hb _ _
    · have : (fun D : LSCMetric (Space d) =>
          S12.Backward.intrinsicRationalArray D.toExtMetric U pq) = fun _ => ⊤ := by
        funext D; simp [S12.Backward.intrinsicRationalArray, hq]
      rw [this]; exact measurable_const
  · have : (fun D : LSCMetric (Space d) =>
        S12.Backward.intrinsicRationalArray D.toExtMetric U pq) = fun _ => ⊤ := by
      funext D; simp [S12.Backward.intrinsicRationalArray, hp]
    rw [this]; exact measurable_const

end Measurability

attribute [local instance] lscMetricTopology lscMetricMeasurable

namespace S11.S11LFPPCoupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
variable (C : S11LFPPCoupling p ε I2 I8)

/-- The retained rational array of the limit epigraph coordinate. -/
def limitArray (ω : C.Ω) : S12.RationalPairArray p.d :=
  fun pq => C.epiLim ω (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)

theorem measurable_limitArray : Measurable C.limitArray :=
  (C.measurable_lfppJointCode).snd

/-- The Borel version of the limiting metric (12.18 decoder of the retained array). -/
def lfppBorelMetric (ω : C.Ω) : LSCMetric (Space p.d) := S12.borelMetricOfArray (C.limitArray ω)

theorem measurable_lfppBorelMetric : Measurable C.lfppBorelMetric := by
  change Measurable[_, @borel _ (TopologicalSpace.induced S12.Backward.metricAsEpigraph
    inferInstance)] C.lfppBorelMetric
  rw [borel_comap, measurable_comap_iff]
  exact S12.measurable_borelMetricOfArray.comp C.measurable_limitArray

/-- On a good outcome the Borel version is the §§12.1–12.4 limit metric. -/
theorem lfppBorelMetric_eq {k₀ : ℕ} {ω : C.Ω} (hω : C.Good k₀ ω) (hd : 0 < p.d) :
    C.lfppBorelMetric ω = (C.realizationAt k₀ ω hω).metric hd := by
  let ρ := C.realizationAt k₀ ω hω
  have harr : C.limitArray ω =
      fun pq => ρ.metric hd (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2) := by
    funext pq
    exact (C.realizationAt_metric k₀ ω hω hd _).symm
  have henv : S12.rationalEnvelope (C.limitArray ω) = (ρ.metric hd : _ → ℝ≥0∞) := by
    rw [harr]
    funext z
    exact rationalEnvelope_rationalArray_eq (ρ.metric hd) (ρ.rational_near hd) z
  have htests : S12.metricTests (S12.rationalEnvelope (C.limitArray ω)) :=
    (S12.rationalEnvelope_isExtMetric_iff _).mp (henv ▸ (ρ.metric hd).2.1)
  exact Subtype.ext ((S12.borelMetricOfArray_eq_of_tests _ htests).trans henv)

end S11.S11LFPPCoupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- **Fixed points are nonsingular (Corollary 12.12)** for the actual LFPP limit, from the
source form of (12.1) by Fatou and the epigraph lower inequality. -/
theorem lfpp_ae_nonsingular (C : S11LFPPCoupling p ε I2 I8) (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11InternalPointMomentLFPP p) (x : Space p.d) :
    ∀ᵐ ω ∂C.P, (C.lfppBorelMetric ω).toExtMetric.Nonsingular x := by
  have hd : 0 < p.d := by have := p.dimension; omega
  have : Nontrivial (Space p.d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c (pointMoment_of_internal I3)
  -- the internal moment in the unit ball around `x`
  obtain ⟨q, β, Cc, δ₀, ε₀, hq, -, hCc, hδ₀, hε₀, hmom⟩ := I3 (ball x 1) (closedBall x (1 / 2))
    isOpen_ball ((convex_ball x 1).isConnected (nonempty_ball.2 one_pos)) (isCompact_closedBall x _)
    (closedBall_subset_ball (by norm_num))
  set r : ℝ := min δ₀ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hδ₀ (by norm_num)
  obtain ⟨v, hv⟩ := exists_norm_eq (Space p.d) hr0.le
  set y : Space p.d := x + v
  have hxy : dist x y = r := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hv]
  have hxH : x ∈ closedBall x (1 / 2) := mem_closedBall_self (by norm_num)
  have hyH : y ∈ closedBall x (1 / 2) := by
    rw [mem_closedBall, dist_comm, hxy]; exact min_le_right _ _
  have hyx : y ≠ x := by
    intro h; rw [h, dist_self] at hxy; exact hr0.ne' hxy.symm
  -- prelimit global distances and their moments, eventually in `n`
  let Xn : ℕ → C.Ω → ℝ≥0∞ := fun n ω => normalizedLFPP p (ε (C.φ n)) (C.hk n ω) (x, y)
  have hXn : ∀ n, AEMeasurable (Xn n) C.P := fun n =>
    ((measurable_normalizedLFPP_field p _ (x, y)).comp (C.measurable_hk n)).aemeasurable
  have hεn : Tendsto (fun n => (ε (C.φ n)).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hε).comp C.mono.tendsto_atTop
  have hfine : ∀ᶠ n in atTop, (ε (C.φ n)).1 < dist x y ∧ (ε (C.φ n)).1 ≤ ε₀ :=
    (hεn.eventually (gt_mem_nhds (by rw [hxy]; exact hr0))).and
      (hεn.eventually (ge_mem_nhds hε₀))
  have hbound : ∀ᶠ n in atTop,
      (∫⁻ ω, Xn n ω ^ q ∂C.P) ≤ ENNReal.ofReal (Cc * dist x y ^ β) := by
    filter_upwards [hfine] with n hn
    have hm := hmom x hxH y hyH (by rw [hxy]; exact hr0)
      (by rw [hxy]; exact min_le_left _ _) (ε (C.φ n)) hn.1 hn.2
    have hmeas : Measurable fun h : Distribution p.d =>
        normalizedLFPP p (ε (C.φ n)) h (x, y) ^ q :=
      (measurable_normalizedLFPP_field p _ (x, y)).pow_const q
    refine (lintegral_comp_of_map (f := fun h : Distribution p.d =>
      normalizedLFPP p (ε (C.φ n)) h (x, y) ^ q) (C.measurable_hk n) (C.hk_law n) hmeas).trans_le ?_
    refine (lintegral_mono fun h => ?_).trans hm
    apply ENNReal.rpow_le_rpow _ hq.le
    unfold normalizedLFPP lfppDistance lfppDistanceIn
    gcongr
    exact weightedDistanceIn_anti _ _ (subset_univ _) _ _
  have hlower : ∀ᵐ ω ∂C.P,
      (C.lfppBorelMetric ω).toExtMetric (x, y) ≤ liminf (fun n => Xn n ω) atTop := by
    filter_upwards [hk₀] with ω hω
    rw [C.lfppBorelMetric_eq hω hd]
    have hl := lscTendsto_lower ((C.realizationAt k₀ ω hω).lscTendsto hd)
      (tendsto_const_nhds (x := (x, y)))
    refine hl.trans_eq (liminf_congr (Eventually.of_forall fun n => ?_))
    change ENNReal.ofReal ((prelimitMetric p (ε (C.φ n)) (C.hk n ω)).1 (x, y)) = _
    rw [ofReal_prelimitMetric]
  have hX : AEMeasurable (fun ω => (C.lfppBorelMetric ω).toExtMetric (x, y)) C.P :=
    ((measurable_lscMetric_eval (x, y)).comp C.measurable_lfppBorelMetric).aemeasurable
  have hfin := (lintegral_rpow_le_of_liminf_eventual_bound C.P hXn hq hlower hbound).trans_lt
    ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (hX.pow_const q) hfin.ne] with ω hω
  exact ⟨y, hyx, (ENNReal.rpow_lt_top_iff_of_pos hq).mp hω⟩

/-- **SV-12.2 for the actual LFPP limit**: almost surely, simultaneously for every connected
open `U`, nonsingular points of `U` have finite intrinsic distance. -/
theorem lfpp_ae_intrinsic_lt_top_of_nonsingular (C : S11LFPPCoupling p ε I2 I8)
    (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11InternalPointMomentLFPP p) :
    ∀ᵐ ω ∂C.P, ∀ (U : Set (Space p.d)), IsOpen U → IsConnected U → ∀ x y : U,
      (C.lfppBorelMetric ω).toExtMetric.Nonsingular x →
      (C.lfppBorelMetric ω).toExtMetric.Nonsingular y →
      (C.lfppBorelMetric ω).toExtMetric.internal U (x, y) < ⊤ := by
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨k₀, hk₀⟩ := C.ae_cubeGood hQ hε I1 I2c I3
  filter_upwards [hk₀] with ω hω U hU hUc x y hx hy
  rw [C.lfppBorelMetric_eq hω.1 hd] at hx hy ⊢
  let ρ := C.realizationAt k₀ ω hω.1
  exact intrinsic_lt_top_of_nonsingular ρ.Dext (ρ.limit hd) (C.cubeCoordinates k₀ ω hω)
    (ρ.compactPathExtractionInput hd) (ρ.localIntrinsicRationalDensityInput hd) hU hUc x y hx hy

/-- **SV-12.5, Corollary 12.12, for the actual LFPP limit.** For every fixed deterministic
connected open `U` and `x, y ∈ U`, the actual intrinsic distance is finite almost surely. The
only hypotheses are those of the §§12.1–12.4 construction (standing `Q > 0`, §10's Theorem 11.1
inputs in S11's form). -/
theorem lfpp_ae_intrinsic_lt_top (C : S11LFPPCoupling p ε I2 I8) (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11InternalPointMomentLFPP p)
    {U : Set (Space p.d)} (hU : IsOpen U) (hUc : IsConnected U) (x y : U) :
    ∀ᵐ ω ∂C.P, (C.lfppBorelMetric ω).toExtMetric.internal U (x, y) < ∞ := by
  filter_upwards [lfpp_ae_intrinsic_lt_top_of_nonsingular C hQ hε I1 I2c I3,
    lfpp_ae_nonsingular C hQ hε I1 I2c I3 x, lfpp_ae_nonsingular C hQ hε I1 I2c I3 y]
    with ω h hx hy
  exact h U hU hUc x y hx hy

/-- **(1.5)** for the actual LFPP limit: finite set-to-set intrinsic infima. -/
theorem lfpp_ae_internalSetDist_lt_top (C : S11LFPPCoupling p ε I2 I8) (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11InternalPointMomentLFPP p)
    {U : Set (Space p.d)} (hU : IsOpen U) (hUc : IsConnected U)
    {K₁ K₂ : Set U} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) :
    ∀ᵐ ω ∂C.P, (C.lfppBorelMetric ω).toExtMetric.internalSetDist U K₁ K₂ < ∞ := by
  obtain ⟨x, hx⟩ := hK₁
  obtain ⟨y, hy⟩ := hK₂
  filter_upwards [lfpp_ae_intrinsic_lt_top C hQ hε I1 I2c I3 hU hUc x y] with ω hω
  exact ((C.lfppBorelMetric ω).toExtMetric.internalSetDist_le U hx hy).trans_lt hω

/-- The stage infimum code is measurable when the stage codes are. -/
theorem measurable_iInf_intrinsic_stage {d : ℕ} {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    (D : Ω → ExtMetric (Space d)) (V : ι → ℕ → Set (Space d))
    (hmeasV : ∀ i k, Measurable fun ω => S12.Backward.intrinsicRationalArray (D ω) (V i k))
    (i : ι) :
    Measurable fun ω (c : (Fin d → ℚ) × (Fin d → ℚ)) =>
      ⨅ k, S12.Backward.intrinsicRationalArray (D ω) (V i k) c :=
  Measurable.of_eval fun c => Measurable.iInf fun k => (measurable_pi_apply c).comp (hmeasV i k)

/-- **SV-12.17 with almost-sure continuity.** As `intrinsic_iCondIndepFun`, with Euclidean
continuity of the metric points only almost surely and the open-set codes' measurability not
assumed (they are a.e. equal to the measurable decreasing limits of the stage codes). -/
theorem intrinsic_iCondIndepFun_of_ae_continuous {d : ℕ} {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → ExtMetric (Space d)) (hD : ∀ᵐ ω ∂μ, Continuous (D ω).val)
    (U : ι → Set (Space d)) (V : ι → ℕ → Set (Space d))
    (hVopen : ∀ i k, IsOpen (V i k)) (hVmono : ∀ i, Monotone (V i))
    (hVU : ∀ i, ⋃ k, V i k = U i)
    (hmeasV : ∀ i k, Measurable fun ω => S12.Backward.intrinsicRationalArray (D ω) (V i k))
    (m' : MeasurableSpace Ω) (hm' : m' ≤ mΩ)
    (hstage : ∀ k, iCondIndepFun m' hm'
      (fun i ω => S12.Backward.intrinsicRationalArray (D ω) (V i k)) μ) :
    iCondIndepFun m' hm' (fun i ω => S12.Backward.intrinsicRationalArray (D ω) (U i)) μ := by
  have hanti : ∀ i ω c, Antitone fun k =>
      S12.Backward.intrinsicRationalArray (D ω) (V i k) c := fun i ω c k k' hkk' =>
    intrinsicRationalArray_anti (D ω) (hVmono i hkk') c
  have hind := @iCondIndepFun_of_antitone_limit Ω ι _ mΩ _ _ μ _
    (fun k i ω => S12.Backward.intrinsicRationalArray (D ω) (V i k))
    (fun i ω c => ⨅ k, S12.Backward.intrinsicRationalArray (D ω) (V i k) c)
    (fun k i => hmeasV i k) (measurable_iInf_intrinsic_stage (mΩ := mΩ) D V hmeasV) hanti
    (fun i ω c => tendsto_atTop_iInf (hanti i ω c)) m' hm' hstage
  have hae : ∀ i, (fun ω c => ⨅ k, S12.Backward.intrinsicRationalArray (D ω) (V i k) c) =ᵐ[μ]
      fun ω => S12.Backward.intrinsicRationalArray (D ω) (U i) := by
    intro i
    filter_upwards [hD] with ω hω
    funext c
    exact (intrinsicRationalArray_eq_iInf_exhaustion (D ω) hω (V i) (hVopen i) (hVmono i)
      (hVU i) c).symm
  exact @iCondIndepFun_congr_ae Ω ι mΩ _ μ _ _ _ _ _ hae m' hm' hind

namespace S11.S11LFPPCoupling

variable (C : S11LFPPCoupling p ε I2 I8)

/-- Bounded-domain intrinsic codes of the Borel limit are measurable (A.2). -/
theorem measurable_lfpp_intrinsic_bounded {V : Set (Space p.d)} (hV : IsOpen V)
    (hb : Bornology.IsBounded V) :
    Measurable fun ω => S12.Backward.intrinsicRationalArray (C.lfppBorelMetric ω).toExtMetric V :=
  (measurable_intrinsicRationalArray_bounded hV hb).comp C.measurable_lfppBorelMetric

/-- The Borel limit has Euclidean-continuous metric points almost surely. -/
theorem ae_continuous_lfppBorelMetric (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11PointMomentLFPP p) :
    ∀ᵐ ω ∂C.P, Continuous (C.lfppBorelMetric ω).toExtMetric.val := by
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c I3
  filter_upwards [hk₀] with ω hω
  rw [C.lfppBorelMetric_eq hω hd]
  exact sv12_continuous_val _ ((C.realizationAt k₀ ω hω).metricBallsBoundedInput hd)

end S11.S11LFPPCoupling

/-- **SV-12.17 for the actual LFPP limit**, measurability discharged: for open sets `U_i` with
increasing exhaustions by BOUNDED open stage buffers `V_{i,k}` (XR-F07), finite-stage conditional
products of the stage codes given `m'` give conditional independence of the actual intrinsic
codes of `D^{U_i}`. -/
theorem lfpp_intrinsic_iCondIndepFun (C : S11LFPPCoupling p ε I2 I8) [StandardBorelSpace C.Ω]
    (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    {ι : Type*} (U : ι → Set (Space p.d)) (V : ι → ℕ → Set (Space p.d))
    (hVopen : ∀ i k, IsOpen (V i k)) (hVb : ∀ i k, Bornology.IsBounded (V i k))
    (hVmono : ∀ i, Monotone (V i)) (hVU : ∀ i, ⋃ k, V i k = U i)
    (m' : MeasurableSpace C.Ω) (hm' : m' ≤ C.mΩ)
    (hstage : ∀ k, iCondIndepFun m' hm'
      (fun i ω => S12.Backward.intrinsicRationalArray (C.lfppBorelMetric ω).toExtMetric
        (V i k)) C.P) :
    iCondIndepFun m' hm'
      (fun i ω => S12.Backward.intrinsicRationalArray (C.lfppBorelMetric ω).toExtMetric
        (U i)) C.P :=
  @intrinsic_iCondIndepFun_of_ae_continuous p.d C.Ω ι C.mΩ _ C.P _
    (fun ω => (C.lfppBorelMetric ω).toExtMetric)
    (C.ae_continuous_lfppBorelMetric hQ hε I1 I2c I3) U V hVopen hVmono hVU
    (fun i k => C.measurable_lfpp_intrinsic_bounded (hVopen i k) (hVb i k)) m' hm' hstage

end PositiveQMetric

#print axioms PositiveQMetric.measurable_internal_bounded
#print axioms PositiveQMetric.measurable_intrinsicRationalArray_bounded
#print axioms PositiveQMetric.S11.S11LFPPCoupling.measurable_lfppBorelMetric
#print axioms PositiveQMetric.S11.S11LFPPCoupling.lfppBorelMetric_eq
#print axioms PositiveQMetric.lfpp_ae_nonsingular
#print axioms PositiveQMetric.lfpp_ae_intrinsic_lt_top_of_nonsingular
#print axioms PositiveQMetric.lfpp_ae_intrinsic_lt_top
#print axioms PositiveQMetric.lfpp_ae_internalSetDist_lt_top
#print axioms PositiveQMetric.intrinsic_iCondIndepFun_of_ae_continuous
#print axioms PositiveQMetric.lfpp_intrinsic_iCondIndepFun
