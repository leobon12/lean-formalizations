import PositiveQMetric.S12.BridgedLFPPProbability
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S12.BridgedLFPP

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S12.BridgedLFPPProbability` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open S11 Assembly

attribute [local instance] epigraphBorel

section Measurability

variable {d : ℕ}

attribute [local instance] lscMetricTopology lscMetricMeasurable

local instance lscMetricBorelA112 (d : ℕ) : BorelSpace (LSCMetric (Space d)) := ⟨rfl⟩

local instance lscMetricSecondCountableA112 (d : ℕ) :
    SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

end Measurability

attribute [local instance] lscMetricTopology lscMetricMeasurable

namespace S11.S11LFPPCouplingA

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
variable (C : S11LFPPCouplingA p ε I2 I8)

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

end S11.S11LFPPCouplingA

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- **Fixed points are nonsingular (Corollary 12.12)** for the actual LFPP limit, from the
source form of (12.1) by Fatou and the epigraph lower inequality. -/
theorem lfpp_ae_nonsingularA (C : S11LFPPCouplingA p ε I2 I8) (hQ : 0 < Q p)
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
theorem lfpp_ae_intrinsic_lt_top_of_nonsingularA (C : S11LFPPCouplingA p ε I2 I8)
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
theorem lfpp_ae_intrinsic_lt_topA (C : S11LFPPCouplingA p ε I2 I8) (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11InternalPointMomentLFPP p)
    {U : Set (Space p.d)} (hU : IsOpen U) (hUc : IsConnected U) (x y : U) :
    ∀ᵐ ω ∂C.P, (C.lfppBorelMetric ω).toExtMetric.internal U (x, y) < ∞ := by
  filter_upwards [lfpp_ae_intrinsic_lt_top_of_nonsingularA C hQ hε I1 I2c I3,
    lfpp_ae_nonsingularA C hQ hε I1 I2c I3 x, lfpp_ae_nonsingularA C hQ hε I1 I2c I3 y]
    with ω h hx hy
  exact h U hU hUc x y hx hy

namespace S11.S11LFPPCouplingA

variable (C : S11LFPPCouplingA p ε I2 I8)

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

end S11.S11LFPPCouplingA

end PositiveQMetric

