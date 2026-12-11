import PositiveQMetric.S20.Obstacles
import PositiveQMetric.Metric.Internal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Internal-speed fibers of the geometric obstacle class

SV-20.3, Lemma 13.39, paper pp. 89–90, text lines 4736–4742.
The port is a closed subspace of the quotient. Its distance tests are permitted
to take the value infinity. Moving windows are affinely parameterized on
`[-1,1]`; clamping outside this interval supplies the continuous curve required
by Appendix A.9 and has no effect on the window itself.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace PositiveQMetric

variable {Y : Type*} [MetricSpace Y]
variable {A M a β h τ : ℝ} {hA : 0 ≤ A} {χ : C(Y, ℝ)} {B : Set Y}

/-- The field-independent geometric code carrier, with the uniform topology. -/
abbrev GeometricObstacle := obstacleClass A M a β h τ hA χ B

/-- One window as a continuous curve in the actual closed port, retaining its
quotient points rather than choosing ambient representatives. -/
def obstaclePortCurve
    (c : GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B))
    (i : Bool) (u : ℝ) : B :=
  ⟨obstacleWindowEval hA h c.val i
      (projIcc (-1 : ℝ) 1 (by norm_num) u),
    c.property.2.2.2.2 i (projIcc (-1 : ℝ) 1 (by norm_num) u)⟩

theorem continuous_obstaclePortCurve (i : Bool) :
    Continuous (fun cu : GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B) × ℝ =>
      obstaclePortCurve cu.1 i cu.2) := by
  apply Continuous.subtype_mk
  have hp : Continuous (fun u : ℝ =>
      (projIcc (-1 : ℝ) 1 (by norm_num) u : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  exact (continuous_obstacleWindowEval_joint hA h i).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (hp.comp continuous_snd))

/-- Clamping has no effect on the actual normalized window. -/
@[simp] theorem obstaclePortCurve_coe
    (c : GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B))
    (i : Bool) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (obstaclePortCurve c i u : Y) = obstacleWindowEval hA h c.val i u := by
  simp only [obstaclePortCurve, projIcc_of_mem _ hu]

/-- The normalization of the speed constant is exactly the original-time
Euclidean distance between the two affine window parameters. -/
theorem obstacleWindow_time_dist (hh : 0 ≤ h) (t s u : ℝ) :
    dist (t + h * s) (t + h * u) = h * dist s u := by
  simp only [Real.dist_eq]
  rw [show t + h * s - (t + h * u) = h * (s - u) by ring,
    abs_mul, abs_of_nonneg hh]

/-- Speed at most one in original time is speed at most `h` in affine window
time. This is imposed separately on both retained windows. -/
def obstacleWindowFiber (D : B → B → ℝ≥0∞) (hh : 0 ≤ h) :
    Set (GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B)) :=
  {c | ∀ i, Appendix.MetricSpeedBound D (obstaclePortCurve c i) (NNReal.mk h hh) (-1) 1}

/-- In affine coordinates the speed tests have exactly the elapsed original
time on their right-hand side. Every point of either window has this form. -/
theorem obstacleWindowFiber_iff_affine_speed (D : B → B → ℝ≥0∞) (hh : 0 ≤ h)
    (c : GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B)) :
    c ∈ obstacleWindowFiber D hh ↔
      ∀ i (s t : Icc (-1 : ℝ) 1),
        D (obstaclePortCurve c i s) (obstaclePortCurve c i t) ≤ ENNReal.ofReal
          (dist (obstacleCenter c.val i + h * (s : ℝ))
            (obstacleCenter c.val i + h * (t : ℝ))) := by
  constructor
  · intro hc i s t
    simpa only [obstacleWindow_time_dist hh, NNReal.coe_mk] using hc i s s.property t t.property
  · intro hc i s hs t ht
    simpa only [obstacleWindow_time_dist hh, NNReal.coe_mk] using hc i ⟨s, hs⟩ ⟨t, ht⟩

/-- Lower semicontinuity of the actual local internal distance makes its
speed fiber closed, including under motion of both window centers. -/
theorem isClosed_obstacleWindowFiber (D : B → B → ℝ≥0∞) (hh : 0 ≤ h)
    (hD : LowerSemicontinuous (fun xy : B × B => D xy.1 xy.2)) :
    IsClosed (obstacleWindowFiber (A := A) (M := M) (a := a) (β := β)
      (τ := τ) (hA := hA) (χ := χ) D hh) := by
  unfold obstacleWindowFiber Appendix.MetricSpeedBound
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun s =>
    isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  have hs : Continuous (fun c : GeometricObstacle (A := A) (M := M) (a := a)
      (β := β) (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B) =>
      obstaclePortCurve c i s) :=
    (continuous_obstaclePortCurve i).comp (continuous_id.prodMk continuous_const)
  have ht : Continuous (fun c : GeometricObstacle (A := A) (M := M) (a := a)
      (β := β) (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B) =>
      obstaclePortCurve c i t) :=
    (continuous_obstaclePortCurve i).comp (continuous_id.prodMk continuous_const)
  exact (lowerSemicontinuous_iff_isClosed_epigraph.mp (hD.comp (hs.prodMk ht))).preimage
    (continuous_id.prodMk continuous_const)

/-- The fixed-metric speed subfamily is compact in the original curve/time
code space, not merely sequentially compact in some auxiliary metric. -/
theorem isCompact_obstacleWindowFiber [CompactSpace Y]
    (hB : IsClosed B) (ha : 0 < a) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (D : B → B → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun xy : B × B => D xy.1 xy.2)) :
    IsCompact (Subtype.val '' obstacleWindowFiber (A := A) (M := M) (a := a)
      (β := β) (τ := τ) (hA := hA) (χ := χ) D hh) := by
  letI : CompactSpace (GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B)) :=
    isCompact_iff_compactSpace.mp
      (isCompact_obstacleClass A M a β h τ hA χ hB ha hβ hh)
  exact (isClosed_obstacleWindowFiber D hh hD).isCompact.image continuous_subtype_val

/-- Rational window parameters, with endpoints included, test the entire
internal speed condition. This is the countable reduction in SV-20.3. -/
theorem obstacleWindowFiber_iff_rational (D : B → B → ℝ≥0∞) (hh : 0 ≤ h)
    (hD : LowerSemicontinuous (fun xy : B × B => D xy.1 xy.2))
    (c : GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B)) :
    c ∈ obstacleWindowFiber D hh ↔
      ∀ i, ∀ s t : Appendix.rationalTimes (-1) 1,
        (s : ℝ) ∈ Icc (-1 : ℝ) 1 → (t : ℝ) ∈ Icc (-1 : ℝ) 1 →
          D (obstaclePortCurve c i s) (obstaclePortCurve c i t) ≤
            ENNReal.ofReal (h * dist (s : ℝ) (t : ℝ)) := by
  unfold obstacleWindowFiber
  simp only [mem_ofPred_eq]
  apply forall_congr'
  intro i
  exact Appendix.metricSpeedBound_iff_rational D hD _
    ((continuous_obstaclePortCurve i).comp (continuous_const.prodMk continuous_id)) _
    (by norm_num)

/-- Joint Borel graph of the window fiber in a Borel local-distance parameter
and a geometric obstacle code. No compactness-to-measurability inference is used:
Appendix A.9's countable speed tests prove the assertion. -/
theorem measurableSet_obstacleWindowFiberGraph {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B))]
    [BorelSpace (GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B))]
    (D : Z → B → B → ℝ≥0∞) (hh : 0 ≤ h)
    (hDt : ∀ z, LowerSemicontinuous (fun xy : B × B => D z xy.1 xy.2))
    (hDm : Measurable (fun zxy : Z × (B × B) => D zxy.1 zxy.2.1 zxy.2.2)) :
    MeasurableSet {zc : Z × GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B) |
      zc.2 ∈ obstacleWindowFiber (D zc.1) hh} := by
  change MeasurableSet {zc : Z × GeometricObstacle (A := A) (M := M) (a := a)
      (β := β) (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B) | ∀ i,
    Appendix.MetricSpeedBound (D zc.1) (obstaclePortCurve zc.2 i) (NNReal.mk h hh) (-1) 1}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply Appendix.measurableSet_metricSpeedBound
    (fun (zc : Z × GeometricObstacle (A := A) (M := M) (a := a) (β := β)
      (h := h) (τ := τ) (hA := hA) (χ := χ) (B := B)) x y => D zc.1 x y)
    (fun zc => obstaclePortCurve zc.2 i)
    (fun _ => (NNReal.mk h hh : ℝ≥0)) (a := -1) (b := 1) (by norm_num)
  · intro zc
    exact hDt zc.1
  · exact hDm.comp (measurable_fst.prodMap measurable_id)
  · intro zc
    exact (continuous_obstaclePortCurve i).comp (continuous_const.prodMk continuous_id)
  · intro t
    exact ((continuous_obstaclePortCurve i).comp
      (continuous_id.prodMk continuous_const)).measurable.comp measurable_snd
  · exact measurable_const

#print axioms isCompact_obstacleWindowFiber
#print axioms obstacleWindowFiber_iff_rational
#print axioms measurableSet_obstacleWindowFiberGraph

end PositiveQMetric
