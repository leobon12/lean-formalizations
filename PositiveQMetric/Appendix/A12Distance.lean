import PositiveQMetric.Appendix.A12Compact
import Mathlib.Topology.MetricSpace.Sequences

/-! # Appendix A.2: actual internal metrics and ambient path coordinates

The ambient topology is kept explicit. The metric model carries the tested
extended metric, which may induce a different topology. Actual internal paths
use metric continuity. The auxiliary ambient version additionally requires
ambient continuity; on compact constraints this follows from lower
semicontinuity and separation.
-/

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.Appendix

/-- The same points, with the topology of the tested extended metric. -/
def TestedMetricSpace {X : Type*} (_m : EMetricSpace X) := X

instance {X : Type*} (m : EMetricSpace X) : EMetricSpace (TestedMetricSpace m) := m

/-- The identity on points into the tested metric model. -/
def testedPoint {X : Type*} (m : EMetricSpace X) (x : X) : TestedMetricSpace m := x

/-- The identity on points back to the ambient space. -/
def ambientPoint {X : Type*} {m : EMetricSpace X} (x : TestedMetricSpace m) : X := x

/-- The literal extended metric evaluation, independent of the ambient topology. -/
def testedDistance {X : Type*} (m : EMetricSpace X) (x y : X) : ℝ≥0∞ :=
  edist (testedPoint m x) (testedPoint m y)

/-- The library's actual internal length distance in the tested metric. -/
def testedInternalDistance {X : Type*} (m : EMetricSpace X) (K : Set X) (x y : X) : ℝ≥0∞ :=
  LQGMetric.MetricGeometry.internalEDist (ambientPoint ⁻¹' K) (testedPoint m x) (testedPoint m y)

/-- The tested internal distance has the compact-product speed formula. -/
theorem testedInternalDistance_eq_speed {X : Type*} (m : EMetricSpace X)
    (K : Set X) (x y : X) :
    testedInternalDistance m K x y = constrainedSpeedInf (testedDistance m) K x y := by
  exact (constrainedSpeedInf_eq_internalEDist (X := TestedMetricSpace m)
    (ambientPoint ⁻¹' K) (testedPoint m x) (testedPoint m y)).symm

/-- A.2, first assertion: joint lower semicontinuity of actual compactly
constrained distances, including endpoints outside the constraint. -/
theorem lemmaA2_compact_internal_lsc {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {K : Set X} (hK : IsCompact K) :
    LowerSemicontinuous (fun p : S × (X × X) =>
      testedInternalDistance (m p.1) K p.2.1 p.2.2) := by
  simp_rw [testedInternalDistance_eq_speed]
  exact lowerSemicontinuous_constrainedSpeedInf (fun s => testedDistance (m s)) hm hK

/-- A.2: the same actual compact constrained distance is jointly Borel. -/
theorem lemmaA2_compact_internal_measurable {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace (S × (X × X))] [OpensMeasurableSpace (S × (X × X))]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {K : Set X} (hK : IsCompact K) :
    Measurable (fun p : S × (X × X) => testedInternalDistance (m p.1) K p.2.1 p.2.2) :=
  (lemmaA2_compact_internal_lsc m hm hK).measurable

/-- On a compact ambient constraint, continuity in a separating lsc extended
metric implies ambient continuity. -/
theorem continuous_ambient_of_compact_range {X : Type*} (m : EMetricSpace X)
    [ambientMetric : MetricSpace X]
    (hm : LowerSemicontinuous (fun p : X × X => testedDistance m p.1 p.2))
    {K : Set X} (hK : IsCompact K) {f : unitInterval → TestedMetricSpace m}
    (hfK : ∀ t, ambientPoint (f t) ∈ K) (hf : Continuous f) :
    Continuous (fun t => ambientPoint (f t)) := by
  let : PseudoEMetricSpace X := ambientMetric.toPseudoEMetricSpace
  have : FirstCountableTopology X := inferInstance
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨w, hwK, φ, hφ, hw⟩ := hK.tendsto_subseq (fun n => hfK (ns n))
  refine ⟨φ, ?_⟩
  have hd : Tendsto (fun n => f (ns (φ n))) atTop (𝓝 (f t)) :=
    (hf.tendsto t).comp (hns.comp hφ.tendsto_atTop)
  have hd0 : Tendsto (fun n => edist (f (ns (φ n))) (f t)) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp hd
  have hpair : Tendsto (fun n =>
      ((ambientPoint (f (ns (φ n))), ambientPoint (f t)),
        testedDistance m (ambientPoint (f (ns (φ n)))) (ambientPoint (f t)))) atTop
      (𝓝 ((w, ambientPoint (f t)), (0 : ℝ≥0∞))) :=
    (hw.prodMk_nhds tendsto_const_nhds).prodMk_nhds hd0
  have hzero : testedDistance m w (ambientPoint (f t)) ≤ 0 :=
    hm.isClosed_epigraph.mem_of_tendsto hpair
      (Eventually.of_forall fun _ => show testedDistance m _ _ ≤ testedDistance m _ _ from le_rfl)
  have heq' : testedPoint m w = f t := eq_of_edist_eq_zero (le_zero_iff.mp hzero)
  have heq : w = ambientPoint (f t) := congrArg ambientPoint heq'
  simpa only [Function.comp_def, heq] using hw

/-- Internal distance along paths continuous also in the ambient coordinates.
For general unbounded constraints this is a restriction of the source's
metric-continuous path class. The bridges below state when they agree. -/
def ambientInternalDistance {X : Type*} (m : EMetricSpace X) [TopologicalSpace X]
    (U : Set X) (x y : X) : ℝ≥0∞ :=
  ⨅ γ : Path (testedPoint m x) (testedPoint m y),
    ⨅ (_ : Continuous (fun t => ambientPoint (γ t)))
      (_ : ∀ t, ambientPoint (γ t) ∈ U), LQGMetric.MetricGeometry.pathLength γ

/-- Exhaustion by compact constraints gives the actual ambient internal
distance, including infinity when either endpoint lies outside the domain. -/
theorem ambientInternalDistance_eq_iInf_compact {X : Type*} (m : EMetricSpace X) [MetricSpace X]
    (hm : LowerSemicontinuous (fun p : X × X => testedDistance m p.1 p.2))
    {U : Set X} (H : CompactExhaustion U) (x y : X) :
    ambientInternalDistance m U x y =
      ⨅ n, testedInternalDistance m ((H n).image Subtype.val) x y := by
  open LQGMetric.MetricGeometry in
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n => ?_
    unfold testedInternalDistance internalEDist
    refine le_iInf fun γ => ?_
    have hc : Continuous (fun t => ambientPoint (γ.1 t)) :=
      continuous_ambient_of_compact_range m hm ((H.isCompact n).image continuous_subtype_val)
        γ.2 γ.1.continuous
    have hU : ∀ t, ambientPoint (γ.1 t) ∈ U := by
      intro t
      obtain ⟨u, hu, heq⟩ := γ.2 t
      exact heq ▸ u.2
    exact iInf_le_of_le γ.1 <| iInf_le_of_le hc <| iInf_le_of_le hU le_rfl
  · unfold ambientInternalDistance
    refine le_iInf fun γ => le_iInf fun hc => le_iInf fun hU => ?_
    let f : unitInterval → U := fun t => ⟨ambientPoint (γ t), hU t⟩
    have hf : Continuous f := hc.subtype_mk _
    obtain ⟨n, hn⟩ := H.exists_superset_of_isCompact (isCompact_univ.image hf)
    refine (iInf_le (fun n => testedInternalDistance m ((H n).image Subtype.val) x y) n).trans ?_
    exact internalEDist_le_pathLength γ (fun t =>
      ⟨f t, hn (mem_image_of_mem f (mem_univ t)), rfl⟩)

/-- A.2, second assertion: infima of compact constrained distances over two
continuously varying compact endpoint parameter spaces are lower semicontinuous. -/
theorem lemmaA2_compact_curve_lsc {S X T V : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace V] [CompactSpace V]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {K : Set X} (hK : IsCompact K) (a : S × T → X) (b : S × V → X)
    (ha : Continuous a) (hb : Continuous b) :
    LowerSemicontinuous (fun s => ⨅ t, ⨅ v,
      testedInternalDistance (m s) K (a (s, t)) (b (s, v))) := by
  have hcont : Continuous (fun p : S × (T × V) =>
      (p.1, (a (p.1, p.2.1), b (p.1, p.2.2)))) := by fun_prop
  have hf := (lemmaA2_compact_internal_lsc m hm hK).comp hcont
  simpa only [Function.comp_apply, iInf_prod] using
    lowerSemicontinuous_iInf_compact_parameter hf

/-- A.2: compact-curve constrained infima are jointly Borel functions of all
metric and curve coordinates incorporated in the parameter space. -/
theorem lemmaA2_compact_curve_measurable {S X T V : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace X] [T2Space X]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace V] [CompactSpace V]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {K : Set X} (hK : IsCompact K) (a : S × T → X) (b : S × V → X)
    (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun s => ⨅ t, ⨅ v,
      testedInternalDistance (m s) K (a (s, t)) (b (s, v))) :=
  (lemmaA2_compact_curve_lsc m hm hK a b ha hb).measurable

/-- A.2, open-domain assertion for an explicit compact exhaustion. -/
theorem lemmaA2_ambient_internal_measurable {S X : Type*}
    [TopologicalSpace S] [MetricSpace X]
    [MeasurableSpace (S × (X × X))] [OpensMeasurableSpace (S × (X × X))]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {U : Set X} (H : CompactExhaustion U) :
    Measurable (fun p : S × (X × X) => ambientInternalDistance (m p.1) U p.2.1 p.2.2) := by
  have hfixed (s : S) :
      LowerSemicontinuous (fun p : X × X => testedDistance (m s) p.1 p.2) :=
    hm.comp (continuous_const.prodMk continuous_id)
  simp_rw [ambientInternalDistance_eq_iInf_compact _ (hfixed _) H]
  exact Measurable.iInf (fun n => lemmaA2_compact_internal_measurable m hm
    ((H.isCompact n).image continuous_subtype_val))

/-- A.2, open-domain compact-curve assertion. The countable compact-exhaustion
infimum commutes with both compact endpoint infima. -/
theorem lemmaA2_ambient_curve_measurable {S X T V : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MetricSpace X]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace V] [CompactSpace V]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {U : Set X} (H : CompactExhaustion U) (a : S × T → X) (b : S × V → X)
    (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun s => ⨅ t, ⨅ v,
      ambientInternalDistance (m s) U (a (s, t)) (b (s, v))) := by
  have hfixed (s : S) :
      LowerSemicontinuous (fun p : X × X => testedDistance (m s) p.1 p.2) :=
    hm.comp (continuous_const.prodMk continuous_id)
  simp_rw [ambientInternalDistance_eq_iInf_compact _ (hfixed _) H]
  have hm' := Measurable.iInf (fun n => lemmaA2_compact_curve_measurable m hm
    ((H.isCompact n).image continuous_subtype_val) a b ha hb)
  convert hm' using 1
  funext s
  exact (iInf_comm.trans (congrArg iInf (funext fun _ => iInf_comm))).symm

/-- If the tested metric topology controls the ambient topology, the two
actual path classes agree on every domain. -/
theorem testedInternalDistance_eq_ambient_of_continuous {X : Type*}
    (m : EMetricSpace X) [TopologicalSpace X]
    (hc : Continuous (ambientPoint : TestedMetricSpace m → X))
    (U : Set X) (x y : X) :
    testedInternalDistance m U x y = ambientInternalDistance m U x y := by
  open LQGMetric.MetricGeometry in
  refine le_antisymm ?_ ?_
  · unfold ambientInternalDistance
    refine le_iInf fun γ => le_iInf fun _ => le_iInf fun hU => ?_
    exact internalEDist_le_pathLength γ hU
  · unfold testedInternalDistance internalEDist
    refine le_iInf fun γ => ?_
    exact iInf_le_of_le γ.1 <| iInf_le_of_le (hc.comp γ.1.continuous) <|
      iInf_le_of_le γ.2 le_rfl

/-- For a constraint with compact ambient closure, metric-continuous paths
are already ambient continuous; no topology-compatibility hypothesis is needed. -/
theorem testedInternalDistance_eq_ambient_of_compact_closure {X : Type*}
    (m : EMetricSpace X) [MetricSpace X]
    (hm : LowerSemicontinuous (fun p : X × X => testedDistance m p.1 p.2))
    {U : Set X} (hU : IsCompact (closure U)) (x y : X) :
    testedInternalDistance m U x y = ambientInternalDistance m U x y := by
  open LQGMetric.MetricGeometry in
  refine le_antisymm ?_ ?_
  · unfold ambientInternalDistance
    refine le_iInf fun γ => le_iInf fun _ => le_iInf fun htr => ?_
    exact internalEDist_le_pathLength γ htr
  · unfold testedInternalDistance internalEDist
    refine le_iInf fun γ => ?_
    have hc : Continuous (fun t => ambientPoint (γ.1 t)) :=
      continuous_ambient_of_compact_range m hm hU
        (fun t => subset_closure (γ.2 t)) γ.1.continuous
    exact iInf_le_of_le γ.1 <| iInf_le_of_le hc <| iInf_le_of_le γ.2 le_rfl

/-- The paper's compact-exhaustion identity for actual metric-continuous
internal distances, with the ambient compact-closure condition made explicit. -/
theorem testedInternalDistance_eq_iInf_compact_of_compact_closure {X : Type*}
    (m : EMetricSpace X) [MetricSpace X]
    (hm : LowerSemicontinuous (fun p : X × X => testedDistance m p.1 p.2))
    {U : Set X} (hU : IsCompact (closure U)) (H : CompactExhaustion U) (x y : X) :
    testedInternalDistance m U x y =
      ⨅ n, testedInternalDistance m ((H n).image Subtype.val) x y := by
  rw [testedInternalDistance_eq_ambient_of_compact_closure m hm hU]
  exact ambientInternalDistance_eq_iInf_compact m hm H x y

/-- A.2 for the actual metric-continuous internal distance on any domain
with compact ambient closure, and hence on bounded Euclidean open domains. -/
theorem lemmaA2_bounded_open_internal_measurable {S X : Type*}
    [TopologicalSpace S] [MetricSpace X]
    [MeasurableSpace (S × (X × X))] [OpensMeasurableSpace (S × (X × X))]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {U : Set X} (hU : IsCompact (closure U)) (H : CompactExhaustion U) :
    Measurable (fun p : S × (X × X) => testedInternalDistance (m p.1) U p.2.1 p.2.2) := by
  have hfixed (s : S) :
      LowerSemicontinuous (fun p : X × X => testedDistance (m s) p.1 p.2) :=
    hm.comp (continuous_const.prodMk continuous_id)
  simp_rw [testedInternalDistance_eq_ambient_of_compact_closure _ (hfixed _) hU]
  exact lemmaA2_ambient_internal_measurable m hm H

/-- Corrected unrestricted-domain assertion of A.2, with the needed
ambient-topology compatibility supplied explicitly. -/
theorem lemmaA2_open_internal_measurable_of_continuous_ambient {S X : Type*}
    [TopologicalSpace S] [MetricSpace X]
    [MeasurableSpace (S × (X × X))] [OpensMeasurableSpace (S × (X × X))]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    (hc : ∀ s, Continuous (ambientPoint : TestedMetricSpace (m s) → X))
    {U : Set X} (H : CompactExhaustion U) :
    Measurable (fun p : S × (X × X) => testedInternalDistance (m p.1) U p.2.1 p.2.2) := by
  simp_rw [testedInternalDistance_eq_ambient_of_continuous _ (hc _)]
  exact lemmaA2_ambient_internal_measurable m hm H

/-- A.2 for actual internal compact-curve infima on relatively compact domains. -/
theorem lemmaA2_bounded_open_curve_measurable {S X T V : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MetricSpace X]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace V] [CompactSpace V]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {U : Set X} (hU : IsCompact (closure U)) (H : CompactExhaustion U)
    (a : S × T → X) (b : S × V → X) (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun s => ⨅ t, ⨅ v,
      testedInternalDistance (m s) U (a (s, t)) (b (s, v))) := by
  have hfixed (s : S) :
      LowerSemicontinuous (fun p : X × X => testedDistance (m s) p.1 p.2) :=
    hm.comp (continuous_const.prodMk continuous_id)
  simp_rw [testedInternalDistance_eq_ambient_of_compact_closure _ (hfixed _) hU]
  exact lemmaA2_ambient_curve_measurable m hm H a b ha hb

/-- Corrected unrestricted-domain compact-curve assertion, with explicit
ambient-topology compatibility for every tested metric. -/
theorem lemmaA2_open_curve_measurable_of_continuous_ambient {S X T V : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MetricSpace X]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace V] [CompactSpace V]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    (hc : ∀ s, Continuous (ambientPoint : TestedMetricSpace (m s) → X))
    {U : Set X} (H : CompactExhaustion U) (a : S × T → X) (b : S × V → X)
    (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun s => ⨅ t, ⨅ v,
      testedInternalDistance (m s) U (a (s, t)) (b (s, v))) := by
  simp_rw [testedInternalDistance_eq_ambient_of_continuous _ (hc _)]
  exact lemmaA2_ambient_curve_measurable m hm H a b ha hb

/-- The open-target test at source line 4353. Only the endpoint target is
exhausted; connecting paths remain in the fixed compact constraint K.
An explicit compact exhaustion permits any such target, not just bounded ones. -/
theorem lemmaA2_compact_constraint_target_measurable {S X : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace X] [T2Space X]
    (m : S → EMetricSpace X)
    (hm : LowerSemicontinuous (fun p : S × (X × X) => testedDistance (m p.1) p.2.1 p.2.2))
    {K O : Set X} (hK : IsCompact K) (H : CompactExhaustion O)
    (a : S → X) (ha : Continuous a) :
    Measurable (fun s => ⨅ y : O, testedInternalDistance (m s) K (a s) (y : X)) := by
  have heq (s : S) :
      (⨅ y : O, testedInternalDistance (m s) K (a s) (y : X)) =
        ⨅ n, ⨅ y : H n, testedInternalDistance (m s) K (a s) (y.1 : X) := by
    refine le_antisymm (le_iInf fun n => le_iInf fun y => iInf_le _ y.1) ?_
    refine le_iInf fun y => ?_
    obtain ⟨n, hn⟩ := H.exists_mem y
    exact iInf_le_of_le n <| iInf_le_of_le (⟨y, hn⟩ : H n) le_rfl
  simp_rw [heq]
  refine Measurable.iInf fun n => ?_
  let : CompactSpace (H n) := isCompact_iff_compactSpace.mp (H.isCompact n)
  simpa only [iInf_unique] using lemmaA2_compact_curve_measurable
    (T := Unit) (V := H n) m hm hK
    (fun p : S × Unit => a p.1) (fun p : S × (H n) => (p.2.1 : X))
    (ha.comp continuous_fst) (by fun_prop)

end PositiveQMetric.Appendix
