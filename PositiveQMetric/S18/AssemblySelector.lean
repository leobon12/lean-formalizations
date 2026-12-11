import PositiveQMetric.S18.AssemblyMeasurable
import PositiveQMetric.S15.Selection
import LQGMetric.Prob.PolishContinuousMap
import PositiveQMetric.S14.Geometry
import PositiveQMetric.S01.Scaling
import PositiveQMetric.S21.Attainment

/-!
# A universally measurable selector of constrained geodesics (A.8) for Borel rules

The second block of the measurable output events of SV-18.19 (Lemma 13.26 / A.8;
the paper fixes one Borel selector of geodesics, SV-18.20 "every selector returns the
same path").

* `s18_measurableSet_constrainedGeodesic`: for a family of metrics `D z` with jointly
  Borel distances and a Borel speed `L z`, the relation "`P` is a constant-speed curve
  from `p` to `q` in the closed set `K` with speed `L z > 0`" is Borel (S15's
  `measurableSet_geodesic` pattern, A.9 rational speed tests);
* `s18_exists_constrained_selector`: for a Borel rule `D`, compact `K ∋ p, q`, and the
  speed `L g = D g[K](p, q)` (A.2, `s18_measurable_internal_rule`), one selector
  `Sel : Distribution → C(I, Space)` choosing such a curve whenever one exists, measurable
  in the completion of **every** finite law (A.8, `lemmaA8_analytic_selection`; the field
  space is standard Borel).

A constant-speed curve in `K` from `p` to `q` with speed `D[K](p,q)` has `D`-length
`≤ D[K](p,q)`, hence is a `K`-constrained minimizer.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The constrained constant-speed relation. -/
def S18ConstrainedGeodesicRel {Z X : Type*} [TopologicalSpace X] (D : Z → LSCMetric X)
    (p q : X) (K : Set X) (L : Z → ℝ≥0) : Set (Z × C(unitInterval, X)) :=
  {zP | 0 < L zP.1 ∧ zP.2 0 = p ∧ zP.2 1 = q ∧ (∀ t, zP.2 t ∈ K) ∧
    Appendix.MetricSpeedBound (fun x y => (D zP.1).toExtMetric (x, y))
      (ContinuousMap.IccExtendCM zP.2) (L zP.1) 0 1}

/-- The constrained constant-speed relation is Borel. -/
theorem s18_measurableSet_constrainedGeodesic {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [SecondCountableTopology X]
    [MeasurableSpace C(unitInterval, X)] [BorelSpace C(unitInterval, X)]
    (D : Z → LSCMetric X) (p q : X) {K : Set X} (hK : IsClosed K) (L : Z → ℝ≥0)
    (hD : Measurable (fun zxy : Z × (X × X) => (D zxy.1).toExtMetric zxy.2))
    (hL : Measurable L) :
    MeasurableSet (S18ConstrainedGeodesicRel D p q K L) := by
  have hspeed : MeasurableSet {zP : Z × C(unitInterval, X) |
      Appendix.MetricSpeedBound (fun x y => (D zP.1).toExtMetric (x,y))
        (ContinuousMap.IccExtendCM zP.2) (L zP.1) 0 1} := by
    apply Appendix.measurableSet_metricSpeedBound _ _ _ zero_le_one
    · intro zP
      exact (D zP.1).lowerSemicontinuous
    · exact hD.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · intro zP
      exact (ContinuousMap.IccExtendCM zP.2).continuous
    · intro t
      change Measurable (fun zP : Z × C(unitInterval, X) =>
        zP.2 (Set.projIcc 0 1 zero_le_one t))
      exact (continuous_eval_const _).measurable.comp measurable_snd
    · exact hL.comp measurable_fst
  have hp : Measurable (fun zP : Z × C(unitInterval, X) => zP.2 0) :=
    (continuous_eval_const 0).measurable.comp measurable_snd
  have hq : Measurable (fun zP : Z × C(unitInterval, X) => zP.2 1) :=
    (continuous_eval_const 1).measurable.comp measurable_snd
  have hKset : MeasurableSet {zP : Z × C(unitInterval, X) | ∀ t, zP.2 t ∈ K} := by
    have hcl : IsClosed {P : C(unitInterval, X) | ∀ t, P t ∈ K} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun t => hK.preimage (continuous_eval_const t)
    exact hcl.measurableSet.preimage measurable_snd
  exact (measurableSet_lt measurable_const (hL.comp measurable_fst)).inter
    ((measurableSet_eq_fun hp measurable_const).inter
      ((measurableSet_eq_fun hq measurable_const).inter (hKset.inter hspeed)))

open Assembly

local instance s18SelEpi {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

/-- The speed `D g [K](p, q)` (as a nonnegative real). -/
def s18ConstrainedSpeed {p : Parameters} (D : Rule p) (K : Set (Space p.d)) (x y : K)
    (g : Distribution p.d) : ℝ≥0 :=
  ((D g).toExtMetric.internal K (x, y)).toNNReal

/-- **A.8 selector of constrained geodesics for a Borel rule.** -/
theorem s18_exists_constrained_selector {p : Parameters} {D : Rule p} (hD : BorelRule D)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) :
    letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
    ∃ Sel : Distribution p.d → C(unitInterval, Space p.d),
      (∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
          (s18ConstrainedSpeed D K x y)) →
        (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
          (s18ConstrainedSpeed D K x y)) ∧
      ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable Sel μ := by
  letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
  haveI : BorelSpace C(unitInterval, Space p.d) := ⟨rfl⟩
  haveI : PolishSpace C(unitInterval, Space p.d) :=
    LQGMetric.polishSpace_continuousMap unitInterval (Space p.d)
  let U := upgradeStandardBorel (Distribution p.d)
  letI : TopologicalSpace (Distribution p.d) := U.toTopologicalSpace
  haveI : PolishSpace (Distribution p.d) := U.toPolishSpace
  haveI : BorelSpace (Distribution p.d) := U.toBorelSpace
  have hL : Measurable (s18ConstrainedSpeed D K x y) :=
    ENNReal.measurable_toNNReal.comp (s18_measurable_internal_rule hD hK x y)
  have hR : MeasurableSet (S18ConstrainedGeodesicRel D (x : Space p.d) y K
      (s18ConstrainedSpeed D K x y)) :=
    s18_measurableSet_constrainedGeodesic D (x : Space p.d) y hK.isClosed _
      (s18_measurable_eval_rule hD) hL
  haveI : Nonempty C(unitInterval, Space p.d) := ⟨ContinuousMap.const _ (x : Space p.d)⟩
  obtain ⟨Sel, hSel, hm⟩ := Appendix.lemmaA8_analytic_selection hR.analyticSet
  refine ⟨Sel, fun g ⟨P, hP⟩ => hSel g ⟨(g, P), hP, rfl⟩, hm⟩

/-- **The selector's output is the survivor scene's minimizer** (`hsel` for the base
path). Let `M = λ · D^{w}` (the rule at the pinned base field: Definition 1.1(iii) with
weight `w = e^{−ξ F_Z}`, then the pinning constant), `w ≥ m > 0`, `D` a length metric.
A curve `γ` from `x` to `y` in `K` with `M`-speed `≤ M[K](x,y)` on `[0,1]` (the selector
relation) is a `D`-curve, and its `w`-weighted `D`-length is the weighted constrained
distance `D^{w}[K](x,y)`. -/
theorem hsel_of_constantSpeed {X : Type*} (Dh : ExtMetric X) (hlen : Dh.IsLength)
    (w : X → ℝ) (hw : Continuous (w ∘ Dh.val)) (hpos : ∀ x, 0 < w x) {m : ℝ} (hm : 0 < m)
    (hwm : ∀ x, m ≤ w x) {lam : ℝ} (hlam : 0 < lam) (M : ExtMetric X)
    (hM : M = (Dh.weighted w hw hpos).scale lam hlam) {K : Set X} (x y : K) (γ : ℝ → X)
    (hγK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) (hγ0 : γ 0 = x) (hγ1 : γ 1 = y) {L' : ℝ≥0}
    (hspeed : Appendix.MetricSpeedBound (fun a b => M (a, b)) γ L' 0 1)
    (hL' : (L' : ℝ≥0∞) = M.internal K (x, y)) :
    Dh.IsCurve γ 0 1 ∧ Dh.weightedLen w γ 0 1 = Dh.weightedDistOn w K (x, y) := by
  set W := Dh.weighted w hw hpos with hWdef
  have hlm : 0 < lam * m := mul_pos hlam hm
  have hMW : ∀ a b, M (a, b) = ENNReal.ofReal lam * W (a, b) := by
    intro a b; rw [hM, ExtMetric.scale_apply]
  have hmW : ∀ a b, ENNReal.ofReal m * Dh (a, b) ≤ W (a, b) := by
    intro a b
    have hc := Dh.weightedDistOn_const univ hm ⟨a, mem_univ _⟩ ⟨b, mem_univ _⟩
    rw [Dh.internal_univ hlen] at hc
    calc ENNReal.ofReal m * Dh (a, b) = Dh.weightedDistOn (fun _ => m) univ (a, b) := hc.symm
      _ ≤ Dh.weightedDistOn w univ (a, b) := Dh.weightedDistOn_mono_weight univ (fun z _ => hwm z) _
      _ = W (a, b) := rfl
  -- `D`-Lipschitz bound from the `M`-speed bound
  have hDle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Dh (γ s, γ t) ≤ ENNReal.ofReal (L' / (lam * m) * dist s t) := by
    intro s hs t ht
    have h1 : ENNReal.ofReal (lam * m) * Dh (γ s, γ t) ≤ ENNReal.ofReal (L' * dist s t) := by
      calc ENNReal.ofReal (lam * m) * Dh (γ s, γ t)
          = ENNReal.ofReal lam * (ENNReal.ofReal m * Dh (γ s, γ t)) := by
            rw [ENNReal.ofReal_mul hlam.le, mul_assoc]
        _ ≤ ENNReal.ofReal lam * W (γ s, γ t) := mul_le_mul' le_rfl (hmW _ _)
        _ = M (γ s, γ t) := (hMW _ _).symm
        _ ≤ ENNReal.ofReal (L' * dist s t) := hspeed s hs t ht
    have h0 : ENNReal.ofReal (lam * m) ≠ 0 := (ENNReal.ofReal_pos.mpr hlm).ne'
    have hT : ENNReal.ofReal (lam * m) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2 : Dh (γ s, γ t) ≤ ENNReal.ofReal (L' * dist s t) / ENNReal.ofReal (lam * m) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hT), mul_comm]; exact h1
    rw [← ENNReal.ofReal_div_of_pos hlm] at h2
    calc Dh (γ s, γ t) ≤ ENNReal.ofReal (L' * dist s t / (lam * m)) := h2
      _ = ENNReal.ofReal (L' / (lam * m) * dist s t) := by congr 1; ring
  have hlip : LipschitzOnWith (Real.toNNReal (L' / (lam * m))) (Dh.pt ∘ γ) (Icc 0 1) := by
    intro s hs t ht
    have := hDle s hs t ht
    calc edist ((Dh.pt ∘ γ) s) ((Dh.pt ∘ γ) t) = Dh (γ s, γ t) := rfl
      _ ≤ ENNReal.ofReal (L' / (lam * m) * dist s t) := this
      _ = (Real.toNNReal (L' / (lam * m)) : ℝ≥0∞) * edist s t := by
          rw [edist_dist, ENNReal.ofReal_mul (by positivity)]; rfl
  have hcurve : Dh.IsCurve γ 0 1 := ⟨zero_le_one, hlip.continuousOn⟩
  refine ⟨hcurve, le_antisymm ?_ ?_⟩
  · -- the weighted length is at most the weighted constrained distance
    have hWlen : Dh.weightedLen w γ 0 1 = W.len γ 0 1 :=
      (Dh.len_weighted w hw hpos hcurve.2).symm
    have hMlen : M.len γ 0 1 = ENNReal.ofReal lam * W.len γ 0 1 := by
      rw [hM, ExtMetric.len_scale]
    have hMle : M.len γ 0 1 ≤ (L' : ℝ≥0∞) := by
      rw [S14.len_eq_curveLengthWith]
      have := hspeed.curveLength_le
      rw [sub_zero, mul_one, ENNReal.ofReal_coe_nnreal] at this
      exact this
    have hMint : M.internal K (x, y) = ENNReal.ofReal lam * Dh.weightedDistOn w K (x, y) := by
      rw [hM, ExtMetric.internal_scale, Dh.internal_weighted w hw hpos]
    have h0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
    have hT : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hWlen]
    refine (ENNReal.mul_le_mul_iff_right h0 hT).mp ?_
    rw [← hMlen, ← hMint, ← hL']
    exact hMle
  · have h := Dh.weightedDistOn_le_weightedLen w K hcurve (fun t ht => hγK t ht)
    rwa [hγ0, hγ1] at h

/-- **The selector relation is nonempty** (constrained attainment, SV-21.7): for an
`LSCMetric` `M` on `Space d`, compact `K` and `x ≠ y` in `K` with `M[K](x,y) < ∞`, there is a
continuous code from `x` to `y` in `K` with `M`-speed `≤ M[K](x,y)` — a member of the selector
relation at any field where the rule is `M`. Euclidean continuity of the extracted curve
comes from its `M`-Lipschitz bound and compactness (A.2,
`continuous_ambient_of_compact_range`). -/
theorem exists_constrained_code {d : ℕ} (M : LSCMetric (Space d)) {K : Set (Space d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space d) ≠ y)
    (hfin : M.toExtMetric.internal K (x, y) < ⊤) :
    ∃ code : C(unitInterval, Space d), 0 < (M.toExtMetric.internal K (x, y)).toNNReal ∧
      code 0 = x ∧ code 1 = y ∧ (∀ t, code t ∈ K) ∧
      Appendix.MetricSpeedBound (fun a b => M.toExtMetric (a, b)) (ContinuousMap.IccExtendCM code)
        (M.toExtMetric.internal K (x, y)).toNNReal 0 1 := by
  set Lint := M.toExtMetric.internal K (x, y) with hLint
  have hset : s21SetDist M.toExtMetric K {(x : Space d)} {(y : Space d)} = Lint := by
    simp only [s21SetDist, iInf_singleton]
    rfl
  obtain ⟨P, hP0, hP1, hspeed⟩ := s21_exists_constrained_minimizing_path M hK isClosed_singleton
    isClosed_singleton (singleton_subset_iff.mpr x.2) (singleton_subset_iff.mpr y.2)
    (by rw [hset]; exact hfin)
  rw [hset] at hspeed
  -- Euclidean continuity of the extracted curve
  let f : unitInterval → Appendix.TestedMetricSpace (lscEMetric M) :=
    fun t => Appendix.testedPoint (lscEMetric M) (P t : Space d)
  have hflip : LipschitzWith Lint.toNNReal f := by
    intro s t
    change M ((P s : Space d), (P t : Space d)) ≤ _
    rw [ENNReal.coe_toNNReal hfin.ne]
    exact hspeed s t
  have hcont : Continuous fun t => Appendix.ambientPoint (f t) :=
    Appendix.continuous_ambient_of_compact_range (lscEMetric M) M.lowerSemicontinuous hK
      (fun t => (P t).2) hflip.continuous
  let code : C(unitInterval, Space d) := ⟨fun t => (P t : Space d), hcont⟩
  have hpos : 0 < Lint.toNNReal := by
    have hle : M.toExtMetric ((x : Space d), y) ≤ Lint := M.toExtMetric.le_internal K (x, y)
    have hne : M.toExtMetric ((x : Space d), y) ≠ 0 := fun h0 =>
      hxy ((M.toExtMetric.eq_zero_iff _ _).mp h0)
    exact ENNReal.toNNReal_pos (ne_bot_of_le_ne_bot hne hle) hfin.ne
  refine ⟨code, hpos, (mem_singleton_iff.mp hP0 : _), (mem_singleton_iff.mp hP1 : _),
    fun t => (P t).2, ?_⟩
  intro s hs t ht
  rw [ContinuousMap.IccExtendCM_of_mem hs, ContinuousMap.IccExtendCM_of_mem ht]
  change M ((P ⟨s, hs⟩ : Space d), (P ⟨t, ht⟩ : Space d)) ≤ _
  calc M ((P ⟨s, hs⟩ : Space d), (P ⟨t, ht⟩ : Space d)) ≤ Lint * edist (⟨s, hs⟩ : unitInterval) ⟨t, ht⟩ :=
        hspeed _ _
    _ = ENNReal.ofReal ((Lint.toNNReal : ℝ) * dist s t) := by
        rw [Subtype.edist_eq, edist_dist, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hfin.ne]

end PositiveQMetric

#print axioms PositiveQMetric.s18_measurableSet_constrainedGeodesic
#print axioms PositiveQMetric.s18_exists_constrained_selector
#print axioms PositiveQMetric.hsel_of_constantSpeed
#print axioms PositiveQMetric.exists_constrained_code
