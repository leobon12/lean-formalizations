import ChargeContinuity.A5Proj
import PositiveQMetric.S17.PathTests
import HigherDimLQGMetric.Coord.RecoveryHelpers

/-!
# `StA5`, part 2: codes of paths; lengths and weighted lengths are Borel

A path is coded by `f : C([0,1], X)`; `C([0,1], X)` is Polish. `X` is `ℝ^d` or a closed subset. A random distance function is a family `δ z : X × X → [0,∞]`, lsc for each `z` and jointly measurable (`RDist`):
no triangle inequality is needed, so `δ` may be an `LSCMetric`, an element of `LSC(F × F)`, an internal or a weighted distance.

* `cLen δ f u v`, `cWLen δ w f u v`: length and weighted length of `f` between two times (partition sums as in the libraries; for a metric they are `ExtMetric.len`, `ExtMetric.weightedLen`, see `A5Met`);
* `measurable_cLen`, `measurable_cWLen`: Borel in everything at once: distance, weight, path AND the two times;
* `measurable_cWLen_on`: weights which are continuous only on an open set (weights which blow up at the boundary); the value is `∞` for paths which leave the set;
* `IsCode δ f ℓ`: `f` has constant speed `ℓ`; `measurableSet_isCode`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric HigherDimLQGMetric
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {Z X : Type*} [MeasurableSpace Z]

/-- the path as a function on `ℝ`, constant before `0` and after `1` -/
abbrev ext {X : Type*} [TopologicalSpace X] (f : C(I, X)) : ℝ → X := IccExtend zero_le_one f

/-- length of `f` between the times `u ≤ v` for the distance function `δ` -/
def cLen [TopologicalSpace X] (δ : X × X → ℝ≥0∞) (f : C(I, X)) (u v : ℝ) : ℝ≥0∞ := curveLengthWith (fun x y => δ (x, y)) (ext f) u v

/-- length with weight `w` -/
def cWLen [TopologicalSpace X] (δ : X × X → ℝ≥0∞) (w : X → ℝ) (f : C(I, X)) (u v : ℝ) : ℝ≥0∞ := weightedLengthWith (fun x y => δ (x, y)) w (ext f) u v

/-- **A random lsc distance function.** -/
structure RDist [TopologicalSpace X] [MeasurableSpace X] (δ : Z → X × X → ℝ≥0∞) : Prop where
  lsc : ∀ z, LowerSemicontinuous (δ z)
  meas : Measurable fun q : Z × (X × X) => δ q.1 q.2

/-- **`f` is a path of constant speed `ℓ`** on `[0,1]`. For a metric this is `len f s t = ℓ (t - s)` for `s ≤ t` (`IsCode.len_eq` in `A5Met`). -/
structure IsCode [TopologicalSpace X] (δ : X × X → ℝ≥0∞) (f : C(I, X)) (ℓ : ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  lip : ∀ s t : I, δ (f s, f t) ≤ ENNReal.ofReal (ℓ * |(s : ℝ) - t|)
  le_len : ENNReal.ofReal ℓ ≤ cLen δ f 0 1

section
variable [TopologicalSpace X] [MeasurableSpace X] {δ : Z → X × X → ℝ≥0∞}

theorem RDist.comp (h : RDist δ) {Z' : Type*} [MeasurableSpace Z'] {g : Z' → Z} (hg : Measurable g) : RDist fun z => δ (g z) :=
  ⟨fun z => h.lsc (g z), h.meas.comp ((hg.comp measurable_fst).prodMk measurable_snd)⟩

theorem RDist.apply (h : RDist δ) {x y : Z → X} (hx : Measurable x) (hy : Measurable y) : Measurable fun z => δ z (x z, y z) :=
  h.meas.comp (measurable_id.prodMk (hx.prodMk hy))

theorem weightedLengthWith_comp (δ : X → X → ℝ≥0∞) (w : X → ℝ) (P : ℝ → X) {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b)) (hm : MonotoneOn φ (Icc a b)) :
    weightedLengthWith δ w (P ∘ φ) a b = weightedLengthWith δ w P (φ a) (φ b) := by
  rw [weightedLengthWith, weightedLengthWith, ← partitionSup_comp hab hc hm]
  refine partitionSup_congr fun u v hu huv hv => ?_
  have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
  rw [infAlong_comp_monotoneOn huv (hc.mono hs) (hm.mono hs), curveLengthWith_comp_monotoneOn δ P huv (hc.mono hs) (hm.mono hs)]
end

section
variable [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {δ : Z → X × X → ℝ≥0∞} {f : Z → C(I, X)} {u v : Z → ℝ}

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_ext : Continuous fun q : C(I, X) × ℝ => ext q.1 q.2 := by
  have h : Continuous fun q : C(I, X) × ℝ => (q.1, projIcc (0 : ℝ) 1 zero_le_one q.2) := continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  exact continuous_eval.comp h

/-- **The position at a random time is Borel in the path and the time.** -/
theorem measurable_ext (hf : Measurable f) (hu : Measurable u) : Measurable fun z => ext (f z) (u z) :=
  continuous_ext.measurable.comp (hf.prodMk hu)

/-- **Length between two times is Borel in the distance, the path and the times.** -/
theorem measurable_cLen (hδ : RDist δ) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) : Measurable fun z => cLen (δ z) (f z) (u z) (v z) := by
  have h1 : (fun z => cLen (δ z) (f z) (u z) (v z)) = fun z => if u z ≤ v z then curveLengthWith (fun x y => δ z (x, y)) (fun t => ext (f z) (u z + t * (v z - u z))) 0 1 else 0 := by
    funext z
    split_ifs with h
    · have h2 := curveLengthWith_comp_monotoneOn (fun x y => δ z (x, y)) (ext (f z)) (φ := fun t => u z + t * (v z - u z)) zero_le_one (by fun_prop)
        fun s _ t _ hst => by have := mul_le_mul_of_nonneg_right hst (sub_nonneg.2 h); linarith
      simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h2
      exact h2.symm
    · exact curveLengthWith_of_lt (not_le.1 h)
  rw [h1]
  refine Measurable.ite (measurableSet_le hu hv) ?_ measurable_const
  refine Appendix.measurable_curveLength (fun z x y => δ z (x, y)) (fun z t => ext (f z) (u z + t * (v z - u z))) 0 1 hδ.lsc hδ.meas (fun z => ?_) fun t => ?_
  · exact (f z).continuous.Icc_extend'.comp (by fun_prop)
  · exact measurable_ext hf (by fun_prop)

/-- **Weighted length between two times is Borel in the distance, the weight, the path and the times.** The weight has to be continuous along the path. -/
theorem measurable_cWLen (hδ : RDist δ) {w : Z → X → ℝ} (hw : Measurable fun q : Z × X => w q.1 q.2) (hwc : ∀ z, Continuous fun t : I => w z (f z t)) (hf : Measurable f) (hu : Measurable u)
    (hv : Measurable v) : Measurable fun z => cWLen (δ z) (w z) (f z) (u z) (v z) := by
  have h1 : (fun z => cWLen (δ z) (w z) (f z) (u z) (v z)) =
      fun z => if u z ≤ v z then weightedLengthWith (fun x y => δ z (x, y)) (w z) (fun t => ext (f z) (u z + t * (v z - u z))) 0 1 else 0 := by
    funext z
    split_ifs with h
    · have h2 := weightedLengthWith_comp (fun x y => δ z (x, y)) (w z) (ext (f z)) (φ := fun t => u z + t * (v z - u z)) zero_le_one (by fun_prop)
        fun s _ t _ hst => by have := mul_le_mul_of_nonneg_right hst (sub_nonneg.2 h); linarith
      simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h2
      exact h2.symm
    · exact partitionSup_of_lt (not_le.1 h)
  rw [h1]
  refine Measurable.ite (measurableSet_le hu hv) ?_ measurable_const
  refine Appendix.measurable_weightedLength (fun z x y => δ z (x, y)) w (fun z t => ext (f z) (u z + t * (v z - u z))) 0 1 hδ.lsc hδ.meas (fun z => ?_) (fun t => ?_) (fun z => ?_) fun t => ?_
  · exact (f z).continuous.Icc_extend'.comp (by fun_prop)
  · exact measurable_ext hf (by fun_prop)
  · exact (hwc z).comp (continuous_projIcc.comp (by fun_prop : Continuous fun t : ℝ => u z + t * (v z - u z)))
  · exact hw.comp (measurable_id.prodMk (measurable_ext hf (by fun_prop)))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem measurableSet_mapsTo_open {U : Set X} (hU : IsOpen U) (hf : Measurable f) : MeasurableSet {z | ∀ t, f z t ∈ U} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := I) (isCompact_univ) hU).measurableSet.preimage hf
  convert h using 1
  ext z; simp [MapsTo]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem measurableSet_mapsTo_closed {F : Set X} (hF : IsClosed F) (hf : Measurable f) : MeasurableSet {z | ∀ t, f z t ∈ F} := by
  have h1 : IsClosed {g : C(I, X) | ∀ t, g t ∈ F} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => hF.preimage (continuous_eval_const t)
  exact h1.measurableSet.preimage hf

open Classical in
/-- **Weights which are continuous on an open set `U` only.** -/
theorem measurable_cWLen_on (hδ : RDist δ) {w : X → ℝ} {U : Set X} (hU : IsOpen U) (hw : ContinuousOn w U) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun z => if ∀ t, f z t ∈ U then cWLen (δ z) w (f z) (u z) (v z) else ∞ := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_mapsTo_open hU hf) ?_ ?_
  · have h1 : Measurable (U.indicator w) := by
      classical
      rw [← piecewise_eq_indicator]
      exact hw.measurable_piecewise continuous_const.continuousOn hU.measurableSet
    have h2 := measurable_cWLen (Z := {z | ∀ t, f z t ∈ U}) (δ := fun z => δ z) (f := fun z => f z) (u := fun z => u z) (v := fun z => v z) (w := fun _ => U.indicator w)
      (hδ.comp measurable_subtype_coe) (h1.comp measurable_snd) (fun z => ?_) (hf.comp measurable_subtype_coe) (hu.comp measurable_subtype_coe) (hv.comp measurable_subtype_coe)
    · convert h2 using 1
      funext z
      have hz : ∀ t, f z t ∈ U := z.2
      simp only [domRestrict_apply, hz, implies_true, ite_true]
      refine partitionSup_congr fun s t _ _ _ => ?_
      exact congrArg (· * _) (infAlong_congr (P := ext (f z)) (Q := ext (f z)) (w' := U.indicator w) fun r _ => (indicator_of_mem (hz _) w).symm)
    · have hz : ∀ t, f z t ∈ U := z.2
      have e : (fun t : I => U.indicator w (f z t)) = fun t => w (f z t) := funext fun t => indicator_of_mem (hz t) w
      rw [e]; exact hw.comp_continuous (f z).continuous hz
  · convert (measurable_const : Measurable fun _ : ({z | ∀ t, f z t ∈ U}ᶜ : Set Z) => (∞ : ℝ≥0∞)) using 1
    funext z
    exact ite_eq_right z.2

/-- **"`f` is a path of constant speed `ℓ`" is Borel in the distance, the path and the speed.** -/
theorem measurableSet_isCode (hδ : RDist δ) (hf : Measurable f) {ℓ : Z → ℝ} (hℓ : Measurable ℓ) : MeasurableSet {z | IsCode (δ z) (f z) (ℓ z)} := by
  have h2 := measurable_cLen hδ hf (measurable_const (a := (0 : ℝ))) (measurable_const (a := (1 : ℝ)))
  have h3 : ∀ s : I, Measurable fun z => f z s := fun s => (continuous_eval_const s).measurable.comp hf
  have e : {z | IsCode (δ z) (f z) (ℓ z)} = ({z | 0 ≤ ℓ z} ∩ {z | ENNReal.ofReal (ℓ z) ≤ cLen (δ z) (f z) 0 1}) ∩
      ⋂ (i : ℕ) (j : ℕ), {z | δ z (f z (denseSeq I i), f z (denseSeq I j)) ≤ ENNReal.ofReal (ℓ z * |(denseSeq I i : ℝ) - denseSeq I j|)} := by
    ext z
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h => ⟨⟨h.nonneg, h.le_len⟩, fun i j => h.lip _ _⟩, fun h => ⟨h.1.1, fun s t => ?_, h.1.2⟩⟩
    have h4 : IsClosed {p : I × I | δ z (f z p.1, f z p.2) ≤ ENNReal.ofReal (ℓ z * |(p.1 : ℝ) - p.2|)} := by
      have h5 := ((hδ.lsc z).comp (g := fun p : I × I => (f z p.1, f z p.2)) (by fun_prop)).isClosed_epigraph
      exact h5.preimage (f := fun p : I × I => (p, ENNReal.ofReal (ℓ z * |(p.1 : ℝ) - p.2|))) (continuous_id.prodMk (ENNReal.continuous_ofReal.comp (by fun_prop)))
    have h6 : DenseRange fun p : ℕ × ℕ => (denseSeq I p.1, denseSeq I p.2) := (denseRange_denseSeq I).prodMap (denseRange_denseSeq I)
    exact h4.closure_subset_iff.2 (range_subset_iff.2 fun p => h.2 p.1 p.2) (h6 (s, t))
  rw [e]
  refine ((measurableSet_le measurable_const hℓ).inter (measurableSet_le hℓ.ennreal_ofReal h2)).inter (.iInter fun i => .iInter fun j => ?_)
  exact measurableSet_le (hδ.apply (h3 _) (h3 _)) (by fun_prop)

end

end ChargeContinuity.A5
