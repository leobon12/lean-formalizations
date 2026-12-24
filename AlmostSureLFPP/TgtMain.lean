import AlmostSureLFPP.SkelC7
import SupercriticalLQGUniqueness.B2.Strong.WeakOfStrong
import SupercriticalLQGUniqueness.Uniqueness.TwoScale.Transfer.Transfer
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.FieldTranslations
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.PathInfimum.PathInf

/-!
# Step C13: the sixth clause of the planar weak metric from the comparison with a strong metric

`𝓓` is strong, so its crossing and surrounding costs at the radius `r`, divided by `r^{ψq}e^{ψ h_r(0)}`, are tight together with their inverses (`tightness_of_strong`). A cost is an infimum of distances or of lengths of curves, so `C⁻¹𝓓 ≤ 𝓔 ≤ C𝓓` gives the same for `𝓔`.
Two transfers are needed. The hypothesis is about a field on `ℝ²` with sphere average `0`; the clause is about fields on `ℂ` with circle average `0` in the sense of the planar library: subtract the circle average, both metrics get the same factor (`comp_pin`).
The clause is for every such field on every probability space, the hypothesis for one: the normalized costs are measurable functions of the field and the law of the field is unique (`tight_law`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF)
open LQGMetric (DistC addConst circleAvg IsGFFPlusCont)
open SupercriticalLQGUniqueness (EuclideanAnnulus IsTwoSidedTight IsCircleAverage IsNormalizedWholePlaneGFF acrossDist aroundDist)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Tgt

/-! ### Tightness -/

/-- Two-sided tightness passes to a family which is comparable up to a constant. -/
theorem tight_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : ι → Ω → ℝ≥0∞} {C : ℝ} (hC : 0 < C) (hU : IsTwoSidedTight P U) (hV : ∀ i, AEMeasurable (V i) P)
    (h : ∀ i, ∀ᵐ ω ∂P, V i ω ≤ ENNReal.ofReal C * U i ω ∧ U i ω ≤ ENNReal.ofReal C * V i ω) : IsTwoSidedTight P V := by
  refine ⟨hV, fun ε hε => ?_⟩
  obtain ⟨M, hM, H⟩ := hU.2 ε hε
  refine ⟨C * M, mul_pos hC hM, fun i => ⟨(measure_mono_ae ?_).trans (H i).1, (measure_mono_ae ?_).trans (H i).2⟩⟩
  · filter_upwards [h i] with ω hω (h1 : ENNReal.ofReal (C * M) < V i ω)
    show ENNReal.ofReal M < U i ω
    by_contra h2
    refine absurd h1 (not_lt.2 (hω.1.trans ?_))
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right (not_lt.1 h2) _
  · filter_upwards [h i] with ω hω (h1 : V i ω < ENNReal.ofReal (C * M)⁻¹)
    show U i ω < ENNReal.ofReal M⁻¹
    have h2 : ENNReal.ofReal C * V i ω < ENNReal.ofReal C * ENNReal.ofReal (C * M)⁻¹ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top h1
    rw [← ENNReal.ofReal_mul hC.le, mul_inv, mul_inv_cancel_left₀ hC.ne'] at h2
    exact hω.2.trans_lt h2

/-- Two-sided tightness of functions of the field depends only on the law of the field. -/
theorem tight_law {Ω Ω' ι X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] {P : Measure Ω} {P' : Measure Ω'} {g : Ω → X} {g' : Ω' → X} (hg : Measurable g) (hg' : Measurable g') (hlaw : P.map g = P'.map g')
    {Y : ι → X → ℝ≥0∞} (hY : ∀ i, Measurable (Y i)) {V : ι → Ω' → ℝ≥0∞} (hV : ∀ i, V i =ᵐ[P'] fun ω => Y i (g' ω)) (h : IsTwoSidedTight P fun i ω => Y i (g ω)) : IsTwoSidedTight P' V := by
  have key : ∀ i, ∀ S : Set ℝ≥0∞, MeasurableSet S → P' {ω | V i ω ∈ S} = P {ω | Y i (g ω) ∈ S} := fun i S hS => by
    have h1 : P' {ω | V i ω ∈ S} = P' (g' ⁻¹' (Y i ⁻¹' S)) := measure_congr <| by
      filter_upwards [hV i] with ω hω
      exact congrArg (· ∈ S) hω
    rw [h1, ← Measure.map_apply hg' (hY i hS), ← hlaw, Measure.map_apply hg (hY i hS)]
    rfl
  refine ⟨fun i => ((hY i).comp hg').aemeasurable.congr (hV i).symm, fun ε hε => ?_⟩
  obtain ⟨M, hM, H⟩ := h.2 ε hε
  exact ⟨M, hM, fun i => ⟨(key i (Ioi _) measurableSet_Ioi).trans_le (H i).1, (key i (Iio _) measurableSet_Iio).trans_le (H i).2⟩⟩

/-! ### The costs are comparable -/

/-- `E ≤ C D` for all pairs of points of the plane -/
def Le2 (C : ℝ) (D E : SupercriticalLQGUniqueness.LSCMetric) : Prop := ∀ x y : ℂ, E (x, y) ≤ ENNReal.ofReal C * D (x, y)

theorem across_le {C : ℝ} (hC : 0 < C) {D E : SupercriticalLQGUniqueness.LSCMetric} (h : Le2 C D E) (A : EuclideanAnnulus) : acrossDist E A ≤ ENNReal.ofReal C * acrossDist D A := by
  unfold acrossDist
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top]
  exact iInf_mono fun x => iInf_mono fun _ => iInf_mono fun y => iInf_mono fun _ => h x y

theorem around_le {C : ℝ} (hC : 0 < C) {D E : SupercriticalLQGUniqueness.LSCMetric} (h : Le2 C D E) (A : EuclideanAnnulus) : aroundDist E A ≤ ENNReal.ofReal C * aroundDist D A :=
  SupercriticalLQGUniqueness.Uniqueness.TwoScale.Transfer.aroundDist_le_mul_of_allPairs_le D E C.toNNReal (Real.toNNReal_pos.2 hC) h A

/-! ### The field with circle average zero -/

theorem plusCont_of_plane {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : Ω → DistC} (hk : LQGMetric.IsWholePlaneGFF k P) : IsGFFPlusCont k P := by
  refine ⟨hk.measurable, 0, measurable_const, ?_⟩
  have e : (fun ω => k ω - LQGMetric.ofCont ((0 : Ω → C(ℂ, ℝ)) ω)) = k := funext fun ω => by
    change k ω - Distribution.ofFun ⊤ (0 : ℂ → ℝ) volume ⊤ = k ω
    rw [Distribution.ofFun_zero, sub_zero]
  exact (congrArg (fun k => LQGMetric.IsWholePlaneGFF k P) e).mpr hk

/-- `h ∘ A` minus its average over the unit circle -/
def pin (h : Distribution 2) : DistC := addConst (toPlane h) (-circleAvg (toPlane h) 1 0)

theorem pin_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) : IsNormalizedWholePlaneGFF (fun ω => pin (h ω)) P := by
  have hg := ST.isWholePlaneGFF_toPlane hh.1
  have hc : Measurable fun ω => -circleAvg (toPlane (h ω)) 1 0 := ((LQGMetric.measurable_circleAvg_left 1 0).comp hg.measurable).neg
  refine SupercriticalLQGUniqueness.isNormalizedWholePlaneGFF_iff_old.mpr ⟨hg.addConst hc, ?_⟩
  filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero hg] with ω hω
  exact (hω _).trans (add_neg_cancel _)

/-- The comparison passes from `h` to `pin h`: both metrics get the factor `e^{ψc}`. -/
theorem comp_pin {ψ C : ℝ} {𝓓 𝓔 : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : Skel.WeakCore ψ 𝓓) (hE : Skel.WeakCore ψ 𝓔) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P)
    (hc : ∀ᵐ ω ∂P, Skel.Comp2 C (ofPlane 𝓓 (h ω)) (ofPlane 𝓔 (h ω))) : ∀ᵐ ω ∂P, Le2 C (𝓓 (pin (h ω))) (𝓔 (pin (h ω))) ∧ Le2 C (𝓔 (pin (h ω))) (𝓓 (pin (h ω))) := by
  have hg := ST.isGFFPlusCont_toPlane hh
  have scale : ∀ {F : DistC → SupercriticalLQGUniqueness.LSCMetric}, Skel.WeakCore ψ F → ∀ᵐ ω ∂P, ∀ p : ℂ × ℂ, F (pin (h ω)) p = ENNReal.ofReal (Real.exp (ψ * -circleAvg (toPlane (h ω)) 1 0)) * F (toPlane (h ω)) p := fun hF => by
    filter_upwards [hF.2.1 P _ hg, hF.2.2.2.1 P _ hg] with ω h1 h2 p
    have h3 := congrFun (h2 (ContinuousMap.const ℂ (-circleAvg (toPlane (h ω)) 1 0))) p
    rw [SupercriticalLQGUniqueness.weylScale_const _ _ _ h1] at h3
    exact h3.symm
  filter_upwards [scale hD, scale hE, hc] with ω h1 h2 h3
  have h4 : ∀ x y : ℂ, 𝓔 (toPlane (h ω)) (x, y) ≤ ENNReal.ofReal C * 𝓓 (toPlane (h ω)) (x, y) ∧ 𝓓 (toPlane (h ω)) (x, y) ≤ ENNReal.ofReal C * 𝓔 (toPlane (h ω)) (x, y) := fun x y => by
    have h5 := h3 (planeIso x, planeIso y)
    change (𝓔 (toPlane (h ω))).1 (planeIso.symm (planeIso x), planeIso.symm (planeIso y)) ≤ ENNReal.ofReal C * (𝓓 (toPlane (h ω))).1 (planeIso.symm (planeIso x), planeIso.symm (planeIso y)) ∧
      (𝓓 (toPlane (h ω))).1 (planeIso.symm (planeIso x), planeIso.symm (planeIso y)) ≤ ENNReal.ofReal C * (𝓔 (toPlane (h ω))).1 (planeIso.symm (planeIso x), planeIso.symm (planeIso y)) at h5
    rwa [planeIso.symm_apply_apply, planeIso.symm_apply_apply] at h5
  constructor <;> intro x y <;> rw [h1, h2, mul_left_comm]
  · exact mul_le_mul_right (h4 x y).1 _
  · exact mul_le_mul_right (h4 x y).2 _

/-! ### The sixth clause -/

/-- `r^{-ψq} e^{-ψ g_r(0)}` -/
def unit (ψ q : ℝ) (r : Ioi (0 : ℝ)) (g : DistC) : ℝ≥0∞ := ENNReal.ofReal ((r : ℝ) ^ (-(ψ * q)) * Real.exp (-(ψ * circleAvg g r 0)))

theorem measurable_unit (ψ q : ℝ) (r : Ioi (0 : ℝ)) : Measurable (unit ψ q r) :=
  ((((LQGMetric.measurable_circleAvg_left (r : ℝ) 0).const_mul ψ).neg.exp).const_mul _).ennreal_ofReal

/-- **One cost** `F` (crossing or surrounding): tightness for `𝓓` gives tightness for `𝓔`, for every normalized field `h'`. -/
theorem tight_cost {ψ q C : ℝ} (hC : 0 < C) {𝓓 𝓔 : DistC → SupercriticalLQGUniqueness.LSCMetric} (hE : Measurable 𝓔) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {g : Ω → DistC} {h' : Ω' → DistC} (hg : IsNormalizedWholePlaneGFF g P) (hh' : IsNormalizedWholePlaneGFF h' P') (hc : ∀ᵐ ω ∂P, Le2 C (𝓓 (g ω)) (𝓔 (g ω)) ∧ Le2 C (𝓔 (g ω)) (𝓓 (g ω)))
    {a : Ioi (0 : ℝ) → Ω' → ℝ} (ha : ∀ r, ∀ᵐ ω ∂P', IsCircleAverage (h' ω) r 0 (a r ω)) (F : SupercriticalLQGUniqueness.LSCMetric → EuclideanAnnulus → ℝ≥0∞) (hF : ∀ A, Measurable fun D => F D A)
    (hle : ∀ {D E}, Le2 C D E → ∀ A, F E A ≤ ENNReal.ofReal C * F D A) (B : Ioi (0 : ℝ) → EuclideanAnnulus) (hT : IsTwoSidedTight P fun r ω => unit ψ q r (g ω) * F (𝓓 (g ω)) (B r)) :
    IsTwoSidedTight P' fun (r : Ioi (0 : ℝ)) ω => ENNReal.ofReal ((r : ℝ) ^ (-(ψ * q)) * Real.exp (-(ψ * a r ω))) * F (𝓔 (h' ω)) (B r) := by
  have hm : ∀ r, Measurable fun k : DistC => unit ψ q r k * F (𝓔 k) (B r) := fun r => (measurable_unit ψ q r).mul ((hF _).comp hE)
  refine tight_law (Y := fun r k => unit ψ q r k * F (𝓔 k) (B r)) hg.1.measurable hh'.1.measurable (SupercriticalLQGUniqueness.map_eq_of_candidate_normalized hg hh') hm (fun r => ?_) (tight_comp hC hT (fun r => ((hm r).comp hg.1.measurable).aemeasurable) fun r => ?_)
  · filter_upwards [ha r, SupercriticalLQGUniqueness.ae_isCircleAverage_old hh'.1 r 0] with ω h1 h2
    simp only [unit, SupercriticalLQGUniqueness.B2.Strong.circleAverage_eq h1 h2]
  · filter_upwards [hc] with ω hω
    constructor <;> rw [mul_left_comm]
    · exact mul_le_mul_right (hle hω.1 _) _
    · exact mul_le_mul_right (hle hω.2 _) _

/-- **Step C13.** -/
theorem main : Skel.StC13 := by
  intro ψ hψ q C 𝓓 𝓔 hD hE hC Ω _ P _ h hh hc
  have hC0 : 0 < C := one_pos.trans_le hC
  have hDw := SupercriticalLQGUniqueness.B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric hD
  have hDc : Skel.WeakCore ψ 𝓓 := ⟨hDw.1, hDw.2.1, hDw.2.2.1, hDw.2.2.2.1, hDw.2.2.2.2.1⟩
  have hg := pin_normalized hh
  have hcp := comp_pin hDc hE hh hc
  refine ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2, fun {Ω'} _ P' _ h' hh' a ha A => ?_⟩
  obtain ⟨h1, h2⟩ := SupercriticalLQGUniqueness.B2.Strong.tightness_of_strong hD P _ hg (fun r ω => circleAvg (pin (h ω)) r 0) (fun r => SupercriticalLQGUniqueness.ae_isCircleAverage_old hg.1 r 0) A
  exact ⟨tight_cost hC0 hE.1 hg hh' hcp ha acrossDist SupercriticalLQGUniqueness.Uniqueness.Toolkit.PathInfimum.measurable_acrossDist (across_le hC0) (fun r => A.dilate r r.2) h1,
    tight_cost hC0 hE.1 hg hh' hcp ha aroundDist SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36.measurable_aroundDist_fixed (around_le hC0) (fun r => A.dilate r r.2) h2⟩

end AlmostSureLFPP.Tgt
