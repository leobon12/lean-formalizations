import ConformalDimension.Planar.Field
import ConformalDimension.ConfDimAPI.Invariance
import HigherDimLQGMetric.Metric.WeylBasic
import HigherDimLQGMetric.Frozen.ContMetricInternal
import HigherDimLQGMetric.Frozen.ContMetricIsLength
import LQGMetric.Metric.WeylScaling
import LQGMetric.Metric.InternalOps

/-!
# Transport of continuous metrics from `ℂ` to `ℝ²` (packet PD4, items (c) and blueprint D §3.4 item 6)

`toR2Metric : LQGMetric.ContMetric → HigherDimLQGMetric.ContMetric 2` (the map `M` of the blueprint),
`M(D)(x, y) = D(e⁻¹ x, e⁻¹ y)` with `e = cToR2`. Then:

* `M` is continuous for the compact-open topologies (precomposition with `e⁻¹ × e⁻¹`), hence measurable
  (`measurable_toR2Metric`);
* `e : (ℂ, D) → (ℝ², M D)` is an isometric equivalence (`isoSpace`), so **item (c)**:
  `confDim (M D).Space = confDim D.Space` (`confDim_toR2Metric`, from PD1's `confDim_congr`);
* lengths, length spaces, internal metrics and unit-speed parametrizations are invariant under isometric equivalences,
  hence `IsLength` transfers (`isLength_toR2Metric`), `(M D)(x, y; U) = D(e⁻¹x, e⁻¹y; e⁻¹U)`
  (`internal_toR2Metric`) and `(e^{ξ f}·M D)(x, y) = (e^{ξ f∘e}·D)(e⁻¹x, e⁻¹y)` (`weylScale_toR2Metric`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ConformalDimension.Planar

open HigherDimLFPP (Rd cToR2 norm_cToR2_symm_sub)
open LQGMetric.MetricGeometry

/-! ### General facts on isometric equivalences -/

section General

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Unit speed is a property of the distances along the curve. -/
theorem hasUnitSpeedOn_of_edist_eq {F : ℝ → X} {G : ℝ → Y} {S : Set ℝ}
    (h : ∀ s t, edist (F s) (F t) = edist (G s) (G t)) (hG : HasUnitSpeedOn G S) : HasUnitSpeedOn F S :=
  fun x hx y hy => (eVariationOn_eq_mul_of_edist (F := F) (G := G) (c := 1)
    (fun s t => by rw [one_mul]; exact h s t) _).trans (by rw [one_mul]; exact hG hx hy)

/-- Being a length space is invariant under isometric equivalences. -/
theorem isLengthSpace_of_isometryEquiv (e : X ≃ᵢ Y) (hX : IsLengthSpace X) : IsLengthSpace Y := by
  intro x y ε hε
  obtain ⟨γ, hγ⟩ := hX (e.symm x) (e.symm y) ε hε
  refine ⟨(γ.map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm, ?_⟩
  have h1 : pathLength ((γ.map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm) =
      pathLength γ := by
    show pathLength (γ.map e.continuous) = pathLength γ
    rw [pathLength_map_of_edist_eq (c := 1) (fun a b => by rw [one_mul, e.edist_eq]) e.continuous γ, one_mul]
  rw [h1]
  calc pathLength γ ≤ edist (e.symm x) (e.symm y) + ENNReal.ofReal ε := hγ
    _ = edist x y + ENNReal.ofReal ε := by rw [e.symm.edist_eq]

end General

/-! ### The metric map `M` -/

/-- `e⁻¹ × e⁻¹ : ℝ² × ℝ² → ℂ × ℂ`. -/
def pairSymm : C(Rd 2 × Rd 2, ℂ × ℂ) := ⟨fun p => (cToR2.symm p.1, cToR2.symm p.2), by fun_prop⟩

theorem isContinuousMetric_comp_pairSymm (D : LQGMetric.ContMetric) :
    HigherDimLQGMetric.IsContinuousMetric (D.1.comp pairSymm) where
  self_eq_zero x := D.2.self_eq_zero _
  eq_of_eq_zero x y h := cToR2.symm.injective (D.2.eq_of_eq_zero _ _ h)
  symm x y := D.2.symm _ _
  triangle x y z := D.2.triangle _ _ _
  euclidean_of_small x ε hε := by
    obtain ⟨δ, hδ, h⟩ := D.2.euclidean_of_small (cToR2.symm x) ε hε
    exact ⟨δ, hδ, fun y hy => by rw [← norm_cToR2_symm_sub]; exact h _ hy⟩

/-- **The metric map `M`**: `M(D)(x, y) = D(e⁻¹ x, e⁻¹ y)`. -/
def toR2Metric (D : LQGMetric.ContMetric) : HigherDimLQGMetric.ContMetric 2 :=
  ⟨D.1.comp pairSymm, isContinuousMetric_comp_pairSymm D⟩

theorem toR2Metric_apply (D : LQGMetric.ContMetric) (x y : Rd 2) :
    (toR2Metric D).1 (x, y) = D.1 (cToR2.symm x, cToR2.symm y) := rfl

theorem continuous_toR2Metric : Continuous toR2Metric :=
  Continuous.subtype_mk ((ContinuousMap.continuous_precomp pairSymm).comp continuous_subtype_val) _

theorem measurable_toR2Metric : Measurable toR2Metric :=
  Measurable.subtype_mk ((ContinuousMap.continuous_precomp pairSymm).measurable.comp measurable_subtype_coe)

/-- **`e` is an isometry** `(ℂ, D) → (ℝ², M D)`. -/
def isoSpace (D : LQGMetric.ContMetric) : D.Space ≃ᵢ (toR2Metric D).Space where
  toFun z := (cToR2 z : Rd 2)
  invFun x := (cToR2.symm x : ℂ)
  left_inv z := cToR2.symm_apply_apply z
  right_inv x := cToR2.apply_symm_apply x
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    show D.1 (cToR2.symm (cToR2 z), cToR2.symm (cToR2 w)) = D.1 (z, w)
    exact congrArg D.1 (Prod.ext (cToR2.symm_apply_apply z) (cToR2.symm_apply_apply w))

theorem isoSpace_apply (D : LQGMetric.ContMetric) (z : ℂ) : isoSpace D (D.pt z) = (toR2Metric D).pt (cToR2 z) :=
  rfl

theorem isoSpace_symm_apply (D : LQGMetric.ContMetric) (x : Rd 2) :
    (isoSpace D).symm ((toR2Metric D).pt x) = D.pt (cToR2.symm x) :=
  rfl

/-- **Item (c).** `Cdim(ℝ², M D) = Cdim(ℂ, D)`. -/
theorem confDim_toR2Metric (D : LQGMetric.ContMetric) : confDim (toR2Metric D).Space = confDim D.Space :=
  (confDim_congr (isoSpace D)).symm

theorem edist_toR2Metric_pt (D : LQGMetric.ContMetric) (x y : Rd 2) :
    edist ((toR2Metric D).pt x) ((toR2Metric D).pt y) = edist (D.pt (cToR2.symm x)) (D.pt (cToR2.symm y)) := by
  rw [edist_dist, edist_dist]
  rfl

theorem edist_toR2Metric_pt_cToR2 (D : LQGMetric.ContMetric) (z w : ℂ) :
    edist ((toR2Metric D).pt (cToR2 z)) ((toR2Metric D).pt (cToR2 w)) = edist (D.pt z) (D.pt w) := by
  rw [edist_toR2Metric_pt, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-! ### Transfer of the metric notions -/

/-- `(ℝ², M D)` is a length space iff `(ℂ, D)` is (direction used: `⇐`). -/
theorem isLength_toR2Metric {D : LQGMetric.ContMetric} (hD : D.IsLength) : (toR2Metric D).IsLength :=
  isLengthSpace_of_isometryEquiv (isoSpace D) hD

/-- Internal metrics: `(M D)(x, y; U) = D(e⁻¹ x, e⁻¹ y; e⁻¹ U)`. -/
theorem internal_toR2Metric (D : LQGMetric.ContMetric) (U : Set (Rd 2)) (x y : Rd 2) :
    (toR2Metric D).internal U x y = D.internal (cToR2 ⁻¹' U) (cToR2.symm x) (cToR2.symm y) := by
  have key := internalEDist_image_of_edist_eq (isoSpace D).toEquiv one_ne_zero ENNReal.one_ne_top
    (fun a b => by rw [one_mul]; exact (isoSpace D).edist_eq a b) (D.pt '' (cToR2 ⁻¹' U))
    (D.pt (cToR2.symm x)) (D.pt (cToR2.symm y))
  rw [one_mul] at key
  have hset : (isoSpace D).toEquiv '' (D.pt '' (cToR2 ⁻¹' U)) = (toR2Metric D).pt '' U := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨cToR2 z, hz, rfl⟩
    · rintro ⟨x', hx', rfl⟩
      refine ⟨D.pt (cToR2.symm x'), ⟨cToR2.symm x', ?_, rfl⟩, ?_⟩
      · show cToR2 (cToR2.symm x') ∈ U
        rwa [LinearIsometryEquiv.apply_symm_apply]
      · show (toR2Metric D).pt (cToR2 (cToR2.symm x')) = (toR2Metric D).pt x'
        rw [LinearIsometryEquiv.apply_symm_apply]
  have hx : (isoSpace D).toEquiv (D.pt (cToR2.symm x)) = (toR2Metric D).pt x := by
    show (toR2Metric D).pt (cToR2 (cToR2.symm x)) = (toR2Metric D).pt x
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hy : (isoSpace D).toEquiv (D.pt (cToR2.symm y)) = (toR2Metric D).pt y := by
    show (toR2Metric D).pt (cToR2 (cToR2.symm y)) = (toR2Metric D).pt y
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hset, hx, hy] at key
  exact key

/-- Weyl scaling: `(e^{ξ f}·M D)(x, y) = (e^{ξ (f ∘ e)}·D)(e⁻¹ x, e⁻¹ y)`. -/
theorem weylScale_toR2Metric (ξ : ℝ) (f : C(Rd 2, ℝ)) (D : LQGMetric.ContMetric) (x y : Rd 2) :
    HigherDimLQGMetric.weylScale ξ f (toR2Metric D) x y =
      LQGMetric.weylScale ξ (f.comp eCM) D (cToR2.symm x) (cToR2.symm y) := by
  apply le_antisymm
  · unfold LQGMetric.weylScale
    refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun _ => le_iInf fun hu =>
      le_iInf fun h0 => le_iInf fun h1 => ?_
    have hu' : HasUnitSpeedOn ((toR2Metric D).pt ∘ fun t => cToR2 (P t)) (Icc 0 L) :=
      hasUnitSpeedOn_of_edist_eq (fun s t => edist_toR2Metric_pt_cToR2 D (P s) (P t)) hu
    refine (HigherDimLQGMetric.weylScale_le hL (continuousOn_of_hasUnitSpeedOn hu') hu'
      (by rw [h0, LinearIsometryEquiv.apply_symm_apply]) (by rw [h1, LinearIsometryEquiv.apply_symm_apply])).trans_eq ?_
    rfl
  · refine HigherDimLQGMetric.le_weylScale fun L P hL _ hu h0 h1 => ?_
    have hu' : HasUnitSpeedOn (D.pt ∘ fun t => cToR2.symm (P t)) (Icc 0 L) :=
      hasUnitSpeedOn_of_edist_eq (fun s t => (edist_toR2Metric_pt D (P s) (P t)).symm) hu
    have hle : LQGMetric.weylScale ξ (f.comp eCM) D (cToR2.symm x) (cToR2.symm y) ≤
        ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * (f.comp eCM) (cToR2.symm (P t)))) := by
      unfold LQGMetric.weylScale
      exact iInf_le_of_le L <| iInf_le_of_le (fun t => cToR2.symm (P t)) <| iInf_le_of_le hL <|
        iInf_le_of_le (continuousOn_of_hasUnitSpeedOn hu') <| iInf_le_of_le hu' <|
        iInf_le_of_le (congrArg cToR2.symm h0) <| iInf_le_of_le (congrArg cToR2.symm h1) le_rfl
    refine hle.trans_eq ?_
    simp only [ContinuousMap.comp_apply, eCM_apply, LinearIsometryEquiv.apply_symm_apply]

end ConformalDimension.Planar
