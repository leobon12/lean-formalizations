import ConformalDimension.Planar.Strong
import LQGMetric.Statement.LQGMetric

/-!
# The reverse transport: strong exponential metrics on `ℝ²` are Gwynne–Miller metrics on `ℂ` (packet PR-RT2)

ConformalDimension transports a strong γ-LQG metric `D : 𝒟'(ℂ) → ContMetric(ℂ)` to `ℝ²`
(`ConformalDimension.Planar.transport D = M ∘ D ∘ T⁻¹`, `isStrongExpMetric_transport`). This file goes the other way:
for `E : 𝒟'(ℝ²) → ContMetric(ℝ²)`,
`untransport E := M⁻¹ ∘ E ∘ T : 𝒟'(ℂ) → ContMetric(ℂ)`, `(untransport E)_h(z, w) = E_{T h}(e z, e w)`
(`e = cToR2`), and

* `transport_untransport : transport (untransport E) = E` (and `untransport_transport`);
* `isStrongLQGMetric_untransport`: if `E` satisfies `IsStrongExpMetric 2 ξ_γ Q E` with `Q = 2/γ + γ/2`, then
  `untransport E` is a strong γ-LQG metric (`LQGMetric.IsStrongLQGMetric γ`), axiom by axiom (the inverse of
  `isStrongExpMetric_transport`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace SmallParameterAllDim.Planar

open HigherDimLFPP (Rd cToR2 norm_cToR2_sub)
open ConformalDimension.Planar
open LQGMetric.MetricGeometry

/-! ### The metric map `M⁻¹` -/

/-- `e × e : ℂ × ℂ → ℝ² × ℝ²`. -/
def pairE : C(ℂ × ℂ, Rd 2 × Rd 2) := ⟨fun p => (cToR2 p.1, cToR2 p.2), by fun_prop⟩

theorem isContinuousMetric_comp_pairE (D : HigherDimLQGMetric.ContMetric 2) :
    LQGMetric.IsContinuousMetric (D.1.comp pairE) where
  self_eq_zero x := D.2.self_eq_zero _
  eq_of_eq_zero x y h := cToR2.injective (D.2.eq_of_eq_zero _ _ h)
  symm x y := D.2.symm _ _
  triangle x y z := D.2.triangle _ _ _
  euclidean_of_small x ε hε := by
    obtain ⟨δ, hδ, h⟩ := D.2.euclidean_of_small (cToR2 x) ε hε
    exact ⟨δ, hδ, fun y hy => by rw [← norm_cToR2_sub]; exact h _ hy⟩

/-- **The metric map `M⁻¹`**: `M⁻¹(D)(z, w) = D(e z, e w)`. -/
def ofR2Metric (D : HigherDimLQGMetric.ContMetric 2) : LQGMetric.ContMetric :=
  ⟨D.1.comp pairE, isContinuousMetric_comp_pairE D⟩

theorem ofR2Metric_apply (D : HigherDimLQGMetric.ContMetric 2) (z w : ℂ) :
    (ofR2Metric D).1 (z, w) = D.1 (cToR2 z, cToR2 w) := rfl

theorem measurable_ofR2Metric : Measurable ofR2Metric :=
  Measurable.subtype_mk ((ContinuousMap.continuous_precomp pairE).measurable.comp measurable_subtype_coe)

@[simp]
theorem toR2Metric_ofR2Metric (D : HigherDimLQGMetric.ContMetric 2) : toR2Metric (ofR2Metric D) = D := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  show D.1 (cToR2 (cToR2.symm p.1), cToR2 (cToR2.symm p.2)) = D.1 p
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem ofR2Metric_toR2Metric (D : LQGMetric.ContMetric) : ofR2Metric (toR2Metric D) = D := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  show D.1 (cToR2.symm (cToR2 p.1), cToR2.symm (cToR2 p.2)) = D.1 p
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-! ### Distributions on open subsets of `ℂ` -/

/-- `e⁻¹⁻¹ V = e V ⊆ ℝ²` for an open `V ⊆ ℂ`. -/
def opensR (V : Opens ℂ) : Opens (Rd 2) :=
  ⟨cToR2.symm ⁻¹' (V : Set ℂ), V.isOpen.preimage cToR2.symm.continuous⟩

@[simp]
theorem mem_opensR {V : Opens ℂ} {x : Rd 2} : x ∈ opensR V ↔ cToR2.symm x ∈ V := Iff.rfl

theorem preimage_opensR (V : Opens ℂ) : cToR2 ⁻¹' (opensR V : Set (Rd 2)) = (V : Set ℂ) := by
  ext z
  show cToR2.symm (cToR2 z) ∈ V ↔ z ∈ V
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem preimage_opensR_subset (V : Opens ℂ) :
    cToR2.toContinuousLinearEquiv ⁻¹' (opensR V : Set (Rd 2)) ⊆ (V : Set ℂ) := fun z hz => by
  have h : cToR2.symm (cToR2 z) ∈ V := hz
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

/-- `φ ↦ φ ∘ e`, `𝓓(e V) → 𝓓(V)`. -/
def pullOn (V : Opens ℂ) : HigherDimLQGMetric.TestOn (opensR V) →L[ℝ] LQGMetric.TestOn V :=
  testComp cToR2.toContinuousLinearEquiv (preimage_opensR_subset V)

theorem pullOn_apply (V : Opens ℂ) (φ : HigherDimLQGMetric.TestOn (opensR V)) (z : ℂ) :
    pullOn V φ z = φ (cToR2 z) := rfl

/-- `T` on `𝒟'(V)`: `𝒟'(V) → 𝒟'(e V)`, `⟨k, φ⟩ ↦ ⟨k, φ ∘ e⟩`. -/
def toR2On (V : Opens ℂ) (k : LQGMetric.DistOn V) : HigherDimLQGMetric.DistOn (opensR V) :=
  k.comp (pullOn V)

theorem measurable_toR2On (V : Opens ℂ) : Measurable (toR2On V) :=
  HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => LQGMetric.measurable_distOn_apply (pullOn V φ)

/-- Restriction commutes with the transport: `(T h)|_{e V} = T_V (h|_V)`. -/
theorem restrictTo_toR2 (V : Opens ℂ) (h : LQGMetric.DistC) :
    HigherDimLQGMetric.restrictTo (opensR V) (toR2 h) = toR2On V (LQGMetric.restrictTo V h) := by
  ext φ
  show h (pullTest (HigherDimLQGMetric.testIncl (opensR V) φ)) = h (TestFunction.monoCLM ℝ (pullOn V φ))
  congr 1
  refine TestFunction.ext fun z => ?_
  rw [pullTest_apply, HigherDimLQGMetric.testIncl_apply, TestFunction.monoCLM_apply,
    ite_eq_left ⟨le_rfl, le_top⟩, pullOn_apply]

/-! ### Field operations under `T` -/

theorem toR2_add (h k : LQGMetric.DistC) : toR2 (h + k) = toR2 h + toR2 k := by
  ext φ
  rfl

theorem comp_eSymmCM_comp_eCM (f : C(ℂ, ℝ)) : (f.comp eSymmCM).comp eCM = f := by
  ext z
  simp only [ContinuousMap.comp_apply, eCM_apply, eSymmCM_apply, LinearIsometryEquiv.symm_apply_apply]

theorem toR2_addFun (h : LQGMetric.DistC) (f : C(ℂ, ℝ)) :
    toR2 (LQGMetric.addFun h f) = HigherDimLQGMetric.addFun (toR2 h) (f.comp eSymmCM) := by
  have : ofR2 (HigherDimLQGMetric.addFun (toR2 h) (f.comp eSymmCM)) = LQGMetric.addFun h f := by
    rw [ofR2_addFun, ofR2_toR2, comp_eSymmCM_comp_eCM]
  rw [← this, toR2_ofR2]

theorem toR2_addConst_affineComp {r : ℝ} (hr : r ≠ 0) (z : ℂ) (h : LQGMetric.DistC) (c : ℝ) :
    toR2 (LQGMetric.addConst (LQGMetric.affineComp r z h) c) =
      HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r (cToR2 z) (toR2 h)) c := by
  have : ofR2 (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r (cToR2 z) (toR2 h)) c) =
      LQGMetric.addConst (LQGMetric.affineComp r z h) c := by
    rw [ofR2_addConst, ofR2_affineComp hr, ofR2_toR2, LinearIsometryEquiv.symm_apply_apply]
  rw [← this, toR2_ofR2]

theorem cToR2_mul_add (r : ℝ) (u z : ℂ) : cToR2 ((r : ℂ) * u + z) = r • cToR2 u + cToR2 z := by
  rw [map_add, ← Complex.real_smul, LinearIsometryEquiv.map_smul]

/-! ### The reverse transport -/

/-- **The reverse transport** `untransport E = M⁻¹ ∘ E ∘ T : 𝒟'(ℂ) → ContMetric(ℂ)`. -/
def untransport (E : HigherDimLQGMetric.DistRd 2 → HigherDimLQGMetric.ContMetric 2) :
    LQGMetric.DistC → LQGMetric.ContMetric :=
  fun h => ofR2Metric (E (toR2 h))

theorem untransport_apply (E : HigherDimLQGMetric.DistRd 2 → HigherDimLQGMetric.ContMetric 2)
    (h : LQGMetric.DistC) (z w : ℂ) : (untransport E h).1 (z, w) = (E (toR2 h)).1 (cToR2 z, cToR2 w) := rfl

theorem toR2Metric_untransport (E : HigherDimLQGMetric.DistRd 2 → HigherDimLQGMetric.ContMetric 2)
    (h : LQGMetric.DistC) : toR2Metric (untransport E h) = E (toR2 h) :=
  toR2Metric_ofR2Metric _

@[simp]
theorem transport_untransport (E : HigherDimLQGMetric.DistRd 2 → HigherDimLQGMetric.ContMetric 2) :
    transport (untransport E) = E := by
  funext g
  rw [transport_apply, toR2Metric_untransport, toR2_ofR2]

@[simp]
theorem untransport_transport (D : LQGMetric.DistC → LQGMetric.ContMetric) :
    untransport (transport D) = D := by
  funext h
  rw [untransport, transport_apply, ofR2_toR2, ofR2Metric_toR2Metric]

/-- **The reverse transport.** A strong exponential metric on `ℝ²` at `(ξ_γ, Q)` with `Q = 2/γ + γ/2` comes, through
`untransport`, from a strong γ-LQG metric of Gwynne–Miller. No restriction on `γ` is needed. -/
theorem isStrongLQGMetric_untransport {γ Q : ℝ} (hQ : Q = 2 / γ + γ / 2)
    {E : HigherDimLQGMetric.DistRd 2 → HigherDimLQGMetric.ContMetric 2}
    (hE : HigherDimLQGMetric.IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E) :
    LQGMetric.IsStrongLQGMetric γ (untransport E) where
  measurable := measurable_ofR2Metric.comp (hE.measurable.comp measurable_toR2)
  length := by
    intro Ω _ P _ h hh
    filter_upwards [hE.length P (fun ω => toR2 (h ω)) (isLGFPlusCont_toR2 hh)] with ω hω
    rw [← toR2Metric_untransport E (h ω)] at hω
    exact isLengthSpace_of_isometryEquiv (isoSpace (untransport E (h ω))).symm hω
  locality := by
    intro Ω _ P _ h hh V
    obtain ⟨F, hF, hae⟩ := hE.locality P (fun ω => toR2 (h ω)) (isLGFPlusCont_toR2 hh) (opensR V)
    refine ⟨fun k z w => F (toR2On V k) (cToR2 z) (cToR2 w), ?_, ?_⟩
    · exact measurable_pi_iff.2 fun z => measurable_pi_iff.2 fun w =>
        ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hF)).comp (measurable_toR2On V)
    · filter_upwards [hae] with ω hω
      intro z hz w hw
      have hz' : cToR2 z ∈ opensR V := by
        rw [mem_opensR, LinearIsometryEquiv.symm_apply_apply]; exact hz
      have hw' : cToR2 w ∈ opensR V := by
        rw [mem_opensR, LinearIsometryEquiv.symm_apply_apply]; exact hw
      have key := hω (cToR2 z) hz' (cToR2 w) hw'
      rw [restrictTo_toR2, ← toR2Metric_untransport E (h ω), internal_toR2Metric, preimage_opensR,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply] at key
      exact key
  weyl := by
    intro Ω _ P _ h hh
    filter_upwards [hE.weyl P (fun ω => toR2 (h ω)) (isLGFPlusCont_toR2 hh)] with ω hω
    intro f z w
    have key := hω (f.comp eSymmCM) (cToR2 z) (cToR2 w)
    rw [← toR2Metric_untransport E (h ω), weylScale_toR2Metric, comp_eSymmCM_comp_eCM,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, ← toR2_addFun] at key
    rw [key, untransport_apply]
  coord := by
    intro Ω _ P _ h hh r hr z
    filter_upwards [hE.coord P (fun ω => toR2 (h ω)) (isLGFPlusCont_toR2 hh) r hr (cToR2 z)] with ω hω
    intro u v
    rw [untransport_apply, untransport_apply, cToR2_mul_add, cToR2_mul_add, hω,
      toR2_addConst_affineComp hr.ne', hQ, LQGMetric.Q]

end SmallParameterAllDim.Planar
