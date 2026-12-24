import AlmostSureLFPP.EvfGeo
import AlmostSureLFPP.SlfLevel

/-!
# Step B1 (field model), part 2: the internal metric on `U` is a function of the field on `U`

* `det`: for an open set `U` there is a set `X` of distributions of full probability such that for `g, g' ∈ X` with the same restriction to `U` the internal metrics of `D_g`, `D_{g'}` on `U` are the same (axiom (A2); `d = 2` through the planar library). No measurability is claimed.
* `ae_const`: `D_{g+c} = e^{ψc} D_g`, almost surely for all `c` at once.
* `cut_eq`: the same for the cutoff: `h ∗ κ_ε(x)` depends on `h` near `x` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addConst restrictTo)
open scoped ENNReal

namespace AlmostSureLFPP.Evf
open Skel
variable {d : ℕ}

/-! ### The metric -/

theorem tsupport_pushTest (χ : LQGMetric.TestC) : tsupport (pushTest χ) = planeIso '' tsupport χ := by
  have h1 := tsupport_comp_eq_preimage (χ : ℂ → ℝ) planeIso.symm.toHomeomorph
  have h2 : (pushTest χ : Space 2 → ℝ) = (χ : ℂ → ℝ) ∘ planeIso.symm.toHomeomorph := rfl
  rw [h2, h1]
  ext y
  constructor
  · intro h; exact ⟨planeIso.symm y, h, planeIso.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    have h3 : planeIso.symm (planeIso x) ∈ tsupport (χ : ℂ → ℝ) := by rwa [planeIso.symm_apply_apply]
    exact h3

theorem restrict_toPlane {U : Opens (Space 2)} {g g' : Distribution 2} (h : restrictTo U g = restrictTo U g') : LQGMetric.restrictTo (Nzr.pullOpen U) (toPlane g) = LQGMetric.restrictTo (Nzr.pullOpen U) (toPlane g') := by
  ext χ
  refine (HigherDimLQGMetric.restrictTo_eq_restrictTo_iff U).1 h (pushTest (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Nzr.pullOpen U) (Ω₂ := ⊤) χ)) ?_
  rw [tsupport_pushTest]
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ tsupport (χ : ℂ → ℝ) := by
    have e : (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Nzr.pullOpen U) (Ω₂ := ⊤) χ : ℂ → ℝ) = χ := funext fun y => by
      rw [TestFunction.monoCLM_apply]; simp
    rwa [e] at hx
  obtain ⟨y, hy, hyx⟩ := χ.tsupport_subset hx'
  rw [← hyx, planeIso.apply_symm_apply]; exact hy

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {h : Ω → Distribution d}

/-- **Locality without measurability**, for the field plus a random constant. -/
theorem det (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) {c : Ω → ℝ} (hc : Measurable c) (U : Opens (Space d)) :
    ∃ X : Set (Distribution d), (∀ᵐ ω ∂P, addConst (h ω) (c ω) ∈ X) ∧ ∀ g ∈ X, ∀ g' ∈ X, restrictTo U g = restrictTo U g' → Ag U (D g).toExtMetric (D g').toExtMetric := by
  cases hD with
  | @plane hψ D hD =>
    have hη : LQGMetric.IsGFFPlusCont (fun ω => LQGMetric.addConst (toPlane (h ω)) (c ω)) P := SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable (ST.isGFFPlusCont_toPlane hh) (F := fun ω => ContinuousMap.const ℂ (c ω)) (ContinuousMap.measurable_iff_eval.2 fun _ => hc)
    obtain ⟨F, -, hF⟩ := hD.2.2.1 P _ hη (Nzr.pullOpen U)
    refine ⟨{g | (D (toPlane g)).internal (Nzr.pullOpen U : Set ℂ) = F (LQGMetric.restrictTo (Nzr.pullOpen U) (toPlane g))}, ?_, fun g hg g' hg' he => ag_of_mem fun x hx y hy => ?_⟩
    · filter_upwards [hF] with ω hω
      change (D (toPlane (addConst (h ω) (c ω)))).internal (Nzr.pullOpen U : Set ℂ) = F (LQGMetric.restrictTo (Nzr.pullOpen U) (toPlane (addConst (h ω) (c ω))))
      rw [Slf.toPlane_addConst]; exact hω
    · have h1 : (D (toPlane g)).internal (Nzr.pullOpen U : Set ℂ) = (D (toPlane g')).internal (Nzr.pullOpen U : Set ℂ) := by
        exact (hg.trans (congrArg F (restrict_toPlane he))).trans (Eq.symm hg')
      have h2 := congrFun h1 (⟨planeIso.symm x, mem_image_of_mem _ hx⟩, ⟨planeIso.symm y, mem_image_of_mem _ hy⟩)
      rw [← LSCMetric.ofPlanar_internal, ← LSCMetric.ofPlanar_internal] at h2
      exact (Nzr.intDist_ofPlane g U x y).trans (h2.trans (Nzr.intDist_ofPlane g' U x y).symm)
  | higher _ _ hD =>
    have hη : HigherDimLQGMetric.IsLGFPlusCont (fun ω => addConst (h ω) (c ω)) P := (ST.isLGFPlusCont_of_normalized hh).addConst hc
    obtain ⟨F, -, hF⟩ := hD.strong.locality P _ hη U
    refine ⟨{g | ∀ p : U × U, (D g).toExtMetric.internal U p = F (restrictTo U g) p}, hF, fun g hg g' hg' he => ag_of_mem fun x hx y hy => ?_⟩
    have h1 := hg (⟨x, hx⟩, ⟨y, hy⟩)
    have h2 := hg' (⟨x, hx⟩, ⟨y, hy⟩)
    rw [he, ← h2] at h1
    exact h1

/-- the rule for constants, for all constants at once -/
theorem ae_const (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addConst (h ω) c) (x, y) = ENNReal.ofReal (Real.exp (ψ * c)) * D (h ω) (x, y) := by
  cases hD with
  | @plane hψ D hD =>
    have hg := ST.isGFFPlusCont_toPlane hh
    filter_upwards [hD.2.1 P _ hg, hD.2.2.2.1 P _ hg] with ω h3 h4 c x y
    have h5 := congrFun (h4 (ContinuousMap.const ℂ c)) (planeIso.symm x, planeIso.symm y)
    rw [SupercriticalLQGUniqueness.weylScale_const _ _ _ h3] at h5
    change (D (toPlane (addConst (h ω) c))).1 (planeIso.symm x, planeIso.symm y) = _
    rw [Slf.toPlane_addConst]
    exact h5.symm
  | higher _ _ hD => exact hD.strong.addConst P h (ST.isLGFPlusCont_of_normalized hh)

end

/-! ### The cutoff -/

/-- the mollified field at `x` depends only on the field near `x` -/
theorem cut_eq {κ : Mollifier d} {ρ₀ : ℝ} (hκ : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) (ε : Scale) {U : Opens (Space d)} {g g' : Distribution d} (h : restrictTo U g = restrictTo U g') {x : Space d}
    (hx : cbox x (ρ₀ * ε.1) ⊆ U) : mollifiedField κ ε g x = mollifiedField κ ε g' x :=
  (HigherDimLQGMetric.restrictTo_eq_restrictTo_iff U).1 h _ ((mollifierTest_tsupport_subset_cbox κ hκ ε x).trans hx)

/-- path metrics of fields which agree on `V` have the same internal metric on `V` -/
theorem ag_pathMet (ψ : ℝ) {f f' : C(Space d, ℝ)} {V : Set (Space d)} (h : ∀ x ∈ V, f x = f' x) : Ag V (pathMet ψ f) (pathMet ψ f') := ag_of_mem fun x hx y hy => by
  rw [intDist_pathMet ψ f hx hy, intDist_pathMet ψ f' hx hy]
  refine HigherDimLQGMetric.weylDistOn_congr_weight ?_
  rintro _ ⟨z, hz, rfl⟩
  exact congrArg (fun t => Real.exp (ψ * t)) (h z hz)

theorem ag_smul {V : Set (Space d)} {F G : ExtMetric (Space d)} (h : Ag V F G) (c : PosReal) : Ag V (smulMet c F) (smulMet c G) := fun x y => by
  rw [smulMet, smulMet, affMet_intDist, affMet_intDist, affE_one]
  simp only [Equiv.refl_apply, Equiv.coe_refl, image_id, h _ _]

theorem ag_aff {V : Set (Space d)} {F G : ExtMetric (Space d)} (c r : PosReal) (z : Space d) (h : Ag (affE r z '' V) F G) : Ag V (affMet c r z F) (affMet c r z G) := fun x y => by
  rw [affMet_intDist, affMet_intDist, h]

end AlmostSureLFPP.Evf
