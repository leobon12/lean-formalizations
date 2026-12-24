import AlmostSureLFPP.SkelB1
import AlmostSureLFPP.SlfZoom
import AlmostSureLFPP.NzrShift
import NonposCharge.Proofs.S15Tra

/-!
# Step B0 (exact self-similarity) and its law part

* `ae_covariance`: `D_h(z + r x, z + r y) = r^{ψq} e^{ψc} D_{h'}(x,y)` almost surely for all `x, y`, if `h(z + r·) = h' + c` almost surely; every `d ≥ 2` and every sign of the charge.
* `main : StB0 d`; `main_law : StB0L d`.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF ofCont addConst affineComp sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Slf
variable {d : ℕ}

/-! ### `ℂ` and `ℝ²` -/

theorem toPlane_addConst (g : Distribution 2) (c : ℝ) : toPlane (addConst g c) = LQGMetric.addConst (toPlane g) c := by
  ext χ
  have hi : ∫ y, pushTest χ y = ∫ x, χ x := by
    rw [← ST.integral_planeIso]; simp only [ST.pushTest_apply, planeIso.symm_apply_apply]
  change addConst g c (pushTest χ) = _
  rw [HigherDimLQGMetric.addConst_apply, hi, mul_comm]
  exact (LQGMetric.GFFInv.addConst_apply (toPlane g) c χ).symm

theorem toPlane_affineComp {r : ℝ} (hr : 0 < r) (z : Space 2) (g : Distribution 2) : toPlane (affineComp r z g) = LQGMetric.affineComp r (planeIso.symm z) (toPlane g) := by
  ext χ
  change affineComp r z g (pushTest χ) = (r ^ 2)⁻¹ • g (pushTest (LQGMetric.testAffinePull r (planeIso.symm z) χ))
  rw [HigherDimLQGMetric.affineComp_apply]
  congr 2
  ext y
  rw [HigherDimLQGMetric.testAffinePull_apply hr.ne', ST.pushTest_apply, ST.pushTest_apply, map_smul, map_sub, LQGMetric.testAffinePull_apply _ _ hr.ne', Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-! ### The metric -/

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem ae_covariance {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {h h' : Ω → Distribution d} (hh : IsNormalizedLGF h P) (hh' : IsNormalizedLGF h' P) (z : Space d) {r : ℝ} (hr : 0 < r)
    {c : Ω → ℝ} (he : ∀ᵐ ω ∂P, affineComp r z (h ω) = addConst (h' ω) (c ω)) :
    ∀ᵐ ω ∂P, ∀ x y, D (h ω) (z + r • x, z + r • y) = ENNReal.ofReal (r ^ (ψ * q) * Real.exp (ψ * c ω)) * D (h' ω) (x, y) := by
  have hf : ∀ t : ℝ, Real.exp (ψ * (t + q * Real.log r)) = r ^ (ψ * q) * Real.exp (ψ * t) := fun t => by
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add]; congr 1; ring
  cases hD with
  | @plane hψ D hD =>
    have hg := ST.isGFFPlusCont_toPlane hh
    have hg' := ST.isGFFPlusCont_toPlane hh'
    filter_upwards [he, hD.2.2.2.2.1 P _ hg ⟨r, hr⟩ (planeIso.symm z), hD.2.1 P _ hg', hD.2.2.2.1 P _ hg'] with ω h1 h2 h3 h4 x y
    have h5 := congrFun (h4 (ContinuousMap.const ℂ (c ω + q * Real.log r))) (planeIso.symm x, planeIso.symm y)
    rw [SupercriticalLQGUniqueness.weylScale_const _ _ _ h3] at h5
    have h6 := h2 (planeIso.symm x) (planeIso.symm y)
    rw [SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp, ← toPlane_affineComp hr, h1, toPlane_addConst, LQGMetric.addConst, LQGMetric.addConst, LQGMetric.DFGPS.T12.addFun_addFun'] at h6
    change (D (toPlane (h ω))).1 (planeIso.symm (z + r • x), planeIso.symm (z + r • y)) = _
    rw [map_add, map_add, map_smul, map_smul, add_comm (planeIso.symm z), add_comm (planeIso.symm z), ← hf]
    exact h6.trans h5.symm
  | higher _ _ hD =>
    filter_upwards [he, hD.strong.covariance P h (ST.isLGFPlusCont_of_normalized hh) r hr z, hD.strong.addConst P h' (ST.isLGFPlusCont_of_normalized hh')] with ω h1 h2 h3 x y
    rw [add_comm z, add_comm z, h2, h1, HigherDimLQGMetric.addConst_addConst, h3, hf]

end

/-! ### The theorem -/

/-- **B0** with the name of the constant: `c = h_r(z)`; the world `W'` does not depend on `D`, `ψ`, `q`. -/
theorem self_similar [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (z : Space d) (r : Scale) : ∃ W' : World (d := d) P, W'.ker = W.ker ∧
    (∀ᵐ ω ∂P, affineComp r.1 z (W.h ω) = addConst (W'.h ω) (sphereAvg (W.h ω) r.1 z)) ∧
    (∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ ε : Scale, (W.ker = none ∨ ε.1 ≤ 1 ∧ r.1 * ε.1 ≤ 1) →
      ∀ᵐ ω ∂P, ∀ x, W.cut o ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ ω (z + r.1 • x) = W'.cut o ε ω x + sphereAvg (W.h ω) r.1 z) ∧
    ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
      ∀ᵐ ω ∂P, ∀ x y, D (W.h ω) (z + r.1 • x, z + r.1 • y) = ENNReal.ofReal (r.1 ^ (ψ * q) * Real.exp (ψ * sphereAvg (W.h ω) r.1 z)) * D (W'.h ω) (x, y) := by
  obtain ⟨W', h1, h2, h3⟩ := exists_zoom hd W z r
  exact ⟨W', h1, h2, h3, fun ψ q D hD => ae_covariance P hD W.isNormalizedLGF W'.isNormalizedLGF z r.2 h2⟩

theorem main (d : ℕ) [NeZero d] : StB0 d := by
  intro hd ψ q D hD Ω _ P _ W z r
  obtain ⟨W', h1, -, h3, h4⟩ := self_similar hd P W z r
  exact ⟨W', fun ω => sphereAvg (W.h ω) r.1 z, h1, (HigherDimLQGMetric.measurable_sphereAvg_left r.1 z).comp W.isNormalizedLGF.1.measurable, h3, h4 ψ q D hD⟩

/-! ### The law -/

theorem main_law (d : ℕ) [NeZero d] : StB0L d := by
  intro hd Ω Ω' _ _ P P' _ _ W W' hk o ρ₀ ho ε _
  cases W with
  | field h hh =>
    cases W' with
    | noise => cases hk
    | field h' hh' =>
      cases o with
      | none => exact ho.elim
      | some κ =>
        have hT : Measurable fun g : Distribution d => (g, mollifiedField κ ε g) := measurable_id.prodMk (measurable_mollifiedField κ ε)
        refine ⟨(hT.comp hh.1.measurable).aemeasurable, ?_⟩
        have e := congrArg (Measure.map fun g : Distribution d => (g, mollifiedField κ ε g)) ((ST.map_eq_normLGFLaw hd hh).trans (ST.map_eq_normLGFLaw hd hh').symm)
        rwa [Measure.map_map hT hh.1.measurable, Measure.map_map hT hh'.1.measurable] at e
  | noise hd3 K S hS =>
    cases W' with
    | field => cases hk
    | noise _ K' S' hS' =>
      obtain rfl : K = K' := Option.some.inj hk
      have e := NonposCharge.Proofs.law_cut_field hd3 S S' .sphere ε.1
      have hm := (S.measurable_hcut .sphere ε.1).prodMk (S.measurable_hp .sphere)
      have hm' := (S'.measurable_hcut .sphere ε.1).prodMk (S'.measurable_hp .sphere)
      have key : ∀ F : C(Space d, ℝ) → C(Space d, ℝ), Measurable F → AEMeasurable (fun ω => (S.hp .sphere ω, F (S.hcut .sphere ε.1 ω))) P ∧
          P.map (fun ω => (S.hp .sphere ω, F (S.hcut .sphere ε.1 ω))) = P'.map fun ω => (S'.hp .sphere ω, F (S'.hcut .sphere ε.1 ω)) := fun F hF => by
        have hT : Measurable fun p : C(Space d, ℝ) × Distribution d => (p.2, F p.1) := measurable_snd.prodMk (hF.comp measurable_fst)
        refine ⟨(hT.comp hm).aemeasurable, ?_⟩
        have e' := congrArg (Measure.map fun p : C(Space d, ℝ) × Distribution d => (p.2, F p.1)) e
        rwa [Measure.map_map hT hm, Measure.map_map hT hm'] at e'
      cases o with
      | none => exact key id measurable_id
      | some κ => exact key _ ((measurable_mollifiedField κ ε).comp (HigherDimLQGMetric.Measurable.ofCont measurable_id))

end AlmostSureLFPP.Slf
