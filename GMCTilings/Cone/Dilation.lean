import GMCTilings.Cone.RadialDist
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.ConvField.Regularize

/-!
# Dilations of distributions: the deterministic identities of Proposition 2.3

* `addConst_affineComp_ofFun`: `(ofFun F)(r ·) + c = ofFun F'` when `F(r y) + c = F'(y)` a.e.
* `coneMove_radialDist_add`: at `r = e^{-τ_a}`, the move `h(r ·) + Q log r + a` sends `R[S] + g` to `R[θ_{τ_a} S] + g(r ·)`, with `κ = Q - α`.
* `measurable_affineComp_uncurry`: `(r, g) ↦ g(r ·)` is jointly Borel for `r > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `(r^d)⁻¹ ∫ φ(x/r) F(x) dx = ∫ φ(y) F(r y) dy`. -/
theorem integral_pull_smul (φ : TestRd d) (F : Rd d → ℝ) {r : ℝ} (hr : 0 < r) :
    (r ^ d)⁻¹ * ∫ x, (testAffinePull r 0 φ) x • F x = ∫ y, φ y • F (r • y) := by
  have hpull : ∀ x : Rd d, (testAffinePull r 0 φ) x = φ (r⁻¹ • x) := fun x => by
    rw [testAffinePull_apply hr.ne']
    simp
  have hG : ∀ x : Rd d, (testAffinePull r 0 φ) x • F x = (fun y => φ y • F (r • y)) (r⁻¹ • x) := fun x => by
    simp only [hpull, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hint : ∫ x, (testAffinePull r 0 φ) x • F x = ∫ x, (fun y => φ y • F (r • y)) (r⁻¹ • x) :=
    integral_congr_ae (ae_of_all _ hG)
  rw [hint, Measure.integral_comp_inv_smul (μ := (volume : Measure (Rd d))) (fun y => φ y • F (r • y)) r, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hr d).ne', one_mul]

/-- `(ofFun F)(r ·) + c = ofFun F'` when `F(r y) + c = F'(y)` a.e., `F'` being locally integrable. -/
theorem addConst_affineComp_ofFun {F F' : Rd d → ℝ} (hF : LocallyIntegrable F volume) (hF' : LocallyIntegrable F' volume)
    {r c : ℝ} (hr : 0 < r) (h : ∀ᵐ y ∂(volume : Measure (Rd d)), F (r • y) + c = F' y) :
    addConst (affineComp r 0 (Distribution.ofFun ⊤ F volume ⊤ : DistRd d)) c = Distribution.ofFun ⊤ F' volume ⊤ := by
  ext φ
  rw [addConst_apply, affineComp_apply, Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hF),
    Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hF'), integral_pull_smul φ F hr]
  have hiF' : Integrable (fun y => φ y • F' y) volume :=
    hF'.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hiφ : Integrable (fun y => φ y) volume := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hae : (fun y => φ y • F (r • y)) =ᵐ[volume] fun y => φ y • F' y - c * φ y := by
    filter_upwards [h] with y hy
    simp only [smul_eq_mul, ← hy]
    ring
  rw [integral_congr_ae hae, integral_sub hiF' (hiφ.const_mul c), integral_const_mul]
  ring

variable {κ α Q : ℝ} {S : C(ℝ, ℝ)}

/-- The identity behind Proposition 2.3: at `r = e^{-τ_a}`, the radial part of `h(r ·) + Q log r + a` is `R[θ_{τ_a} S]`. -/
theorem coneMove_radialDist_add (hd : 1 ≤ d) (hκ : 0 < κ) (hS : IsSublinear S) (a : ℝ) (hQ : Q = κ + α) (g : DistRd d) :
    coneMove Q 0 (Real.exp (-firstPassage κ S a)) a (radialDist α S + g) =
      radialDist α (recenter κ a S) + affineComp (Real.exp (-firstPassage κ S a)) 0 g := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set τ := firstPassage κ S a with hτ
  set r := Real.exp (-τ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hlog : Real.log r = -τ := by rw [hr, Real.log_exp]
  set c := Q * Real.log r + a with hc
  have hkey : addConst (affineComp r 0 (radialDist α S : DistRd d)) c = radialDist α (recenter κ a S) := by
    refine addConst_affineComp_ofFun (locallyIntegrable_radialFun hd α hS)
      (locallyIntegrable_radialFun hd α (hS.recenter a)) hr0 ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hnorm : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have hlogm : Real.log (r * ‖y‖) = -τ + Real.log ‖y‖ := by
      rw [Real.log_mul hr0.ne' hy0.ne', hlog]
    have hpass : S τ - κ * τ = -a := (isLeast_firstPassage hκ hS a).1
    have hrec : recenter κ a S (-Real.log ‖y‖) = S (τ + -Real.log ‖y‖) - S τ := rfl
    simp only [radialValue, hnorm, hlogm, hrec]
    rw [show -(-τ + Real.log ‖y‖) = τ + -Real.log ‖y‖ by ring, hc, hlog, hQ]
    nlinarith
  ext φ
  have e1 : (radialDist α (recenter κ a S) + affineComp r 0 g : DistRd d) φ =
      (radialDist α (recenter κ a S) : DistRd d) φ + affineComp r 0 g φ := rfl
  have e2 : (radialDist α S + g : DistRd d) (testAffinePull r 0 φ) =
      (radialDist α S : DistRd d) (testAffinePull r 0 φ) + g (testAffinePull r 0 φ) := rfl
  simp only [coneMove]
  rw [e1, ← hkey, addConst_apply, addConst_apply, affineComp_apply, affineComp_apply, affineComp_apply, e2]
  ring

/-! ### Joint measurability of the dilation -/

/-- `r ↦ φ(·/r)` is continuous into the test functions on `(0, ∞)`. -/
theorem continuousOn_testAffinePull (φ : TestRd d) : ContinuousOn (fun r : ℝ => testAffinePull r 0 φ) (Ioi 0) := by
  -- the support of `φ` is bounded
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Rd d)
  have hφ : ∀ y : Rd d, R < ‖y‖ → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have := hR hmem
      rw [mem_closedBall_zero_iff] at this
      linarith
  have hlocal : ∀ a b : ℝ, 0 < a → ContinuousOn (fun r : ℝ => testAffinePull r 0 φ) (Icc a b) := by
    intro a b ha
    rw [continuousOn_iff_continuous_domRestrict]
    let X := ↥(Icc a b)
    have hXpos : ∀ r : X, 0 < (r : ℝ) := fun r => lt_of_lt_of_le ha r.2.1
    let K : TopologicalSpace.Compacts (Rd d) := ⟨Metric.closedBall 0 (b * max R 0 + 1), isCompact_closedBall _ _⟩
    have hs : ∀ r : X, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd d => φ ((r : ℝ)⁻¹ • y)) := fun r =>
      φ.contDiff.comp (contDiff_id.const_smul _)
    have hK : ∀ r : X, ∀ y ∉ (K : Set (Rd d)), φ ((r : ℝ)⁻¹ • y) = 0 := by
      intro r y hy
      apply hφ
      have hyR : b * max R 0 + 1 < ‖y‖ := by simpa [K, mem_closedBall_zero_iff] using hy
      have hrpos := hXpos r
      have hrb : (r : ℝ) ≤ b := r.2.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrpos), inv_mul_eq_div, lt_div_iff₀ hrpos]
      have hRm : R ≤ max R 0 := le_max_left _ _
      have hRm0 : 0 ≤ max R 0 := le_max_right _ _
      nlinarith
    have hD : ∀ i : ℕ, Continuous fun p : X × Rd d => iteratedFDeriv ℝ i (fun y : Rd d => φ ((p.1 : ℝ)⁻¹ • y)) p.2 := by
      intro i
      have hform : ∀ p : X × Rd d, iteratedFDeriv ℝ i (fun y : Rd d => φ ((p.1 : ℝ)⁻¹ • y)) p.2 =
          (((p.1 : ℝ)⁻¹) ^ i) • iteratedFDeriv ℝ i φ ((p.1 : ℝ)⁻¹ • p.2) := by
        intro p
        have hE : (fun y : Rd d => φ ((p.1 : ℝ)⁻¹ • y)) = φ ∘ (((p.1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (Rd d)) := by
          ext y; simp
        rw [hE, (((p.1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (Rd d)).iteratedFDeriv_comp_right φ.contDiff _
          (by exact_mod_cast le_top)]
        ext m
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply, ContinuousLinearMap.id_apply]
        rw [show (fun j => ((p.1 : ℝ)⁻¹) • m j) = (fun j => ((fun _ : Fin i => (p.1 : ℝ)⁻¹) j) • m j) from rfl,
          ContinuousMultilinearMap.map_smul_univ]
        simp
      simp_rw [hform]
      have hinv : Continuous fun p : X × Rd d => (p.1 : ℝ)⁻¹ :=
        (continuous_subtype_val.comp continuous_fst).inv₀ fun p => (hXpos p.1).ne'
      have hder := φ.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)
      exact (hinv.pow i).smul (hder.comp (hinv.smul continuous_snd))
    have hc := continuous_testFamK K (fun (r : X) (y : Rd d) => φ ((r : ℝ)⁻¹ • y)) hs hK hD
    have he : (Icc a b).domRestrict (fun r : ℝ => testAffinePull r 0 φ) =
        ofSuppRd K ∘ testFamK K (fun (r : X) (y : Rd d) => φ ((r : ℝ)⁻¹ • y)) hs hK := by
      funext r
      ext y
      show (testAffinePull (r : ℝ) 0 φ) y = φ ((r : ℝ)⁻¹ • y)
      rw [testAffinePull_apply (hXpos r).ne']
      simp
    rw [he]
    exact (ofSuppRd K).continuous.comp hc
  intro r hr
  have hr' : (0 : ℝ) < r := hr
  have hnh : Icc (r / 2) (2 * r) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  exact ((hlocal _ _ (by positivity)).continuousAt hnh).continuousWithinAt

/-- `(r, g) ↦ g(r ·)` is jointly Borel, for `r > 0`. -/
theorem measurable_affineComp_uncurry : Measurable fun p : Ioi (0 : ℝ) × DistRd d => affineComp (p.1 : ℝ) 0 p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [affineComp_apply]
  refine ((measurable_subtype_coe.comp measurable_fst).pow_const d).inv.mul ?_
  have hu : Measurable (Function.uncurry fun (r : Ioi (0 : ℝ)) (g : DistRd d) => g (testAffinePull (r : ℝ) 0 φ)) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun g => ?_) fun r => measurable_distOn_apply _
    exact g.continuous.comp (continuousOn_iff_continuous_domRestrict.1 (continuousOn_testAffinePull φ))
  exact hu

end Cone
end GMCTilings
