import ParameterizedWalk.Analysis.GreenIdentity
import ParameterizedWalk.Analysis.NewtonianKernel

/-!
# The Laplacian of a product, and cut-off helpers

Auxiliary calculus for Weyl's lemma (Paper Cor 9.7.A, blueprint W5 §9):

* `laplacian_mul`: `Δ(fg) = f Δg + 2⟨∇f, ∇g⟩ + g Δf` for `f, g ∈ C²` near the point (not in Mathlib);
* `gradient_eq_of_hasFDerivAt`: reading off the gradient from a derivative `innerSL ℝ v`;
* `contDiffAt_fundamentalGradient`: `∇Γ` is smooth off the origin;
* `contDiff_smul_of_tsupport_subset`: a smooth cutoff times a function smooth on a neighbourhood of the
  cutoff's support is globally smooth;
* `continuous_mul_of_continuousOn`, `integrable_smul_of_continuousOn`: a function continuous on an open
  set `O` times a compactly supported continuous function supported in `O`.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The gradient of a function whose derivative is `⟪v, ·⟫` is `v`. -/
theorem gradient_eq_of_hasFDerivAt {f : Euc d → ℝ} {x v : Euc d} (h : HasFDerivAt f (innerSL ℝ v) x) :
    gradient f x = v := by
  rw [h.hasGradientAt.gradient]
  exact (toDual ℝ (Euc d)).symm_apply_apply v

/-- **Product rule for the Laplacian**: for `f, g ∈ C²` on an open `W ∋ x`,
`Δ(fg)(x) = f(x) Δg(x) + 2⟨∇f(x), ∇g(x)⟩ + g(x) Δf(x)`. -/
theorem laplacian_mul {W : Set (Euc d)} (hW : IsOpen W) {f g : Euc d → ℝ} (hf : ContDiffOn ℝ 2 f W)
    (hg : ContDiffOn ℝ 2 g W) {x : Euc d} (hx : x ∈ W) :
    Δ (fun y => f y * g y) x = f x * Δ g x + 2 * ⟪gradient f x, gradient g x⟫_ℝ + g x * Δ f x := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hfg : ContDiffOn ℝ 2 (fun y => f y * g y) W := hf.mul hg
  rw [laplacian_eq_sum_coordinate_second hW hfg hx, laplacian_eq_sum_coordinate_second hW hg hx,
    laplacian_eq_sum_coordinate_second hW hf hx, inner_gradient_eq_sum]
  have hf1 : ContDiffOn ℝ 1 f W := hf.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 g W := hg.of_le (by norm_num)
  have hdf : ∀ y ∈ W, DifferentiableAt ℝ f y := fun y hy =>
    (hf1.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hy)
  have hdg : ∀ y ∈ W, DifferentiableAt ℝ g y := fun y hy =>
    (hg1.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hy)
  have key : ∀ i : Fin d, fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y (e i)) x (e i) =
      f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) +
        2 * (fderiv ℝ f x (e i) * fderiv ℝ g x (e i)) +
        g x * fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) := by
    intro i
    have hev : (fun y => fderiv ℝ (fun z => f z * g z) y (e i)) =ᶠ[𝓝 x]
        fun y => f y * fderiv ℝ g y (e i) + g y * fderiv ℝ f y (e i) := by
      filter_upwards [hW.mem_nhds hx] with y hy
      have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
        fderiv_mul (hdf y hy) (hdg y hy)
      rw [hm]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hev.fderiv_eq]
    have ha : DifferentiableAt ℝ (fun y => fderiv ℝ g y (e i)) x :=
      ((contDiffOn_directional_fderiv hW hg (e i)).differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds hx)
    have hb : DifferentiableAt ℝ (fun y => fderiv ℝ f y (e i)) x :=
      ((contDiffOn_directional_fderiv hW hf (e i)).differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds hx)
    have h1 : HasFDerivAt (fun y => f y * fderiv ℝ g y (e i) + g y * fderiv ℝ f y (e i))
        ((f x • fderiv ℝ (fun y => fderiv ℝ g y (e i)) x + fderiv ℝ g x (e i) • fderiv ℝ f x) +
          (g x • fderiv ℝ (fun y => fderiv ℝ f y (e i)) x + fderiv ℝ f x (e i) • fderiv ℝ g x)) x :=
      ((hdf x hx).hasFDerivAt.mul ha.hasFDerivAt).add ((hdg x hx).hasFDerivAt.mul hb.hasFDerivAt)
    rw [h1.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

/-- `∇Γ` is smooth off the origin. -/
theorem contDiffAt_fundamentalGradient {n : WithTop ℕ∞} {x : Euc d} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fundamentalGradient d) x := by
  have h1 : ContDiffAt ℝ n (fun y : Euc d => ‖y‖ ^ d) x := (contDiffAt_norm ℝ hx).pow d
  have hne : ‖x‖ ^ d ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have h2 : ContDiffAt ℝ n (fun y : Euc d => -(‖y‖ ^ d)⁻¹ / unitSphereArea d) x :=
    ((h1.inv hne).neg).div_const _
  exact h2.smul contDiffAt_id

/-- A `Cⁿ` cutoff `κ` with `tsupport κ ⊆ W` (`W` open) times a function `Cⁿ` on `W` is globally `Cⁿ`. -/
theorem contDiff_smul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {W : Set (Euc d)} (hW : IsOpen W) {κ : Euc d → ℝ} (hκ : ContDiff ℝ n κ)
    (hκW : tsupport κ ⊆ W) {F : Euc d → E} (hF : ContDiffOn ℝ n F W) :
    ContDiff ℝ n (fun z => κ z • F z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ W
  · exact hκ.contDiffAt.smul (hF.contDiffAt (hW.mem_nhds hz))
  · have hzs : z ∉ tsupport κ := fun h => hz (hκW h)
    have hzero : (fun y => κ y • F y) =ᶠ[𝓝 z] fun _ => (0 : E) := by
      filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds hzs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- A function continuous on an open `O` times a continuous `k` with `tsupport k ⊆ O` is continuous. -/
theorem continuous_smul_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set (Euc d)} (hO : IsOpen O) {h : Euc d → ℝ} (hh : ContinuousOn h O) {k : Euc d → E}
    (hk : Continuous k) (hkO : tsupport k ⊆ O) : Continuous fun y => h y • k y := by
  refine (hh.smul hk.continuousOn).continuous_of_tsupport_subset hO ?_
  exact (tsupport_smul_subset_right h k).trans hkO

theorem continuous_mul_of_continuousOn {O : Set (Euc d)} (hO : IsOpen O) {h : Euc d → ℝ}
    (hh : ContinuousOn h O) {k : Euc d → ℝ} (hk : Continuous k) (hkO : tsupport k ⊆ O) :
    Continuous fun y => h y * k y :=
  continuous_smul_of_continuousOn hO hh hk hkO

/-- A function continuous on an open `O` times a compactly supported continuous `k` with
`tsupport k ⊆ O` is integrable. -/
theorem integrable_smul_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set (Euc d)} (hO : IsOpen O) {h : Euc d → ℝ} (hh : ContinuousOn h O) {k : Euc d → E}
    (hk : Continuous k) (hkc : HasCompactSupport k) (hkO : tsupport k ⊆ O) :
    Integrable fun y => h y • k y :=
  (continuous_smul_of_continuousOn hO hh hk hkO).integrable_of_hasCompactSupport
    (hkc.smul_left (f := h))

theorem integrable_mul_of_continuousOn {O : Set (Euc d)} (hO : IsOpen O) {h : Euc d → ℝ}
    (hh : ContinuousOn h O) {k : Euc d → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hkO : tsupport k ⊆ O) : Integrable fun y => h y * k y :=
  integrable_smul_of_continuousOn hO hh hk hkc hkO

end ParameterizedWalk
