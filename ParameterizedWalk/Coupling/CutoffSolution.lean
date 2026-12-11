import ParameterizedWalk.Analysis.GreenIdentity
import ParameterizedWalk.Analysis.HolderLocal
import ParameterizedWalk.Analysis.LaplacianProduct
import ParameterizedWalk.Frozen.IsWeakSolution
import ParameterizedWalk.Frozen.IsC1HolderOn
import ParameterizedWalk.Frozen.DecayCondition
import ParameterizedWalk.Frozen.HasBoundedSignedDensity
import ParameterizedWalk.NonVacuity.LebesguePCAF

/-!
# Cutting off a weak solution

The results of Paper §5 need the solution on the whole domain of the tiling. For a weak solution of `-Δu + uμ = 0` on an open `O` and a cut-off `χ` with compact support in `O`, the function `χu`,
extended by `0`, solves on every larger `D`

`-Δ(χu) + (χu)μ = F`, `F = -2⟨∇χ, ∇u⟩ - uΔχ`,

and `F` is continuous with compact support, vanishing where `χ` is locally constant. This is what blueprint W4 (L) (with `(U, D) = (B', D')`) needs when the tilings cover `D ⊋ D'`.

* `integral_inner_gradient_cutoff`: the integral identity behind it (Green's identity, twice);
* `cutoffSource`, `continuous_cutoffSource`, `hasCompactSupport_cutoffSource`;
* `posDensity`, `integral_posDensity_sub_negDensity`, `hasBoundedSignedDensity_posDensity`, `decayCondition_posDensity`: `F` as a difference of two measures with bounded density;
* `isWeakSolution_cutoff`: the weak equation for `χu` on `D`;
* `IsC1HolderOn.smooth_mul`, `IsC1HolderOn.cutoff_mul`: `χu ∈ C^{1,α}_loc(D)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff ENNReal NNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Calculus

lemma inner_gradient_left_eq (f : Euc d → ℝ) (x w : Euc d) : ⟪gradient f x, w⟫_ℝ = fderiv ℝ f x w := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma inner_gradient_right_eq (f : Euc d → ℝ) (x w : Euc d) : ⟪w, gradient f x⟫_ℝ = fderiv ℝ f x w := by
  rw [real_inner_comm, inner_gradient_left_eq]

lemma continuousOn_gradient {O : Set (Euc d)} (hO : IsOpen O) {u : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u O) :
    ContinuousOn (gradient u) O :=
  (toDual ℝ (Euc d)).symm.continuous.comp_continuousOn (hu.continuousOn_fderiv_of_isOpen hO le_rfl)

/-- The derivative of `χu` at a point of `O`, or off the support of `χ`. -/
lemma fderiv_cutoff_mul {O : Set (Euc d)} (hO : IsOpen O) {u χ : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u O) (hχ : ContDiff ℝ 1 χ)
    (hχO : tsupport χ ⊆ O) (x : Euc d) : fderiv ℝ (fun y => χ y * u y) x = χ x • fderiv ℝ u x + u x • fderiv ℝ χ x := by
  by_cases hx : x ∈ O
  · have h₁ : DifferentiableAt ℝ u x := (hu.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
    have h₂ : DifferentiableAt ℝ χ x := hχ.differentiable one_ne_zero x
    rw [fderiv_fun_mul h₂ h₁]
  · have hxs : x ∉ tsupport χ := fun h => hx (hχO h)
    have hzero : (fun y => χ y * u y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [hzero.fderiv_eq, image_eq_zero_of_notMem_tsupport hxs, fderiv_of_notMem_tsupport (𝕜 := ℝ) hxs]
    simp

/-- A function continuous on an open `O` and vanishing off a compact `L ⊆ O` is integrable. -/
lemma integrable_of_continuousOn_of_eq_zero_off {O L : Set (Euc d)} (hO : IsOpen O) (hLc : IsCompact L) (hLO : L ⊆ O) {F : Euc d → ℝ}
    (hF : ContinuousOn F O) (hz : ∀ x ∉ L, F x = 0) : Integrable F := by
  have hsub : tsupport F ⊆ L := closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hLc.isClosed
  exact (hF.continuous_of_tsupport_subset hO (hsub.trans hLO)).integrable_of_hasCompactSupport
    (hLc.of_isClosed_subset (isClosed_tsupport F) hsub)

/-- The source of `χu`: `F = -2⟨∇χ, ∇u⟩ - uΔχ`. -/
noncomputable def cutoffSource (χ u : Euc d → ℝ) (x : Euc d) : ℝ :=
  -(2 * ⟪gradient χ x, gradient u x⟫_ℝ) - u x * Δ χ x

lemma cutoffSource_eq_zero {χ u : Euc d → ℝ} {x : Euc d} (hx : x ∉ tsupport χ) : cutoffSource χ u x = 0 := by
  simp [cutoffSource, gradient_eq_zero_of_notMem_tsupport hx, laplacian_eq_zero_of_notMem_tsupport hx]

variable {O : Set (Euc d)} {u χ φ : Euc d → ℝ}

lemma continuousOn_cutoffSource (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O) (hχ : ContDiff ℝ ∞ χ) : ContinuousOn (cutoffSource χ u) O := by
  have h₁ : Continuous (gradient χ) :=
    (toDual ℝ (Euc d)).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have h₂ := continuousOn_gradient hO hu
  have h₃ : Continuous (Δ χ) := continuous_laplacian (hχ.of_le (by simp))
  unfold cutoffSource
  exact ((continuousOn_const.mul (h₁.continuousOn.inner h₂)).neg).sub (hu.continuousOn.mul h₃.continuousOn)

lemma tsupport_cutoffSource_subset : tsupport (cutoffSource χ u) ⊆ tsupport χ :=
  closure_minimal (fun _ hx => by_contra fun h => hx (cutoffSource_eq_zero h)) (isClosed_tsupport χ)

/-- `F` is continuous. -/
theorem continuous_cutoffSource (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O) (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O) :
    Continuous (cutoffSource χ u) :=
  (continuousOn_cutoffSource hO hu hχ).continuous_of_tsupport_subset hO (tsupport_cutoffSource_subset.trans hχO)

/-- `F` has compact support. -/
theorem hasCompactSupport_cutoffSource (hχc : HasCompactSupport χ) : HasCompactSupport (cutoffSource χ u) :=
  IsCompact.of_isClosed_subset hχc (isClosed_tsupport _) tsupport_cutoffSource_subset

/-- **The integral identity for the cut-off**: `∫⟨∇(χu), ∇φ⟩ = ∫⟨∇u, ∇(χφ)⟩ + ∫ F φ`. It is Green's identity for `(u, χφ)` and for `(χu, φ)`, with the product rule. -/
theorem integral_inner_gradient_cutoff (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪gradient (fun y => χ y * u y) x, gradient φ x⟫_ℝ =
      (∫ x, ⟪gradient u x, gradient (fun y => χ y * φ y) x⟫_ℝ) + ∫ x, cutoffSource χ u x * φ x := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hχφ2 : ContDiff ℝ 2 fun y => χ y * φ y := hχ2.mul hφ2
  have hL : IsCompact (tsupport χ) := hχc
  have hsupp : tsupport (fun y => χ y * φ y) ⊆ tsupport χ :=
    closure_mono fun x hx => by
      have : χ x * φ x ≠ 0 := hx
      exact left_ne_zero_of_mul this
  have hχφc : HasCompactSupport fun y => χ y * φ y := hL.of_isClosed_subset (isClosed_tsupport _) hsupp
  -- Green's identity, twice
  have hA := integral_mul_laplacian_eq_neg_integral_inner hO hu hχφ2 hχφc (hsupp.trans hχO)
  have hχu : ContDiff ℝ 1 fun y => χ y * u y := contDiff_smul_of_tsupport_subset hO hχ1 hχO hu
  have hB := integral_mul_laplacian_eq_neg_integral_inner isOpen_univ hχu.contDiffOn hφ2 hφc (subset_univ _)
  -- the continuity of the pieces
  have hgχ : Continuous (gradient χ) := (toDual ℝ (Euc d)).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hgφ : Continuous (gradient φ) := (toDual ℝ (Euc d)).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have hgu := continuousOn_gradient hO hu
  have huc := hu.continuousOn
  have hΔχ : Continuous (Δ χ) := continuous_laplacian hχ2
  have hΔφ : Continuous (Δ φ) := continuous_laplacian hφ2
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hgχ0 : ∀ x ∉ tsupport χ, gradient χ x = 0 := fun x hx => gradient_eq_zero_of_notMem_tsupport hx
  have hΔχ0 : ∀ x ∉ tsupport χ, Δ χ x = 0 := fun x hx => laplacian_eq_zero_of_notMem_tsupport hx
  have hm : Integrable fun x => u x * (χ x * Δ φ x) :=
    integrable_of_continuousOn_of_eq_zero_off hO hL hχO (huc.mul (hχ.continuous.mul hΔφ).continuousOn) fun x hx => by simp [hχ0 x hx]
  have hi : Integrable fun x => u x * ⟪gradient χ x, gradient φ x⟫_ℝ :=
    integrable_of_continuousOn_of_eq_zero_off hO hL hχO (huc.mul (hgχ.inner hgφ).continuousOn) fun x hx => by simp [hgχ0 x hx]
  have hl : Integrable fun x => u x * (φ x * Δ χ x) :=
    integrable_of_continuousOn_of_eq_zero_off hO hL hχO (huc.mul (hφ.continuous.mul hΔχ).continuousOn) fun x hx => by simp [hΔχ0 x hx]
  have hj : Integrable fun x => χ x * ⟪gradient u x, gradient φ x⟫_ℝ :=
    integrable_of_continuousOn_of_eq_zero_off hO hL hχO (hχ.continuous.continuousOn.mul (hgu.inner hgφ.continuousOn)) fun x hx => by simp [hχ0 x hx]
  have hk : Integrable fun x => φ x * ⟪gradient u x, gradient χ x⟫_ℝ :=
    integrable_of_continuousOn_of_eq_zero_off hO hL hχO (hφ.continuous.continuousOn.mul (hgu.inner hgχ.continuousOn)) fun x hx => by simp [hgχ0 x hx]
  -- the product rule, pointwise
  have ptA : ∀ x, u x * Δ (fun y => χ y * φ y) x = u x * (χ x * Δ φ x) + 2 * (u x * ⟪gradient χ x, gradient φ x⟫_ℝ) + u x * (φ x * Δ χ x) := fun x => by
    rw [laplacian_mul isOpen_univ hχ2.contDiffOn hφ2.contDiffOn (mem_univ x)]
    ring
  have ptA' : ∀ x, ⟪gradient u x, gradient (fun y => χ y * φ y) x⟫_ℝ = χ x * ⟪gradient u x, gradient φ x⟫_ℝ + φ x * ⟪gradient u x, gradient χ x⟫_ℝ := fun x => by
    rw [inner_gradient_right_eq, fderiv_cutoff_mul isOpen_univ hφ1.contDiffOn hχ1 (subset_univ _), inner_gradient_right_eq, inner_gradient_right_eq]
    simp
  have ptB : ∀ x, ⟪gradient (fun y => χ y * u y) x, gradient φ x⟫_ℝ = χ x * ⟪gradient u x, gradient φ x⟫_ℝ + u x * ⟪gradient χ x, gradient φ x⟫_ℝ := fun x => by
    rw [inner_gradient_left_eq, fderiv_cutoff_mul hO hu hχ1 hχO, inner_gradient_left_eq, inner_gradient_left_eq]
    simp
  have ptB' : ∀ x, χ x * u x * Δ φ x = u x * (χ x * Δ φ x) := fun x => by ring
  have ptF : ∀ x, cutoffSource χ u x * φ x = -(2 * (φ x * ⟪gradient u x, gradient χ x⟫_ℝ)) - u x * (φ x * Δ χ x) := fun x => by
    rw [cutoffSource, real_inner_comm]
    ring
  -- the integrals
  simp_rw [ptA] at hA
  simp_rw [ptA'] at hA ⊢
  simp_rw [ptB'] at hB
  simp_rw [ptB] at hB ⊢
  simp_rw [ptF]
  have hmi : Integrable fun x => u x * (χ x * Δ φ x) + 2 * (u x * ⟪gradient χ x, gradient φ x⟫_ℝ) := hm.add (hi.const_mul 2)
  rw [integral_add hmi hl, integral_add hm (hi.const_mul 2), integral_const_mul, integral_add hj hk] at hA
  rw [integral_add hj hi] at hB
  have hk2 : Integrable fun x => -(2 * (φ x * ⟪gradient u x, gradient χ x⟫_ℝ)) := (hk.const_mul 2).neg
  rw [integral_add hj hi, integral_add hj hk, integral_sub hk2 hl, integral_neg, integral_const_mul]
  linarith

end Calculus

/-! ## The source as a difference of measures -/

section Density

variable {D : Set (Euc d)} {F : Euc d → ℝ}

/-- The measure `F⁺ dx` on `D`. -/
noncomputable def posDensity (D : Set (Euc d)) (F : Euc d → ℝ) : Measure (Euc d) :=
  (volume.restrict D).withDensity fun x => ENNReal.ofReal (F x)

/-- `∫ φ dF⁺ - ∫ φ dF⁻ = ∫_D F φ`, with `F⁻ = (-F)⁺`. -/
theorem integral_posDensity_sub_negDensity (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    (∫ x, φ x ∂posDensity D F) - ∫ x, φ x ∂posDensity D (-F) = ∫ x in D, F x * φ x := by
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hφD : Integrable φ (volume.restrict D) := hφi.restrict
  have key : ∀ G : Euc d → ℝ, Continuous G → (∀ x, |G x| ≤ M) →
      ∫ x, φ x ∂posDensity D G = ∫ x in D, max (G x) 0 * φ x := by
    intro G hG _
    have hm : Measurable fun x => ENNReal.ofReal (G x) := hG.measurable.ennreal_ofReal
    have hlt : ∀ x, ENNReal.ofReal (G x) < ⊤ := fun _ => ENNReal.ofReal_lt_top
    rw [posDensity, integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall hlt)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hbd : ∀ G : Euc d → ℝ, Continuous G → (∀ x, |G x| ≤ M) → Integrable (fun x => max (G x) 0 * φ x) (volume.restrict D) := by
    intro G hG hGM
    refine hφD.bdd_mul (c := M) (hG.max continuous_const).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hGM x)) hM0
  have hF' : ∀ x, |(-F) x| ≤ M := fun x => by simpa using hM x
  rw [key F hF hM, key (-F) hF.neg hF', ← integral_sub (hbd F hF hM) (hbd (-F) hF.neg hF')]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : max (F x) 0 - max (-F x) 0 = F x := max_zero_sub_max_neg_zero_eq_self (F x)
  simp only [Pi.neg_apply]
  rw [← sub_mul, this]

/-- `F⁺ dx`, `F⁻ dx` have the bounded signed density `F`. -/
theorem hasBoundedSignedDensity_posDensity (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    HasBoundedSignedDensity D (posDensity D F) (posDensity D (-F)) := by
  refine ⟨F, hF.measurable, ⟨M, hM⟩, fun s hs hsb => ?_⟩
  have hm₁ : Measurable fun x => ENNReal.ofReal (F x) := hF.measurable.ennreal_ofReal
  have hm₂ : Measurable fun x => ENNReal.ofReal ((-F) x) := hF.neg.measurable.ennreal_ofReal
  have hrest : (volume.restrict D).restrict s = volume.restrict (s ∩ D) := Measure.restrict_restrict hs
  have hfin : volume (s ∩ D) ≠ ⊤ := (hsb.subset inter_subset_left).measure_lt_top.ne
  have hint : Integrable F (volume.restrict (s ∩ D)) := by
    have hfin' : IsFiniteMeasure (volume.restrict (s ∩ D)) := ⟨by simpa using hfin.lt_top⟩
    exact Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, posDensity, posDensity, withDensity_apply _ hs,
    withDensity_apply _ hs, hrest]
  rfl

/-- A continuous bounded density has the decay condition with `δ = 0`. -/
theorem decayCondition_posDensity (D : Set (Euc d)) (F : Euc d → ℝ) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    ∃ C, DecayCondition D (posDensity D F) 0 C := by
  obtain ⟨-, -, hC, hball⟩ := decayCondition_volume_restrict (d := d) D
  set C₀ := (volume (Metric.ball (0 : Euc d) 1)).toReal
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨(M + 1) * C₀, le_rfl, one_pos, by positivity, fun z hz r hr hr1 => ?_⟩
  have hle : ∀ x, ENNReal.ofReal (F x) ≤ ENNReal.ofReal (M + 1) := fun x =>
    ENNReal.ofReal_le_ofReal (((le_abs_self _).trans (hM x)).trans (by linarith))
  calc posDensity D F (ball z r) = ∫⁻ x in ball z r, ENNReal.ofReal (F x) ∂volume.restrict D := by
        rw [posDensity, withDensity_apply' _ _]
    _ ≤ ∫⁻ _ in ball z r, ENNReal.ofReal (M + 1) ∂volume.restrict D := lintegral_mono fun x => hle x
    _ = ENNReal.ofReal (M + 1) * volume.restrict D (ball z r) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (M + 1) * ENNReal.ofReal (C₀ * r ^ ((d : ℝ) - 0)) := by gcongr; exact hball z hz r hr hr1
    _ = ENNReal.ofReal ((M + 1) * C₀ * r ^ ((d : ℝ) - 0)) := by
        rw [← ENNReal.ofReal_mul (by linarith), mul_assoc]

end Density

/-! ## The weak equation for `χu` -/

section Weak

variable {D O : Set (Euc d)} {μ : Measure (Euc d)} {u χ : Euc d → ℝ}

/-- **The cut-off of a weak solution**: if `-Δu + uμ = 0` weakly on `O`, and `χ ∈ C_c^∞(O)`, then `-Δ(χu) + χu μ = F` weakly on every `D`, with `F = -2⟨∇χ, ∇u⟩ - uΔχ`. -/
theorem isWeakSolution_cutoff (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O) (hw : IsWeakSolution O μ 0 0 u)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O) :
    IsWeakSolution D μ (posDensity D (cutoffSource χ u)) (posDensity D (-cutoffSource χ u)) fun y => χ y * u y := by
  intro φ hφ hφc hφD
  have hF := continuous_cutoffSource hO hu hχ hχO
  obtain ⟨M, hM⟩ := (hasCompactSupport_cutoffSource (u := u) hχc).exists_bound_of_continuous hF
  have hM' : ∀ x, |cutoffSource χ u x| ≤ M := hM
  rw [integral_posDensity_sub_negDensity hF hM' hφ.continuous hφc]
  have hsupp : tsupport (fun y => χ y * φ y) ⊆ tsupport χ :=
    closure_mono fun x hx => by
      have : χ x * φ x ≠ 0 := hx
      exact left_ne_zero_of_mul this
  have hχφc : HasCompactSupport fun y => χ y * φ y :=
    IsCompact.of_isClosed_subset hχc (isClosed_tsupport _) hsupp
  have h₁ := hw (fun y => χ y * φ y) (hχ.mul hφ) hχφc (hsupp.trans hχO)
  simp only [integral_zero_measure, sub_self] at h₁
  have hO₁ : ∫ x in O, ⟪gradient u x, gradient (fun y => χ y * φ y) x⟫_ℝ = ∫ x, ⟪gradient u x, gradient (fun y => χ y * φ y) x⟫_ℝ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [gradient_eq_zero_of_notMem_tsupport fun h => hx (hχO (hsupp h)), inner_zero_right]
  have hD₁ : ∫ x in D, ⟪gradient (fun y => χ y * u y) x, gradient φ x⟫_ℝ = ∫ x, ⟪gradient (fun y => χ y * u y) x, gradient φ x⟫_ℝ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [gradient_eq_zero_of_notMem_tsupport fun h => hx (hφD h), inner_zero_right]
  have hD₂ : ∫ x in D, cutoffSource χ u x * φ x = ∫ x, cutoffSource χ u x * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφD h), mul_zero]
  have hmass : ∫ x, χ x * u x * φ x ∂μ = ∫ x, u x * (χ x * φ x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [hD₁, hD₂, hmass, integral_inner_gradient_cutoff hO hu hχ hχc hχO hφ hφc]
  rw [hO₁] at h₁
  linarith

end Weak

/-! ## The regularity of `χu` -/

section Regularity

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The product of bounded Hölder functions on `s` is Hölder on `s`. -/
theorem holderOnWith_smul {Cf Cg A B r : ℝ≥0} {f : X → ℝ} {g : X → Y} {s : Set X} (hf : HolderOnWith Cf r f s)
    (hg : HolderOnWith Cg r g s) (hA : ∀ x ∈ s, ‖f x‖₊ ≤ A) (hB : ∀ x ∈ s, ‖g x‖₊ ≤ B) :
    HolderOnWith (A * Cg + B * Cf) r (fun x => f x • g x) s := by
  intro x hx y hy
  have h₁ : edist (f x • g x) (f x • g y) ≤ A * (Cg * edist x y ^ (r : ℝ)) := by
    rw [edist_smul₀]
    refine mul_le_mul' (by exact_mod_cast hA x hx) (hg x hx y hy)
  have h₂ : edist (f x • g y) (f y • g y) ≤ B * (Cf * edist x y ^ (r : ℝ)) := by
    rw [edist_eq_enorm_sub, ← sub_smul, enorm_smul, mul_comm, ← edist_eq_enorm_sub]
    refine mul_le_mul' ?_ (hf x hx y hy)
    change ((‖g y‖₊ : ℝ≥0) : ℝ≥0∞) ≤ B
    exact_mod_cast hB y hy
  calc edist (f x • g x) (f y • g y) ≤ edist (f x • g x) (f x • g y) + edist (f x • g y) (f y • g y) := edist_triangle _ _ _
    _ ≤ _ := add_le_add h₁ h₂
    _ = ((A * Cg + B * Cf : ℝ≥0) : ℝ≥0∞) * edist x y ^ (r : ℝ) := by
        push_cast
        ring

variable {O : Set (Euc d)} {u χ : Euc d → ℝ} {α : ℝ≥0}

/-- A `C¹` function on a neighbourhood of a closed ball is `α`-Hölder on it, for `α ≤ 1`. -/
lemma exists_holderOnWith_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Euc d → E} {x : Euc d} {ρ : ℝ} (hf : ContDiffOn ℝ 1 f (closedBall x ρ))
    (hα : α ≤ 1) : ∃ C : ℝ≥0, HolderOnWith C α f (closedBall x ρ) := by
  obtain ⟨L, hLip⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_closedBall x _) (isCompact_closedBall x _)
  have hdiam : ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ, edist y z ≤ ((2 * ρ : ℝ).toNNReal : ℝ≥0∞) := by
    intro y hy z hz
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.le_coe_toNNReal _))
    have := dist_triangle y x z
    rw [mem_closedBall] at hy hz
    linarith [dist_comm x z]
  exact ⟨_, hLip.holderOnWith.of_le hdiam hα⟩

lemma exists_nnnorm_le_of_continuousOn {E : Type*} [SeminormedAddCommGroup E] {K : Set (Euc d)} (hK : IsCompact K) {f : Euc d → E} (hf : ContinuousOn f K) :
    ∃ A : ℝ≥0, ∀ y ∈ K, ‖f y‖₊ ≤ A := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨C.toNNReal, fun y hy => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC y hy).trans (Real.le_coe_toNNReal C)

/-- `χu ∈ C^{1,α}_loc(O)`, for `u ∈ C^{1,α}_loc(O)` and smooth `χ`. -/
theorem IsC1HolderOn.smooth_mul (hO : IsOpen O) (hu : IsC1HolderOn u O α) (hχ : ContDiff ℝ ∞ χ) (hα : α ≤ 1) :
    IsC1HolderOn (fun y => χ y * u y) O α := by
  refine isC1HolderOn_of_locally hO fun x hx => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  have hcb : closedBall x (ε / 2) ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hball : ball x (ε / 2) ⊆ closedBall x (ε / 2) := ball_subset_closedBall
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hχ2 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (m := 1) (by simp)
  refine ⟨ε / 2, half_pos hε, hball.trans hcb, (hχ1.contDiffOn.mul hu.1).mono (hball.trans hcb), fun K hK hKc => ?_⟩
  have hKb : K ⊆ closedBall x (ε / 2) := hK.trans hball
  have hKO : K ⊆ O := hKb.trans hcb
  obtain ⟨C₁, h₁⟩ := exists_holderOnWith_closedBall (x := x) (ρ := ε / 2) hχ1.contDiffOn hα
  obtain ⟨C₂, h₂⟩ := exists_holderOnWith_closedBall (x := x) (ρ := ε / 2) (hu.1.mono hcb) hα
  obtain ⟨C₃, h₃⟩ := exists_holderOnWith_closedBall (x := x) (ρ := ε / 2) hχ2.contDiffOn hα
  obtain ⟨C₄, h₄⟩ := hu.2 K hKO hKc
  have hgu : ContinuousOn (fderiv ℝ u) O := hu.1.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨A₁, hA₁⟩ := exists_nnnorm_le_of_continuousOn hKc (hχ1.continuous.continuousOn (s := K))
  obtain ⟨A₂, hA₂⟩ := exists_nnnorm_le_of_continuousOn hKc (hgu.mono hKO)
  obtain ⟨A₃, hA₃⟩ := exists_nnnorm_le_of_continuousOn hKc (hu.1.continuousOn.mono hKO)
  have hχd : Continuous (fderiv ℝ χ) := hχ2.continuous
  obtain ⟨A₄, hA₄⟩ := exists_nnnorm_le_of_continuousOn hKc (hχd.continuousOn (s := K))
  have hsum := holderOnWith_add (holderOnWith_smul (h₁.mono hKb) h₄ hA₁ hA₂) (holderOnWith_smul (h₂.mono hKb) (h₃.mono hKb) hA₃ hA₄)
  refine ⟨_, holderOnWith_congr_set hsum fun y hy => ?_⟩
  have hdu : DifferentiableAt ℝ u y := (hu.1.contDiffAt (hO.mem_nhds (hKO hy))).differentiableAt one_ne_zero
  have hdχ : DifferentiableAt ℝ χ y := hχ1.differentiable one_ne_zero y
  simp only [Pi.add_apply]
  rw [fderiv_fun_mul hdχ hdu]

/-- `χu ∈ C^{1,α}_loc(D)`, for `u ∈ C^{1,α}_loc(O)` and `χ ∈ C_c^∞(O)`, on every open `D`. -/
theorem IsC1HolderOn.cutoff_mul {D : Set (Euc d)} (hD : IsOpen D) (hO : IsOpen O) (hu : IsC1HolderOn u O α) (hχ : ContDiff ℝ ∞ χ)
    (hχO : tsupport χ ⊆ O) (hα : α ≤ 1) : IsC1HolderOn (fun y => χ y * u y) D α := by
  have hglob := hu.smooth_mul hO hχ hα
  refine isC1HolderOn_of_locally hD fun x hx => ?_
  by_cases hxO : x ∈ O
  · obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hD.inter hO) x ⟨hx, hxO⟩
    exact ⟨ε, hε, hεs.trans inter_subset_left, hglob.mono_of_subset (hεs.trans inter_subset_right)⟩
  · have hxs : x ∉ tsupport χ := fun h => hxO (hχO h)
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hD.inter (isClosed_tsupport χ).isOpen_compl) x ⟨hx, hxs⟩
    refine ⟨ε, hε, hεs.trans inter_subset_left, ?_⟩
    have hzero : IsC1HolderOn (fun _ : Euc d => (0 : ℝ)) (ball x ε) α :=
      isC1HolderOn_of_contDiffOn isOpen_ball contDiffOn_const hα
    refine hzero.congr isOpen_ball fun y hy => ?_
    have hys : y ∉ tsupport χ := (hεs hy).2
    simp [image_eq_zero_of_notMem_tsupport hys]

end Regularity

end ParameterizedWalk
