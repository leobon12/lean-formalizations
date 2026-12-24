import AllChargeCovariance.PlaneCore
import AllChargeCovariance.PlaneConjDomain

/-!
# Conformal diffeomorphisms of the plane: holomorphic or antiholomorphic

* `holo_or_antiholo`: a `ConformalDiffeo` of the plane is holomorphic or antiholomorphic on every connected subset of its domain.
* `abs_det_of_*`: `|det Df| = ‖f'‖²`, also when `f̄` or `f(z̄)` is the holomorphic function.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ComplexConjugate

namespace AllChargeCovariance.Plane

theorem det_eq_plane (A : ℂ →L[ℝ] ℂ) : A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem det_of_hasDerivAt {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt f c z) : (fderiv ℝ f z).det = ‖c‖ ^ 2 := by
  have h1 : fderiv ℝ f z = (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h1, det_eq_plane, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

theorem det_of_hasDerivAt_conj {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt (fun w => cj (f w)) c z) : (fderiv ℝ f z).det = -‖c‖ ^ 2 := by
  have h1 : HasFDerivAt f ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)) z := by
    have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (cj_cj (f w)).symm
  rw [h1.fderiv, det_eq_plane, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem abs_det_of_hasDerivAt {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt f c z) : |(fderiv ℝ f z).det| = ‖c‖ ^ 2 := by
  rw [det_of_hasDerivAt h, abs_of_nonneg (by positivity)]

theorem abs_det_of_hasDerivAt_conj {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt (fun w => cj (f w)) c z) : |(fderiv ℝ f z).det| = ‖c‖ ^ 2 := by
  rw [det_of_hasDerivAt_conj h, abs_neg, abs_of_nonneg (by positivity)]

theorem abs_det_of_hasDerivAt_comp_conj {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt (fun w => f (cj w)) c (cj z)) : |(fderiv ℝ f z).det| = ‖c‖ ^ 2 := by
  have h1 := h.conj_conj
  have h2 : HasDerivAt (fun w => cj (f w)) (conj c) z := by
    have e1 : (conj (cj z) : ℂ) = z := cj_cj z
    rw [e1] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change cj (f w) = cj (f (cj (cj w)))
    rw [cj_cj]
  rw [abs_det_of_hasDerivAt_conj h2, Complex.norm_conj]

variable {U V : Opens ℂ}

/-- **Orientation is constant on connected sets.** -/
theorem holo_or_antiholo (χ : ConformalDiffeo U V) {S : Set ℂ} (hS : IsPreconnected S) (hSU : S ⊆ U) :
    (∀ z ∈ S, DifferentiableAt ℂ χ.toFun z) ∨ ∀ z ∈ S, DifferentiableAt ℂ (fun w => cj (χ.toFun w)) z := by
  have hc : ContinuousOn (fun z => (fderiv ℝ χ.toFun z).det) S :=
    (contDiff_det.continuous.comp_continuousOn (χ.smooth.continuousOn_fderiv_of_isOpen U.isOpen (by simp))).mono hSU
  have h0 : ∀ z ∈ S, (fderiv ℝ χ.toFun z).det ≠ 0 := fun z hz => ST.det_ne_zero χ (hSU hz)
  have hd : ∀ z ∈ S, DifferentiableAt ℂ χ.toFun z ∨ DifferentiableAt ℂ (fun w => cj (χ.toFun w)) z := fun z hz => by
    rcases (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.1 (χ.conformal z (hSU hz))).1 with h | h
    · exact Or.inl h
    · right
      have h1 := h.conj_conj
      have e1 : (conj (conj z) : ℂ) = z := cj_cj z
      rw [e1] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change cj (χ.toFun w) = cj (χ.toFun (cj (cj w)))
      rw [cj_cj]
  by_cases hpos : ∃ a ∈ S, 0 < (fderiv ℝ χ.toFun a).det
  · obtain ⟨a, ha, hap⟩ := hpos
    refine Or.inl fun z hz => (hd z hz).resolve_right fun h => ?_
    have h1 : (fderiv ℝ χ.toFun z).det ≤ 0 := by rw [det_of_hasDerivAt_conj h.hasDerivAt]; simp
    obtain ⟨w, hw, hw0⟩ := hS.intermediate_value hz ha hc ⟨h1, hap.le⟩
    exact h0 w hw hw0
  · push Not at hpos
    refine Or.inr fun z hz => (hd z hz).resolve_left fun h => ?_
    have h1 : 0 ≤ (fderiv ℝ χ.toFun z).det := by rw [det_of_hasDerivAt h.hasDerivAt]; positivity
    exact h0 z hz (le_antisymm (hpos z hz) h1)

theorem lam_eq_norm (χ : ConformalDiffeo U V) {z c : ℂ} (h : |(fderiv ℝ χ.toFun z).det| = ‖c‖ ^ 2) : χ.lam z = ‖c‖ := by
  rw [ConformalDiffeo.lam, h, Complex.finrank_real_complex, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

end AllChargeCovariance.Plane
