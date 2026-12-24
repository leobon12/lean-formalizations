import ThickPoints.StatementDefs
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# M8, part 1: mollification with bounds which do not depend on the values

`E` finite dimensional, `N : E → V` bounded by one and `1`-Lipschitz.
`exists_mollify`: for every `h > 0` there are constants `B j` (dependent on `E`, `h` only) and for
every such `N` a smooth `M : E → V` with `‖M - N‖ ≤ h`, `‖M‖ ≤ 1`, `‖D^j M‖ ≤ B j`, and every
closed linear relation of `N` holds for `M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Convolution ContDiff

namespace ThickPoints.Qe

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The derivatives of a convolution, all of them on the smooth factor. -/
theorem norm_iteratedFDeriv_convolution_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (j : ℕ) :
    ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] V →L[ℝ] G) (f : E → F) (g : E → V),
      HasCompactSupport f → ContDiff ℝ ∞ f → Continuous g → (∀ x, ‖g x‖ ≤ 1) → ‖L‖ ≤ 1 →
      ∀ x, ‖iteratedFDeriv ℝ j (f ⋆[L, volume] g) x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ j f y‖ := by
  induction j with
  | zero =>
    intro F G _ _ _ _ _ L f g hcf hf hg hg1 hL x
    simp only [norm_iteratedFDeriv_zero]
    rw [convolution_def]
    refine norm_integral_le_of_norm_le
      ((hf.continuous.norm).integrable_of_hasCompactSupport hcf.norm) (ae_of_all _ fun y => ?_)
    calc ‖L (f y) (g (x - y))‖ ≤ ‖L‖ * ‖f y‖ * ‖g (x - y)‖ := L.le_opNorm₂ _ _
      _ ≤ 1 * ‖f y‖ * 1 := by gcongr; exact hg1 _
      _ = ‖f y‖ := by ring
  | succ j ih =>
    intro F G _ _ _ _ _ L f g hcf hf hg hg1 hL x
    have hder : fderiv ℝ (f ⋆[L, volume] g) = (fderiv ℝ f ⋆[L.precompL E, volume] g) :=
      funext fun y => (hcf.hasFDerivAt_convolution_left L (hf.of_le (by exact_mod_cast le_top))
        hg.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hder]
    have := ih (L.precompL E) (fderiv ℝ f) g (hcf.fderiv (𝕜 := ℝ))
      (hf.fderiv_right (by simp)) hg hg1 ((ContinuousLinearMap.norm_precompL_le E L).trans hL) x
    simpa only [norm_iteratedFDeriv_fderiv] using this

/-- **Mollification.** -/
theorem exists_mollify (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : ℝ} (hh : 0 < h) :
    ∃ B : ℕ → ℝ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (N : E → V), (∀ u, ‖N u‖ ≤ 1) → (∀ u v, ‖N u - N v‖ ≤ ‖u - v‖) →
      ∃ M : E → V, ContDiff ℝ ∞ M ∧ (∀ u, ‖M u - N u‖ ≤ h) ∧ (∀ u, ‖M u‖ ≤ 1) ∧
        (∀ j u, ‖iteratedFDeriv ℝ j M u‖ ≤ B j) ∧
        (∀ L : V →L[ℝ] ℝ, (∀ u, L (N u) = 0) → ∀ u, L (M u) = 0) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let φ : ContDiffBump (0 : E) := ⟨h / 2, h, by positivity, by linarith⟩
  let f : E → ℝ := φ.normed volume
  have hfc : HasCompactSupport f := φ.hasCompactSupport_normed
  have hfs : ContDiff ℝ ∞ f := φ.contDiff_normed
  refine ⟨fun j => ∫ y, ‖iteratedFDeriv ℝ j f y‖, fun V _ _ _ N hN1 hNL => ?_⟩
  have hNc : Continuous N := by
    have : LipschitzWith 1 N := LipschitzWith.of_dist_le_mul fun u v => by
      simpa [dist_eq_norm] using hNL u v
    exact this.continuous
  have hbd := fun j => norm_iteratedFDeriv_convolution_le (E := E) j
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) f N hfc hfs hNc hN1
    ContinuousLinearMap.opNorm_lsmul_le
  refine ⟨f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N,
    hfc.contDiff_convolution_left _ hfs hNc.locallyIntegrable, fun u => ?_, fun u => ?_, hbd, ?_⟩
  · rw [← dist_eq_norm]
    refine φ.dist_normed_convolution_le hNc.aestronglyMeasurable fun x hx => ?_
    rw [dist_eq_norm]
    refine (hNL x u).trans ?_
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hx).le
  · have := hbd 0 u
    simp only [norm_iteratedFDeriv_zero] at this
    refine this.trans (le_of_eq ?_)
    rw [← φ.integral_normed (μ := (volume : Measure E))]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [Real.norm_eq_abs]; exact abs_of_nonneg (φ.nonneg_normed y))
  · intro L hL u
    rw [convolution_def]
    have hint : Integrable (fun t => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) (f t)
        (N (u - t))) volume :=
      ((hfs.continuous.smul (hNc.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport hfc.smul_right)
    rw [← L.integral_comp_comm hint]
    simp [hL]

end ThickPoints.Qe
