import AlmostSureLFPP.SkelC1
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Step J9 (`Fat`), part 1: the cosine transform of a mollifier

`cosT ϱ` is the Fourier transform of `ϱ` (`fourier_eq`). It decreases faster than every power (`decay`), it is one at the origin and continuous (`near_zero`), and `ϱ ∗ ϱ` is a mollifier with transform `(cosT ϱ)²` (`exists_sq`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set PositiveQMetric AlmostSureLFPP.Skel
open scoped FourierTransform Convolution SchwartzMap

namespace AlmostSureLFPP.Fat
variable {d : ℕ}

theorem even (ϱ : Mollifier d) (x : Space d) : ϱ.1 (-x) = ϱ.1 x := ϱ.2.2.1 _ _ (norm_neg x)

theorem integrable (ϱ : Mollifier d) : Integrable (ϱ.1 : Space d → ℝ) := ϱ.1.contDiff.continuous.integrable_of_hasCompactSupport ϱ.1.hasCompactSupport

theorem integrable_mul_cos {f : Space d → ℝ} (hf : Integrable f) (ζ : Space d) : Integrable fun x => f x * Real.cos (2 * Real.pi * inner ℝ x ζ) :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => by simpa using Real.abs_cos_le_one _)

theorem integrable_mul_sin {f : Space d → ℝ} (hf : Integrable f) (ζ : Space d) : Integrable fun x => f x * Real.sin (2 * Real.pi * inner ℝ x ζ) :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => by simpa using Real.abs_sin_le_one _)

/-- the cosine transform of an even integrable function is its Fourier transform -/
theorem fourier_eq {f : Space d → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) (ζ : Space d) : 𝓕 (fun x => (f x : ℂ)) ζ = (cosT f ζ : ℂ) := by
  have h0 : ∫ x, f x * Real.sin (2 * Real.pi * inner ℝ x ζ) = 0 := by
    have h := integral_neg_eq_self (fun x => f x * Real.sin (2 * Real.pi * inner ℝ x ζ)) volume
    simp only [he, inner_neg_left, mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  rw [Real.fourier_eq']
  have h1 : ∀ x : Space d, Complex.exp (↑(-2 * Real.pi * inner ℝ x ζ) * Complex.I) • (f x : ℂ) =
      ((f x * Real.cos (2 * Real.pi * inner ℝ x ζ) : ℝ) : ℂ) - Complex.I * ((f x * Real.sin (2 * Real.pi * inner ℝ x ζ) : ℝ) : ℂ) := fun x => by
    have : -2 * Real.pi * inner ℝ x ζ = -(2 * Real.pi * inner ℝ x ζ) := by ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; rw [smul_eq_mul]; ring
  simp_rw [h1]
  rw [integral_sub (integrable_mul_cos hf ζ).ofReal ((integrable_mul_sin hf ζ).ofReal.const_mul _), integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, h0]
  simp [cosT]

theorem cosT_zero (ϱ : Mollifier d) : cosT ϱ.1 0 = 1 := by simpa [cosT] using ϱ.2.2.2

theorem abs_cosT_le (ϱ : Mollifier d) (ζ : Space d) : |cosT ϱ.1 ζ| ≤ 1 := by
  refine (abs_integral_le_integral_abs).trans (le_of_le_of_eq (b := ∫ x, ϱ.1 x) ?_ ϱ.2.2.2)
  refine (integral_mono (integrable_mul_cos (integrable ϱ) ζ).abs (integrable ϱ) fun x => ?_)
  simp only [abs_mul, abs_of_nonneg (ϱ.2.1 x)]
  exact mul_le_of_le_one_right (ϱ.2.1 x) (Real.abs_cos_le_one _)

/-- `ϱ` as a complex Schwartz function -/
def sch (ϱ : Mollifier d) : 𝓢(Space d, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((ϱ.1 x : ℝ) : ℂ)) (ϱ.1.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)) (Complex.ofRealCLM.contDiff.comp ϱ.1.contDiff)

theorem fourier_sch (ϱ : Mollifier d) (ζ : Space d) : (𝓕 (sch ϱ)) ζ = (cosT ϱ.1 ζ : ℂ) := by
  rw [SchwartzMap.fourier_coe, ← fourier_eq (integrable ϱ) (even ϱ)]; rfl

/-- the transform decreases faster than every power -/
theorem decay (ϱ : Mollifier d) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ζ, ‖ζ‖ ^ N * |cosT ϱ.1 ζ| ≤ C := by
  obtain ⟨C, hC, h⟩ := (𝓕 (sch ϱ)).decay N 0
  refine ⟨C, hC, fun ζ => ?_⟩
  simpa [fourier_sch] using h ζ

theorem continuous_cosT (ϱ : Mollifier d) : Continuous (cosT ϱ.1) := by
  have h : cosT ϱ.1 = fun ζ => ((𝓕 (sch ϱ)) ζ).re := funext fun ζ => by rw [fourier_sch, Complex.ofReal_re]
  rw [h]; exact Complex.continuous_re.comp (𝓕 (sch ϱ)).continuous

/-- the transform is at least `1/2` near the origin -/
theorem near_zero (ϱ : Mollifier d) : ∃ c : ℝ, 0 < c ∧ ∀ ζ : Space d, ‖ζ‖ ≤ c → 1 / 2 ≤ cosT ϱ.1 ζ := by
  have h : ∀ᶠ ζ in 𝓝 (0 : Space d), 1 / 2 < cosT ϱ.1 ζ := (continuous_cosT ϱ).continuousAt.eventually_const_lt (by rw [cosT_zero]; norm_num)
  obtain ⟨c, hc, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨c / 2, by positivity, fun ζ hζ => (h ζ (by rw [mem_ball_zero_iff]; linarith)).le⟩

/-- `ϱ ∗ ϱ` is a mollifier; its transform is `(cosT ϱ)²` -/
theorem exists_sq (ϱ : Mollifier d) : ∃ w : Mollifier d, ∀ ζ, cosT w.1 ζ = cosT ϱ.1 ζ ^ 2 := by
  let w : Space d → ℝ := fun x => ∫ y, ϱ.1 y * ϱ.1 (x - y)
  have hw : w = (ϱ.1 : Space d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ] (ϱ.1 : Space d → ℝ) := rfl
  have hc : HasCompactSupport w := hw ▸ ϱ.1.hasCompactSupport.convolution _ ϱ.1.hasCompactSupport
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := hw ▸ ϱ.1.hasCompactSupport.contDiff_convolution_right _ (integrable ϱ).locallyIntegrable ϱ.1.contDiff
  have hr : ∀ x y, ‖x‖ = ‖y‖ → w x = w y := fun x y h => by
    let T := Submodule.reflection (Submodule.span ℝ {x - y})ᗮ
    have hT : T x = y := Submodule.reflection_sub h
    have h2 := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding fun z => ϱ.1 z * ϱ.1 (y - z)
    change _ = ∫ z, ϱ.1 z * ϱ.1 (y - z)
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ϱ.1 z * ϱ.1 (x - z) = ϱ.1 (T z) * ϱ.1 (y - T z)
    rw [ϱ.2.2.1 (T z) z (T.norm_map z), ϱ.2.2.1 (y - T z) (x - z) (by rw [← hT, ← map_sub, T.norm_map])]
  have hi : Integrable w := hs.continuous.integrable_of_hasCompactSupport hc
  have hF : ∀ ζ, cosT w ζ = cosT ϱ.1 ζ ^ 2 := fun ζ => by
    have h1 : (fun x => (w x : ℂ)) = (fun x => ((ϱ.1 x : ℝ) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => ((ϱ.1 x : ℝ) : ℂ)) := by
      funext x
      simp only [w, convolution, ContinuousLinearMap.mul_apply']
      rw [← integral_complex_ofReal]; push_cast; rfl
    have h2 := Real.fourier_mul_convolution_eq (integrable ϱ).ofReal (integrable ϱ).ofReal ζ (R := ℂ) (f₁ := fun x => ((ϱ.1 x : ℝ) : ℂ)) (f₂ := fun x => ((ϱ.1 x : ℝ) : ℂ))
    rw [← h1, fourier_eq hi (fun x => hr _ _ (norm_neg x)), fourier_eq (integrable ϱ) (even ϱ)] at h2
    rw [sq]; exact_mod_cast h2
  refine ⟨⟨⟨w, hs, hc, subset_univ _⟩, fun x => integral_nonneg fun y => mul_nonneg (ϱ.2.1 _) (ϱ.2.1 _), hr, ?_⟩, hF⟩
  have h := hF 0
  rw [cosT_zero] at h
  simpa [cosT] using h

end AlmostSureLFPP.Fat
