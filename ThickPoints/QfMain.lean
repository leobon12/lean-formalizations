import ThickPoints.QfDefs
import ThickPoints.QfPull
import ThickPoints.StatementCheckKernel

/-!
# Step M12: pull-back of the noise by a diffeomorphism

`main_M12 : StM12`. Stronger: `exists_pullback` (the isometry is onto). For users: `isPull_bandVec` (the values on the vectors `k_x = bandVec K a b x`), `isPull_unique`.

Route: `Ψ_*(|det DΨ| dy) = dy` (change of variables), so `(s,y) ↦ (s,Ψ(y))` maps the measure with density `|det DΨ(y)|` to Lebesgue measure on `ℝ × ℝ^d`; then `Qf.exists_pull`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open PositiveQMetric
open HigherDimLFPP (bandKernel bandVec)

namespace ThickPoints.Qf

variable {d : ℕ} {Ψ : Space d → Space d}

theorem measurable_absDet (h1 : ContDiff ℝ 1 Ψ) : Measurable fun y => |(fderiv ℝ Ψ y).det| :=
  (ContinuousLinearMap.continuous_det.comp (h1.continuous_fderiv one_ne_zero)).abs.measurable

/-- `Ψ_*(|det DΨ(y)| dy) = dy`. -/
theorem measurePreserving_space (h1 : ContDiff ℝ 1 Ψ) (h2 : Function.Bijective Ψ) : MeasurePreserving Ψ (dens volume fun y => |(fderiv ℝ Ψ y).det|) volume := by
  refine ⟨h1.continuous.measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (Space d)) (s := Set.univ) nullMeasurableSet_univ
    (fun x _ => ((h1.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt) h2.injective.injOn
  rwa [Set.image_univ, h2.surjective.range_eq, Measure.restrict_univ] at h

/-- `(s,y) ↦ (s,Ψ(y))` maps the measure `|det DΨ(y)| ds dy` to `ds dy`. -/
theorem measurePreserving_pull (h1 : ContDiff ℝ 1 Ψ) (h2 : Function.Bijective Ψ) :
    MeasurePreserving (fun p : ℝ × Space d => (p.1, Ψ p.2)) (dens volume fun p => |(fderiv ℝ Ψ p.2).det|) volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_space h1 h2)
  rwa [prod_withDensity_right (measurable_absDet h1).ennreal_ofReal] at h

/-- The preimage of a null set under `(s,y) ↦ (s,Ψ(y))` is a null set. -/
theorem quasiMeasurePreserving_pull (h1 : ContDiff ℝ 1 Ψ) (h2 : Function.Bijective Ψ) (h3 : ∀ y, (fderiv ℝ Ψ y).det ≠ 0) :
    Measure.QuasiMeasurePreserving (fun p : ℝ × Space d => (p.1, Ψ p.2)) volume volume :=
  (measurePreserving_pull h1 h2).quasiMeasurePreserving.mono_left
    (ac_dens ((measurable_absDet h1).comp measurable_snd) fun p => abs_pos.2 (h3 p.2))

/-- **M12, with an isometry onto `𝓗`.** -/
theorem exists_pullback (h1 : ContDiff ℝ 1 Ψ) (h2 : Function.Bijective Ψ) (h3 : ∀ y, (fderiv ℝ Ψ y).det ≠ 0) :
    ∃ U : WhiteNoiseIndex d ≃ₗᵢ[ℝ] WhiteNoiseIndex d, IsPull Ψ U.toLinearIsometry := by
  have hΨ : MeasurableEmbedding Ψ := h1.continuous.measurableEmbedding h2.injective
  let E : Space d ≃ᵐ Space d :=
    { toEquiv := Equiv.ofBijective Ψ h2
      measurable_toFun := h1.continuous.measurable
      measurable_invFun := fun s hs => by
        rw [← Equiv.image_eq_preimage_symm]
        exact hΨ.measurableSet_image.2 hs }
  exact exists_pull (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) E) ((measurable_absDet h1).comp measurable_snd)
    (fun p => abs_pos.2 (h3 p.2)) (measurePreserving_pull h1 h2)

/-- **M12.** -/
theorem main_M12 : StM12 := fun _ _ h1 h2 h3 => by
  obtain ⟨U, hU⟩ := exists_pullback h1 h2 h3
  exact ⟨U.toLinearIsometry, hU⟩

/-- The formula determines the isometry. -/
theorem isPull_unique {U V : WhiteNoiseIndex d →ₗᵢ[ℝ] WhiteNoiseIndex d} (hU : IsPull Ψ U) (hV : IsPull Ψ V) : U = V :=
  LinearIsometry.ext fun f => Lp.ext ((hU f).trans (hV f).symm)

/-- **Values of a pull-back on the vectors `k_x`**: for a kernel `K` of Section 2 and `0 < a`, `(U k_x)(s,y) = |det DΨ(y)|^{1/2} k_x(s,Ψ(y))` almost everywhere, with the explicit function `k_x = bandKernel K a b x`. -/
theorem isPull_bandVec (h1 : ContDiff ℝ 1 Ψ) (h2 : Function.Bijective Ψ) (h3 : ∀ y, (fderiv ℝ Ψ y).det ≠ 0)
    {U : WhiteNoiseIndex d →ₗᵢ[ℝ] WhiteNoiseIndex d} (hU : IsPull Ψ U) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Space d) :
    (U (bandVec K a b x) : ℝ × Space d → ℝ) =ᵐ[volume] fun p => √|(fderiv ℝ Ψ p.2).det| * bandKernel K a b x (p.1, Ψ p.2) := by
  filter_upwards [hU (bandVec K a b x), (quasiMeasurePreserving_pull h1 h2 h3).ae (ST.coeFn_bandVec hK ha b x)] with p h4 h5
  rw [h4, h5]

end ThickPoints.Qf
