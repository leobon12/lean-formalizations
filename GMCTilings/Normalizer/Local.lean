import GMCTilings.Normalizer.Zoom

/-!
# The local functionals of a field

`coneW`: the truncated expectation of the local root functional of a field, with its Poisson process in `B̄(0,R)`. `coneE`: the error of the comparison. Both are bounded and measurable in the field.
(T3 and T4 state Input 4.H for the field on `B(0,R)`, which would need these functionals to be local. W10 proves it on the whole space, so measurability is enough.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The truncated expectation is measurable in the intensity and the mass. -/
theorem measurable_rootW_finPart (R : ℝ) (A : ℝ≥0∞) :
    Measurable fun p : Config (Euc d) × Config (Euc d) => rootW R A (finPart p.1) p.2 := by
  have hI : Measurable fun p : Config (Euc d) × Config (Euc d) => (finPart p.1 : Config (Euc d)) := measurable_finPart.comp measurable_fst
  have hσ : ∀ p : Config (Euc d) × Config (Euc d), SigmaFinite (finPart p.1 : Config (Euc d)) := fun p => by
    by_cases h : p.1 univ = ⊤
    · rw [finPart_of_eq_top h]
      infer_instance
    · rw [finPart_of_ne_top h]
      have : IsFiniteMeasure p.1 := ⟨lt_top_iff_ne_top.2 h⟩
      infer_instance
  have hf : Measurable fun q : (Config (Euc d) × Config (Euc d)) × Config (Euc d) => min A (rootL R q.2 q.1.2) :=
    measurable_const.min (measurable_rootL R measurable_snd (measurable_snd.comp measurable_fst))
  exact Measurable.lintegral_kernel_prod_right' (κ := pppKernel hI hσ) hf

/-- `𝔚`: the truncated local functional of a field, with its Poisson process in `B̄(0,R)`. -/
noncomputable def coneW (d : ℕ) (β₁ β₂ R : ℝ) (A : ℝ≥0∞) (f : DistRd d) : ℝ≥0∞ :=
  rootW R A ((gmc β₁ f).restrict (closedBall 0 R)) ((gmc β₂ f).restrict (closedBall 0 R))

/-- `𝔈`: the error of the comparison. -/
noncomputable def coneE (d : ℕ) (β₁ R K : ℝ) (f : DistRd d) : ℝ≥0∞ := nzProb (K * ((gmc β₁ f) (closedBall 0 R)).toReal)

lemma isFiniteMeasure_restrict_closedBall (β : ℝ) (f : DistRd d) (R : ℝ) : IsFiniteMeasure ((gmc β f).restrict (closedBall 0 R)) := by
  have := isLocallyFiniteMeasure_gmc β f
  exact ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩

lemma measurable_nzProb : Measurable nzProb := by
  unfold nzProb
  fun_prop

lemma measurable_coneE (d : ℕ) (β R K : ℝ) : Measurable (coneE d β R K) := by
  unfold coneE
  exact measurable_nzProb.comp (((Measure.measurable_coe measurableSet_closedBall).comp (measurable_gmc β)).ennreal_toReal.const_mul K)

lemma measurable_coneW (d : ℕ) (β₁ β₂ R : ℝ) (A : ℝ≥0∞) : Measurable (coneW d β₁ β₂ R A) := by
  have h1 : Measurable fun f : DistRd d => ((gmc β₁ f).restrict (closedBall 0 R) : Config (Euc d)) :=
    (measurable_config_restrict measurableSet_closedBall).comp (measurable_gmc β₁)
  have h2 : Measurable fun f : DistRd d => ((gmc β₂ f).restrict (closedBall 0 R) : Config (Euc d)) :=
    (measurable_config_restrict measurableSet_closedBall).comp (measurable_gmc β₂)
  have h3 := (measurable_rootW_finPart (d := d) R A).comp (h1.prodMk h2)
  have e : ((fun p : Config (Euc d) × Config (Euc d) => rootW R A (finPart p.1) p.2) ∘
      fun f : DistRd d => ((gmc β₁ f).restrict (closedBall 0 R), (gmc β₂ f).restrict (closedBall 0 R))) = coneW d β₁ β₂ R A := by
    funext f
    have hfin := isFiniteMeasure_restrict_closedBall β₁ f R
    simp only [Function.comp_apply, coneW]
    rw [finPart_of_ne_top (measure_ne_top _ _)]
  rw [← e]
  exact h3

end GMCTilings.Normalizer
