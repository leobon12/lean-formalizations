import MathFin.Probability.Brownian.LevyCharacterization

/-!
# Optional sampling and the Brownian identification in DDS

The sampling theorem here is for true martingales and stopping times bounded
at each new deterministic time. The final lemma explicitly exposes the two
local-martingale sampling obligations needed for an unbounded inverse clock.
It does not assert the DDS representation theorem.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InteractingSLE.Ito.GenCont

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- Read a process at a finite random time. -/
def readAt (M : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M (τ t ω) ω

/-- The filtration at a monotone family of stopping times. -/
def samplingFiltration {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime 𝓕 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hm : ∀ ω, Monotone (τ · ω)) : Filtration ℝ≥0 mΩ where
  seq t := (hτ t).measurableSpace
  mono' s t hst := (hτ s).measurableSpace_mono (hτ t)
    (fun ω => WithTop.coe_le_coe.2 (hm ω hst))
  le' t := (hτ t).measurableSpace_le

lemma stronglyAdapted_readAt (hM : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous (M · ω)) {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime 𝓕 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hm : ∀ ω, Monotone (τ · ω)) :
    StronglyAdapted (samplingFiltration hτ hm) (readAt M τ) := by
  intro t
  change StronglyMeasurable[(hτ t).measurableSpace] _
  convert
    stronglyMeasurable_stoppedValue
      (hM.isStronglyProgressive_of_rightContinuous (fun ω => (hc ω).isRightContinuous))
      (fun ω => (hc ω).isRightContinuous) (hτ t) using 1
  rfl

/-- Optional sampling along a monotone family, bounded at each new time. -/
theorem martingale_readAt [IsFiniteMeasure P] [Approximable 𝓕 P]
    (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous (M · ω))
    {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime 𝓕 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hm : ∀ ω, Monotone (τ · ω)) (hb : ∀ t, ∃ R, ∀ ω, τ t ω ≤ R) :
    Martingale (readAt M τ) (samplingFiltration hτ hm) P := by
  refine ⟨stronglyAdapted_readAt hM.stronglyAdapted hc hτ hm, fun s t hst => ?_⟩
  obtain ⟨R, hR⟩ := hb t
  have h := hM.stoppedValue_min_ae_eq_condExp'
    (fun ω => (hc ω).isRightContinuous) (hτ t) (hτ s)
    (n := R) (fun ω => by exact_mod_cast hR ω)
  have hmin : (fun ω => min (τ t ω : WithTop ℝ≥0) (τ s ω)) =
      (fun ω => (τ s ω : WithTop ℝ≥0)) := by
    funext ω
    exact min_eq_right (WithTop.coe_le_coe.2 (hm ω hst))
  rw [hmin] at h
  exact h.symm

/-- Lévy identifies the sampled process once optional sampling has supplied the
two local martingales. The clock identity converts the sampled bracket to time.
The local-martingale premises are the remaining DDS sampling obligations. -/
theorem isFilteredPreBrownian_readAt_of_sampling [IsProbabilityMeasure P]
    (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω))
    {τ : ℝ≥0 → Ω → ℝ≥0} {A : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ t, IsStoppingTime 𝓕 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hm : ∀ ω, Monotone (τ · ω))
    (hBc : ∀ ω, Continuous (readAt M τ · ω)) (hB0 : ∀ ω, readAt M τ 0 ω = 0)
    (hAτ : ∀ t ω, A (τ t ω) ω = (t : ℝ))
    (hB : IsLocalMartingale (readAt M τ) (samplingFiltration hτ hm) P)
    (hB2 : IsLocalMartingale (readAt (fun t ω => M t ω ^ 2 - A t ω) τ)
      (samplingFiltration hτ hm) P) :
    IsFilteredPreBrownian (readAt M τ) (samplingFiltration hτ hm) P := by
  apply MathFin.LevyCharacterization.isFilteredPreBrownian_of_localMartingale
    (stronglyAdapted_readAt hM hc hτ hm) hBc hB0 hB
  have heq : readAt (fun t ω => M t ω ^ 2 - A t ω) τ =
      (fun t ω => readAt M τ t ω ^ 2 - (t : ℝ)) := by
    funext t ω
    simp only [readAt, hAτ]
  rwa [← heq]

end InteractingSLE.Ito.GenCont
