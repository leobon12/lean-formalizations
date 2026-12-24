import ThickPoints.StatementDefs
import NonposCharge.Proofs.S14StrNoise

/-!
# Probability spaces in every universe

`ae_every_universe`: what holds almost surely for the bands of every white noise on every probability space in `Type`, holds almost surely in every universe. The property `Φ` of the sequence of functions need not be measurable.
The pair (noise, bands) is a random element of `(L² → ℝ) × C(ℝ^d)^ℕ`, a space in `Type`, and its coordinates are a white noise and its bands.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Of

universe u

variable {d : ℕ}

theorem ae_every_universe {K : Space d → ℝ} {Φ : (ℕ → Space d → ℝ) → Prop}
    (h : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H → ∀ᵐ ω ∂P, Φ fun n x => H n x ω)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, Φ fun n x => H n x ω := by
  let T : Ω → (WhiteNoiseIndex d → ℝ) × (ℕ → C(Space d, ℝ)) := fun ω => (fun f => W f ω, fun n => ⟨fun x => H n x ω, (hH n).continuous ω⟩)
  have hT : Measurable T := (measurable_pi_iff.2 hW.measurable).prodMk
    (measurable_pi_iff.2 fun n => ContinuousMap.measurable_iff_eval.2 (hH n).measurable)
  have m1 : ∀ f : WhiteNoiseIndex d, Measurable fun p : (WhiteNoiseIndex d → ℝ) × (ℕ → C(Space d, ℝ)) => p.1 f := fun f => (measurable_pi_apply f).comp measurable_fst
  have m2 : ∀ (n : ℕ) (x : Space d), Measurable fun p : (WhiteNoiseIndex d → ℝ) × (ℕ → C(Space d, ℝ)) => p.2 n x := fun n x =>
    (continuous_eval_const (F := C(Space d, ℝ)) x).measurable.comp ((measurable_pi_apply n).comp measurable_snd)
  have hW' : IsWhiteNoise (P.map T) (fun f p => p.1 f) := NonposCharge.Proofs.isWhiteNoise_map m1 hT hW
  have hH' : IsBandSequence (P.map T) (fun f p => p.1 f) K (fun n x p => p.2 n x) := fun n =>
    { continuous := fun p => (p.2 n).continuous
      measurable := m2 n
      ae_eq := fun z => (ae_map_iff hT.aemeasurable (measurableSet_eq_fun (m2 n z) (m1 _))).2 ((hH n).ae_eq z) }
  exact ae_of_ae_map hT.aemeasurable (h _ _ _ hW' hH')

end ThickPoints.Of
