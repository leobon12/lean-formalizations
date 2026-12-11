import GMCTilings.Environment.FromRerooting
import GMCTilings.Environment.LBMResolvent
import GMCTilings.Spec.Held
import GMCTilings.Rerooting.Polar
import GMCTilings.Clock.Input
import GMCTilings.Normalizer.Discharge
import GMCTilings.ConeMass.Discharge
import GMCTilings.Voronoi.Inputs
import GMCTilings.GMC.ConeInputs

/-!
# `Environment.LBMInput`, and Theorem 1.1 modulo T5 Theorem 6.5 (GST-W11)

* `lbmInput : LBMInput`, with no hypothesis:
  - `measurable_lbmPath`: GST-W9's `measurable_lbmPath_gmc` (the composite form, ruling G25);
  - `start`: the clock of the cone from `0` is a full clock (GST-W9's `fullFields`), so `X_0 = W_0 = 0`;
  - `resolvent`: the density `r(x, y) = g(x - y)`, `g = greenK` the Brownian Green kernel (`LBMGreen.lean`), and the occupation
    identity without killing (`LBMResolvent.lean`; T5 Lemma 6.1, (6.2) at `λ = 0`, (6.3)).
* `clockLawInput_of_translationTriviality`, `theorem11_of_translationTriviality`: Theorem 1.1 modulo `TranslationTrivialityInput`
  (T5 Theorem 6.5, GST-W6b).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

/-- `(g(x - y))` as a function of `(ν, x, y)` is Borel. -/
theorem measurable_greenK_sub {d : ℕ} :
    Measurable (fun q : Measure (Euc d) × Euc d × Euc d => greenK (q.2.1 - q.2.2)) :=
  measurable_greenK.comp ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))

/-- The Green kernel has degree `d - 2` under the similarities `simPt`. -/
theorem greenK_simPt {d : ℕ} (z : Euc d) {ρ : ℝ} (hρ : 0 < ρ) (x y : Euc d) :
    greenK (simPt z ρ x - simPt z ρ y) = ENNReal.ofReal (ρ ^ ((d : ℝ) - 2)) * greenK (x - y) := by
  have e : simPt z ρ x - simPt z ρ y = ρ⁻¹ • (x - y) := by
    simp only [simPt, ← smul_sub, sub_sub_sub_cancel_right]
  rw [e, greenK_smul (inv_pos.2 hρ), Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le, neg_sub]

/-- **`LBMInput`** (block E for Lemma 6.2), with no hypothesis. -/
theorem lbmInput : LBMInput where
  measurable_lbmPath d γ _ := measurable_lbmPath_gmc (alpha d γ)
  start d γ hγ Ω _ P _ h hc := by
    filter_upwards [ae_mem_fullFields_map hγ hc] with f hf
    exact ae_lbmPath_zero_of_full (fullFields_props hγ.three_le hf).2.2.1
  resolvent d hd := by
    refine ⟨fun _ x y => greenK (x - y), measurable_greenK_sub, fun ν x y => ?_, fun ν z ρ hρ x y => greenK_simPt z hρ x y, ?_⟩
    · show greenK (x - y) = greenK (y - x)
      rw [← neg_sub, greenK_neg]
    · intro γ hγ Ω _ P _ h hc
      filter_upwards [ae_mem_fullFields_map hγ hc] with f hf
      obtain ⟨hlf, hdec, hfull, hX⟩ := fullFields_props hd hf
      refine ⟨fun x y hxy => ⟨greenK_pos _, greenK_lt_top hd (sub_ne_zero.2 hxy)⟩, fun G hG => ?_⟩
      exact lintegral_occupation_eq_of_full hd hdec hfull hX hG

/-- **T6 Lemma 7.1 as `ClockLawInput`**, modulo T5 Theorem 6.5. -/
theorem clockLawInput_of_translationTriviality (hT : TranslationTrivialityInput) : ClockLawInput :=
  clockLawInput_of_rerooting GMCTilings.Rerooting.rerootingInput lbmInput GMCTilings.gmcInput GMCTilings.massBoundsInput
    (GMCTilings.ConeMass.coneMassInput_of_gmcInput GMCTilings.gmcInput GMCTilings.massBoundsInput)
    GMCTilings.Voronoi.poissonInput GMCTilings.Normalizer.normalizerInput hT

/-- **Theorem 1.1, modulo T5 Theorem 6.5** (`TranslationTrivialityInput`, GST-W6b). -/
theorem theorem11_of_translationTriviality (hT : TranslationTrivialityInput) : Theorem11Statement :=
  GMCTilings.Spec.theorem11_of_remaining_inputs GMCTilings.clockInput (clockLawInput_of_translationTriviality hT)
    GMCTilings.Normalizer.normalizerInput

end GMCTilings.Environment
