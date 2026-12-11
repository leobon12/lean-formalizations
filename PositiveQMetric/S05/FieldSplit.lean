import PositiveQMetric.S05.Inputs
import PositiveQMetric.Field.StationaryRealization

/-!
# The law part of the split (4.1) for the actual convolution field (F-0)

Discharges `FineSplitLawInput` (the exact split, the measurability of the fine
field and its scaling law `F_(ℓ,n)(y + 2^-ℓ ·) =_law X_(n-ℓ)`) for the actual
stationary convolution field of §2 built in F-0:
`X_n = mollifiedField ρ 2^-n F`, `G_(ℓ,n) = (sharp H_ℓ) * ρ_(2^-n)`,
`F_(ℓ,n) = (F - H_ℓ) * ρ_(2^-n)`, using `stationaryField_split` and
`stationaryFine_scaling_contField`. Together with the locality part
`FineLocalityInput` this gives `FineSplitInput` (`fineSplitInput_of_parts`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The coarse sharp field `H_ℓ` as a continuous function. -/
def coarseCont {K : NoiseKernel d} {W : WhiteNoiseIndex d → Ω → ℝ}
    (Hk : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k))
    (ℓ : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  ⟨fun u => Hk ℓ u ω, (hH ℓ).continuous ω⟩

/-- `X_n = H_{0,∞} * ρ_(2^-n)`. -/
def convField (ρ : Mollifier d) (F : Ω → Distribution d) (n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  mollifiedField ρ (dyadicScale (n : ℝ≥0)) (F ω)

/-- `G_(ℓ,n) = H_ℓ * ρ_(2^-n)`. -/
def convCoarse {K : NoiseKernel d} {W : WhiteNoiseIndex d → Ω → ℝ} (ρ : Mollifier d)
    (Hk : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k))
    (ℓ n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  ⟨coarseMollification ρ (n : ℝ≥0) (coarseCont Hk hH ℓ ω),
    continuous_mollify ρ _ (HigherDimLQGMetric.ofCont (coarseCont Hk hH ℓ ω))⟩

/-- `F_(ℓ,n) = (H_{0,∞} - H_ℓ) * ρ_(2^-n)`. -/
def convFine {K : NoiseKernel d} {W : WhiteNoiseIndex d → Ω → ℝ} (ρ : Mollifier d)
    (F : Ω → Distribution d)
    (Hk : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k))
    (ℓ n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  mollifiedField ρ (dyadicScale (n : ℝ≥0)) (fineBelow (F ω) (coarseCont Hk hH ℓ ω))

/-- **`FineSplitLawInput` for the F-0 convolution field.** -/
theorem fineSplitLaw_conv {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (ρ : Mollifier d) (Hk : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k)) :
    FineSplitLawInput P (convField ρ F) (convCoarse ρ Hk hH) (convFine ρ F Hk hH) := by
  intro ℓ n hℓn
  have hbelow : Measurable fun ω => fineBelow (F ω) (coarseCont Hk hH ℓ ω) :=
    HigherDimLQGMetric.wns_measurable_sub_ofCont hF.measurable (hH ℓ).continuous
      (hH ℓ).measurable
  have hFm : Measurable (convFine ρ F Hk hH ℓ n) := (measurable_mollifiedField ρ _).comp hbelow
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, hFm, fun y => ?_⟩
  · ext x
    exact stationaryField_split ρ (n : ℝ≥0) (F ω) (coarseCont Hk hH ℓ ω) x
  · have hkt : ((ℓ : ℕ) : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hℓn
    have hlaw := stationaryFine_scaling_contField hW K hF ρ (ℓ : ℝ≥0) (n : ℝ≥0) hkt y (hH ℓ)
    have hsc : (dyadicScale ((ℓ : ℕ) : ℝ≥0)).1 = rscale ℓ := dyadicScale_nat ℓ
    have hsub : ((n - ℓ : ℕ) : ℝ≥0) = (n : ℝ≥0) - (ℓ : ℝ≥0) := Nat.cast_tsub n ℓ
    have hmeas1 : Measurable (fun ω => fieldPullback (rscale ℓ) y (convFine ρ F Hk hH ℓ n ω)) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact (ContinuousMap.measurable_eval (y + rscale ℓ • x)).comp hFm
    have hmeas2 : Measurable (convField ρ F (n - ℓ)) :=
      (measurable_mollifiedField ρ _).comp hF.measurable
    refine ⟨hmeas1.aemeasurable, hmeas2.aemeasurable, ?_⟩
    have e1 : (fun ω => fieldPullback (rscale ℓ) y (convFine ρ F Hk hH ℓ n ω)) =
        (fun ω => (⟨fun x => stationaryField ρ (n : ℝ≥0) (fineBelow (F ω)
          ⟨fun u => Hk ℓ u ω, (hH ℓ).continuous ω⟩) (y + (dyadicScale ((ℓ : ℕ) : ℝ≥0)).1 • x),
          (continuous_stationaryField ρ _ _).comp
            (by fun_prop : Continuous fun x : Space d =>
              y + (dyadicScale ((ℓ : ℕ) : ℝ≥0)).1 • x)⟩ : C(Space d, ℝ))) := by
      funext ω
      ext x
      simp only [fieldPullback, convFine, ContinuousMap.coe_mk, hsc]
      rfl
    have e2 : convField ρ F (n - ℓ) = fun ω => mollifiedField ρ
        (dyadicScale ((n : ℝ≥0) - (ℓ : ℝ≥0))) (F ω) := by
      funext ω
      simp only [convField, hsub]
    rw [e1, e2]
    exact hlaw

end PositiveQMetric

#print axioms PositiveQMetric.fineSplitLaw_conv
