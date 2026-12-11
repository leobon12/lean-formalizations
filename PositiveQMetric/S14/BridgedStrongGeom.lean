import PositiveQMetric.S14.BridgedStdBorelMap
import PositiveQMetric.S14.BridgedPairSrc
import PositiveQMetric.S13.Unconditional
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# PR-SV-14 round 7: strong rules on the pinned law

* `strong_ae_geometry`: for **every strong rule** (Definition 1.1), almost surely under the pinned
  law: bounded balls, the length property and a deterministic germ inverse-Hölder exponent. This is
  §13's `lemma13_2_unconditional` on F-0's source model, moved to the law by
  `ae_map_of_ae_measurableGraph`. There is no input.
* `BallsAE p D`: a.s. bounded balls under the pinned law. It holds for strong rules
  (`ballsAE_of_strong`) and for canonical rules (`ballsAE_of_canonical`, `…A`).
* `ruleVer_ae_of_balls`, `continuous_val_ruleVer_of_balls`: `BridgedPairSrc`'s versions for any
  rule with `BallsAE`.

SV-14.14 on the pinned law without the locality sandwich (`PairSrcInputsG.fullMixed_law`) and
ASM-5's field 4 without field 5 (`asm5_pairMixedBound_of_srcG`, `…AG`) are in BridgedGuardedLabels,
with the fine-edge moments guarded to `r > 0` (round 6's unguarded `PairSrcInputs` is
uninhabited, F21).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly Classical

variable {p : Parameters}

/-- **§13's a.s. geometry for every strong rule, under the pinned law.** -/
theorem strong_ae_geometry {D : Rule p} (hD : Strong p D) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
      MetricBallsBoundedInput (D g).toExtMetric ∧ (D g).toExtMetric.IsLength ∧
        GermInverseHolder ((D g).toExtMetric.comapEquiv (coordEquiv p.d)) α := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  obtain ⟨h, F, hh, -, h11, -, h16⟩ := S13.lemma13_2_unconditional p D hD.2.1 hD.1 hD.2.2 srcP
    (srcW p.d) (srcW_spec p.d) (srcKernel p.d)
  obtain ⟨α, hα, hgerm⟩ := germInverseHolder_of_SV13_16 srcP (fun ω => D (h ω)) h16
  have hL := hD.2.1.length srcP h hh.1.isLGFPlusCont
  have hmeas : Measurable h := hh.1.measurable
  have hlaw : srcP.map h = HigherDimLQGMetric.normLGFLaw p.d :=
    HigherDimLQGMetric.l9b_map_eq_normLGFLaw (by have := p.dimension; omega) hh
  refine ⟨α, hα, ?_⟩
  rw [← hlaw]
  refine ae_map_of_ae_measurableGraph srcP hmeas (measurableSet_graph_distribution hmeas)
    (Q := fun g => MetricBallsBoundedInput (D g).toExtMetric ∧ (D g).toExtMetric.IsLength ∧
      GermInverseHolder ((D g).toExtMetric.comapEquiv (coordEquiv p.d)) α) ?_
  filter_upwards [h11.1, hL, hgerm] with ω h1 h2 h3
  refine ⟨?_, h2, h3⟩
  intro x R hR
  apply h1.2.1
  refine ⟨R + R, ENNReal.add_lt_top.mpr ⟨hR, hR⟩, fun y hy y' hy' => ?_⟩
  calc D (h ω) (y, y') ≤ D (h ω) (y, x) + D (h ω) (x, y') :=
        (D (h ω)).toExtMetric.triangle y x y'
    _ ≤ R + R := by
        gcongr
        · have e : D (h ω) (y, x) = D (h ω) (x, y) := (D (h ω)).toExtMetric.comm y x
          rw [e]
          exact hy
        · exact hy'

/-- Almost surely bounded balls under the pinned law. -/
def BallsAE (p : Parameters) (D : Rule p) : Prop :=
  ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, MetricBallsBoundedInput (D g).toExtMetric

theorem ballsAE_of_strong {D : Rule p} (hD : Strong p D) : BallsAE p D := by
  obtain ⟨α, -, h⟩ := strong_ae_geometry hD
  exact h.mono fun g hg => hg.1

theorem ballsAE_of_canonical (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    BallsAE p D :=
  I13CanonicalBoundedBallsInput_holds H D hD

theorem ballsAE_of_canonicalA (H : XferS11InputsA p) {D : Rule p} (hD : Canonical p D) :
    BallsAE p D :=
  I13CanonicalBoundedBallsInput_holdsA H D hD

theorem ae_ruleGood_of_balls [NeZero p.d] {D : Rule p} (hB : BallsAE p D) :
    ∀ᵐ ω ∂srcP, ω ∈ ruleGood D := by
  have hlaw : srcP.map (srcField p.d) = HigherDimLQGMetric.normLGFLaw p.d := srcField_law p
  have h : ∀ᵐ g ∂srcP.map (srcField p.d), MetricBallsBoundedInput (D g).toExtMetric := by
    rw [hlaw]
    exact hB
  exact ae_of_ae_map (srcField_measurable p.d).aemeasurable h

theorem ae_ruleGoodM_of_balls [NeZero p.d] {D : Rule p} (hB : BallsAE p D) :
    ∀ᵐ ω ∂srcP, ω ∈ ruleGoodM D := by
  have h0 : srcP (toMeasurable srcP (ruleGood D)ᶜ) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp (ae_ruleGood_of_balls hB)
  rw [ae_iff]
  simpa [ruleGoodM] using h0

theorem ruleVer_ae_of_balls [NeZero p.d] {D : Rule p} (hB : BallsAE p D) :
    ∀ᵐ ω ∂srcP, ruleVer D ω = LSCMetric.toFin (D (srcField p.d ω)) := by
  filter_upwards [ae_ruleGoodM_of_balls hB] with ω hω
  simp [ruleVer, hω]

theorem continuous_val_ruleVer_of_balls [NeZero p.d] {D : Rule p} (hB : BallsAE p D)
    (ω : SrcΩ) : Continuous (ruleVer D ω).toExtMetric.val := by
  have hne : (ruleGoodM D).Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := (ae_ruleGoodM_of_balls hB).exists
    exact ⟨ω₀, hω₀⟩
  by_cases hω : ω ∈ ruleGoodM D
  · rw [show ruleVer D ω = LSCMetric.toFin (D (srcField p.d ω)) by simp [ruleVer, hω]]
    exact continuous_val_toFin _ (ruleGoodM_subset D hω)
  · rw [show ruleVer D ω = LSCMetric.toFin (D (srcField p.d hne.some)) by
      simp [ruleVer, hω, hne]]
    exact continuous_val_toFin _ (ruleGoodM_subset D hne.some_mem)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.strong_ae_geometry
