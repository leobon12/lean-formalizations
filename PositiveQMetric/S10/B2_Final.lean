import PositiveQMetric.S10.B2_Interfaces
import PositiveQMetric.S07.BridgedS06
import PositiveQMetric.S07.BridgedRawCore
import PositiveQMetric.Interfaces.I03Close
import PositiveQMetric.Interfaces.I03Pinned
import PositiveQMetric.Interfaces.I03LargeRatio

/-!
# I05 and I06 from §10's SV-10.6 output alone (and SV-10.12 for I06)

Packet PR-SV-10-B2. `B2_Interfaces.lean` proves IF-05's `I05Section10Input` and IF-06's
`I06Section10Input` from IF-03's `S06AnnularQIdentificationInput` and the bundle `S10B2Inputs`
(§4's raw core, §6's Corollary 6.3 at two reference geometries, and the SV-10.6 output). Here
every input other than the SV-10.6 output is discharged by results of other packets:

* `S06AnnularQIdentificationInput` (Proposition 6.2 with SV-04.12): IF-03's
  `i03_annularQIdentification_holds` with `i03_annularPointExponentInput_holds` (`I03Close`,
  from §6's `s06_annularPointExponentInput_holds_of_raw`) and `i03_pointIdent_holds`
  (`I03Pinned`);
* `S04RawCoreConstructionInput` (SV-04.14): §7's `s07_s04RawCoreConstructionInput_source`
  (`S07/BridgedRawCore.lean`, PR-SV-04-B3's proof adopted by PR-SV-07);
* `S06ReferenceMomentInput` for the convolution field and `S06PointMomentRateInput` for the
  sharp field at `(0,e₁;(-3/2,3/2)^d)` (Corollary 6.3 at `Q = annularQ K ξ`):
  §7's `s07_referenceMomentInput_conv`, `s07_pointMomentRateInput_sharp_small`
  (`S07/BridgedS06.lean`).

What remains is `S10B2VanishingInputs` (the SV-10.6 output for the actual objects, at a
crossing-shell radius `R` chosen per kernel) and, for I06, SV-10.12 (`S10B2EndpointInput`).

These imports (`S07/BridgedS06`, `S07/BridgedRawCore`) were untracked §7 continuation files
when this module was written (21:30 CET); `B2_Interfaces.lean` does not depend on them.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-- **IF-03's `S06AnnularQIdentificationInput`, proved** (`Q_a = Q` under `Q > 0`). -/
theorem s10b2_annularQIdentification (p : Parameters) : S06AnnularQIdentificationInput p :=
  i03_annularQIdentification_holds p (i03_annularPointExponentInput_holds p)
    (i03_pointIdent_holds p)

/-- **The SV-10.6 output at one realization**: one moment order `p_m` in §7's range and one
admissible crossing level `p₀` of §§5, 7 at shell radius `R` with the vanishing bridge
`S10B2VanishingInput` for every small envelope slack. -/
def S10B2VanishingBundle {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : NoiseKernel d)
    (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ Q : ℝ) (R : ℕ) : Prop :=
  ∃ pm : ℝ, 0 < pm ∧ pm < 1 / 8 ∧ 8 * pm * ξ < Q ∧
    ∃ (RK Rρ p₀ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) ∧ 0 ≤ RK ∧ 0 ≤ Rρ ∧
      tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ ∧ 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ θ ≤ 1 ∧
      (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ ∧
      (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ ∧
      ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → S10B2VanishingInput P ρ Fd ξ pm Q η R p₀

/-- **The only §10 input left for I05**: under `Q > 0` and I02, for every kernel there is a
natural crossing-shell radius `R` such that the SV-10.6 output holds for the actual stationary
field of every white noise and fine version. -/
def S10B2VanishingInputs (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ExponentStatement p → ∀ K : NoiseKernel p.d, ∃ R : ℕ, 0 < R ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ Fd : Ω → Distribution p.d, IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd →
      S10B2VanishingBundle P K p.ρ Fd p.ξ.1 (Q p) R

/-- **`S10B2Inputs` from the SV-10.6 output alone**: §4's raw core and §6's Corollary 6.3
are discharged by §7's bridged results, at `Q = Q p = annularQ K ξ`. -/
theorem s10b2_inputs_of_vanishing (p : Parameters) (hvan : S10B2VanishingInputs p) :
    S10B2Inputs p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ hexp K
  obtain ⟨R, hR, hv⟩ := hvan hQ hexp K
  refine ⟨R, hR, ?_⟩
  intro Ω _ P W hW Fd Hs hF hH
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  have hQ' : 0 < annularQ K p.ξ.1 := hQa ▸ hQ
  obtain ⟨pm, hpm, hpm8, hpmQ, hvanR⟩ := hv hW Fd hF
  have hpQ2 : pm < 2 * annularQ K p.ξ.1 / p.ξ.1 := by
    rw [hQa, lt_div_iff₀ hξ]
    nlinarith
  obtain ⟨RK, -, hK⟩ := s10b2_kernel_radius K
  obtain ⟨Rρ, hRρ, hρ⟩ := s10b2_mollifier_radius p.ρ
  have hRaw := s07_s04RawCoreConstructionInput_source p.dimension hW K hF p.ρ hH hK hRρ hρ hξ
    (Q p)
  have hMoment := s07_referenceMomentInput_conv p.dimension hW K hF p.ρ hH hξ hQ' hpm hpQ2
  have hSharp := s07_pointMomentRateInput_sharp_small p.dimension hW K hH p.ρ hξ hQ' hpm hpQ2
  rw [hQa] at hMoment hSharp
  exact ⟨hRaw, pm, hpm, hpm8, hpmQ, hMoment, hSharp, hvanR⟩

/-- **IF-05's `I05Section10Input` from the SV-10.6 output alone.** -/
theorem s10b2_i05Section10Input_final (p : Parameters) (hvan : S10B2VanishingInputs p) :
    I05Section10Input p :=
  s10b2_i05Section10Input p (s10b2_annularQIdentification p) (s10b2_inputs_of_vanishing p hvan)

/-- **I05 (bounded comparison, pinned) from the SV-10.6 output alone.** -/
theorem s10b2_i05_holds_final (p : Parameters) (hQ : 0 < Q p) (exponent : ExponentStatement p)
    (hvan : S10B2VanishingInputs p) : BoundedComparisonStatement p :=
  s10b2_i05_holds p hQ exponent (s10b2_annularQIdentification p)
    (s10b2_inputs_of_vanishing p hvan)

/-- **IF-06's `I06Section10Input` from the SV-10.6 output and SV-10.12.** -/
theorem s10b2_i06Section10Input_final (p : Parameters) (hvan : S10B2VanishingInputs p)
    (hend : S10B2EndpointInput p) : I06Section10Input p :=
  s10b2_i06Section10Input p (s10b2_annularQIdentification p) (s10b2_inputs_of_vanishing p hvan)
    hend

/-- **I06 (Theorem 11.1 items 1–3, pinned) from the SV-10.6 output and SV-10.12.** -/
theorem s10b2_i06_holds_final (p : Parameters) (hQ : 0 < Q p) (hvan : S10B2VanishingInputs p)
    (hend : S10B2EndpointInput p) : QuantitativeOutputStatement p :=
  s10b2_i06_holds p hQ (s10b2_annularQIdentification p) (s10b2_inputs_of_vanishing p hvan) hend

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_annularQIdentification
#print axioms PositiveQMetric.s10b2_inputs_of_vanishing
#print axioms PositiveQMetric.s10b2_i05Section10Input_final
#print axioms PositiveQMetric.s10b2_i05_holds_final
#print axioms PositiveQMetric.s10b2_i06Section10Input_final
#print axioms PositiveQMetric.s10b2_i06_holds_final
