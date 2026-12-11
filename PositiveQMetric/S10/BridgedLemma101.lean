import PositiveQMetric.S10.Lemma101
import PositiveQMetric.S10.BridgedField
import PositiveQMetric.S04.B2_Erasure

/-!
# Lemma 10.1 (SV-10.1–10.3) for the actual stationary field, with no input

Packet PR-SV-10 (round 2, bridged forms). Paper Lemma 10.1 / (10.1), text lines 1970–1997;
blueprint steps SV-10.1 (fixed deletion), SV-10.2 (stop, localize, add the coarse field) and
SV-10.3 (assembly).

`s10_lemma_10_1` and `s10_contact_crossing` (`S10/Lemma101.lean`) take the §§2–4 inputs of
SV-10.1/SV-10.2. For the actual F-0 fields all of them have landed producers:

* (2.10), Euclidean invariance in law and finite-range locality:
  `Bridges.ConvolutionDecompositionInput_holds`, `ConvolutionSymmetryInput_holds`,
  `FineRestrictionInput_holds` (F-0 / PR-SV-03);
* Lemma 4.3 (`S04WeightedErasureInput`): `S04.B2.s04WeightedErasureInput_holds` (§4);
* measurability (`BridgedField.lean`) and the mollifier support (the closed-ball radius
  `R_ρ` of `tsupport ρ` gives the support radius `R_ρ + 1`).

So Lemma 10.1 holds for the actual stationary field with **no input**: for every kernel radius
`R_K`, mollifier radius `R_ρ` and admissible pair `(p₀, θ)` of the counting condition there is
`k₁` such that for every `k₀ ≥ k₁` and every wide reference shell of radius `R ≥ 2^{k₀}` the
estimate (10.1) holds uniformly in `n`, with `c_n` the lower `p₀`-quantile of the crossing of
that shell.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- The support radius `R_ρ + 1` from a closed ball containing `tsupport ρ`. -/
theorem s10br_support_of_tsupport (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) : ∀ z, Rρ + 1 ≤ ‖z‖ → ρ.1 z = 0 := by
  intro z hz
  by_contra hne
  have hz' := hρ (subset_tsupport _ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hz'
  linarith

/-- **Lemma 10.1 / (10.1) for the actual stationary field, no input.** -/
theorem s10br_lemma_10_1 [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ d * p ≤ θ ^ ((⌈2 * (5 + RK + (Rρ + 1))⌉₊ + 1) ^ d))
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹) :
    ∃ k₁ : ℕ, ∀ k₀ : ℕ, k₁ ≤ k₀ → ∀ R : ℝ, (2 : ℝ) ^ k₀ ≤ R → 1 ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ n : ℕ,
        ENNReal.ofReal a ≤ P {ω | ENNReal.ofReal
          (lfppSetDist ξ (sourceStationary ρ Fd n ω) (obox 0 2) (obox 0 (δ / 8))
            (obox (e₁ d) (δ / 8))) ≤
          ENNReal.ofReal (L * LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (sourceStationary ρ Fd n ω))) p)} := by
  have hP := hW.isProbabilityMeasure
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hρ' : tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 1) :=
    hρ.trans (Metric.closedBall_subset_closedBall (by linarith))
  exact s10_lemma_10_1 hW hd (Bridges.ConvolutionDecompositionInput_holds hW K hF ρ hH)
    (Bridges.ConvolutionSymmetryInput_holds hW K hF ρ)
    (Bridges.FineRestrictionInput_holds hW K hF ρ hH hK (by linarith) hρ') hRK (by linarith)
    (s10br_support_of_tsupport ρ hρ) S04.B2.s04WeightedErasureInput_holds hξ hp0 hp1 hθ1
    hpSmall hθ (fun n x => s10br_measX hF ρ n x) (fun n x => s10br_measH hH n x)
    (s10br_measF hF ρ hH)

/-- **Lemma 10.1 in path form at contact indices, for the actual stationary field, no input**
(the `hcross` premise of SV-10.4, `s10_localized_low_event`). -/
theorem s10br_contact_crossing [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ d * p ≤ θ ^ ((⌈2 * (5 + RK + (Rρ + 1))⌉₊ + 1) ^ d))
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹) :
    ∃ k₁ : ℕ, ∀ k₀ : ℕ, k₁ ≤ k₀ → ∀ R : ℝ, (2 : ℝ) ^ k₀ ≤ R → 1 ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L' : ℝ, 0 < L' ∧ ∃ p' : ℝ, 0 < p' ∧
        ∀ (Cn : ℕ → ℝ) (N : ℕ → ℕ),
          (∀ j, Cn (N j) = LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (sourceStationary ρ Fd (N j) ω))) p) →
          ∀ j, ENNReal.ofReal p' ≤ P {ω | ∃ (γ : ℝ → Space d) (y z : Space d),
            (γ 0 ∈ obox (0 : Rd d) (δ / 8) ∧ γ 1 ∈ obox (e₁ d) (δ / 8)) ∧
            HigherDimLQGMetric.IsPiecewiseC1Path γ y z ∧ MapsTo γ (Icc 0 1) (obox (0 : Rd d) 2) ∧
            weightedLength ξ (sourceStationary ρ Fd (N j) ω) γ <
              ENNReal.ofReal (L' * Cn (N j))} := by
  have hP := hW.isProbabilityMeasure
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hρ' : tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 1) :=
    hρ.trans (Metric.closedBall_subset_closedBall (by linarith))
  exact s10_contact_crossing hW hd (Bridges.ConvolutionDecompositionInput_holds hW K hF ρ hH)
    (Bridges.ConvolutionSymmetryInput_holds hW K hF ρ)
    (Bridges.FineRestrictionInput_holds hW K hF ρ hH hK (by linarith) hρ') hRK (by linarith)
    (s10br_support_of_tsupport ρ hρ) S04.B2.s04WeightedErasureInput_holds hξ hp0 hp1 hθ1
    hpSmall hθ (fun n x => s10br_measX hF ρ n x) (fun n x => s10br_measH hH n x)
    (s10br_measF hF ρ hH)

/-- **SV-10.3 at a natural shell radius, in the exact form of PR-SV-10-B2's
`S10B2ContactCrossingInput P ρ Fd ξ R p₀`** (`S10/B2_Vanishing.lean`; its body is the
conclusion below), for the actual stationary field and **every natural radius `R ≥ 2^{k₁}`**,
no input. The crossing level `p₀` must satisfy the counting condition of SV-10.1 (`hpSmall`,
independent of `R`). -/
theorem s10br_contact_crossing_nat [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p₀ : ℝ} {θ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ d * ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (5 + RK + (Rρ + 1))⌉₊ + 1) ^ d))
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹) :
    ∃ k₁ : ℕ, ∀ R : ℕ, 2 ^ k₁ ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L' : ℝ, 0 < L' ∧ ∃ p' : ℝ, 0 < p' ∧
        ∀ (Cn : ℕ → ℝ) (N : ℕ → ℕ),
          (∀ j, Cn (N j) = LQGMetric.lowerQuantile
            (P.map (fun ω => S07.shellCrossing ξ R (sourceStationary ρ Fd (N j) ω)))
            (ENNReal.ofReal p₀)) →
          ∀ j, ENNReal.ofReal p' ≤ P {ω | ∃ (γ : ℝ → Space d) (y z : Space d),
            (γ 0 ∈ obox (0 : Space d) (δ / 8) ∧ γ 1 ∈ obox (e₁ d) (δ / 8)) ∧
            HigherDimLQGMetric.IsPiecewiseC1Path γ y z ∧
            MapsTo γ (Icc 0 1) (obox (0 : Space d) 2) ∧
            weightedLength ξ (sourceStationary ρ Fd (N j) ω) γ <
              ENNReal.ofReal (L' * Cn (N j))} := by
  obtain ⟨k₁, hk₁⟩ := s10br_contact_crossing hW K hF ρ hH hK hRK hRρ hρ hξ
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ
  refine ⟨k₁, fun R hR => ?_⟩
  have hR' : (2 : ℝ) ^ k₁ ≤ (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hR'
  exact hk₁ k₁ le_rfl (R : ℝ) hR' hR1

end PositiveQMetric

#print axioms PositiveQMetric.s10br_support_of_tsupport
#print axioms PositiveQMetric.s10br_lemma_10_1
#print axioms PositiveQMetric.s10br_contact_crossing
#print axioms PositiveQMetric.s10br_contact_crossing_nat
