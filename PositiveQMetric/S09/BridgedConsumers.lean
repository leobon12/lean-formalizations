import PositiveQMetric.S09.BridgedInputs

/-!
# §9 steps for the actual sharp fields: SV-09.4 and the SV-09.13 envelope factor (bridged)

* `measurable_iSup_abs_of_continuous`: a compact (indeed any) supremum `ω ↦ sup_{z ∈ s} |H z ω|` of
  a field that is measurable at every point and continuous in space is measurable — the supremum
  equals the supremum over a countable dense subset of `s` (`Dense.ciSup'`).
* `measurable_depthSupMax`, and **SV-09.4 for the sharp fields** `correction_exp_moment_sharp`:
  the literal correction `Z*_N = C*(1 + M_N) + T_{N,M_N}` has every fixed exponential moment
  uniformly in `N`, from E-21's Lemma 2.5(1) (`s02DepthSupMomentInput_sharp`) and §5's depth tail
  (`S05FirstGoodDepthTailInput`, owner §5).
* **The SV-09.13 envelope factor for the sharp model** `core_envelope_sharp`:
  `2^{-K} C_{n-K} ≤ K_δ 2^{-(ξQ-δ)K} C_n` for §7's literal crossing envelope, from
  `s08EnvelopeRatiosInput_sharp` (§7) and the positivity of the §7 crossing quantiles.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- Pointwise measurable, spatially continuous fields have measurable suprema over every set:
the supremum is attained along a countable dense subset. -/
theorem measurable_iSup_abs_of_continuous {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Space d → Ω → ℝ} (hm : ∀ z, Measurable (H z)) (hc : ∀ ω, Continuous (fun z => H z ω))
    (s : Set (Space d)) : Measurable (fun ω => ⨆ z : s, |H z ω|) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense s
  have : Countable D := hDc.to_subtype
  have heq : (fun ω => ⨆ z : s, |H z ω|) = fun ω => ⨆ z : D, |H z.1.1 ω| := by
    funext ω
    have hcont : Continuous (fun z : s => |H z.1 ω|) :=
      continuous_abs.comp ((hc ω).comp continuous_subtype_val)
    exact (hDd.ciSup' hcont).symm
  rw [heq]
  exact Measurable.iSup fun z => (hm z.1.1).abs

/-- The literal `T_{N,m}` of SV-09.4 is measurable. -/
theorem measurable_depthSupMax {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : ℕ → Space d → Ω → ℝ} (hm : ∀ j z, Measurable (H j z))
    (hc : ∀ j ω, Continuous (fun z => H j z ω)) (x₀ : Space d) (R : ℝ) (N m : ℕ) :
    Measurable (depthSupMax H x₀ R N m) := by
  unfold depthSupMax
  apply Finset.measurable_range_sup''
  intro j _
  exact measurable_iSup_abs_of_continuous (hm j) (hc j) _

/-- **SV-09.4 and (9.2) for the sharp fields.** The literal random-depth correction built from
the sharp-field suprema `T_{N,m} = depthSupMax` has every fixed exponential moment uniformly in
the cutoff; the only remaining input is §5's first-good-depth tail. -/
theorem correction_exp_moment_sharp {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {H : ℕ → Rd d → Ω → ℝ}
    (hH : ∀ j : ℕ, IsBandVersion P W κ ((2 : ℝ) ^ (-(j : ℝ))) 1 (H j))
    (x₀ : Space d) {R : ℝ} (hR : 0 ≤ R) {M : ℕ → Ω → ℕ} (hM : ∀ N, Measurable (M N))
    (hMrange : ∀ N ω, M N ω ≤ N + 1) (hdepth : S05FirstGoodDepthTailInput P M) (Cstar : ℝ) :
    ∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
      Integrable (fun ω => Real.exp (q * coareaCorrection Cstar M (depthSupMax H x₀ R) N ω)) P ∧
      (∫ ω, Real.exp (q * coareaCorrection Cstar M (depthSupMax H x₀ R) N ω) ∂P) ≤ Dq := by
  have := hW.isProbabilityMeasure
  have hT : ∀ N m, Measurable (depthSupMax H x₀ R N m) := fun N m =>
    measurable_depthSupMax (fun j z => (hH j).measurable z) (fun j ω => (hH j).continuous ω) x₀ R
      N m
  exact correction_exp_moment_of_inputs P hM hT hMrange hdepth
    (s02DepthSupMomentInput_sharp hκ hW hH x₀ hR) Cstar

/-- **The SV-09.13 envelope factor for the sharp model.** For §7's literal crossing envelope
`C = crossingEnvelope c (1-ξQ-η)` of the sharp dyadic realization,
`2^{-K} C_{n-K} ≤ K_δ 2^{-(ξQ-δ)K} C_n` for all `K ≤ n`: the hypothesis `henv` of
`core_ratio_truncated_le` with `a_G = ξQ - δ`. Remaining inputs: §7's §4 inputs. -/
theorem core_envelope_sharp {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R) (hη : 0 < η)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P H ξ R (1-ξ*Q) p0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kδ : ℝ, 0 < Kδ ∧ ∀ n k : ℕ, k ≤ n →
      (2 : ℝ) ^ (-(k : ℝ)) * crossingEnvelope (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => S07.shellCrossing ξ R (H n · ω))) p0) (1-ξ*Q-η) (n - k) ≤
        Kδ * (2 : ℝ) ^ (-(ξ * Q - δ) * k) * crossingEnvelope (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => S07.shellCrossing ξ R (H n · ω))) p0) (1-ξ*Q-η) n := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hc : ∀ n, 0 < LQGMetric.lowerQuantile
      (P.map (fun ω => S07.shellCrossing ξ R (H n · ω))) p0 := fun n =>
    HigherDimLFPP.Conc.lowerQuantile_map_pos
      (measurable_acrossDist (hH.band n).continuous (hH.band n).measurable
        ξ 0 (2*R) R).aemeasurable
      (ae_of_all _ fun ω => acrossDist_pos (Nat.pos_of_ne_zero (NeZero.ne d))
        ((hH.band n).continuous ω) hR0.le (by linarith)) hp0 hp1
  have henv := s08EnvelopeRatiosInput_sharp (p := p) K hH hRK hErase hξ hR hη hp0 hp1 hθ1
    hpSmall hθ hRate
  obtain ⟨Kδ, hKδ, h⟩ := core_envelope_of_input hδ (crossingEnvelope_pos hc _) henv
  refine ⟨Kδ, hKδ, fun n k hkn => ?_⟩
  have := h n k hkn
  have heq : -(1 - (1 - ξ * Q) - δ) = -(ξ * Q - δ) := by ring
  rwa [heq] at this

end PositiveQMetric

#print axioms PositiveQMetric.measurable_iSup_abs_of_continuous
#print axioms PositiveQMetric.measurable_depthSupMax
#print axioms PositiveQMetric.correction_exp_moment_sharp
#print axioms PositiveQMetric.core_envelope_sharp
