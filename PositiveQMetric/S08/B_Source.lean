import PositiveQMetric.S08.B_TerminalDepth
import PositiveQMetric.S07.BridgedConvolution
import PositiveQMetric.S07.SourceEnvelopes
import PositiveQMetric.Prelim.E21StationaryMoment
import PositiveQMetric.Bridges.F0.S05

/-!
# §2 and §7 inputs of the §8 template theorem, discharged for the actual field (PR-SV-08-B)

The actual field of the paper in the stationary convolution model (F-0, §3 `SourceBridge`, §7
`BridgedConvolution`): white noise `W`, kernel `K`, fine version `Fd`, sharp versions `Hs`, mollifier
`ρ`; the terminal field `X_N = sourceStationary ρ Fd N` and the coarse field
`H_m = sourceSharp Hs _ m`; the literal §7 envelopes in the convolution model
`A = referencePointMoment …`, `C = crossingEnvelope c (1-ξQ-η)`, `B = combinedEnvelope A C`,
`R = recordRatio A C` (`s08SrcA`, `s08SrcC`, `s08SrcB`, `s08SrcR`).

* `s08AbsoluteSupMomentInput_stationary` — Lemma 2.5(1) for `X`, from E-21's
  `stationary_field_exp_sup_abs` (ce0513a2e), no input;
* `s08AbsoluteSupMomentInput_sharpSource` — Lemma 2.5(1) for `H`, from the forward prover's
  `sharp_absoluteSupMomentInput` (E-21's `sharp_field_exp_sup_abs`), no input;
* `s08EnvelopeRatiosInput_conv` — (7.3) for the literal convolution envelopes, from §7's
  `convolution_reference_envelope_ratios` with every §2/§3 input discharged by the §7 source bridges
  (eca015eab: `convolutionDecompositionInput_source`, `fineRestrictionInput_source`,
  `e21PolynomialOscillationInput_source`, `sharpBand_invPow`, `measX`, `measF`); the inputs left are
  §7's own §4 inputs `S04WeightedErasureInput` (SV-04.6) and `S04AnnularQuantileRateInput` (SV-04.9);
* `s08SrcB_pos`, `one_le_s08SrcR` — positivity of the literal envelopes;
* **`s08_prop82_source`** — Proposition 8.2 / (8.2) for the cubical template and the actual field,
  with the blueprint's quantifier order, conditional on: the success-form SV-08.4 tail and
  SV-08.5–SV-08.7 good branch (the shapes of the forward prover's `s08Success_tail` and
  `s08_good_branch`), and §4's two inputs of (7.3).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### Lemma 2.5(1) -/

/-- **Lemma 2.5(1) for the actual terminal field** `X_n = H_{0,∞} * ρ_{2^{-n}}` (E-21). -/
theorem s08AbsoluteSupMomentInput_stationary [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) :
    S08AbsoluteSupMomentInput P (fun n ω => sourceStationary ρ Fd (n : ℝ≥0) ω) := by
  intro u R hu hR
  obtain ⟨C, hC, h⟩ := stationary_field_exp_sup_abs K ρ hW hF
    (HigherDimLFPP.Osc.box (0 : Space d) R) (HigherDimLFPP.Osc.isCompact_box _ _).isBounded u hu
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨hi, hb⟩ := h n
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm.trans_le (ENNReal.ofReal_le_ofReal hb)

/-- **Lemma 2.5(1) for the actual coarse (sharp) field** `H_m` (E-21 via the forward prover). -/
theorem s08AbsoluteSupMomentInput_sharpSource [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S08AbsoluteSupMomentInput P
      (fun m ω => sourceSharp Hs (fun k => (hH k).continuous) (m : ℝ≥0) ω) :=
  sharp_absoluteSupMomentInput hW K _ (fun n => hH (n : ℝ≥0))

/-! ### The literal §7 envelopes in the convolution model and (7.3) -/

/-- The reference point moments `A_n` of the actual convolution field. -/
def s08SrcA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ p : ℝ) (ρ : Mollifier d)
    (Fd : Ω → Distribution d) : ℕ → ℝ :=
  referencePointMoment P ξ p (fun (n : ℕ) x ω => sourceStationary ρ Fd (n : ℝ≥0) ω x)

/-- The crossing quantiles `c_n` of the actual convolution field. -/
def s08SrcQuantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ R : ℝ) (p0 : ℝ≥0∞)
    (ρ : Mollifier d) (Fd : Ω → Distribution d) : ℕ → ℝ := fun n =>
  LQGMetric.lowerQuantile (P.map (fun ω => S07.shellCrossing ξ R (sourceStationary ρ Fd (n : ℝ≥0) ω)))
    p0

/-- The crossing envelope `C_n` of (7.1). -/
def s08SrcC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ Q R η : ℝ) (p0 : ℝ≥0∞)
    (ρ : Mollifier d) (Fd : Ω → Distribution d) : ℕ → ℝ :=
  crossingEnvelope (s08SrcQuantile P ξ R p0 ρ Fd) (1 - ξ * Q - η)

/-- The combined envelope `B_n = R_n C_n` of (7.1). -/
def s08SrcB {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ p Q R η : ℝ) (p0 : ℝ≥0∞)
    (ρ : Mollifier d) (Fd : Ω → Distribution d) : ℕ → ℝ :=
  combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ Q R η p0 ρ Fd)

/-- The running ratio `R_n` of (7.1). -/
def s08SrcR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ p Q R η : ℝ) (p0 : ℝ≥0∞)
    (ρ : Mollifier d) (Fd : Ω → Distribution d) : ℕ → ℝ :=
  recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ Q R η p0 ρ Fd)

theorem one_le_s08SrcR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ p Q R η : ℝ)
    (p0 : ℝ≥0∞) (ρ : Mollifier d) (Fd : Ω → Distribution d) (n : ℕ) :
    1 ≤ s08SrcR P ξ p Q R η p0 ρ Fd n := one_le_recordRatio _ _ n

/-- The crossing quantiles of the actual field are positive. -/
theorem s08SrcQuantile_pos [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) {ξ R : ℝ} (hR : 0 < R)
    {p0 : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (n : ℕ) :
    0 < s08SrcQuantile P ξ R p0 ρ Fd n := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  exact HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_acrossDist (fun ω => (sourceStationary ρ Fd (n : ℝ≥0) ω).continuous)
      (measX hF n) ξ 0 (2 * R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (sourceStationary ρ Fd (n : ℝ≥0) ω).continuous hR.le
      (by linarith)) hp0 hp1

theorem s08SrcB_pos [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) {ξ p Q R η : ℝ} (hR : 0 < R)
    {p0 : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (n : ℕ) :
    0 < s08SrcB P ξ p Q R η p0 ρ Fd n :=
  combinedEnvelope_pos (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hR hp0 hp1) _) n

/-- **(7.3) for the literal convolution envelopes of the actual field** (§7 bridged): every §2 and
§3 input of §7's `convolution_reference_envelope_ratios` is discharged by the §7 source bridges; the
inputs left are §7's own §4 inputs `S04WeightedErasureInput` and `S04AnnularQuantileRateInput`. -/
theorem s08EnvelopeRatiosInput_conv [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0) :
    S08EnvelopeRatiosInput (s08SrcB P ξ p Q R η p0 ρ Fd) (s08SrcC P ξ Q R η p0 ρ Fd)
      (1 - ξ * Q) η := by
  intro δ hδ
  obtain ⟨Kr, hKr, h⟩ := convolution_reference_envelope_ratios (p := p) hW K (by omega)
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hδ (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (measF hF hH) hRate
  refine ⟨Kr, lt_of_lt_of_le zero_lt_one hKr, fun n k hkn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (n - k) k
  rw [Nat.sub_add_cancel hkn] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Proposition 8.2 for the actual field -/

/-- **SV-08.13: Proposition 8.2 / (8.2) for the cubical template and the actual field, blueprint
quantifiers.** Terminal field `X_N = sourceStationary ρ Fd N`, coarse field
`H_m = sourceSharp Hs _ m`, literal §7 envelopes `B = s08SrcB`, `R = s08SrcR`, envelope
`Z_{N,m} = armGoodDepthEnvelope A ξ V' H m`, cutoff metrics `D_N(ω)` between the internal LFPP distances
of `X_N` and the whole-space LFPP distance. Lemma 2.5(1) and (7.3) are proved here; the inputs left
are the success-form SV-08.4 tail and SV-08.5–SV-08.7 good branch, and §4's `S04WeightedErasureInput`
and `S04AnnularQuantileRateInput` (through (7.3)). -/
theorem s08_prop82_source [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    {r₀ r₁ ηb : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hηb : 0 < ηb) (hηr : ηb ≤ r₀) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ ηb / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4)
    (A : ℝ) {buffer : Set (Space d)} (hbuf : IsCompact buffer) {Rb : ℝ} (hRb : 0 < Rb)
    (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) Rb)
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ (N : ℕ) ω (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U)
      (hy : y ∈ U), (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤
        weightedDistanceIn ξ (sourceStationary ρ Fd (N : ℝ≥0) ω) U x y)
    (hDlow : ∀ (N : ℕ) ω x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ
      (sourceStationary ρ Fd (N : ℝ≥0) ω) x y) ≤ D N ω (x, y))
    (L₀ : ℕ) (Succ : ℕ → ℕ → Set Ω) (htail : S08SuccessTailInput P Succ L₀)
    (hgood : S08GoodBranchSuccInput (s08Band (r₀ - ηb) (r₁ + ηb)) (fun _ => True)
      (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P)
      (s08InternalAtt (s08Band (r₀ - ηb) (r₁ + ηb)) D) (fun N ω P => (D N ω).len P 0 1)
      (fun N ω x => ENNReal.ofReal (Real.exp (ξ * sourceStationary ρ Fd (N : ℝ≥0) ω x)))
      (s08SrcB P ξ p Q R η p0 ρ Fd) (s08SrcR P ξ p Q R η p0 ρ Fd) Succ L₀
      (fun _ m => armGoodDepthEnvelope A ξ buffer
        (fun m ω => sourceSharp Hs (fun k => (hH k).continuous) (m : ℝ≥0) ω) m)) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ (Kc : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, L₁ ≤ L → Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, Y N L ω ^ q ∂P) ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        S08CommonCoreClauses (s08Band (r₀ - ηb) (r₁ + ηb)) (fun _ => True)
          (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P)
          (s08InternalAtt (s08Band (r₀ - ηb) (r₁ + ηb)) D) (fun N ω P => (D N ω).len P 0 1)
          (fun N ω x => ENNReal.ofReal (Real.exp (ξ * sourceStationary ρ Fd (N : ℝ≥0) ω x)))
          (s08SrcB P ξ p Q R η p0 ρ Fd) (s08SrcR P ξ p Q R η p0 ρ Fd) C c N L ω (Kc N L ω)
          (Y N L ω) :=
  s08_prop82_template_terminal hd P hr₀ hr hηb hηr hξ J₀ hJ₀η hJ₀r
    (s08SrcB_pos hF ρ hR hp0 hp1) (one_le_s08SrcR P ξ p Q R η p0 ρ Fd)
    (s08EnvelopeRatiosInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hR hη hp0 hp1 hθ1 hpSmall
      hθ hRate)
    (fun N ω => sourceStationary ρ Fd (N : ℝ≥0) ω) (fun N x => measX hF N x)
    (s08AbsoluteSupMomentInput_stationary K ρ hW hF)
    (fun m ω => sourceSharp Hs (fun k => (hH k).continuous) (m : ℝ≥0) ω)
    (fun m => Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k x => (hH k).measurable x)
      (m : ℝ≥0))
    (s08AbsoluteSupMomentInput_sharpSource hW K hH) A hbuf hRb hfit D hDup hDlow L₀ Succ htail
    hgood

end PositiveQMetric

#print axioms PositiveQMetric.s08AbsoluteSupMomentInput_stationary
#print axioms PositiveQMetric.s08AbsoluteSupMomentInput_sharpSource
#print axioms PositiveQMetric.s08EnvelopeRatiosInput_conv
#print axioms PositiveQMetric.s08SrcB_pos
#print axioms PositiveQMetric.s08_prop82_source
