import PositiveQMetric.S10.B2_Theorem103
import PositiveQMetric.S10.B2_E21
import PositiveQMetric.S05.FieldStationarity
import PositiveQMetric.Bridges.F0.S03
import PositiveQMetric.S06.BridgedArms

/-!
# SV-10.8 and SV-10.10 for the actual stationary convolution field

Packet PR-SV-10-B2. Instantiation of §10's SV-10.8 (`s10_integer_normalizer_ratios`; Theorem
11.1(1) / (11.1) at integer cutoffs, text lines 2093–2107, PDF p. 39) and SV-10.10
(`s10_point_fractional_upper_conv`, `s10_crossing_fractional_lower_conv`,
`s10_point_fractional_lower_conv`; fractional bridge, text lines 2113–2121) for the actual
stationary convolution field `X_t = sourceStationary ρ Fd t` (every real `t ≥ 0`), with the
point quantile `b_t = s10b2b` and §7's crossing envelope `C_n = s10b2C`.

Discharged here:
* (5.1) at **every real cutoff** (`s10b2_crossing_le_point_real`): §5's
  `low_crossing_quantile_le_point` applied to the constant sequence `X_t`, with the
  translation invariance in law at real cutoffs (`s10b2_fieldTranslation_real`, the proof of
  §5's `fieldTranslation_stationary` with `n` replaced by `t`);
* (7.4) on the dilated reference geometries (`S07DilatedReferenceMomentInput`): §7's
  `bridged_conv_normalized_point_moment` on the buffered family `s10b2DilatedFamily`
  (`(0, 2^θ e₁; obox(0, 2·2^θ))`, `θ ∈ [0,1]`, clearance `1/2`);
* Lemma 2.5(1) at real depth (`s10b2_e21RealDepthSupMoment_source`, `B2_E21.lean`);
* Lemma 5.2 for the two thin shells (`s10b2_crossingTail_source`, `B2_ThinShell.lean`);
* (2.10) (`Bridges.ConvolutionDecompositionInput_holds`, F-0).

Carried: the hypotheses of `s10b2_theorem_10_3_source` (the §4/§6 inputs of §7's bridged
forms and the SV-10.6 output `S10B2VanishingInput`), for every envelope slack `η ≤ η₀`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### (5.1) at every real cutoff -/

/-- **Translation invariance in law of `X_t` at every real cutoff `t`** (the proof of §5's
`fieldTranslation_stationary`, which is stated for integer cutoffs, with `n` replaced by `t`),
as a constant sequence. -/
theorem s10b2_fieldTranslation_real [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d) (t : ℝ≥0) :
    FieldTranslationInput P (fun (_ : ℕ) ω => mollifiedField ρ (dyadicScale t) (F ω)) := by
  intro _ z
  have hp : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := fun φ => by
    simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ
  have hev : ∀ x, Measurable (fun ω => stationaryField ρ t (F ω) x) := fun x =>
    (HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ (dyadicScale t) x)).comp
      hF.measurable
  have hcz : ∀ ω, Continuous fun x => stationaryField ρ t (F ω) (z + x) := fun ω =>
    (continuous_stationaryField ρ t (F ω)).comp (continuous_const.add continuous_id)
  have hfun : P.map (fun ω x => stationaryField ρ t (F ω) (z + x)) =
      P.map (fun ω x => stationaryField ρ t (F ω) x) := by
    have h1 : P.map (fun ω x => stationaryField ρ t (F ω) (z + x)) =
        P.map (fun ω x => stationaryIntegral W K ρ t (z + x) ω) :=
      map_eq_of_forall_ae_eq (measurable_pi_iff.mpr fun x => hev (z + x)).aemeasurable
        (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable
        (fun x => stationaryField_ae_eq_integral K ρ t hp (z + x))
    have h2 : P.map (fun ω x => stationaryField ρ t (F ω) x) =
        P.map (fun ω x => stationaryIntegral W K ρ t x ω) :=
      map_eq_of_forall_ae_eq (measurable_pi_iff.mpr fun x => hev x).aemeasurable
        (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable
        (fun x => stationaryField_ae_eq_integral K ρ t hp x)
    rw [h1, h2]
    exact convolutionIntegral_stationary hW K ρ ⟨1, zero_lt_one⟩ (dyadicScale t) z
  have hcont := HigherDimLFPP.map_contField_eq_of_map_eq
    (H := fun x ω => stationaryField ρ t (F ω) (z + x))
    (H' := fun x ω => stationaryField ρ t (F ω) x) hcz (fun x => hev (z + x))
    (fun ω => continuous_stationaryField ρ t (F ω)) hev hfun
  have hm1 : Measurable (fun ω => (mollifiedField ρ (dyadicScale t) (F ω)).comp
      ⟨fun x => z + x, continuous_const.add continuous_id⟩) :=
    HigherDimLFPP.measurable_contField hcz (fun x => hev (z + x))
  have hm2 : Measurable (fun ω => mollifiedField ρ (dyadicScale t) (F ω)) :=
    (measurable_mollifiedField ρ _).comp hF.measurable
  exact ⟨hm1.aemeasurable, hm2.aemeasurable, hcont⟩

/-- The real-cutoff crossing quantile `c_t` of the shell `[R,2R]` at level `p₀`. -/
def s10b2cReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (Fd : Ω → Distribution d) (ξ : ℝ) (R : ℕ) (p₀ : ℝ) (t : ℝ≥0) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => S07.shellCrossing ξ R (sourceStationary ρ Fd t ω))
    (ENNReal.ofReal p₀)

theorem s10b2cReal_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (Fd : Ω → Distribution d) (ξ : ℝ) (R : ℕ) (p₀ : ℝ) (n : ℕ) :
    s10b2cReal P ρ Fd ξ R p₀ n = s10b2c P ρ Fd ξ R p₀ n := rfl

/-- **(5.1) at every real cutoff**, for the actual field: `c_t ≤ (R+1) b_t` (shell `[R,2R]`,
`R+1` translated copies of the reference geometry; budget `(R+1)(1-q) ≤ 1-p₀`). -/
theorem s10b2_crossing_le_point_real [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) (ξ : ℝ) {R : ℕ}
    (hR : 0 < R) {p₀ q : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hbudget : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 - p₀) (t : ℝ≥0) :
    s10b2cReal P ρ Fd ξ R p₀ t ≤ ((R + 1 : ℕ) : ℝ) * s10b2b P ρ Fd ξ q t := by
  have h := low_crossing_quantile_le_point (Nat.pos_of_ne_zero (NeZero.ne d)) P
    (fun (_ : ℕ) ω => mollifiedField ρ (dyadicScale t) (Fd ω))
    (fun _ => (measurable_mollifiedField ρ _).comp hF.measurable)
    (s10b2_fieldTranslation_real hW K hF ρ t) ξ hR hp₀ hp₁ hq0 hq1 hbudget 0
  have e1 : lowCrossingQuantile P (fun (_ : ℕ) ω => mollifiedField ρ (dyadicScale t) (Fd ω))
      ξ p₀ R 0 = s10b2cReal P ρ Fd ξ R p₀ t := by
    simp only [lowCrossingQuantile, s10b2cReal, S07.shellCrossing, sourceStationary]
  have e2 : pointQuantile P (fun (_ : ℕ) ω => mollifiedField ρ (dyadicScale t) (Fd ω)) ξ q 0 =
      s10b2b P ρ Fd ξ q t := by
    simp only [pointQuantile, s10b2b]
    congr 2
    funext ω
    simp only [pointDistance, sourceStationary, HigherDimLFPP.DGZ.cube_eq_obox]
  rw [e1, e2] at h
  exact h

/-! ### The dilated reference family -/

/-- The compact buffered family of dilated reference geometries
`(0, 2^θ e₁; obox(0, 2·2^θ))`, `θ ∈ [0,1]` (one segment, clearance `1/2`). -/
def s10b2DilatedFamily (d : ℕ) (hd : 0 < d) : E22BufferedFamily d {θ : ℝ≥0 // θ ≤ 1} where
  x := fun _ => 0
  y := fun θ => ((2 : ℝ) ^ (θ.1 : ℝ)) • HigherDimLFPP.e₁ d
  domain := fun θ => obox (0 : Space d) (2 * (2 : ℝ) ^ (θ.1 : ℝ))
  isOpen := fun θ => HigherDimLFPP.DGZ.isOpen_obox _ _
  R := d * 4
  R_pos := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  bounded := by
    intro θ z hz
    have h2 : (2 : ℝ) ^ (θ.1 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (θ.1 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) θ.2
        _ = 2 := Real.rpow_one 2
    have hbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) 4 := by
      intro k
      have := (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hz) k
      linarith
    have := s06_norm_sub_le_of_box (by norm_num) hbox
    rwa [sub_zero] at this
  separation := 1
  separation_pos := one_pos
  separated := by
    intro θ
    rw [sub_zero, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact Real.one_le_rpow (by norm_num) θ.1.2
  clearance := 1 / 2
  clearance_pos := by norm_num
  segments := 1
  segments_pos := one_pos
  vertex := fun θ k => if k = 0 then 0 else ((2 : ℝ) ^ (θ.1 : ℝ)) • HigherDimLFPP.e₁ d
  start := fun θ => by simp
  finish := fun θ => by simp
  buffer := by
    intro θ j hj t ht w hw
    have hj0 : j = 0 := by omega
    subst hj0
    intro i
    simp only [PiLp.zero_apply, sub_zero]
    set y : Space d := ((2 : ℝ) ^ (θ.1 : ℝ)) • HigherDimLFPP.e₁ d with hy
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (θ.1 : ℝ) := Real.one_le_rpow (by norm_num) θ.1.2
    have hwi : |w i - (AffineMap.lineMap (0 : Space d) y t) i| < 1 / 2 := by
      have h := PiLp.norm_apply_le (w - AffineMap.lineMap (0 : Space d) y t) i
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact h.trans_lt hw
    have hli : |(AffineMap.lineMap (0 : Space d) y t) i| ≤ (2 : ℝ) ^ (θ.1 : ℝ) := by
      rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
      have h := PiLp.norm_apply_le (t • y) i
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      rw [norm_smul, hy, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (θ.1 : ℝ)),
        abs_of_nonneg ht.1]
      nlinarith [ht.2]
    calc |w i| = |(w i - (AffineMap.lineMap (0 : Space d) y t) i) +
          (AffineMap.lineMap (0 : Space d) y t) i| := by ring_nf
      _ ≤ |w i - (AffineMap.lineMap (0 : Space d) y t) i| +
          |(AffineMap.lineMap (0 : Space d) y t) i| := abs_add_le _ _
      _ < 1 / 2 + (2 : ℝ) ^ (θ.1 : ℝ) := by linarith
      _ ≤ 2 * (2 : ℝ) ^ (θ.1 : ℝ) := by linarith

/-! ### SV-10.8 for the actual field -/

/-- **SV-10.8 for the actual stationary convolution field.** Under the hypotheses of
`s10b2_theorem_10_3_source` (shell radius `R`) for every envelope slack `η ≤ η₀`, with
`p₀ ≤ 1/2` and a point level `q` with `(R+1)(1-q) ≤ 1/2` (the budget of (5.1)): `b_n ≍ C_n`
(`C_n` the slope-`(χ-η₀)` crossing envelope) and, for every `η' > 0`, the integer ratio bounds
(11.1) with `χ = 1 - ξQ`. -/
theorem s10b2_integer_normalizers_source [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q p η₀ : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hη₀ : 0 < η₀) (hp : 0 < p) (hp8 : p < 1 / 8)
    (hpQ : 8 * p * ξ < Q)
    {R : ℕ} (hR : 0 < R) {p₀ : ℝ} {θ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2) (hθ1 : θ ≤ 1)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ)
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1 - ξ * Q)
      (ENNReal.ofReal p₀))
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d))
    (hvanish : ∀ η : ℝ, 0 < η → η ≤ η₀ → S10B2VanishingInput P ρ Fd ξ p Q η R p₀)
    {q : ℝ} (hq : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 / 2) (hq1 : q < 1) :
    (∃ k K' : ℝ, 0 < k ∧ 0 < K' ∧ ∀ n : ℕ, k * s10b2C P ρ Fd ξ Q η₀ R p₀ n ≤ s10b2b P ρ Fd ξ q n ∧
      s10b2b P ρ Fd ξ q n ≤ K' * s10b2C P ρ Fd ξ Q η₀ R p₀ n) ∧
    ∀ η' : ℝ, 0 < η' → ∃ clo chi : ℝ, 0 < clo ∧ 0 < chi ∧ ∀ s t : ℕ, s ≤ t →
      clo * (2 : ℝ) ^ ((1 - ξ * Q - η') * ((t : ℝ) - s)) ≤
          s10b2b P ρ Fd ξ q s / s10b2b P ρ Fd ξ q t ∧
        s10b2b P ρ Fd ξ q s / s10b2b P ρ Fd ξ q t ≤
          chi * (2 : ℝ) ^ ((1 - ξ * Q + η') * ((t : ℝ) - s)) := by
  have hd0 : 0 < d := by omega
  have hp₁ : p₀ < 1 := by linarith
  have hR1 : (2 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast; linarith
  have hq0 : 0 < q := by nlinarith
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have T103 := fun η (hη : 0 < η) (hle : η ≤ η₀) =>
    s10b2_theorem_10_3_source hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hQ hη hp hp8 hpQ hR hp₀
      hp₁ hθ1 hpSmall hθ hRate hRaw hMoment hSharp (hvanish η hη hle) hq0 hq1
  obtain ⟨-, ⟨f, hf, hfb⟩, -⟩ := T103 η₀ hη₀ le_rfl
  have hc : ∀ n, 0 < s10b2c P ρ Fd ξ R p₀ n := by
    intro n
    rw [s10b2c, s10b2_crossingQuantile_eq]
    exact lowCrossingQuantile_pos hd0 P (convField ρ Fd) (measurable_convField hF ρ) ξ hp₀ hp₁
      hR n
  have hbudget : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 - p₀ := by linarith
  have hJ : S05PointCrossingComparisonInput (fun n : ℕ => s10b2b P ρ Fd ξ q n)
      (s10b2c P ρ Fd ξ R p₀) :=
    ⟨((R + 1 : ℕ) : ℝ), by linarith, fun n =>
      s10b2_crossing_le_point_real hW K hF ρ ξ hR hp₀ hp₁ hq0 hq1 hbudget n⟩
  have hgap : S07CrossingLargeGapInput (s10b2c P ρ Fd ξ R p₀) (1 - ξ * Q) :=
    bridged_conv_crossingLargeGapInput hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hRr hη₀ hp
      (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ hRate
  have hbounded : ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ KR : ℝ, ∀ n,
      recordRatio (s10b2A P ρ Fd ξ p) (crossingEnvelope (s10b2c P ρ Fd ξ R p₀) (1 - ξ * Q - η)) n
        ≤ KR := by
    intro η hη hle
    obtain ⟨⟨KR, -, hKR⟩, -⟩ := T103 η hη hle
    exact ⟨KR, hKR⟩
  obtain ⟨h1, h2⟩ := s10_integer_normalizer_ratios (A := s10b2A P ρ Fd ξ p)
    (b := fun n : ℕ => s10b2b P ρ Fd ξ q n) hc hη₀ hf hfb hJ hgap hbounded
  exact ⟨h1, h2⟩

/-! ### SV-10.10 for the actual field -/

/-- **SV-10.10 (fractional bridge) for the actual stationary convolution field.** Under the
hypotheses of `s10b2_theorem_10_3_source` at one slack `η₀` (shell radius `R`, `p₀ ≤ 1/2`,
§5's smallness `hsmall5` for the thin-shell tails, `(R+1)(1-q) ≤ 1/2`):
`k_f b_n ≤ b_{n+θ} ≤ K_f b_n` for all `n ∈ ℕ`, `θ ∈ [0,1]`. -/
theorem s10b2_fractional_bridge_source [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q p η₀ : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hη₀ : 0 < η₀) (hp : 0 < p) (hp8 : p < 1 / 8)
    (hpQ : 8 * p * ξ < Q)
    {R : ℕ} (hR : 0 < R) {p₀ : ℝ} {θ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2) (hθ1 : θ ≤ 1)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ)
    (hsmall5 : ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ)
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1 - ξ * Q)
      (ENNReal.ofReal p₀))
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d))
    (hvanish : S10B2VanishingInput P ρ Fd ξ p Q η₀ R p₀)
    {q : ℝ} (hq : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 / 2) (hq1 : q < 1) :
    ∃ kf Kf : ℝ, 0 < kf ∧ 0 < Kf ∧ ∀ (n : ℕ) (θ' : ℝ≥0), θ' ≤ 1 →
      kf * s10b2b P ρ Fd ξ q n ≤ s10b2b P ρ Fd ξ q ((n : ℝ≥0) + θ') ∧
        s10b2b P ρ Fd ξ q ((n : ℝ≥0) + θ') ≤ Kf * s10b2b P ρ Fd ξ q n := by
  have hd0 : 0 < d := by omega
  have hp₁ : p₀ < 1 := by linarith
  have hR1 : (2 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast; linarith
  have hq0 : 0 < q := by nlinarith
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set J : ℝ := ((R + 1 : ℕ) : ℝ) with hJdef
  have hJ : 0 < J := by linarith
  set hc' : ∀ k ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  obtain ⟨⟨KR, hKR1, hKR⟩, ⟨f, hf, hfb⟩, κ, hκ, hκb⟩ :=
    s10b2_theorem_10_3_source hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hQ hη₀ hp hp8 hpQ hR hp₀
      hp₁ hθ1 hpSmall hθ hRate hRaw hMoment hSharp hvanish hq0 hq1
  -- objects
  set A := s10b2A P ρ Fd ξ p with hAdef
  set c := s10b2c P ρ Fd ξ R p₀ with hcdef
  set C := s10b2C P ρ Fd ξ Q η₀ R p₀ with hCdef
  set b := s10b2b P ρ Fd ξ q with hbdef
  have hc : ∀ n, 0 < c n := by
    intro n
    rw [hcdef, s10b2c, s10b2_crossingQuantile_eq]
    exact lowCrossingQuantile_pos hd0 P (convField ρ Fd) (measurable_convField hF ρ) ξ hp₀ hp₁
      hR n
  have hCpos : ∀ n, 0 < C n := crossingEnvelope_pos hc _
  have hbudget : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 - p₀ := by linarith
  have h51 : ∀ t : ℝ≥0, s10b2cReal P ρ Fd ξ R p₀ t ≤ J * b t := fun t =>
    s10b2_crossing_le_point_real hW K hF ρ ξ hR hp₀ hp₁ hq0 hq1 hbudget t
  -- `B_n ≤ KR C_n ≤ KR c_n ≤ J KR b_n` and `b_n ≤ (KR/f) C_n`
  have hBC : ∀ n, combinedEnvelope A C n ≤ KR * C n := fun n =>
    mul_le_mul_of_nonneg_right (hKR n) (hCpos n).le
  have hBb : ∀ n : ℕ, combinedEnvelope A C n ≤ (J * KR) * b n := by
    intro n
    have h1 := hBC n
    have h2 : C n ≤ c n := crossingEnvelope_le c _ n
    have h3 : c n ≤ J * b n := h51 n
    nlinarith
  have hbC : ∀ n : ℕ, b n ≤ (KR / f) * C n := by
    intro n
    have h1 := hfb n
    have h2 : A n ≤ combinedEnvelope A C n := pointMoment_le_combinedEnvelope hCpos n
    have h3 := hBC n
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    nlinarith
  -- the field-level data
  obtain ⟨Rρ', hRρ', hSupport⟩ : ∃ R' : ℝ, 0 < R' ∧ ∀ z, R' ≤ ‖z‖ → ρ.1 z = 0 :=
    ⟨Rρ + 1, by linarith, mollifier_support_radius ρ hρ⟩
  have h210 := Bridges.ConvolutionDecompositionInput_holds hW K hF ρ hH
  have hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => sourceStationary ρ Fd t ω x) :=
    fun t x => (ContinuousMap.measurable_eval x).comp
      (measurable_sourceStationary ρ hF.measurable t)
  have hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => sourceSharp Hs hc' t ω x) :=
    fun t x => (hH t).measurable x
  have hE21 := s10b2_e21RealDepthSupMoment_source hW K hH
  -- (7.4) on the dilated reference family
  obtain ⟨M, -, hM⟩ := bridged_conv_normalized_point_moment hd hW K hF ρ hH hK hRK hRρ hρ hErase
    hξ hRr hη₀ hp (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ
    hRate hQ hp8 (show 0 < (ξ * Q - 2 * p * ξ ^ 2) / 2 by nlinarith)
    (show (ξ * Q - 2 * p * ξ ^ 2) / 2 < ξ * Q - 2 * p * ξ ^ 2 by nlinarith) hRaw hMoment
    (s10b2DilatedFamily d hd0) p (Or.inl rfl)
  have hmom : S07DilatedReferenceMomentInput P (sourceStationary ρ Fd) ξ
      (combinedEnvelope A C) p := ⟨M, fun n θ' hθ' => hM n ⟨θ', hθ'⟩⟩
  -- upper bridge
  obtain ⟨Kf, hKf, hup⟩ := s10_point_fractional_upper_conv h210 hRρ' hSupport hXm hHm hE21 hξ
    hq0 hq1 (combinedEnvelope A C) (combinedEnvelope_pos hCpos) hp hmom
    (show 0 < J * KR by nlinarith) hBb
  -- lower bridge: the crossing bridge, then (5.1) and (10.3)
  have htail : ∀ ρo ρi : ℝ, 0 ≤ ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (sourceStationary ρ Fd n ω) 0 ρo ρi) C := fun ρo ρi h0 h1 =>
    s10b2_crossingTail_source P hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall5
      (1 - ξ * Q) η₀ 0 h0 h1
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2' : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hKRf : 0 < KR / f := div_pos (by linarith) hf
  obtain ⟨k', hk', hcross⟩ := s10_crossing_fractional_lower_conv hd0 h210 hRρ' hSupport hXm hHm
    hE21 hξ (R := (R : ℝ)) hRr (p₀ := ENNReal.ofReal p₀) (ENNReal.ofReal_pos.mpr hp₀)
    (ENNReal.ofReal_lt_one.mpr hp₁) C hCpos
    (htail _ _ (by positivity) (by nlinarith)) (htail _ _ (by positivity) (by nlinarith))
    (k := (J * (KR / f))⁻¹) (by positivity) (fun n => by
      have h1 : c n ≤ J * b n := h51 n
      have h2 := hbC n
      have e : LQGMetric.lowerQuantile (P.map (fun ω => S07.shellCrossing ξ R
          (sourceStationary ρ Fd n ω))) (ENNReal.ofReal p₀) = c n := rfl
      rw [e, inv_mul_le_iff₀ (by positivity)]
      calc c n ≤ J * b n := h1
        _ ≤ J * ((KR / f) * C n) := mul_le_mul_of_nonneg_left h2 hJ.le
        _ = J * (KR / f) * C n := by ring)
  have hlow := s10_point_fractional_lower_conv b (s10b2cReal P ρ Fd ξ R p₀) hJ hk' h51
    (fun n => hκb n) (fun n θ' hθ' => hcross n θ' hθ')
  refine ⟨k' * κ / J, Kf, by positivity, hKf, fun n θ' hθ' => ⟨hlow n θ' hθ', hup n θ' hθ'⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_fieldTranslation_real
#print axioms PositiveQMetric.s10b2_crossing_le_point_real
#print axioms PositiveQMetric.s10b2_integer_normalizers_source
#print axioms PositiveQMetric.s10b2_fractional_bridge_source
