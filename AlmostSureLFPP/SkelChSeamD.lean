import AlmostSureLFPP.SkelChB
import AlmostSureLFPP.SkelD5

/-!
# Derivations of Part D at the charge

The convergence of the crossing costs from D1, and `convolution_converges`, `lfpp_tendsto_ae`, `heat_converges` with the types of `Proofs.lean` after the hypotheses.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun ofCont)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

theorem crossConv_ch (h1 : StD1c d) (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hc : IsCh d ψ q) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)
    (hh : IsNormalizedLGF h P) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) {φ : Scale → Ω → C(Space d, ℝ)} (H : ConvP P ψ m φ fun ω => D (h ω)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    SeqConv P (fun ε ω => ENNReal.ofReal (m ε)⁻¹ * crossT (lfppDist ψ (φ ε ω)) a b) fun ω => crossT (D (h ω)) a b := fun ε hε => by
  obtain ⟨s, hs, H⟩ := H ε hε
  refine ⟨s, hs, ?_⟩
  filter_upwards [H, h1 hd ψ q D hc hD P h hh a b ha hab] with ω h2 h3
  exact epi_crossT (by omega) (fun n => inv_pos.2 (hm _)) h2 ha hab h3

theorem nconv_shell_ch (h1 : StD1c d) (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hc : IsCh d ψ q) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)
    (hh : IsNormalizedLGF h P) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) {φ : Scale → Ω → C(Space d, ℝ)} (H : ConvP P ψ m φ fun ω => D (h ω)) {a : ℝ} (ha : 0 < a) :
    NConv P ψ m φ (fun ω => D (h ω)) (shell a) := fun ε hε => by
  obtain ⟨s, hs, H⟩ := crossConv_ch h1 hd hc hD P h hh hm H ha (show a < 2 * a by linarith) ε hε
  refine ⟨s, hs, ?_⟩
  filter_upwards [H, ST.ae_isLength hD P h hh] with ω h2 h3
  have e : shell a (AllChargeCovariance.intDist (D (h ω)).toExtMetric) = crossT (D (h ω)) a (2 * a) := congrArg (fun F => crossT F a (2 * a)) (funext fun p => ST.intDist_univ h3 p.1 p.2)
  change Tendsto _ _ (𝓝 (shell a _))
  rw [e]; exact h2

theorem nconv_conv_ch (n1 : StD1c d) (n3 : StD3 d) (n4 : StD4) (hd : 2 ≤ d) {ψ q : ℝ} (hc : IsCh d ψ q) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (ϱ : Mollifier d) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε)
    (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω)) : NConv P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) N := by
  cases hN with
  | shell ha _ => exact nconv_shell_ch n1 hd hc hD P h hh hm H ha
  | point hq => exact n3 hd ψ q D hc hq hD P h hh ϱ m hm H
  | square => exact n4 ψ q D hc hD P h hh ϱ m hm H

theorem convolution_converges_of_ch [NeZero d] (h3 : Nzr.ChargeEq d) (h2 : Nzr.ChargePlane) (n1 : StD1c d) (n2 : StD2 d) (n3 : StD3 d) (n4 : StD4) (n5 : StD5 d) (c5 : StC5p d) (as : StAsc d)
    (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ a₀) N) :
    HasScalingRatio ψ (lfppCharge ψ ϱ a₀) (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a₀) D → IsNormalizedBy N D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ConvergesAlmostSurely P ψ (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) (fun ε ω => mollify ϱ ε (h ω)) (fun ε ω f => mollify ϱ ε (addFun (h ω) f)) fun ω => D (h ω) := by
  have hc := isCh_lfppCharge h3 h2 hd hψ ϱ ha₀ ha₀'
  obtain ⟨m, hm, D₀, hD₀, H⟩ := start h3 h2 c5 hd hψ ϱ ϱ ha₀ ha₀'
  obtain ⟨ρ₀, hρ₀⟩ := exists_support ϱ
  obtain ⟨hP, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have hH := H (normLGFLaw d) id hid
  have hNC := nconv_conv_ch n1 n3 n4 hd hc hN hD₀ (normLGFLaw d) id hid ϱ hm hH
  have hpos := Nzr.mollify_median_pos hN ψ ϱ
  have hmeas : ∀ ε, AEMeasurable (fun g : Distribution d => mollifiedField ϱ ε g) (normLGFLaw d) := fun ε => (measurable_mollifiedField ϱ ε).aemeasurable
  have hG : AEMeasurable (fun g => N (AllChargeCovariance.intDist (D₀ g).toExtMetric)) (normLGFLaw d) := aemeas_limit (fun ε => ((Nzr.measurable_normalizer hN ψ).comp_aemeasurable (hmeas ε)).const_mul _) hNC
  refine ⟨?_, fun D hD hDN Ω _ P _ h hh => ?_⟩
  · obtain ⟨M, hM, hr, -⟩ := unit_and_factor h3 h2 n2 hd hψ ϱ ha₀ ha₀' hN hD₀ hG hid hm hmeas hNC
    exact ratio_change hm (fun ε => hpos ε hd) hM hr (n5 hd ψ _ D₀ hc hD₀ (normLGFLaw d) (.field id hid) (some ϱ) ρ₀ hρ₀ m hm hH)
  · obtain ⟨M, hM, hr, hf⟩ := unit_and_factor h3 h2 n2 hd hψ ϱ ha₀ ha₀' hN hD₀ hG hh hm (φ := fun ε ω => mollifiedField ϱ ε (h ω)) (fun ε => (measurable_mollifiedField ϱ ε).comp_aemeasurable hh.1.measurable.aemeasurable)
      (nconv_conv_ch n1 n3 n4 hd hc hN hD₀ P h hh ϱ hm (H P h hh))
    have hr' : Tendsto (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε) / m ε) Assembly.smallScales (𝓝 M) := hr.congr fun ε => congrArg (· / m ε) (Nzr.mollify_median_eq hN ψ ϱ ε hd hh).symm
    exact cas_change hm (fun ε => hpos ε hd) hM hr' (hf D hD hDN) (as hd ψ _ D₀ hc hD₀ P (.field h hh) (some ϱ) ρ₀ hρ₀ m hm (H P h hh))

theorem lfpp_tendsto_ae_of_ch [NeZero d] (e3 : StE3 d) (e2 : StE2) (n1 : StD1c d) (n2 : StD2 d) (n3 : StD3 d) (n4 : StD4) (n5 : StD5 d) (c5 : StC5p d) (as : StAsc d)
    (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) :
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) ∧
    (∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D ∧ IsNormalized a D) ∧
    (∀ D D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D → IsLQGMetric ψ (lfppCharge ψ ϱ a) D' → IsNormalized a D' →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (aEps ψ ϱ a ε)⁻¹ * lfppDist ψ (mollify ϱ ε (h ω)) p) (D (h ω)) := by
  have h3 := chargeEq_of e3
  have h2 : Nzr.ChargePlane := @chargePlane_of e2
  have hN : IsNormalizer (lfppCharge ψ ϱ a) (shell (d := d) a) := .shell ha ha'
  refine ⟨tendsto_exponent e3 e2 hd hψ ϱ ha, ?_, fun D D' hD hDN hD' hDN' Ω _ P _ h hh => ?_, fun D hD hDN Ω _ P _ h hh => ?_⟩
  · obtain ⟨D, hD, hDN⟩ := Nzr.exists_normalizedBy h3 h2 hd hψ ϱ ha ha' hN
    exact ⟨D, hD, (ST.isNormalizedBy_shell_iff hd hD a).1 hDN⟩
  · exact Nzr.normalizedBy_unique h3 h2 hd hψ ϱ ha ha' hN hD ((ST.isNormalizedBy_shell_iff hd hD a).2 hDN) hD' ((ST.isNormalizedBy_shell_iff hd hD' a).2 hDN') P h hh
  · exact ((convolution_converges_of_ch h3 h2 n1 n2 n3 n4 n5 c5 as hd hψ ϱ ha ha' hN).2 D hD ((ST.isNormalizedBy_shell_iff hd hD a).2 hDN) P h hh).convergence

theorem nconv_heat_ch (n1 : StD1c 2) (n3 : StD3h) (n4 : StD4h) {ψ q : ℝ} (hc : IsCh 2 ψ q) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer q N) {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) {X : Scale → Ω → C(Space 2, ℝ)} (hX : IsHeatConvolution P h X) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε)
    (H : ConvP P ψ m X fun ω => D (h ω)) : NConv P ψ m X (fun ω => D (h ω)) N := by
  cases hN with
  | shell ha _ => exact nconv_shell_ch n1 le_rfl hc hD P h hh hm H ha
  | point hq => exact n3 ψ q D hc hD P h hh X hX m hm H
  | square => exact n4 ψ q D hc hD P h hh X hX m hm H

theorem heat_converges_of_ch (h3 : Nzr.ChargeEq 2) (h2 : Nzr.ChargePlane) (n1 : StD1c 2) (n2 : StD2 2) (n3 : StD3h) (n4 : StD4h) (n5 : StD5h) (n13 : StB13h)
    {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier 2) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √(2 : ℕ))) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (X : Scale → Ω → C(Space 2, ℝ)) (hX : IsHeatConvolution P h X) :
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ N fun ω => X ε ω) ∧
    ∀ D : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ N fun ω => X ε ω) (fun ε ω => X ε ω) (fun ε ω f x => X ε ω x + heatConv ε f x) fun ω => D (h ω) := by
  have hc := isCh_lfppCharge h3 h2 le_rfl hψ ϱ₀ ha₀ ha₀'
  obtain ⟨m, hm, D₀, hD₀, H⟩ := heat_start hψ (h2 hψ ϱ₀ ha₀ ha₀').1
  obtain ⟨hC, hA⟩ := H P h hh X hX
  obtain ⟨hP, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
  have hG : AEMeasurable (fun g => N (AllChargeCovariance.intDist (D₀ g).toExtMetric)) (normLGFLaw 2) := by
    obtain ⟨Y, hY⟩ := Nzr.exists_isHeatConvolution (normLGFLaw 2) id hid
    exact aemeas_limit (fun ε => (Nzr.aemeasurable_normalizer_heat hid hY hN ψ ε).const_mul _) (nconv_heat_ch n1 n3 n4 hc hN hD₀ _ id hid hY hm (H _ id hid Y hY).1)
  obtain ⟨M, hM, hr, hf⟩ := unit_and_factor h3 h2 n2 le_rfl hψ ϱ₀ ha₀ ha₀' hN hD₀ hG hh hm (Nzr.heat_aemeasurable hh hX) (nconv_heat_ch n1 n3 n4 hc hN hD₀ P h hh hX hm hC)
  have hpos := Nzr.heat_median_pos hh hX hN ψ
  exact ⟨ratio_change hm hpos hM hr (n5 ψ _ D₀ hc hD₀ P h hh X hX m hm hC), fun D hD hDN => cas_change hm hpos hM hr (hf D hD hDN) ⟨hA, n13 ψ _ D₀ hc hD₀ P h hh X hX m hm hA⟩⟩

end AlmostSureLFPP.Skel
