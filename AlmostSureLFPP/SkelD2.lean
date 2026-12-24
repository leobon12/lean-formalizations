import AlmostSureLFPP.SkelD1
import AlmostSureLFPP.SkelVocB
import AlmostSureLFPP.StatementCheckCutoffs

/-!
# Part D: exact statements of the steps D2 to D5; the change of unit

The models are the worlds of `SkelVocB.lean` (compact convolution, sharp cutoff, both together), and the heat kernel in the plane separately.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel

variable {d : ℕ}

/-! ### The statements -/

/-- **D2 (quantiles)**: the normalizer cost `N(D_h)` of the limit has one median only. `N` is the shell crossing, for `q > 0` the point pair, for `d = 2` the square crossing. That it is positive and finite is proved (`Nzr.lowerMed_pos_metric`, `Nzr.lowerMed_lt_top_metric`).
Measurability of `N(D_h)` is a hypothesis; its users get it from the convergence of the cutoff costs (`aemeas_limit`).
Proof: `Z(v) = N(e^{ψ v g} · D)`, `g = f - ⟨f,σ⟩`, is continuous in `v`, tends to `∞`, and the laws of `Z(v)` are equivalent (J20); if `s < t` were medians of `Z(0)`, then a.s. `Z` avoids `(s,t)`, so `Z(v) ≥ t` for all `v`, against `P(Z(0) ≤ s) ≥ 1/2`.
Directions: `f = 1` on a shell off the unit sphere which every curve in question crosses (for the square: on a neighbourhood of `[1/4,3/4]×[0,1]`, with `⟨f,σ⟩ < 1`). -/
def StD2 (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (N : InternalDist d → ℝ≥0∞), IsCh d ψ q → IsLQGMetric ψ q D → IsNormalizer q N →
  AEMeasurable (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) (normLGFLaw d) → UniqMed (normLGFLaw d) fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)

/-- **D3 (points), compact convolution, `d ≥ 2`, `q > 0`**: convergence in probability in the lsc topology gives convergence in probability of `m_ε^{-1} D_h^ε(0, e₁ | B₂)`. Any unit `m`: the conclusion is not changed by a factor which converges in `(0,∞)`.
`d ≥ 3`: this is the clause `ReferenceConvergence` of `PositiveQMetric.StatementProvider.theorem12`, its unit differs from `m` by a factor with a positive limit (`unit_tendsto` for the shell). `d = 2`: from the heat kernel by E2 near the end points, B6, B3, J1; and `D(0,e₁;B₂) = D(0,e₁;C₂)` a.s.). -/
def StD3 (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → 0 < q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ (ϱ : Mollifier d) (m : Scale → ℝ), (∀ ε, 0 < m ε) → ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) → NConv P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) pointPair

/-- **D3 for the heat kernel, `d = 2`.** (`q > 0` is then automatic.) Only the versions at each `ε` matter, joint continuity is not used. -/
def StD3h : Prop := ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ (X : Scale → Ω → C(Space 2, ℝ)), IsHeatConvolution P h X → ∀ m : Scale → ℝ, (∀ ε, 0 < m ε) → ConvP P ψ m X (fun ω => D (h ω)) → NConv P ψ m X (fun ω => D (h ω)) pointPair

/-- **D4 (square), compact convolution, `d = 2`**: the same for the left-to-right crossing of `[0,1]²` with paths in the closed square. (The upper bound needs a curve in the OPEN strip, from `exists_ae_sideRemovable`, `ae_goodLoops`, `exists_strip_curve_of_surgery` of the planar library; J21 does not give it at the corners.) -/
def StD4 : Prop := ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ (ϱ : Mollifier 2) (m : Scale → ℝ), (∀ ε, 0 < m ε) → ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) → NConv P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) squareCrossing

/-- **D4 for the heat kernel.** -/
def StD4h : Prop := ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ (X : Scale → Ω → C(Space 2, ℝ)), IsHeatConvolution P h X → ∀ m : Scale → ℝ, (∀ ε, 0 < m ε) → ConvP P ψ m X (fun ω => D (h ω)) → NConv P ψ m X (fun ω => D (h ω)) squareCrossing

/-- **D5 (ratios), all worlds**: any unit `m` with `m_ε^{-1} T_ε → D_h` in probability satisfies `m_{λε}/m_ε → λ^{1-ψq}` for all real `λ > 0`. Proof: SELF at `z = 0`, `r = λ`: `D^{λε}` in the shell of size `λ` is `λ e^{ψ h_λ(0)} D^ε` of the zoomed field in the shell of size `1`; take medians, D1 and D2.
From one unit it passes to all others: `ratio_change`. -/
def StD5 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ m : Scale → ℝ, (∀ ε, 0 < m ε) → ConvP P ψ m (W.cut o) (fun ω => D (W.h ω)) → HasScalingRatio ψ q m

/-- **D5 for the heat kernel, `d = 2`.** -/
def StD5h : Prop := ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ (X : Scale → Ω → C(Space 2, ℝ)), IsHeatConvolution P h X → ∀ m : Scale → ℝ, (∀ ε, 0 < m ε) → ConvP P ψ m X (fun ω => D (h ω)) → HasScalingRatio ψ q m

/-! ### From the law of `h` to a given field `h` -/

section Law
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} {G : Distribution d → ℝ≥0∞}

theorem meas_comp (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) (hG : AEMeasurable G (normLGFLaw d)) {s : Set ℝ≥0∞} (hs : MeasurableSet s) : P {ω | G (h ω) ∈ s} = normLGFLaw d {g | G g ∈ s} := by
  have hm : Measurable h := hh.1.measurable
  rw [← ST.map_eq_normLGFLaw hd hh] at hG ⊢
  exact (Measure.map_apply₀ hm.aemeasurable (hG.nullMeasurableSet_preimage hs)).symm

theorem lowerMed_comp' (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) (hG : AEMeasurable G (normLGFLaw d)) : lowerMed P (fun ω => G (h ω)) = lowerMed (normLGFLaw d) G := by
  unfold lowerMed
  congr 1; ext m
  exact iff_of_eq (congrArg (2⁻¹ ≤ ·) (meas_comp hd hh hG measurableSet_Iic))

theorem uniqMed_comp (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) (hG : AEMeasurable G (normLGFLaw d)) (hu : UniqMed (normLGFLaw d) G) : UniqMed P fun ω => G (h ω) := fun m hm => by
  rw [lowerMed_comp' hd hh hG]
  exact hu m ⟨hm.1.trans_eq (meas_comp hd hh hG measurableSet_Iic), hm.2.trans_eq (meas_comp hd hh hG measurableSet_Ici)⟩

end Law

/-- The limit cost is measurable up to null sets as soon as the cutoff costs converge. -/
theorem aemeas_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Scale → Ω → ℝ≥0∞} {X₀ : Ω → ℝ≥0∞} (hX : ∀ ε, AEMeasurable (X ε) P) (h : SeqConv P X X₀) : AEMeasurable X₀ P := by
  obtain ⟨ε, hε⟩ := ST.exists_seq
  obtain ⟨s, -, H⟩ := h ε (ST.tendsto_smallScales.2 hε)
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hX _) H

/-! ### Change of the unit -/

section Unit
variable {m m' : Scale → ℝ} {M : ℝ}

theorem lsc_change (hm : ∀ ε, 0 < m ε) (hm' : ∀ ε, 0 < m' ε) (hM : 0 < M) (hr : Tendsto (fun ε => m' ε / m ε) Assembly.smallScales (𝓝 M)) {F : Scale → Space d × Space d → ℝ≥0∞} {D D' : Space d × Space d → ℝ≥0∞}
    (hD : ∀ p, D' p = ENNReal.ofReal M⁻¹ * D p) (H : LscConverges (fun ε p => ENNReal.ofReal (m ε)⁻¹ * F ε p) D) : LscConverges (fun ε p => ENNReal.ofReal (m' ε)⁻¹ * F ε p) D' := by
  have e : ∀ ε p, ENNReal.ofReal (m' ε)⁻¹ * F ε p = ENNReal.ofReal (m' ε / m ε)⁻¹ * (ENNReal.ofReal (m ε)⁻¹ * F ε p) := fun ε p => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (div_pos (hm' ε) (hm ε))).le]
    congr 2
    have := (hm ε).ne'; have := (hm' ε).ne'
    field_simp
  have hc : Tendsto (fun ε => ENNReal.ofReal (m' ε / m ε)⁻¹) Assembly.smallScales (𝓝 (ENNReal.ofReal M⁻¹)) := (ENNReal.continuous_ofReal.tendsto _).comp (hr.inv₀ hM.ne')
  simp only [e]
  refine ⟨fun ε hε x y xs ys hx hy => ?_, fun ε hε x y => ?_⟩
  · have h1 := H.lower ε hε x y xs ys hx hy
    have h2 := (hc.comp (ST.tendsto_smallScales.2 hε)).liminf_eq
    rw [hD]
    refine le_trans ?_ ENNReal.le_liminf_mul
    exact mul_le_mul' h2.ge h1
  · obtain ⟨xs, ys, hx, hy, h1⟩ := H.recovery ε hε x y
    refine ⟨xs, ys, hx, hy, ?_⟩
    rw [hD]
    exact ENNReal.Tendsto.mul (hc.comp (ST.tendsto_smallScales.2 hε)) (Or.inl (ENNReal.ofReal_pos.2 (inv_pos.2 hM)).ne') h1 (Or.inr ENNReal.ofReal_ne_top)

/-- **Change of the unit in the conclusion of the theorem**: `m'_ε/m_ε → M` and `D' = M^{-1} D` almost surely. -/
theorem cas_change (hm : ∀ ε, 0 < m ε) (hm' : ∀ ε, 0 < m' ε) (hM : 0 < M) (hr : Tendsto (fun ε => m' ε / m ε) Assembly.smallScales (𝓝 M)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℝ} {φ : Scale → Ω → Space d → ℝ}
    {φf : Scale → Ω → (Space d →ᵇ ℝ) → Space d → ℝ} {D D' : Ω → LSCMetric (Space d)} (hD : ∀ᵐ ω ∂P, ∀ x y : Space d, D' ω (x, y) = ENNReal.ofReal M⁻¹ * D ω (x, y)) (H : ConvergesAlmostSurely P ψ m φ φf D) :
    ConvergesAlmostSurely P ψ m' φ φf D' := by
  constructor
  · filter_upwards [hD, H.convergence] with ω h1 h2
    exact lsc_change hm hm' hM hr (fun p => h1 p.1 p.2) h2
  · filter_upwards [hD, H.perturbed] with ω h1 h2 f
    exact lsc_change hm hm' hM hr (fun p => NonposCharge.Proofs.weyl_scale (inv_pos.2 hM) (fun p => h1 p.1 p.2) _ p) (h2 f)

/-- **The ratio limit passes from one unit to every other.** -/
theorem ratio_change (hm : ∀ ε, 0 < m ε) (hm' : ∀ ε, 0 < m' ε) (hM : 0 < M) (hr : Tendsto (fun ε => m' ε / m ε) Assembly.smallScales (𝓝 M)) {ψ q : ℝ} (H : HasScalingRatio ψ q m) : HasScalingRatio ψ q m' := fun l => by
  have h1 : Tendsto (fun ε : Scale => (⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ : Scale)) Assembly.smallScales Assembly.smallScales :=
    ST.tendsto_smallScales.2 (by
      have h0 : Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝 0) := tendsto_comap
      simpa only [mul_zero] using h0.const_mul l.1)
  have h2 := ((hr.comp h1).mul (H l)).mul (hr.inv₀ hM.ne')
  rw [mul_right_comm, mul_inv_cancel₀ hM.ne', one_mul] at h2
  refine h2.congr fun ε => ?_
  have h3 := (hm ε).ne'; have h4 := (hm' ε).ne'; have h5 := (hm ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩).ne'
  simp only [Function.comp]
  field_simp

end Unit

/-! ### from one unit `m` and one metric `D₀` to every normalizer `N` -/

/-- the charge of page 1 is the charge of the libraries -/
theorem isCh_lfppCharge (h3 : Nzr.ChargeEq d) (h2 : Nzr.ChargePlane) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) : IsCh d ψ (lfppCharge ψ ϱ a) := by
  rcases hd.eq_or_lt with rfl | hd3
  · exact Or.inr ⟨rfl, hψ, (h2 hψ ϱ ha ha').1⟩
  · exact Or.inl ⟨hd3, fun K => (h3 hd3 hψ ϱ ha ha' K).symm⟩

/-- **D5, first half**: `N` a normalizer, `m_ε^{-1} N(T_ε) → N(D₀)` in probability. Then the median unit `m^N_ε` satisfies `m^N_ε/m_ε → M ∈ (0,∞)`, and the metric normalized by `N` is `M^{-1} D₀`. -/
theorem unit_and_factor (h3 : Nzr.ChargeEq d) (h2 : Nzr.ChargePlane) (nd2 : StD2 d) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞}
    (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) {D₀ : Distribution d → LSCMetric (Space d)} (hD₀ : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D₀) (hG : AEMeasurable (fun g => N (AllChargeCovariance.intDist (D₀ g).toExtMetric)) (normLGFLaw d))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) {φ : Scale → Ω → C(Space d, ℝ)} (hφ : ∀ ε, AEMeasurable (φ ε) P)
    (H : NConv P ψ m φ (fun ω => D₀ (h ω)) N) :
    ∃ M : ℝ, 0 < M ∧ Tendsto (fun ε => medianNormalizer P ψ N (fun ω => φ ε ω) / m ε) Assembly.smallScales (𝓝 M) ∧
      ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = ENNReal.ofReal M⁻¹ * D₀ (h ω) (x, y) := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  have h0 := Nzr.lowerMed_pos_metric hd ϱ₀ hN hD₀
  have h1 := Nzr.lowerMed_lt_top_metric h3 h2 hd hψ ϱ₀ ha₀ ha₀' hN hD₀
  have hM := ENNReal.toReal_pos h0.ne' h1.ne
  have hu := nd2 hd ψ _ D₀ N (isCh_lfppCharge h3 h2 hd hψ ϱ₀ ha₀ ha₀') hD₀ hN hG
  refine ⟨_, hM, ?_, fun D hD hDN => ?_⟩
  · refine unit_tendsto (X := fun ε ω => N (weightedDistanceIn ψ (φ ε ω))) (fun ε => (Nzr.measurable_normalizer hN ψ).comp_aemeasurable (hφ ε)) hm H (fun ε => ST.ofReal_medianNormalizer (by omega) hN ψ (φ ε))
      (fun ε => ST.medianNormalizer_pos (by omega) hN ψ (hφ ε)) hM (uniqMed_comp hd hh hG hu) ?_
    rw [lowerMed_comp' hd hh hG, ENNReal.ofReal_toReal h1.ne]
  · obtain ⟨c, hc, Hc⟩ := Nzr.isLQGMetric_unique h3 h2 hd hψ ϱ₀ ha₀ ha₀' hD₀ hD
    have h4 := Nzr.lowerMed_normalizer_of_eq (P := normLGFLaw d) (g := id) hN hc (Hc _ id (HigherDimLQGMetric.normLGFLaw_spec d hd).2.1)
    have h5 : (1 : ℝ≥0∞) = ENNReal.ofReal c * lowerMed (normLGFLaw d) fun g => N (AllChargeCovariance.intDist (D₀ g).toExtMetric) := hDN.symm.trans h4
    have h6 : c * (lowerMed (normLGFLaw d) fun g => N (AllChargeCovariance.intDist (D₀ g).toExtMetric)).toReal = 1 := by
      have := congrArg ENNReal.toReal h5
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_one] at this
      exact this.symm
    rw [← eq_inv_of_mul_eq_one_left h6]
    exact Hc P h hh

end AlmostSureLFPP.Skel
