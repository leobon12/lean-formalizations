import AlmostSureLFPP.SkelD3
import AlmostSureLFPP.SkelD4
import AlmostSureLFPP.JshJoint
import NonposCharge.Proofs.S15ThA

/-!
# Corollary 1.1 for the sharp cutoff; the statement for all weights for the heat kernel

`sharp_converges_of` has the type of `sharp_converges` in `Proofs.lean`, after the hypotheses. The heat kernel is `heat_converges_of_ch` in `SkelChSeamD.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun ofCont)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel

variable {d : ℕ}

/-! ### A5 -/

/-- **B13 for the heat kernel, `d = 2`**: almost sure convergence for `h` gives it simultaneously for all `h + f`, with the cutoff fields `X ε + f ∗ p_{ε²/2}`. (J20 for countably many `f`, S∞ (B11) and J19 (c) for all `f`. The law of `(h, X)` is determined by the law of `h`, since `X` is jointly continuous.) -/
def StB13h : Prop := ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ (X : Scale → Ω → C(Space 2, ℝ)), IsHeatConvolution P h X → ∀ m : Scale → ℝ, (∀ ε, 0 < m ε) → (∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (X ε ω) p) (D (h ω))) →
    ∀ᵐ ω ∂P, ∀ f : Space 2 →ᵇ ℝ, LscConverges (fun ε p => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (fun x => X ε ω x + heatConv ε f x) p) (expWeight ψ f (D (h ω)))

/-! ### A6 -/

/-- Convergence in probability in the form of `thmA_conv` gives the form `ConvP`. -/
theorem convP_of_tendstoInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℝ} {m : Scale → ℝ} {φ : Scale → Ω → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)} {F : ℝ → Ω → LSC d}
    (hF : ∀ ε : Scale, ∀ ω p, F ε.1 ω p = ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (φ ε ω) p) (h : TendstoInProb P F (𝓝[>] 0) fun ω => (D ω).toEpigraph) : ConvP P ψ m φ D := fun ε hε => by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  let _ : MetricSpace (LSC d) := TopologicalSpace.metrizableSpaceMetric (LSC d)
  have hε' : Tendsto (fun n => (ε n).1) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ST.tendsto_smallScales.1 hε, Eventually.of_forall fun n => (ε n).2⟩
  obtain ⟨s, hs, H⟩ := ((tendstoInProb_iff P _ _ _).1 fun U hU hU' => (h U hU hU').comp hε').exists_seq_tendsto_ae
  refine ⟨s, hs, H.mono fun ω hω => ?_⟩
  have h1 := (lsc_tendsto_iff _ _).1 hω
  simp only [hF] at h1
  exact h1

/-- **The start of A6**: Theorem A of `NonposCharge` for the sharp cutoff. -/
theorem sharp_start [NeZero d] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) {K : NoiseKernel d} (hq : setCharge K ψ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P)
    {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (setCharge K ψ) D) (hDN : IsNormalized a D) :
    ConvP P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) fun ω => D (S.hp .sphere ω) := by
  have := S.isProbabilityMeasure
  have hh := ST.isNormalizedLGF_hp hd S
  have e := NonposCharge.Proofs.S15ThA.charge_eq hd S .sphere ha hψ
  have hDs : IsStrongMetric ψ (setCharge K ψ) D := by
    cases hD with
    | plane _ _ => omega
    | higher _ _ hD => exact hD
  have hN : S.IsNormalizedAssignment .sphere a ψ D := by
    refine ⟨by rw [e]; exact hDs.strong, ?_⟩
    rw [lowerMed_comp' (G := fun g => crossT (D g) a (2 * a)) (by omega) hh (Nzr.measurable_setDist hD (isCompact_cbox 0 a) (isCompact_lsph 0 _)).aemeasurable]
    exact hDN
  refine convP_of_tendstoInProb (F := fun ε => S.scaledE .sphere a ψ ε) (fun ε ω p => ?_) (NonposCharge.Proofs.S15ThA.thmA_conv hd S .sphere ha ha' hψ (by rw [e]; exact hq) hN)
  rw [ST.medianNormalizer_sharp]
  exact congrArg (_ * ·) (ST.lfppDist_eq_polygonal ψ (S.hcut .sphere ε.1 ω).continuous p.1 p.2).symm

/-- **A6: `sharp_converges` of `Proofs.lean`.** -/
theorem sharp_converges_of [NeZero d] (h3 : Nzr.ChargeEq d) (h2 : Nzr.ChargePlane) (n5 : StD5 d) (as : StAsc d)
    (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) (hq : lfppCharge ψ ϱ₀ a₀ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d))
    {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S) :
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) (fun ε ω f x => S.hcut .sphere ε.1 ω x + f x) fun ω => D (S.hp .sphere ω) := by
  have := S.isProbabilityMeasure
  have hd2 : 2 ≤ d := by omega
  have hc := isCh_lfppCharge h3 h2 hd2 hψ ϱ₀ ha₀ ha₀'
  have e := h3 hd hψ ϱ₀ ha₀ ha₀' K
  have hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) (shell (d := d) a) := .shell ha ha'
  have hpos : ∀ ε : Scale, 0 < medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω := Nzr.sharp_median_pos S hN ψ
  have hst : ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D → _ := fun D hD hDN => sharp_start hd hψ (e ▸ hq) ha ha' P S (e ▸ hD) hDN
  refine ⟨?_, fun D hD hDN => as hd2 ψ _ D hc hD P (.noise hd K S hS) none 0 trivial _ hpos (hst D hD hDN)⟩
  obtain ⟨D, hD, hDN⟩ := Nzr.exists_normalizedBy h3 h2 hd2 hψ ϱ₀ ha₀ ha₀' hN
  exact n5 hd2 ψ _ D hc hD P (.noise hd K S hS) none 0 trivial _ hpos (hst D hD ((ST.isNormalizedBy_shell_iff hd2 hD a).1 hDN))

end AlmostSureLFPP.Skel
