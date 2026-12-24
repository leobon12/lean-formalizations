import AlmostSureLFPP.SkelC7
import AlmostSureLFPP.SkelB6
import AlmostSureLFPP.SkelD5
import AlmostSureLFPP.ChgNodes
import AlmostSureLFPP.SlfMain
import AlmostSureLFPP.StatementCutoffs
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent
import AlmostSureLFPP.SkelChSeamB
import AlmostSureLFPP.SkelChSeamC
import AlmostSureLFPP.SkelChSeamD

/-!
# Four main theorems from the steps of the proof

`OpenC d` lists the steps which are used directly, for one dimension `d`; `OpenC2` those for the plane. Each `topC_…` has the statement of the theorem `…` of `Proofs.lean`, written out. The steps are proved and put in in `SkelTopNow.lean` and `JoinRest.lean`; the labels are explained there.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel

/-- the steps which are used directly, for one dimension `d` -/
structure OpenC (d : ℕ) [NeZero d] : Prop where
  j19c : StJ19c d
  j20g : StJ20g d
  j20 : StJ20c d
  b2 : StB2c d
  kap : StKapc d
  b3s : StB3sc d
  b3b : StB3bc d
  b8 : StB8c d
  b9 : StB9 d
  b10 : StB10c d
  b11 : StB11c d
  b12L : StB12L d
  c0 : StC0 d
  c0u : StC0uc d
  c3a : StC3a d
  cu3 : StCU3 d
  c4a : StC4ac d
  c5a : StC5ac d
  c9 : StC9 d
  c10a : StC10ac d
  c10b : StC10bc d
  d1 : StD1c d
  d2 : StD2 d
  d3 : StD3 d
  d5 : StD5 d

/-- the steps which are used directly, for the plane -/
structure OpenC2 : Prop where
  j12b : StJ12b
  j20h : StJ20hc
  heatF : StHeatF
  c3b : StC3b
  cu2 : StCU2
  c4b : StC4bc
  c5b : StC5bc
  c11 : StC11
  c12 : StC12c
  c13 : StC13
  d3h : StD3h
  d4 : StD4
  d4h : StD4h
  d5h : StD5h

theorem OpenC.asc {d : ℕ} [NeZero d] (H : OpenC d) : StAsc d := asc_of_ch (b12_of_ch H.b10 H.b11 H.b12L) (b13_of_ch H.j20g H.j20 H.j19c H.b11)

theorem OpenC.c5p {d : ℕ} [NeZero d] (H : OpenC d) (H' : OpenC 2) (P : OpenC2) : StC5p d :=
  c5p_of_ch d H.c0 H.c0u (c1_of_ch H.c0 (Slf.main_law d) H.c9 H.c10b H.b9 H.b8 H.c10a) (c2_of_ch H'.c0 P.c11 P.c12 P.c13 H'.d1 H'.d2) P.j12b H.c3a P.c3b H.cu3 P.cu2 H.c4a P.c4b H.c5a P.c5b H.j20g (b3_of_ch H.b2 H.kap H.b3s H.b3b) H.d5

variable (H : ∀ (d : ℕ) [NeZero d], OpenC d) (P : OpenC2)
include H P

theorem topC_lfpp :
    ∀ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)),
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) ∧
    (∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D ∧ IsNormalized a D) ∧
    (∀ D D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D → IsLQGMetric ψ (lfppCharge ψ ϱ a) D' → IsNormalized a D' →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (aEps ψ ϱ a ε)⁻¹ * lfppDist ψ (mollify ϱ ε (h ω)) p) (D (h ω)) := fun {d} hd =>
  have : NeZero d := ⟨by omega⟩
  lfpp_tendsto_ae_of_ch (Chg.nE3 d) Chg.nE2 (H d).d1 (H d).d2 (H d).d3 P.d4 (H d).d5 ((H d).c5p (H 2) P) (H d).asc hd

theorem topC_convolution :
    ∀ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ a₀) N),
    HasScalingRatio ψ (lfppCharge ψ ϱ a₀) (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a₀) D → IsNormalizedBy N D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ConvergesAlmostSurely P ψ (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) (fun ε ω => mollify ϱ ε (h ω)) (fun ε ω f => mollify ϱ ε (addFun (h ω) f)) fun ω => D (h ω) := fun {d} hd =>
  have : NeZero d := ⟨by omega⟩
  convolution_converges_of_ch (Chg.chargeEq d) (@Chg.chargePlane) (H d).d1 (H d).d2 (H d).d3 P.d4 (H d).d5 ((H d).c5p (H 2) P) (H d).asc hd

theorem topC_heat :
    ∀ {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier 2) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √(2 : ℕ))) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (X : Scale → Ω → C(Space 2, ℝ)) (hX : IsHeatConvolution P h X),
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ N fun ω => X ε ω) ∧
    ∀ D : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ N fun ω => X ε ω) (fun ε ω => X ε ω) (fun ε ω f x => X ε ω x + heatConv ε f x) fun ω => D (h ω) :=
  heat_converges_of_ch (Chg.chargeEq 2) (@Chg.chargePlane) (H 2).d1 (H 2).d2 P.d3h P.d4h P.d5h (b13h_of_ch P.heatF P.j20h (H 2).b11 (H 2).j19c)

omit P in
theorem topC_sharp :
    ∀ {d : ℕ} [NeZero d] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) (hq : lfppCharge ψ ϱ₀ a₀ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S),
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) (fun ε ω f x => S.hcut .sphere ε.1 ω x + f x) fun ω => D (S.hp .sphere ω) := fun {d} _ => sharp_converges_of (Chg.chargeEq d) (@Chg.chargePlane) (H d).d5 (H d).asc

end AlmostSureLFPP.Skel
