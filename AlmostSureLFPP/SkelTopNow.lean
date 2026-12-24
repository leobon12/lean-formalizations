import AlmostSureLFPP.SkelTopC
import AlmostSureLFPP.SkelChFit
import AlmostSureLFPP.AcvMain
import AlmostSureLFPP.AcvHeat
import AlmostSureLFPP.BctMain
import AlmostSureLFPP.BdiMain
import AlmostSureLFPP.CmpRat
import AlmostSureLFPP.CmpMain
import AlmostSureLFPP.ConFin
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.DirHeat
import AlmostSureLFPP.GriCh
import AlmostSureLFPP.KapMain
import AlmostSureLFPP.LczMain
import AlmostSureLFPP.LmtMain
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.LwoMain
import AlmostSureLFPP.MdnUnit
import AlmostSureLFPP.MixMain
import AlmostSureLFPP.MnwMain
import AlmostSureLFPP.MunMain
import AlmostSureLFPP.NeaFull
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.NerNrm
import AlmostSureLFPP.NogLim
import AlmostSureLFPP.PrtCh
import AlmostSureLFPP.RotMain
import AlmostSureLFPP.ShlMain
import AlmostSureLFPP.ShrMain
import AlmostSureLFPP.SolMain
import AlmostSureLFPP.SqcMain
import AlmostSureLFPP.StpMany
import AlmostSureLFPP.TgtMain
import AlmostSureLFPP.UntMain

/-!
# Four main theorems from the last steps

`Rest d`, `Rest2` list the steps which are put in last, in `JoinRest.lean`; all other steps are put in here. `Rest.openC`, `Rest2.openC2` give the lists of `SkelTopC.lean`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel

/-- the steps which are put in last, for one dimension `d` (`b1fu`, `b1nu`: the forms of B1 with constants uniform in `Λ`, needed by B3s) -/
structure Rest (d : ℕ) [NeZero d] : Prop where
  b1f : StB1F d
  b1n : StB1N d
  b1fu : Stp.StB1Fu d
  b1nu : Stp.StB1Nu d
  b5u : StB5u d
  b5l : StB5l d
  c3a : StC3a d
  cub : StCUbc d
  c4a : StC4ac d
  c5a : StC5ac d
  c9 : StC9 d
  d3 : StD3 d

/-- the steps which are put in last, for the plane -/
structure Rest2 : Prop where
  c3b : StC3b
  c4b : StC4bc
  c5b : StC5bc
  c11 : StC11
  c12 : StC12c
  d3h : StD3h

variable {d : ℕ} [NeZero d]

theorem Rest.many (H : Rest d) : StMANY d := many_of (Mnw.main d) H.b1f H.b1n

theorem Rest.b4a (H : Rest d) : StB4a d := Sol.main d H.many

theorem Rest.b5a (H : Rest d) : StB5a d := b5a_of H.b5l

theorem Rest.b6 (H : Rest d) : StB6 d := Cmp.main_a d H.many (Mix.main d H.many H.b4a H.b5u) H.b5u H.b5l

theorem Rest.b6b (H : Rest d) : StB6b d := b6b_of H.b6 (Cmp.main_b d H.b6 H.b5a)

theorem Rest.b8 (H : Rest d) : StB8 d := Con.main d H.many (Rot.main_a d H.many H.b4a H.b5u H.b5a) (Rot.main_b d H.many) H.b5l H.b6b

theorem Rest.b3s (H : Rest d) : StB3s d := Stp.main_b1 H.b1fu H.b1nu

theorem Rest.b3 (H : Rest d) : StB3c d := b3_of_ch (Bct.main_c d) (Kap.main d).c H.b3s.c (Bdi.main_ch d)

theorem Rest.rate (H : Rest d) : StRatec d :=
  rate_of_ch (Dir.main_g d) (Dir.main d).c (Slf.main_law d) (Ner.main_a d) (Ner.main_b d) H.b3 (Lmt.main (Loc.main_a d) (Loc.main_b d)).c (Nog.main_a d).c H.b8.c

theorem Rest.openC (H : Rest d) : OpenC d where
  j19c := Lcz.main d
  j20g := Dir.main_g d
  j20 := (Dir.main d).c
  b2 := Bct.main_c d
  kap := (Kap.main d).c
  b3s := H.b3s.c
  b3b := Bdi.main_ch d
  b8 := H.b8.c
  b9 := SkelCh.b9_of (Shr.main_ch d) (Mun.main d)
  b10 := Gri.main_ch d H.rate
  b11 := Shl.main_ch d
  b12L := Acv.main_a
  c0 := Mdn.main_a d
  c0u := (Mdn.main_b d H.b4a H.b5u H.b5l).c
  c3a := H.c3a
  cu3 := Unt.main_a_ch d H.cub H.c3a
  c4a := H.c4a
  c5a := H.c5a
  c9 := H.c9
  c10a := Prt.main_ch d H.many.c
  c10b := (Lwo.main d).c
  d1 := Shr.main_ch d
  d2 := Mun.main d
  d3 := H.d3
  d5 := SkelCh.d5_of d (Shr.main_ch d) (Mun.main d)

theorem Rest2.openC2 (P : Rest2) (H : Rest 2) : OpenC2 where
  j12b := Nea.full_b
  j20h := StJ20h.c Dir.main_h
  heatF := Acv.main_b
  c3b := P.c3b
  cu2 := Unt.main_b_ch H.cub P.c3b
  c4b := P.c4b
  c5b := P.c5b
  c11 := P.c11
  c12 := P.c12
  c13 := Tgt.main
  d3h := P.d3h
  d4 := Sqc.main_a
  d4h := Sqc.main_b
  d5h := SkelCh.d5h_of (Shr.main_ch 2) (Mun.main 2)

variable (H : ∀ (d : ℕ) [NeZero d], Rest d) (P : Rest2)
include H P

theorem now_lfpp :
    ∀ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)),
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) ∧
    (∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D ∧ IsNormalized a D) ∧
    (∀ D D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D → IsLQGMetric ψ (lfppCharge ψ ϱ a) D' → IsNormalized a D' →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (aEps ψ ϱ a ε)⁻¹ * lfppDist ψ (mollify ϱ ε (h ω)) p) (D (h ω)) := topC_lfpp (fun d _ => (H d).openC) (P.openC2 (H 2))

theorem now_convolution :
    ∀ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ a₀) N),
    HasScalingRatio ψ (lfppCharge ψ ϱ a₀) (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a₀) D → IsNormalizedBy N D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ConvergesAlmostSurely P ψ (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) (fun ε ω => mollify ϱ ε (h ω)) (fun ε ω f => mollify ϱ ε (addFun (h ω) f)) fun ω => D (h ω) := topC_convolution (fun d _ => (H d).openC) (P.openC2 (H 2))

theorem now_heat :
    ∀ {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier 2) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √(2 : ℕ))) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (X : Scale → Ω → C(Space 2, ℝ)) (hX : IsHeatConvolution P h X),
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ N fun ω => X ε ω) ∧
    ∀ D : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ N fun ω => X ε ω) (fun ε ω => X ε ω) (fun ε ω f x => X ε ω x + heatConv ε f x) fun ω => D (h ω) := topC_heat (fun d _ => (H d).openC) (P.openC2 (H 2))

omit P in
theorem now_sharp :
    ∀ {d : ℕ} [NeZero d] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) (hq : lfppCharge ψ ϱ₀ a₀ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S),
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) (fun ε ω f x => S.hcut .sphere ε.1 ω x + f x) fun ω => D (S.hp .sphere ω) := topC_sharp (fun d _ => (H d).openC)

end AlmostSureLFPP.Skel
