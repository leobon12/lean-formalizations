import AlmostSureLFPP.SkelTopNow
import AlmostSureLFPP.EvnMain
import AlmostSureLFPP.EvfMain
import AlmostSureLFPP.MsoMain
import AlmostSureLFPP.PfaMain
import AlmostSureLFPP.PfbFin
import AlmostSureLFPP.PdiFull
import AlmostSureLFPP.PdhMain
import AlmostSureLFPP.RulMain
import AlmostSureLFPP.RwlMain
import AlmostSureLFPP.RwsMain
import AlmostSureLFPP.CptMain
import AlmostSureLFPP.AvgMain
import AlmostSureLFPP.CubMain
import AlmostSureLFPP.LwcMain
import AlmostSureLFPP.UpcMain

/-!
# The four convergence theorems, and the labels of the steps

All steps are put in here, except C11 (in the plane, the limit is a function of the field), which is the hypothesis `StC11`; it is proved in `BorFull.lean` and put in in `Proofs.lean`.

A step `X` is stated as `Skel.StX`, or `Skel.StXc` with "`q` is the charge", in the files `Skel*`; the prefix of the files with its proof is in the last column.

| steps | what they say | paper | files |
|---|---|---|---|
| J1 to J5 | joining curves through shells, first comparison, improvable part of a geodesic, one contraction step, iteration | 3.1 to 3.6 | `Jon`, `Fst`, `Imp`, `Ctr`, `Itr` |
| J6, J7, MANY | many good scales (field, noise) | Lemma 2.2 | `Mnh`, `Mnw` |
| J8 to J12 | Gaussian fields from a spectral density, micro-noise, near kernels | not in the paper | `Spc`, `Fat`, `Cnc`, `Atm`, `Nea` |
| J13, J14 | oscillation in the cutoff | 5.3 | `Osc`, `Shj` |
| J16, J18 | events which happen infinitely often; lower tail by percolation | 5, Lemma 2.3 | `Fat0`, `Low` |
| J19, J20 | weights, Cameron-Martin directions | 4, 5 | `Loc`, `Lcz`, `Dir` |
| B0, B1 | exact self-similarity; events of a shell are measurable and local | 2 | `Slf`, `Evf`, `Evn` |
| B2, B3 | contact of the limit metric passes to the cutoffs: the package at all depths | replaces F1 to F3 of 2.3 and Sections 6, 7 | `Bct`, `Kap`, `Stp`, `Bdi`, `Ner` |
| B4, B5, B6 | joining at small cost, lower bounds, comparison with a constant | 2.5, Lemma 2.3, 3.1 | `Sol`, `Mix`, `Rot`, `Mso`, `Cmp` |
| B7, B8, B9 | local match, comparison with a factor `1+u`, no gain | 3, 4 | `Lmt`, `Con`, `Nog` |
| B10 to B13 | convergence in probability implies almost sure convergence, for all weights at once | Theorem 5.1 | `Gri`, `Shl`, `Acv`, `Lcz` |
| C0 | medians of the crossing of a shell | 1.1, 10 | `Mdn` |
| C1, C6 to C10 | a limit which is comparable with `D` is `D`, `d ≥ 3` | 8 | `Rwl`, `Rws`, `Cpt`, `Avg`, `Prt`, `Lwo` |
| C2, C11 to C13 | the same in the plane | 9 | `Bor`, `Rul`, `Tgt` |
| C3, CU, C4, C5 | the convolution against a family with a known limit, `q ≤ 0` or `d = 2` | replaces 6, 7 | `Pfa`, `Pfb`, `Cua`, `Cub`, `Unt`, `Upc`, `Lwc` |
| D1, D2, D5 | fixed radii, unique medians, ratio limits | 10.1, 10 | `Shr`, `Mun`, `Rtl` |
| D3, D4 | point distances; crossings of the square | 10.3, 10.4 | `Pdi`, `Pdh`, `Sqc` |
| E2, E3, D6 | the exponent for every mollifier; the charge | 1.1 | `Exp`, `Exq`, `Chg` |
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel

variable (d : ℕ) [NeZero d]

theorem fin_many : StMANY d := many_of (Mnw.main d) (Evf.main d) (Evn.main d)
theorem fin_b5u : StB5u d := Mso.main_a' d (Evn.main d)
theorem fin_b5l : StB5l d := Mso.main_b' d (Evn.main d)
theorem fin_b4a : StB4a d := Sol.main d (fin_many d)
theorem fin_b5a : StB5a d := b5a_of (fin_b5l d)
theorem fin_b6 : StB6 d := Cmp.main_a d (fin_many d) (Mix.main d (fin_many d) (fin_b4a d) (fin_b5u d)) (fin_b5u d) (fin_b5l d)
theorem fin_b6b : StB6b d := b6b_of (fin_b6 d) (Cmp.main_b d (fin_b6 d) (fin_b5a d))
theorem fin_b8 : StB8 d :=
  Con.main d (fin_many d) (Rot.main_a d (fin_many d) (fin_b4a d) (fin_b5u d) (fin_b5a d)) (Rot.main_b d (fin_many d)) (fin_b5l d) (fin_b6b d)
theorem fin_b3s : StB3s d := Stp.main_b1 (Evf.main_u d) (Evn.main_u d)

/-- **C6**, local limits of the rows -/
theorem fin_c6 : Rws.StC6 d := Rwl.main d (Evf.main d) (Evn.main d) (fin_b6b d) (fin_b5u d)
/-- **C8**, the bounds for the pair -/
theorem fin_c8 : Rws.StC8 d := Cpt.main d (fin_c6 d) (fin_b6 d)

/-- **C7**, the rows are a scale family -/
theorem fin_c7 : Rws.StC7 d := Rws.main d (fin_c6 d)
/-- **C9** -/
theorem fin_c9 : StC9 d := Avg.main_rws (fin_c6 d) (fin_c7 d) (fin_c8 d)

/-- **C1** -/
theorem fin_c1 : StC1 d :=
  c1_of_ch (Mdn.main_a d) (Slf.main_law d) (fin_c9 d) (Lwo.main d).c (SkelCh.b9_of (Shr.main_ch d) (Mun.main d)) (fin_b8 d).c (Prt.main_ch d (fin_many d).c)

theorem fin_c2 (h11 : StC11) : StC2 := c2_of_ch (Mdn.main_a 2) h11 Rul.main.c Tgt.main (Shr.main_ch 2) (Mun.main 2)

theorem rest : Rest d where
  b1f := Evf.main d
  b1n := Evn.main d
  b1fu := Evf.main_u d
  b1nu := Evn.main_u d
  b5u := fin_b5u d
  b5l := fin_b5l d
  c3a := Pfa.main d (fin_c1 d) (fin_b3s d)
  cub := (Cub.main d).c
  c4a := (Upc.main_a d).c
  c5a := Lwc.main_a_ch
  c9 := fin_c9 d
  d3 := Pdi.main d

theorem rest2 (h11 : StC11) : Rest2 where
  c3b := Pfb.main (fin_b3s 2) (fin_c2 h11)
  c4b := StC4b.c Upc.main_b
  c5b := StC5b.c Lwc.main_b
  c11 := h11
  c12 := Rul.main.c
  d3h := Pdh.main

/-- the sharp cutoff -/
theorem last_sharp :
    ∀ {d : ℕ} [NeZero d] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) (hq : lfppCharge ψ ϱ₀ a₀ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S),
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) (fun ε ω f x => S.hcut .sphere ε.1 ω x + f x) fun ω => D (S.hp .sphere ω) := now_sharp (fun d _ => rest d)

variable (h11 : StC11)
include h11

theorem last_lfpp :
    ∀ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)),
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) ∧
    (∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D ∧ IsNormalized a D) ∧
    (∀ D D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D → IsLQGMetric ψ (lfppCharge ψ ϱ a) D' → IsNormalized a D' →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (aEps ψ ϱ a ε)⁻¹ * lfppDist ψ (mollify ϱ ε (h ω)) p) (D (h ω)) := now_lfpp (fun d _ => rest d) (rest2 h11)

theorem last_convolution :
    ∀ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ a₀) N),
    HasScalingRatio ψ (lfppCharge ψ ϱ a₀) (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a₀) D → IsNormalizedBy N D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ConvergesAlmostSurely P ψ (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) (fun ε ω => mollify ϱ ε (h ω)) (fun ε ω f => mollify ϱ ε (addFun (h ω) f)) fun ω => D (h ω) := now_convolution (fun d _ => rest d) (rest2 h11)

theorem last_heat :
    ∀ {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier 2) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √(2 : ℕ))) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (X : Scale → Ω → C(Space 2, ℝ)) (hX : IsHeatConvolution P h X),
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ N fun ω => X ε ω) ∧
    ∀ D : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ N fun ω => X ε ω) (fun ε ω => X ε ω) (fun ε ω f x => X ε ω x + heatConv ε f x) fun ω => D (h ω) := now_heat (fun d _ => rest d) (rest2 h11)

end AlmostSureLFPP.Skel
