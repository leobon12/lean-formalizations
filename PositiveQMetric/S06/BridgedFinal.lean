import PositiveQMetric.S06.BridgedAssembly
import PositiveQMetric.Bridges.F0.CoordinateRealizationI03
import PositiveQMetric.S04.FamilyBridge
import PositiveQMetric.S04.SharpFractional

/-!
# Proposition 6.2, I03's input and Corollary 6.3 with every landed producer plugged in

* the coordinate realization (`S02CoordinateRealizationInput`, Lemma 2.4's input in Lemma 6.1) is
  COORD-1's `Bridges.s02CoordinateRealizationInput_sharp` / `Bridges.s02SharpCoordinateRealizationInput`;
* Lemma 5.4 (source form) is PR-SV-05-B's `lemma54_sharp` (`s06_sharpLemma54Input_holds`);
* (4.10) is IF-04's `I04SharpPointMomentsInput_holds` (reference triple, `s06_sv04_reference`)
  and PR-SV-04's `s04PointMomentUpperInput_sharp` (E-22 buffered families of any index type);
* Lemma 5.5 is PR-SV-05-B's `tame_points_attach_actual_sharp`.

What remains is Proposition 3.3 for the sharp field at the proximity constant `C₀ = 12d` of §6's
menu (`S03SharpRawMeshInput`, owner PR-SV-03; the landed `sv03RawSuccessiveMeshInput_sharp` covers
`C₀ ≤ 1`). Exports:

* `s06_annularPointExponentInput_holds_of_raw`: I03's `S06AnnularPointExponentInput p` from
  `S03SharpRawMeshInput p.d` only;
* `s06_annularPointExponentInput_of_attachment`: the same from the first-prover form of the
  attachment (`S04S05SharpAttachmentInput p`) only;
* `s06_proposition62_sharp_of_raw`: Proposition 6.2 (`Qa = Qp`) for any continuous version of the
  sharp field, from the law-level order and rates and `SV03RawSuccessiveMeshInput … (12 * d)`;
* `s06_proposition62_full_of_raw`: Proposition 6.2 in full for the sharp model (`Qa = Qp`, the
  integer point limit (6.4) and its uniform real-cutoff form, with PR-SV-04's sharp (4.7)), from
  `S03SharpRawMeshInput` only;
* `s06_corollary63_unconditional`: Corollary 6.3 / (6.6) for every E-22 buffered family, with no
  input.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Interfaces Assembly

/-- **I03's `S06AnnularPointExponentInput` (Proposition 6.2) from Proposition 3.3 at `C₀ = 12d`
only.** -/
theorem s06_annularPointExponentInput_holds_of_raw (p : Parameters)
    (hraw : S03SharpRawMeshInput p.d) : S06AnnularPointExponentInput p :=
  s06_annularPointExponentInput_of_raw p (Bridges.s02SharpCoordinateRealizationInput p) hraw

/-- **I03's `S06AnnularPointExponentInput` from the first-prover attachment input only** (the
realization and Lemma 5.4 discharged). -/
theorem s06_annularPointExponentInput_of_attachment (p : Parameters)
    (hatt : S04S05SharpAttachmentInput p) : S06AnnularPointExponentInput p :=
  s06_annularPointExponentInput p (Bridges.s02SharpCoordinateRealizationInput p) hatt
    (s06_sharpLemma54Input_holds p)

/-- **Proposition 6.2 (`Qa = Qp`, SV-06.16) for any continuous version of the sharp field**, with
the realization, Lemma 5.4, (4.10) and Lemma 5.5 discharged. Inputs: the order `Qa ≤ Qp`, the upper
rates (4.3) of the reference median (law-level, proved for dyadic realizations by §4; see
`s06_annularPointExponentInput_of_raw`) and Proposition 3.3 at `C₀ = 12d`. -/
theorem s06_proposition62_sharp_of_raw (pr : Parameters) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex pr.d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel pr.d) (H : ℕ → Ω → C(Space pr.d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {Qp : ℝ} (hQp : 0 < Qp) (hQaQp : S04ExponentOrderInput (annularQ K pr.ξ.1) Qp)
    (hupper : UpperPointRateInput (s06_sharpReference P pr.ξ.1 H (1 / 2)) (1 - pr.ξ.1 * Qp))
    (hlim : S04PointLimsupInput (i04SharpReference P pr.ξ.1 (fun n z ω => H n ω z)) pr.ξ.1 Qp)
    (hraw : SV03RawSuccessiveMeshInput P pr.ξ.1 H H (cbox (0 : Space pr.d) 3) (12 * pr.d)) :
    annularQ K pr.ξ.1 = Qp :=
  s06_proposition62_assembled pr.dimension P hW K H hsharp (Bridges.sharpKernelMap K)
    (Bridges.s02CoordinateRealizationInput_sharp hW K H hsharp) pr.ξ.2 hQp hQaQp hupper
    (s06_sv04_reference pr K hW H hsharp hQp hlim) hraw

/-- **Proposition 6.2 in full for the sharp model** (SV-06.16–SV-06.17): for every dyadic
realization `Y` and real-cutoff versions `Hr t` of the sharp field, with `γ` the limit of the
normalized log reference medians and `Qp = (1+γ)/ξ > 0`: `Qa = Qp`, the integer medians satisfy
(6.4), and the real-cutoff medians satisfy (6.4) uniformly over fractional parts ((4.7) is
PR-SV-04's `sharp_point_fractional_cutoff_shift`). Only input: Proposition 3.3 at `C₀ = 12d`. -/
theorem s06_proposition62_full_of_raw (pr : Parameters) (hraw : S03SharpRawMeshInput pr.d)
    (K : NoiseKernel pr.d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex pr.d → Ω → ℝ} {Y : ℕ → Space pr.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) (Hr : ℝ → Space pr.d → Ω → ℝ)
    (hHr : ∀ t : ℝ, 0 ≤ t → IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) 1 (Hr t)) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    (hpos : 0 < (1 + γ) / pr.ξ.1) :
    annularQ K pr.ξ.1 = (1 + γ) / pr.ξ.1 ∧
      Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn pr.ξ.1 (fun z => Y n z ω) (cube pr.d) 0 (e₁ pr.d))
          (ENNReal.ofReal (1 / 2))) / (Real.log 2 * (n : ℝ))) atTop
        (𝓝 (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |Real.log (LQGMetric.lowerQuantile
            (P.map fun ω => lfppDistOn pr.ξ.1 (fun z => Hr ((n : ℝ) + u) z ω) (cube pr.d) 0
              (e₁ pr.d)) (ENNReal.ofReal (1 / 2))) / (Real.log 2 * ((n : ℝ) + u)) -
          (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)))| < ε := by
  have hd := pr.dimension
  have hξ := pr.ξ.2
  have hQ := s06_annularPointExponentInput_holds_of_raw pr hraw K hY γ hγ hpos
  have hχ : -(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)) = γ := by field_simp; ring
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hnat : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => lfppDistOn pr.ξ.1 (fun z => Y n z ω) (cube pr.d) 0 (e₁ pr.d))
      (ENNReal.ofReal (1 / 2))) / (Real.log 2 * (n : ℝ))) atTop
      (𝓝 (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)))) := by
    rw [hχ]
    refine hγ.congr fun n => ?_
    rw [hhalf, div_div]
    simp only [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
  obtain ⟨C, hC, hfrac⟩ := sharp_point_fractional_cutoff_shift hd K hξ (q := 1 / 2) (by norm_num)
    (by norm_num) hY Hr hHr
  refine ⟨hQ, hnat, s06_pointLimit_uniform_fractional (breal := fun t =>
    LQGMetric.lowerQuantile (P.map fun ω => lfppDistOn pr.ξ.1 (fun z => Hr t z ω) (cube pr.d) 0
      (e₁ pr.d)) (ENNReal.ofReal (1 / 2))) hnat ⟨C, hC, hfrac⟩⟩

/-- **Corollary 6.3 / (6.6) (SV-06.19) for every E-22 buffered family, with no input**: for every
dyadic realization of the sharp field, `Qp = (1+γ)/ξ` with `γ` the limit of the normalized log
reference medians, and every `0 < p < 2Qp/ξ`, the moment roots of the internal distances have the
exponent `-(1 - ξQp)`, with one upper constant for the whole family. (4.10) is PR-SV-04's
`s04PointMomentUpperInput_sharp`. -/
theorem s06_corollary63_unconditional (pr : Parameters) (K : NoiseKernel pr.d) {ι : Type*}
    (G : E22BufferedFamily pr.d ι) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex pr.d → Ω → ℝ} {Y : ℕ → Space pr.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p q : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / pr.ξ.1) / pr.ξ.1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    (∀ i : ι, Tendsto
      (fun n : ℕ => Real.log ((∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω)
        (G.domain i) (G.x i) (G.y i)) ^ p ∂P) ^ (1 / p)) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1))))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i : ι),
      (∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω) (G.domain i) (G.x i) (G.y i))
        ^ p ∂P) ^ (1 / p) ≤ C * (2 : ℝ) ^ ((-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)) + δ) * n)) := by
  have hd := pr.dimension
  have : NeZero pr.d := ⟨by omega⟩
  have hQ : 0 < (1 + γ) / pr.ξ.1 := s06_pos_of_lt_two_mul_div pr.ξ.2 hp hpQ
  have hQ' : 0 < 1 + γ := by
    have := mul_pos hQ pr.ξ.2
    rwa [div_mul_cancel₀ _ pr.ξ.2.ne'] at this
  exact s06_corollary63_bridged hd K pr.ξ.2 G hY hγ hp hpQ hq0 hq1
    (s04PointMomentUpperInput_sharp hd K pr.ρ hY pr.ξ.2 G hγ hQ' hp hpQ)

end PositiveQMetric

#print axioms PositiveQMetric.s06_annularPointExponentInput_holds_of_raw
#print axioms PositiveQMetric.s06_annularPointExponentInput_of_attachment
#print axioms PositiveQMetric.s06_proposition62_sharp_of_raw
#print axioms PositiveQMetric.s06_proposition62_full_of_raw
#print axioms PositiveQMetric.s06_corollary63_unconditional
