import PositiveQMetric.S09.BridgedConvLower
import PositiveQMetric.S08.ActualInputs

/-!
# Law invariance of the §7/§8 envelopes (bridged)

The reference model of round 6 (the canonical noise on `(Coord, stdP)` with the fine version `refFine`) and
the actual convolution model have the same field laws, so their §7 envelopes coincide:

* `srcX_map_eq_ref`: `P.map X_n = stdP.map X^{ref}_n` (`ae_refX_wnCoordMap_eq`, `convKernel_version`,
  measure preservation of `wnCoordMap`);
* `s08SrcA_eq_ref`, `s08SrcC_eq_ref`, `refRR_eq_actual`: the reference record ratio `refRR` is the record
  ratio `recordRatio A C` of the actual model (the `Rr` of §10's bundle, with `A = s08SrcA`,
  `C = s08SrcC`);
* `refB_div_env`: `refB_N / 𝓔_N = refRR_N` for the §5 envelope `𝓔` of `cellZconv` at slope `χ − η₇`.
-/

noncomputable section

open MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLQGMetric.DGZ (acrossDist)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **The convolution field has the law of the reference field.** -/
theorem srcX_map_eq_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (n : ℕ) : P.map (srcX ρ Fd n) = stdP.map (srcX ρ (refFine Kn) n) := by
  have hae : ∀ᵐ ω ∂P, srcX ρ (refFine Kn) n (wnCoordMap W ω) = srcX ρ Fd n ω := by
    filter_upwards [ae_refX_wnCoordMap_eq hW Kn ρ n (Xf := fun ω x => srcX ρ Fd n ω x)
      (fun ω => (srcX ρ Fd n ω).continuous) (fun x => convKernel_version Kn hF ρ n x)] with ω hω
    exact ContinuousMap.ext hω
  have hm : Measurable (srcX ρ (refFine Kn) n) :=
    measurable_sourceStationary ρ (refFine_spec Kn).measurable (n : ℝ≥0)
  have hmp := measurePreserving_wnCoordMap hW
  calc P.map (srcX ρ Fd n) = P.map (srcX ρ (refFine Kn) n ∘ wnCoordMap W) :=
        Measure.map_congr (hae.mono fun ω h => h.symm)
    _ = (P.map (wnCoordMap W)).map (srcX ρ (refFine Kn) n) :=
        (Measure.map_map hm hmp.measurable).symm
    _ = stdP.map (srcX ρ (refFine Kn) n) := by rw [hmp.map_eq]

/-- **The reference point moments agree.** -/
theorem s08SrcA_eq_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (ξ p : ℝ) : s08SrcA P ξ p ρ Fd = s08SrcA stdP ξ p ρ (refFine Kn) := by
  funext N
  unfold s08SrcA referencePointMoment
  congr 1
  have hg : Measurable (fun f : C(Space d, ℝ) => (HigherDimLFPP.lfppDistance d ξ f) ^ p) :=
    (HigherDimLFPP.DGZ.measurable_lfppDistance_continuousMap ξ).pow_const p
  have hX : Measurable (srcX ρ Fd N) := measurable_sourceStationary ρ hF.measurable (N : ℝ≥0)
  have hXr : Measurable (srcX ρ (refFine Kn) N) :=
    measurable_sourceStationary ρ (refFine_spec Kn).measurable (N : ℝ≥0)
  have e1 := integral_map hX.aemeasurable hg.aestronglyMeasurable (μ := P)
  have e2 := integral_map hXr.aemeasurable hg.aestronglyMeasurable (μ := stdP)
  rw [srcX_map_eq_ref hW Kn hF ρ N] at e1
  exact e1.symm.trans e2

/-- **The crossing envelopes agree.** -/
theorem s08SrcC_eq_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (ξ Q η : ℝ) (R : ℕ) (p₀ : ℝ) :
    s08SrcC P ξ Q R η (ENNReal.ofReal p₀) ρ Fd =
      s08SrcC stdP ξ Q R η (ENNReal.ofReal p₀) ρ (refFine Kn) := by
  rw [s08SrcC_eq_conv, s08SrcC_eq_conv]
  congr 1
  funext N
  unfold lowCrossingQuantile
  congr 1
  have hh : Measurable (fun f : C(Space d, ℝ) => acrossDist ξ f 0 (2 * (R : ℝ)) R) :=
    HigherDimLQGMetric.DGZ.measurable_acrossDist_continuousMap ξ 0 _ _
  have hX : Measurable (srcX ρ Fd N) := measurable_sourceStationary ρ hF.measurable (N : ℝ≥0)
  have hXr : Measurable (srcX ρ (refFine Kn) N) :=
    measurable_sourceStationary ρ (refFine_spec Kn).measurable (N : ℝ≥0)
  have e1 := Measure.map_map hh hX (μ := P)
  have e2 := Measure.map_map hh hXr (μ := stdP)
  rw [srcX_map_eq_ref hW Kn hF ρ N] at e1
  exact e1.symm.trans e2

/-- **The reference record ratio is the record ratio of the actual model.** -/
theorem refRR_eq_actual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (ξ p : ℝ) (R : ℕ) (η₇ p₀ : ℝ) (N : ℕ) :
    refRR Kn ρ ξ p R η₇ p₀ N = recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N := by
  unfold refRR
  rw [s08SrcA_eq_ref hW Kn hF ρ ξ p, s08SrcC_eq_ref hW Kn hF ρ ξ (annularQ Kn ξ) η₇ R p₀]

/-- **The reference combined envelope over the §5 crossing envelope is the record ratio.** -/
theorem refB_div_env (Kn : NoiseKernel d) (ρ : Mollifier d) {ξ : ℝ} (p : ℝ) {R : ℕ} (hR : 0 < R)
    (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (N : ℕ) :
    refB Kn ρ ξ p R η₇ p₀ N / crossingEnvelope
        (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
        ((1 - ξ * annularQ Kn ξ) - η₇) N = refRR Kn ρ ξ p R η₇ p₀ N := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have henv : 0 < crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
      ((1 - ξ * annularQ Kn ξ) - η₇) N :=
    crossingEnvelope_pos (fun N => lowCrossingQuantile_pos hd stdP (convField ρ (refFine Kn))
      (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable (N : ℝ≥0)) ξ hp₀ hp₁ hR N)
      _ _
  unfold refB refRR combinedEnvelope
  rw [s08SrcC_eq_conv]
  field_simp

/-- **Monotonicity in the depth:** `refRR_{n-K} ≤ R_n` for the actual record ratio. -/
theorem refRR_sub_le_actual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (ξ p : ℝ) (R : ℕ) (η₇ p₀ : ℝ) (n K : ℕ) :
    refRR Kn ρ ξ p R η₇ p₀ (n - K) ≤ recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) n := by
  rw [refRR_eq_actual hW Kn hF ρ ξ p R η₇ p₀ (n - K)]
  exact recordRatio_monotone _ _ (Nat.sub_le n K)

/-- **The local branch of `u_S`:** `refB_{n-K}/𝓔_{n-K} ≤ R_n` (record ratio of the actual model). -/
theorem refB_div_env_le_actual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (ξ p : ℝ) {R : ℕ} (hR : 0 < R) (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (n K : ℕ) :
    refB Kn ρ ξ p R η₇ p₀ (n - K) / crossingEnvelope
        (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
        ((1 - ξ * annularQ Kn ξ) - η₇) (n - K) ≤ recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) n := by
  rw [refB_div_env Kn ρ p hR η₇ hp₀ hp₁ (n - K)]
  exact refRR_sub_le_actual hW Kn hF ρ ξ p R η₇ p₀ n K

/-- **The global branch of `u_S`** ((7.3) for the convolution model, `s08EnvelopeRatiosInput_conv`):
for every `δ > 0` there is `K_r` with `refB_{n-K} / C_n ≤ K_r 2^{(χ+δ)K} R_n` for all `K ≤ n`
(`χ = 1 − ξQ`, `C = s08SrcC`, `R_n` the actual record ratio). With the cell factor `2^{-K}` this is the
`2^{-a_T K}` branch, `a_T = ξQ − δ`. -/
theorem refB_sub_div_C_le (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (Kn : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W Kn k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ) (p : ℝ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kr : ℝ, 0 < Kr ∧ ∀ n K : ℕ, K ≤ n →
      refB Kn ρ ξ p R η₇ p₀ (n - K) / s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd n ≤
        Kr * pow2 ((1 - ξ * annularQ Kn ξ + δ) * K) * recordRatio (s08SrcA P ξ p ρ Fd)
          (s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) n := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  obtain ⟨Kr, hKr, h⟩ := s08EnvelopeRatiosInput_conv (p := p) (Q := annularQ Kn ξ) hd hW Kn hF ρ hH
    hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hRpos hη₇ hp0 hp1 hθ1 hpSmall hθ
    (s04AnnularQuantileRateInput_source hd hW Kn hH hξ rfl hRpos hp0 hp1) δ hδ
  refine ⟨Kr, hKr, fun n K hKn => ?_⟩
  obtain ⟨-, -, h3⟩ := h n K hKn
  set A := s08SrcA P ξ p ρ Fd
  set C := s08SrcC P ξ (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd
  have hC : ∀ N, 0 < C N := fun N => crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _ N
  have hRR : ∀ N, 1 ≤ recordRatio A C N := fun N => one_le_recordRatio A C N
  have hB : ∀ N, 0 < s08SrcB P ξ p (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd N := fun N =>
    mul_pos (lt_of_lt_of_le one_pos (hRR N)) (hC N)
  have href : refB Kn ρ ξ p R η₇ p₀ (n - K) =
      s08SrcB P ξ p (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd (n - K) := by
    unfold refB s08SrcB
    rw [s08SrcA_eq_ref hW Kn hF ρ ξ p, s08SrcC_eq_ref hW Kn hF ρ ξ (annularQ Kn ξ) η₇ R p₀]
  have hBn : s08SrcB P ξ p (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd n =
      recordRatio A C n * C n := rfl
  rw [href]
  have hsplit : s08SrcB P ξ p (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd (n - K) / C n =
      s08SrcB P ξ p (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd (n - K) /
        s08SrcB P ξ p (annularQ Kn ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd n * recordRatio A C n := by
    rw [hBn]
    have := (hC n).ne'
    have := (lt_of_lt_of_le one_pos (hRR n)).ne'
    field_simp
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right h3 (zero_le_one.trans (hRR n))

omit [NeZero d] in
/-- **The `θ` sum clause** (deterministic). For an `ε`-near-minimizer (`ε ≤ 2C`), the old masses in the
test bands `cbox(v_S, 2^{-K} r₁) \ obox(v_S, 2^{-K} r₀)` of any family of cells add up to at most
`(⌈2r₁⌉₊+1)^d · F`. -/
theorem band_sum_le_networkF {T : NetworkGeometry d} (G : MarkedPolygonalNetwork T)
    (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (Cs : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : ε ≤ 2 * Cs.val)
    (hG : G.objective w Z Cs lam ≤ networkF T w Z Cs lam + ε) (K Mb : ℕ) {r₀ r₁ : ℝ}
    (s : Finset {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) :
    ∑ z ∈ s, (∫⁻ y in G.graph.trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
        obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
        ENNReal.ofReal (w.val y) ∂(Measure.hausdorffMeasure 1)).toReal ≤
      (((⌈2 * r₁⌉₊ + 1) ^ d : ℕ) : ℝ) * networkF T w Z Cs lam := by
  have hrK : (dyadicScale (K : ℝ≥0)).1 = rscale K := dyadicScale_nat K
  have hwm : Measurable fun y => ENNReal.ofReal (w.val y) :=
    (ENNReal.continuous_ofReal.comp w.val.continuous).measurable
  have hmass_fin := G.density_mass_lt_top w
  have hfin : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      (∫⁻ y in G.graph.trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
        obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀)),
        ENNReal.ofReal (w.val y) ∂(Measure.hausdorffMeasure 1)) ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top hmass_fin.ne (lintegral_mono_set Set.inter_subset_left)
  have hsum := sum_cell_mass_le K Mb r₁ G.graph.trace hwm (Measure.hausdorffMeasure 1)
    (fun z => cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₁) \
      obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r₀))
    (fun z => (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet.diff
      (HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet)
    (fun z => by rw [← hrK]; exact Set.sdiff_subset) s
  rw [← ENNReal.toReal_sum (fun z _ => hfin z)]
  calc _ ≤ ((((⌈2 * r₁⌉₊ + 1) ^ d : ℕ) : ℝ≥0∞) *
        G.graph.mass (fun y => ENNReal.ofReal (w.val y))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hmass_fin.ne) hsum
    _ = (((⌈2 * r₁⌉₊ + 1) ^ d : ℕ) : ℝ) *
        (G.graph.mass (fun y => ENNReal.ofReal (w.val y))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    _ ≤ _ := by
        gcongr
        exact mass_toReal_le_networkF_of_near G w Z Cs lam hε hG

omit [NeZero d] in
/-- **The `min` form of `u_S`** (deterministic). From the local branch `a ≤ e^{2ξG} R Y Z` and the global
branch `a ≤ e^{ξG} k' R 2^{-a_T K} e^{ξX} Y`, with `Fx ≥ Y max(Z, 1)`, `C ≥ 2ξ`, `G ≥ 0`:
`a ≤ (k R Fx) (e^{CG} min(1, 2^{-a_T K} e^{ξX}))` for `k = max 1 k'`. -/
theorem u_min_combine {a ξ G R Y Z Fx X k' C aT : ℝ} {K : ℕ} (hξ : 0 ≤ ξ) (hG : 0 ≤ G)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hCξ : 2 * ξ ≤ C) (hk' : 0 ≤ k')
    (hFxZ : Y * Z ≤ Fx) (hFx1 : Y ≤ Fx)
    (hloc : a ≤ Real.exp (2 * ξ * G) * R * (Y * Z))
    (hglob : a ≤ Real.exp (ξ * G) * (k' * R * (2 : ℝ) ^ (-aT * (K : ℝ))) * Real.exp (ξ * X) * Y) :
    a ≤ (max 1 k' * R * Fx) *
      (Real.exp (C * G) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X))) := by
  have hFx0 : 0 ≤ Fx := hY.trans hFx1
  have hk1 : 1 ≤ max 1 k' := le_max_left _ _
  have hkk : k' ≤ max 1 k' := le_max_right _ _
  have he2 : Real.exp (2 * ξ * G) ≤ Real.exp (C * G) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCξ hG)
  have he1 : Real.exp (ξ * G) ≤ Real.exp (C * G) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hG)
  have hpow : 0 ≤ (2 : ℝ) ^ (-aT * (K : ℝ)) := (Real.rpow_pos_of_pos two_pos _).le
  rcases le_total 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X)) with h1 | h1
  · rw [min_eq_left h1, mul_one]
    calc a ≤ Real.exp (2 * ξ * G) * R * (Y * Z) := hloc
      _ ≤ Real.exp (C * G) * R * Fx := by gcongr
      _ = 1 * R * Fx * Real.exp (C * G) := by ring
      _ ≤ max 1 k' * R * Fx * Real.exp (C * G) := by gcongr
  · rw [min_eq_right h1]
    calc a ≤ Real.exp (ξ * G) * (k' * R * (2 : ℝ) ^ (-aT * (K : ℝ))) * Real.exp (ξ * X) * Y := hglob
      _ ≤ Real.exp (C * G) * (max 1 k' * R * (2 : ℝ) ^ (-aT * (K : ℝ))) * Real.exp (ξ * X) * Fx := by
          gcongr
      _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.srcX_map_eq_ref
#print axioms PositiveQMetric.s08SrcA_eq_ref
#print axioms PositiveQMetric.s08SrcC_eq_ref
#print axioms PositiveQMetric.refRR_eq_actual
#print axioms PositiveQMetric.refB_div_env
#print axioms PositiveQMetric.refRR_sub_le_actual
#print axioms PositiveQMetric.refB_div_env_le_actual
#print axioms PositiveQMetric.refB_sub_div_C_le
#print axioms PositiveQMetric.band_sum_le_networkF
#print axioms PositiveQMetric.u_min_combine
