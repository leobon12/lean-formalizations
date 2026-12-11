import PositiveQMetric.S08.Prop82CubeExtMargin0
import PositiveQMetric.S08.ClipMultiFaceDil

/-!
# P2b0-Margin0: field 2 from Proposition 8.2 on the cube exterior at test margin 0

P2c-MultiFace reduced field 2 (`T131MPrelimitCoreMomentsQ p`) to `S08Prop82CubeExtMargin p.d fun _ => 0`
(`s01_prelimitCoreMomentsQ_of_margin0`), but used it only at one template: `(r₀, r₁, η) = (3, 4, 1/2)`,
`S = ∅` (`s08_innerNear_srcDilatedCorePC`). This file proves that statement with `clipped = ∅`
(`S08Prop82CubeExtMargin0E`, `s08_prop82CubeExtMargin0E_holds`, from `proposition_8_2_cubeExtM0_actual`)
and copies P2c's chain with the restriction `S = ∅` carried along:

* `S08CubeExtTemplateInputE p` — `S08CubeExtTemplateInput p` for `S = ∅`;
* `s08mf_cubeExtCoreExcess_of_margin0E`, `S11.s08mf_cubeExtTemplateInput_of_margin0E`,
  `s08_innerNear_srcDilatedCorePCE` — copies of P2c's proofs;
* **`s01_prelimitCoreMomentsQ_of_Q_margin0`**: field 2 (cubical buffers) from `0 < Q p` alone;
  **`s08_multiFace_srcDilatedCorePC_of_Q`**: P2c's target from `0 < Q p` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

/-- **Proposition 8.2 on the exterior of a cube at test margin `0`, no clipped coordinate**:
`S08Prop82CubeExtMargin d (fun _ => 0)` with the extra hypothesis `clipped = ∅` (the only instance field 2
uses). -/
def S08Prop82CubeExtMargin0E (d : ℕ) : Prop :=
  ∀ [NeZero d], 3 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
    ∀ (K : NoiseKernel d) {Fd : Ω → Distribution d}, IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd →
    ∀ (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}, (∀ k, IsSharpVersion P W K k (Hs k)) →
    ∀ {RK Rρ : ℝ}, (∀ v, RK ≤ ‖v‖ → K.1 v = 0) → 0 ≤ RK → 0 ≤ Rρ →
    tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ → ∀ {ξ : ℝ}, 0 < ξ →
    ∀ {p : ℝ}, 0 < p → p < 1 / 8 → 2 * p * ξ ^ 2 < ξ * annularQ K ξ →
    ∀ {R : ℕ}, 0 < R → ∀ {η₇ : ℝ}, 0 < η₇ → ∀ {p₀ : ℝ}, 0 < p₀ → p₀ < 1 →
    ∀ {θ : ℝ≥0∞}, θ ≤ 1 → (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ →
    (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d) →
    ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d) →
    ∀ {r₀ r₁ η : ℝ}, 0 < r₀ → r₀ < r₁ → 0 < η → η ≤ r₀ →
    ∀ {clipped : Finset (Fin d)} {sg : Fin d → ℤ}, IsSignVec clipped sg → clipped = ∅ →
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
    ∀ (z' : Space d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
      (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ').Nonempty →
    ∃ core : ℕ → ℕ → Ω → PolygonalTrace (Space d), ∀ N L ω, L₀ ≤ L →
      IsConnected (core N L ω).trace ∧
      (core N L ω).trace ⊆ (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') ∧
      (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
        ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
      (∀ Parm : ℝ → Space d, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve Parm 0 1 →
        ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1 ≠ ⊤ → ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1)
          (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ((s08PrelimitMetric ξ ρ Fd) N ω).internalSetDist (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ (core N L ω).trace} ≤
          ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
            ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1)


/-- **P2b0-Margin0: `S08Prop82CubeExtMargin0E` holds** (from `proposition_8_2_cubeExtM0_actual`). -/
theorem s08_prop82CubeExtMargin0E_holds (d : ℕ) : S08Prop82CubeExtMargin0E d := by
  intro _ hd Ω _ P _ W hW K Fd hF ρ Hs hH RK Rρ hK hRK hRρ hρ ξ hξ p hp hp8 hpξ R hR η₇ hη₇ p₀ hp₀
    hp₁ θ hθ1 hθ hpSmall hsmall r₀ r₁ η hr₀ hr hη hηr clipped sg hsg hS
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hcube⟩ :=
    proposition_8_2_cubeExtM0_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀
      hp₁ hθ1 hθ hpSmall hsmall hr₀ hr hη hηr hsg hS
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, fun z' ρ' hcfg hne => ?_⟩
  obtain ⟨core, hcore⟩ := hcube z' ρ' hcfg hne
  exact ⟨core, fun N L ω hL => ⟨(hcore N L ω hL).1, (hcore N L ω hL).2.1, (hcore N L ω hL).2.2.1,
    (hcore N L ω hL).2.2.2.2.1⟩⟩

/-- **The cube-exterior template input for `S = ∅`** (`S08CubeExtTemplateInput p` with `S = ∅`). -/
def S08CubeExtTemplateInputE (p : Parameters) : Prop :=
  ∀ (r₀ r₁ η : ℝ), 0 < r₀ → r₀ < r₁ → 0 < η → η ≤ r₀ →
  ∀ (S : Finset (Fin p.d)) (sg : Fin p.d → ℤ), IsSignVec S sg → S = ∅ →
  ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧ ∃ Cq : ℝ → ℝ,
    ∀ (z' : Space p.d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
      (s08TestBand r₀ r₁ ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ').Nonempty →
    ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ'))
            (s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ') (cbox (0 : Space p.d) r₀)
            (obox (0 : Space p.d) r₁) ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω

/-- **The cube-exterior template core with `ε` quantified last, from Proposition 8.2 at test margin
`0` with no clipped coordinate** (copy of `s08mf_cubeExtCoreExcess_of_margin0`) (the attachment argument of `s08ofd_orthCoreExcess_actual`, with the cube after the budget). -/
theorem s08mf_cubeExtCoreExcess_of_margin0E {d : ℕ} (h0 : S08Prop82CubeExtMargin0E d)
    [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) (hS : clipped = ∅) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (z' : Space d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
        (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ').Nonempty →
      ∀ (N L : ℕ) (ω : Ω) (ε : ℝ), L₀ ≤ L →
        2 * (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
            Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric ξ ρ Fd N ω) (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')) (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')
            (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) ε 1 ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hcube⟩ :=
    h0 hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall hr₀ hr hη
      hηr hsg hS
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, fun z' ρ' hcfg hne N L ω ε hL hcoef => ?_⟩
  obtain ⟨core, hω⟩ := hcube z' ρ' hcfg hne
  obtain ⟨hcc, hcband, hcm, harm⟩ := hω N L ω hL
  set D := s08PrelimitMetric ξ ρ Fd N ω with hDdef
  set φ : C(Space d, ℝ) := sourceStationary ρ Fd (N : ℝ≥0) ω with hφdef
  have hD := s08PrelimitMetric_le_lfppDistOn ξ ρ Fd N ω
  have hbandK : (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') ⊆ (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') := subset_rfl
  set Kmass := ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω with hKmass
  refine s08_coreExcess_le_of_attach D (G := (core N L ω).trace) (Kmass := Kmass) ?_ ?_
  · -- two core points are joined inside the core at cost at most its mass
    intro x hx y hy
    obtain ⟨γ, hγ, hγP, hγm⟩ := (core N L ω).exists_lfppPath_le_mass hcc.isPreconnected ξ
      φ.continuous hx hy
    obtain ⟨hcurve, hlen⟩ := len_le_lfppLength_of_le D φ.continuous hD hγ
    have hlen' : D.len γ 0 1 ≤ (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
      refine hlen.trans (le_of_eq_of_le ?_ hγm)
      exact (HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous hγ).symm
    have hconn := s08_connection_of_curve D hcurve (fun t ht => hbandK (hcband (hγP ht)))
    rw [hγ.source, hγ.target] at hconn
    exact s08_connection_mono hconn subset_rfl (hlen'.trans hcm)
  · -- every arm code is attached to the core
    intro Pc M hPc hlip
    obtain ⟨Parm, hcurve, hlen, hcont, hband, hstart, hend, hpts, hlenle⟩ :=
      s08_trim_code D hr hPc.2.1 hPc.2.2 hlip
    have hbandO : MapsTo Parm (Icc 0 1)
        (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') :=
      fun s hs => by
        obtain ⟨t, ht⟩ := hpts s hs
        refine ⟨⟨hband hs, ?_⟩, ?_⟩
        · rw [ht]; exact (hPc.1 t).1.2
        · rw [ht]; exact (hPc.1 t).2
    have hb := harm Parm hcurve hlen hcont hbandO hstart hend
    set Cb : ℝ := C * recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
        Real.exp (-(c * Real.log 2) * L) with hCb
    have hCb0 : 0 < Cb := by
      have := recordRatio_pos (s08SrcA P ξ p ρ Fd)
        (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N
      positivity
    have hne : Parm 0 ≠ Parm 1 := by
      intro h
      obtain ⟨i, hi⟩ := hend
      have := hstart i
      rw [h] at this
      linarith
    have hLpos : 0 < D.len Parm 0 1 := by
      have hDpos : 0 < D (Parm 0, Parm 1) := by
        rw [pos_iff_ne_zero]
        intro h0
        exact hne ((D.eq_zero_iff _ _).mp h0)
      exact lt_of_lt_of_le hDpos (D.le_len Parm zero_le_one)
    have hlt : D.internalSetDist (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ (core N L ω).trace} <
          ENNReal.ofReal ε * codeLen (localRho D (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')) Pc :=
        by
      have hbL : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlen
      have hbL0 : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hCb0).ne' hLpos.ne'
      calc _ ≤ ENNReal.ofReal Cb * D.len Parm 0 1 := hb
        _ < ENNReal.ofReal Cb * D.len Parm 0 1 + ENNReal.ofReal Cb * D.len Parm 0 1 :=
          ENNReal.lt_add_right hbL hbL0
        _ = ENNReal.ofReal (2 * Cb) * D.len Parm 0 1 := by
          rw [two_mul, ENNReal.ofReal_add hCb0.le hCb0.le, add_mul]
        _ ≤ ENNReal.ofReal ε * codeLen (localRho D (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')) Pc :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hlenle
    obtain ⟨x, ⟨s, hs, hxs⟩, y, hy, hxy⟩ := s08_connection_of_internalSetDist D hlt
    obtain ⟨t, ht⟩ := hpts s hs
    refine ⟨t, y, hy, ?_⟩
    rw [← ht, ← hxs]
    exact s08_connection_mono hxy hbandK le_rfl


namespace S11

/-- **The cube-exterior template input with `S = ∅`, from Proposition 8.2 at test margin `0` with no
clipped coordinate** (copy of `S11.s08mf_cubeExtTemplateInput_of_margin0`) (source model, pinned
units: the unit chain of `S11.s08ofd_orthCore_srcPinned`, with the cube after the constants). -/
theorem s08mf_cubeExtTemplateInput_of_margin0E (p : Parameters) (hQ : 0 < Q p)
    (h0 : S08Prop82CubeExtMargin0E p.d) : S08CubeExtTemplateInputE p := by
  intro r₀ r₁ η hr₀ hr hη hηr clipped sg hsg hS
  classical
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  obtain ⟨q₀, hq₀, hA'⟩ := s08_srcA_pinned est
  have hd : 3 ≤ p.d := p.dimension
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set pm : ℝ := min (min q₀ (1 / 16)) (Q p / (4 * p.ξ.1)) with hpmdef
  have hpm : 0 < pm := lt_min (lt_min hq₀ (by norm_num)) (by positivity)
  have hpm1 : pm ≤ q₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hpm8 : pm < 1 / 8 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hpmQ : 2 * pm * p.ξ.1 < Q p := by
    have h : pm ≤ Q p / (4 * p.ξ.1) := min_le_right _ _
    have h' : pm * (4 * p.ξ.1) ≤ Q p := (le_div_iff₀ (by positivity)).mp h
    nlinarith [mul_pos hpm hξ]
  have hA := hA' pm hpm hpm1
  have hc : ∀ p₀ : ℝ, 0 < p₀ → p₀ < 1 → ∃ Kc : ℝ, ∀ n : ℕ,
      s08SrcQuantile srcP p.ξ.1 ((1 : ℕ) : ℝ) (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) n ≤
        Kc * i07cNormalizer p n := fun _ hp0 hp1 => s08_cross_upper est hp0 hp1
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  choose Hs hH using fun k : ℝ≥0 => exists_sharpVersion (srcW_spec p.d) (srcKernel p.d) k
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  have hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ := B_tsupport_subset_of_radius hRρv
  obtain ⟨p₀, θ, hp₀, hp₀h, hθ1, hθ, hpSmall, hsmall⟩ :=
    s10b2_exists_params p.d 1 (srcR p.d) Rρ
  have hQa : annularQ (srcKernel p.d) p.ξ.1 = Q p :=
    s10b2_annularQIdentification p (srcKernel p.d) hQ
  have hpξ : 2 * pm * p.ξ.1 ^ 2 < p.ξ.1 * annularQ (srcKernel p.d) p.ξ.1 := by
    rw [hQa]
    have := mul_lt_mul_of_pos_left hpmQ hξ
    nlinarith
  obtain ⟨kc, hkc, hck⟩ := t08vu_cross est (R := 1) one_pos hp₀ (by linarith)
  obtain ⟨c', hc', hge⟩ := t08vx_envelope_ge est (η := 1) one_pos
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Kc, hKc⟩ := hc p₀ hp₀ (by linarith)
  have han : ∀ n : ℕ, 0 < i07cNormalizer p n := fun n => (i01_holds p).1 _
  set KA' : ℝ := max KA 0 with hKA'
  set Kc' : ℝ := max Kc 0 with hKc'
  have hKA'0 : 0 ≤ KA' := le_max_right _ _
  have hKc'0 : 0 ≤ Kc' := le_max_right _ _
  set Cs := s08SrcC srcP p.ξ.1 (annularQ (srcKernel p.d) p.ξ.1) ((1 : ℕ) : ℝ) 1
    (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) with hCsdef
  set cq := s08SrcQuantile srcP p.ξ.1 ((1 : ℕ) : ℝ) (ENNReal.ofReal p₀) p.ρ
    (srcFineAt p.d stdUnit) with hcqdef
  have hCs_eq : Cs = crossingEnvelope cq (χ p - 1) := by
    rw [hCsdef, hcqdef]
    unfold s08SrcC
    congr 1
    rw [χ, hQa]
    try ring
  have hCge : ∀ n : ℕ, kc * c' * i07cNormalizer p n ≤ Cs n := by
    intro n
    rw [hCs_eq]
    exact hge cq kc hkc.le hck n
  have hCle : ∀ n : ℕ, Cs n ≤ Kc' * i07cNormalizer p n := by
    intro n
    rw [hCs_eq]
    refine (crossingEnvelope_le_term cq (χ p - 1) (le_refl n)).trans ?_
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, pow2_zero, mul_one]
    exact (hKc n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (han n).le)
  set KR : ℝ := max 1 (KA' / (kc * c')) with hKR
  have hRR : ∀ N, recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N ≤ KR := by
    refine s08_recordRatio_le_of_ratio fun j => ?_
    have hpos : 0 < kc * c' * i07cNormalizer p j := by have := han j; positivity
    have hCj : 0 < Cs j := hpos.trans_le (hCge j)
    rw [div_le_iff₀ hCj]
    calc s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit) j
        ≤ KA' * i07cNormalizer p j :=
          (hKA j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (han j).le)
      _ = KA' / (kc * c') * (kc * c' * i07cNormalizer p j) := by
          field_simp
      _ ≤ KA' / (kc * c') * Cs j :=
          mul_le_mul_of_nonneg_left (hCge j) (by positivity)
  have hKR1 : 1 ≤ KR := le_max_left _ _
  have hKR0 : 0 ≤ KR := le_trans zero_le_one hKR1
  obtain ⟨L₀, C, c, hL₀, hC, hcpos, Yh, hYm, hmom, hY⟩ :=
    s08mf_cubeExtCoreExcess_of_margin0E h0 hd srcP (srcW_spec p.d) (srcKernel p.d) hF p.ρ hH
      (srcR_spec p.d) (srcR_pos p.d).le hRρ0.le hρ hξ hpm hpm8 hpξ (R := 1) one_pos
      (η₇ := 1) one_pos hp₀ (by linarith) hθ1 hθ hpSmall hsmall hr₀ hr hη hηr hsg hS
  -- the moment exponents
  have hmom' : ∀ q : ℝ, ∃ Cq : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
      ∫⁻ ω, Yh N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq * L)) := by
    intro q
    by_cases hq : 0 < q
    · obtain ⟨Cq, -, hCq⟩ := hmom q hq
      exact ⟨Cq, fun _ => hCq⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Cq0 hCq0 using hmom'
  set K₀ : ℝ := max (KR * Kc') 1 with hK₀
  have hK₀1 : 1 ≤ K₀ := le_max_right _ _
  set c₀ : ℝ≥0∞ := ENNReal.ofReal K₀ with hc₀
  refine ⟨L₀, 2 * C * KR, c, hL₀, by positivity, hcpos,
    fun q => q * Real.log K₀ + Cq0 q, fun z' ρ' hcfg hne => ⟨fun N L ω => c₀ * Yh N L ω,
    fun N L => measurable_const.mul (hYm N L), fun q hq N L hL => ?_, fun N L ε ω hL hε => ?_⟩⟩
  · calc ∫⁻ ω, (c₀ * Yh N L ω) ^ q ∂srcP = ∫⁻ ω, c₀ ^ q * Yh N L ω ^ q ∂srcP := by
          congr 1
          funext ω
          exact ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ = c₀ ^ q * ∫⁻ ω, Yh N L ω ^ q ∂srcP := lintegral_const_mul _ ((hYm N L).pow_const _)
      _ ≤ c₀ ^ q * ENNReal.ofReal (Real.exp (Cq0 q * L)) := mul_le_mul' le_rfl (hCq0 q hq N L hL)
      _ ≤ ENNReal.ofReal (Real.exp ((q * Real.log K₀ + Cq0 q) * L)) :=
          s08mf_const_mul_exp_le hK₀1 hq.le (hL₀.trans hL)
  · have hcoef : 2 * (C * recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N *
        Real.exp (-(c * Real.log 2) * L)) ≤ ε := by
      have hmono : C * recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N *
          Real.exp (-(c * Real.log 2) * L) ≤ C * KR * Real.exp (-(c * Real.log 2) * L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRR N) hC.le) (Real.exp_pos _).le
      linarith
    refine (hY z' ρ' hcfg hne N L ω ε hL hcoef).trans ?_
    have hB : combinedEnvelope (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N ≤
        i07cNormalizer p N * K₀ := by
      unfold combinedEnvelope
      calc recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N * Cs N
          ≤ KR * (Kc' * i07cNormalizer p N) :=
            mul_le_mul (hRR N) (hCle N)
              (le_trans (by have := han N; positivity) (hCge N)) hKR0
        _ = i07cNormalizer p N * (KR * Kc') := by ring
        _ ≤ i07cNormalizer p N * K₀ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (han N).le
    calc ENNReal.ofReal (combinedEnvelope (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit))
            Cs N) * Yh N L ω ≤ ENNReal.ofReal (i07cNormalizer p N * K₀) * Yh N L ω :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl
      _ = ENNReal.ofReal (i07cNormalizer p N) * (c₀ * Yh N L ω) := by
          rw [ENNReal.ofReal_mul (han N).le, mul_assoc]

end S11

section Inner

variable {d : ℕ}

/-- **(copy of `s08_innerNear_srcDilatedCorePC` from the `S = ∅` template input) The type-(I) near-face clips (inner cube near the hole: one face, reflex edges and corners), in
the form field 2's bridge consumes, from the cube-exterior template input.** One template
`s08BandK 3 4 (1/2) ∩ s08CubeExterior z' ρ'`; the dominating variable at `λ` is the template's variable
for the cube `(λ⁻¹ z, λ⁻¹ (R/4 − δ))`. -/
theorem s08_innerNear_srcDilatedCorePCE (p : Parameters) (hcube : S08CubeExtTemplateInputE p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08InnerNearClip z R := by
  classical
  obtain ⟨L₀, C, c, -, hC, hc, Cq, hT⟩ := hcube 3 4 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ∅ (fun _ => 1) (fun k hk => absurd hk (Finset.notMem_empty k)) rfl
  refine ⟨L₀, C, c, hC, hc, Cq, fun z R hR hI => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hI
  have hR118 : 118 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hz : ∀ k, |z k| ≤ R / 4 + 11 / 4 := fun k => (s08_abs_le_cubicalRadius z k).trans h2.le
  obtain ⟨i, hi⟩ := s08mf_exists_abs_ge (by linarith) h1
  filter_upwards [eventually_ge_atTop 7] with j hj
  set δ := t131mBuf j with hδdef
  have hδ0 : 0 < δ := t131mBuf_pos j
  have hδ : δ ≤ 1 / 8 := by
    refine (t131mBuf_anti hj).trans (le_of_eq ?_)
    unfold t131mBuf; norm_num
  have key : ∀ lam : ℝ, lam ∈ Icc (1 / 2 : ℝ) 1 → ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞,
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (s08BandK (3 : ℝ) 4 (1 / 2) ∩ s08Orthant ∅ (fun _ => (1 : ℤ)) ∩
                s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ))))
            (s08BandK (3 : ℝ) 4 (1 / 2) ∩ s08Orthant ∅ (fun _ => (1 : ℤ)) ∩
                s08CubeExterior (lam⁻¹ • z) (lam⁻¹ * (R / 4 - δ)))
            (cbox (0 : Space p.d) 3) (obox (0 : Space p.d) 4) ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω := fun lam hlam =>
    hT _ _ (s08mf_I_config (by linarith) hlam (by norm_num))
      (s08mf_I_nonempty hδ0.le hlam _ hi)
  choose Yf hYm hYmom hYb using key
  refine ⟨fun N L lam ω => if h : lam ∈ Icc (1 / 2 : ℝ) 1 then Yf lam h N L ω else 0,
    fun N L lam => ?_, fun q hq N L lam hlam hL => ?_, ?_⟩
  · by_cases h : lam ∈ Icc (1 / 2 : ℝ) 1
    · simp only [dif_pos h]; exact hYm lam h N L
    · simp only [dif_neg h]; exact measurable_const
  · simp only [dif_pos hlam]
    exact hYmom lam hlam q hq N L hL
  · refine Eventually.of_forall fun N L lam ε ω hlam hL hε => ?_
    simp only [dif_pos hlam]
    refine le_trans ?_ (hYb lam hlam N L ε ω hL hε)
    unfold t131mSrcDilCoreQ
    exact s08mf_core_le_cubeExt _ (by norm_num) (by norm_num) ε
      (s08mf_I_T hR118 hδ0.le hδ hz hlam _)
      (fun x hx _ => s08mf_I_band hRpos hδ0.le hlam _ hx)
      (fun x _ hx => s08mf_I_hole hδ0.le hδ hlam hx)
      (fun x _ hx => s08mf_I_outer hδ0.le hδ hlam hx)

end Inner

/-- **The type-(I) near-face clips from `0 < Q p` alone.** -/
theorem s08_innerNear_srcDilatedCorePC_of_Q (p : Parameters) (hQ : 0 < Q p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08InnerNearClip z R :=
  s08_innerNear_srcDilatedCorePCE p
    (S11.s08mf_cubeExtTemplateInput_of_margin0E p hQ (s08_prop82CubeExtMargin0E_holds p.d))

/-- **The whole near-face family from `0 < Q p` alone.** -/
theorem s08_nearFace_srcDilatedCorePC_of_Q (p : Parameters) (hQ : 0 < Q p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R :=
  s08_nearFace_srcDilatedCorePC_of_inner p hQ (s08_innerNear_srcDilatedCorePC_of_Q p hQ)

/-- **P2c-MultiFace's target from `0 < Q p` alone**: the near-face clips with two or more near faces. -/
theorem s08_multiFace_srcDilatedCorePC_of_Q (p : Parameters) (hQ : 0 < Q p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R ∧ ¬ s08OneFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p (s08_nearFace_srcDilatedCorePC_of_Q p hQ) fun _ _ h => h.1

/-- **Field 2 (cubical buffers) from `0 < Q p` alone** (P2b0-Margin0 closes P2c's reduction
`s01_prelimitCoreMomentsQ_of_margin0` at the one template it uses). -/
theorem s01_prelimitCoreMomentsQ_of_Q_margin0 (p : Parameters) (hQ : 0 < Q p) :
    T131MPrelimitCoreMomentsQ p :=
  s01_prelimitCoreMomentsQ_of_nearFace p hQ (s08_nearFace_srcDilatedCorePC_of_Q p hQ)

end PositiveQMetric

#print axioms PositiveQMetric.s08_prop82CubeExtMargin0E_holds
#print axioms PositiveQMetric.S11.s08mf_cubeExtTemplateInput_of_margin0E
#print axioms PositiveQMetric.s08_innerNear_srcDilatedCorePC_of_Q
#print axioms PositiveQMetric.s08_multiFace_srcDilatedCorePC_of_Q
#print axioms PositiveQMetric.s01_prelimitCoreMomentsQ_of_Q_margin0
