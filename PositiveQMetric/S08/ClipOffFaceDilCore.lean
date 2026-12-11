import PositiveQMetric.S08.ClipRegion
import PositiveQMetric.S08.ClipSrcAPinned
import PositiveQMetric.S08.ClipT131MSrc
import PositiveQMetric.S09.R7FieldOne

/-!
# One band template with explicit depth and the coefficient quantified last (P1-OffFace, helper)

Round 5's `s08_regionCoreExcess_actual` (`S08/ClipRegion.lean`) fixes the relative coefficient `ε`
before its witnesses `L₀ C c Y`, although its proof never uses `ε` before the final inequality.
P1's source-form input (`T131MSrcDilatedCoreOnPC`) needs the dominating variable to serve every
`ε ≥ C 2^{-cL}` at once. This file re-runs that proof with `ε` quantified after the witnesses and
passes to the pinned units of the source model.

* `s08od_regionCoreExcess_actual`: `s08_regionCoreExcess_actual` with `∀ ε` inside (white-noise model,
  units `combinedEnvelope`, coefficient `2 C R_N 2^{-cL}`);
* **`S11.s08od_regionCore_srcPinned`**: on the source model (`srcP`, fine field
  `srcFineAt p.d stdUnit`), from `0 < Q p` alone: for one band template `(r₀, r₁, η)`, constants
  `L₀ C c`, one exponent function `C_q` and one measurable family `Y_{N,L}` with
  `E Y_{N,L}^q ≤ e^{C_q L}` (`L ≥ L₀`), such that for every working set `Kr ⊇ s08BandK r₀ r₁ η`, every
  hole inside `cbox 0 r₀`, every outer set containing `obox 0 r₁`, every cutoff, every outcome and every
  `ε ≥ C 2^{-cL}`, the intrinsic core excess is at most `a_{2^{-N}} Y_{N,L}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- **`s08_regionCoreExcess_actual` with the relative coefficient quantified last.** Same proof; the
witnesses `L₀ C c Y` come from `proposition_8_2_actual` and do not depend on `ε`. -/
theorem s08od_regionCoreExcess_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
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
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (Kr hole outer : Set (Space d)), s08BandK r₀ r₁ η ⊆ Kr → hole ⊆ cbox (0 : Space d) r₀ →
        obox (0 : Space d) r₁ ⊆ outer → ∀ (N L : ℕ) (ε : ℝ) (ω : Ω), L₀ ≤ L →
        2 * (C * recordRatio (s08SrcA P ξ p ρ Fd)
          (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
            Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric ξ ρ Fd N ω) Kr) Kr hole outer ε 1 ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ :=
    proposition_8_2_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom,
    fun Kr hole outer hKr hhole houter N L ε ω hL hcoef => ?_⟩
  obtain ⟨hcc, hcband, hcm, -, harm⟩ := hω N L ω hL
  set D := s08PrelimitMetric ξ ρ Fd N ω with hDdef
  set φ : C(Space d, ℝ) := sourceStationary ρ Fd (N : ℝ≥0) ω with hφdef
  have hD := s08PrelimitMetric_le_lfppDistOn ξ ρ Fd N ω
  have hbandK : s08Band (d := d) (r₀ - η) (r₁ + η) ⊆ Kr :=
    (s08Band_subset_BandK (d := d) r₀ r₁ η).trans hKr
  set Kmass := ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω with hKmass
  refine s08_coreExcess_le_of_attach D (G := (core N L ω).trace) (Kmass := Kmass) ?_ ?_
  · intro x hx y hy
    obtain ⟨γ, hγ, hγP, hγm⟩ := (core N L ω).exists_lfppPath_le_mass hcc.isPreconnected ξ
      φ.continuous hx hy
    obtain ⟨hcurve, hlen⟩ := len_le_lfppLength_of_le D φ.continuous hD hγ
    have hlen' : D.len γ 0 1 ≤ (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
      refine hlen.trans (le_of_eq_of_le ?_ hγm)
      exact (HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous hγ).symm
    have hconn := s08_connection_of_curve D hcurve (fun t ht => hbandK (hcband (hγP ht)))
    rw [hγ.source, hγ.target] at hconn
    exact s08_connection_mono hconn subset_rfl (hlen'.trans hcm)
  · intro Pc M hPc hlip
    obtain ⟨Parm, hcurve, hlen, hcont, hband, hstart, hend, hpts, hlenle⟩ :=
      s08_trim_code D hr (hhole hPc.2.1) (fun h => hPc.2.2 (houter h)) hlip
    have hb := harm Parm hcurve hlen hcont hband hstart hend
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
    have hlt : D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ (core N L ω).trace} <
          ENNReal.ofReal ε * codeLen (localRho D Kr) Pc := by
      have hbL : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlen
      have hbL0 : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hCb0).ne' hLpos.ne'
      calc _ ≤ ENNReal.ofReal Cb * D.len Parm 0 1 := hb
        _ < ENNReal.ofReal Cb * D.len Parm 0 1 + ENNReal.ofReal Cb * D.len Parm 0 1 :=
          ENNReal.lt_add_right hbL hbL0
        _ = ENNReal.ofReal (2 * Cb) * D.len Parm 0 1 := by
          rw [two_mul, ENNReal.ofReal_add hCb0.le hCb0.le, add_mul]
        _ ≤ ENNReal.ofReal ε * codeLen (localRho D Kr) Pc :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hlenle
    obtain ⟨x, ⟨s, hs, hxs⟩, y, hy, hxy⟩ := s08_connection_of_internalSetDist D hlt
    obtain ⟨t, ht⟩ := hpts s hs
    refine ⟨t, y, hy, ?_⟩
    rw [← ht, ← hxs]
    exact s08_connection_mono hxy hbandK le_rfl

namespace S11

variable {p : Parameters}

/-- **One band template on the source model in pinned units, explicit depth, `ε` quantified last**
(from `0 < Q p` alone). -/
theorem s08od_regionCore_srcPinned (hQ : 0 < Q p) {r₀ r₁ η : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧ ∃ Cq : ℝ → ℝ,
    ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (Kr hole outer : Set (Space p.d)), s08BandK r₀ r₁ η ⊆ Kr →
        hole ⊆ cbox (0 : Space p.d) r₀ → obox (0 : Space p.d) r₁ ⊆ outer →
        ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω) Kr)
            Kr hole outer ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω := by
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
  obtain ⟨L₀, C, c, hL₀, hC, hcc, Y, hYm, hmom, hY⟩ :=
    s08od_regionCoreExcess_actual hd srcP (srcW_spec p.d) (srcKernel p.d) hF p.ρ hH
      (srcR_spec p.d) (srcR_pos p.d).le hRρ0.le hρ hξ hpm hpm8 hpξ (R := 1) one_pos
      (η₇ := 1) one_pos hp₀ (by linarith) hθ1 hθ hpSmall hsmall hr₀ hr hη hηr
  choose! Cq hCq0 hCq using hmom
  have hKR1 : 1 ≤ KR := le_max_left _ _
  have hKR0 : 0 ≤ KR := le_trans zero_le_one hKR1
  set m : ℝ := max 1 (KR * Kc') with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (KR * Kc') with hc₀
  refine ⟨L₀, 2 * C * KR, c, hL₀, by positivity, hcc, fun q => q * Real.log m + Cq q,
    fun N L ω => c₀ * Y N L ω, fun N L => measurable_const.mul (hYm N L), ?_, ?_⟩
  · intro q hq N L hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL₀.trans hL
    have hc₀q : c₀ ^ q ≤ ENNReal.ofReal (Real.exp (q * Real.log m * L)) := by
      calc c₀ ^ q ≤ ENNReal.ofReal m ^ q :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hq.le
        _ = ENNReal.ofReal (m ^ q) := ENNReal.ofReal_rpow_of_nonneg hm0.le hq.le
        _ ≤ ENNReal.ofReal (Real.exp (q * Real.log m * L)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_def_of_pos hm0]
            refine Real.exp_le_exp.mpr ?_
            have h1 : 0 ≤ q * Real.log m := mul_nonneg hq.le hlogm
            nlinarith
    calc ∫⁻ ω, (c₀ * Y N L ω) ^ q ∂srcP = ∫⁻ ω, c₀ ^ q * Y N L ω ^ q ∂srcP := by
          congr 1
          funext ω
          exact ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ = c₀ ^ q * ∫⁻ ω, Y N L ω ^ q ∂srcP := lintegral_const_mul _ ((hYm N L).pow_const _)
      _ ≤ ENNReal.ofReal (Real.exp (q * Real.log m * L)) *
            ENNReal.ofReal (Real.exp (Cq q * L)) := mul_le_mul' hc₀q (hCq q hq N L hL)
      _ = ENNReal.ofReal (Real.exp ((q * Real.log m + Cq q) * L)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          ring
  · intro Kr hole outer hKr hhole houter N L ε ω hL hcoef
    have hcoef' : 2 * (C * recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N *
        Real.exp (-(c * Real.log 2) * L)) ≤ ε := by
      have he := Real.exp_pos (-(c * Real.log 2) * L)
      have h1 : C * recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N ≤
          C * KR := mul_le_mul_of_nonneg_left (hRR N) hC.le
      have h2 := mul_le_mul_of_nonneg_right h1 he.le
      nlinarith
    refine (hY Kr hole outer hKr hhole houter N L ε ω hL hcoef').trans ?_
    have hB : combinedEnvelope (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N ≤
        i07cNormalizer p N * (KR * Kc') := by
      unfold combinedEnvelope
      calc recordRatio (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit)) Cs N * Cs N
          ≤ KR * (Kc' * i07cNormalizer p N) :=
            mul_le_mul (hRR N) (hCle N)
              (le_trans (by have := han N; positivity) (hCge N)) hKR0
        _ = i07cNormalizer p N * (KR * Kc') := by ring
    calc ENNReal.ofReal (combinedEnvelope (s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit))
            Cs N) * Y N L ω ≤ ENNReal.ofReal (i07cNormalizer p N * (KR * Kc')) * Y N L ω :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl
      _ = ENNReal.ofReal (i07cNormalizer p N) * (c₀ * Y N L ω) := by
          rw [ENNReal.ofReal_mul (han N).le, mul_assoc]

end S11

end PositiveQMetric

#print axioms PositiveQMetric.s08od_regionCoreExcess_actual
#print axioms PositiveQMetric.S11.s08od_regionCore_srcPinned
