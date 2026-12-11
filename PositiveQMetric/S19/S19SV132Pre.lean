import PositiveQMetric.S19.S19SV132Base
import PositiveQMetric.S08.ClipOffFaceDilCore

/-!
# S19-SV132, prelimit part: (13.1)'s moments for the normalized LFPP metric on the base patch template

`S19SV132PrelimitMoments p` (`S19/S19SV132Base.lean`) asks, for every `θ > 0` and order `m`, one finite bound on the
`m`-th moments of the cubically buffered prelimit cores of the base template `cbox 0 2 \ obox 0 1` (hole `cbox 0 1`,
outer set `obox 0 2`) for all large buffer levels and all small REAL cutoffs, under the pinned law. This file proves it
from `0 < Q p` alone, by P1's bridge (`S21/T131MBridge.lean`, `S21/T131MBridgeQ.lean`) re-run on the base template:

* **real cutoff → dyadic cutoff, exact scaling in law** (`s19sv_prelimit_of_dyadicEst`, the proof of
  `t131m_prelimitCoreMomentsQ_of_dyadicMomentsEst` with the base template; the pathwise step is the set-generic
  `t131mbq_core_le_dil`): a cutoff `s = λ 2^{-N}`, `λ ∈ [1/2, 1]`, is the dyadic cutoff of the dilated metric;
* **fine → pinned, random depth** (`s19sv_dyadic_of_src`, the proof of `t131m_dyadicMomentsQ_of_srcPC`; the pathwise
  step is the set-generic `t131mbq_dil_src_le`);
* **§8's Proposition 8.2 on two band templates** (`s19sv_srcInput_holds`, from `S11.s08od_regionCore_srcPinned`): the
  dilated template `λ⁻¹ · (buffered base template)` contains the band `s08BandK 11/5 5/2 1/10` for `λ ∈ [1/2, 3/4]` and
  `s08BandK 3/2 9/5 1/10` for `λ ∈ [3/4, 1]` (with hole inside and outer set outside), once the buffer is `≤ 1/10`.
  A single band cannot serve all of `λ ∈ [1/2, 1]` for a template of aspect ratio 2 (the 64-ratio template of field 2
  needs only one).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

attribute [local instance] epigraphBorel

section S19SV132Pre

variable (p : Parameters)

/-! ## The dilated dyadic core of the base template -/

/-- **The dyadic core of the dilated metric on the cubically buffered base template**
(`t131mDilCoreQ` with the base template in place of the clipped unit annulus). -/
def s19svDilCore (θ : ℝ) (j N : ℕ) (lam : ℝ) (g : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess
    (Appendix.constrainedSpeedInf
      (fun u v => normalizedLFPP p (dyadicScale (N : ℝ≥0)) g (lam⁻¹ • u, lam⁻¹ • v))
      (cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1)))
    (cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1))
    (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1))ᶜ)ᶜ θ 1

/-- The real-cutoff base core is at most the scaling factor times the dilated dyadic core. -/
theorem s19sv_prelimitCore_le_dilCore (θ : ℝ) (j : ℕ) {s : Scale} {N : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hs : s.1 = lam * (2 : ℝ) ^ (-(N : ℝ))) (h : Distribution p.d) :
    s19svPrelimitCore p θ j s h ≤ ENNReal.ofReal (t131mbFactor p s N lam h) *
      s19svDilCore p θ j N lam (s19NormalizedDilation p lam h) :=
  t131mbq_core_le_dil p _ _ _ θ hlam hs h

theorem s19sv_cubThick_ann_isCompact (j : ℕ) :
    IsCompact (cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1)) :=
  t131mbq_isCompact_cubThick (t131mBuf_pos j).le (s19sv_ann_isCompact 0 1)

/-- **The dilated dyadic base core is a.e.-measurable** under the pinned law. -/
theorem s19sv_dilCore_aemeasurable (θ : ℝ) (j N : ℕ) (lam : ℝ) :
    AEMeasurable (s19svDilCore p θ j N lam) (normLGFLaw p.d) := by
  have := s19_normLGFLaw_prob p
  have h1 := nullMeasurable_localCoreExcess
    (fun (w : Appendix.EpigraphFun (Space p.d × Space p.d)) (x y : Space p.d) =>
      Appendix.constrainedSpeedInf (fun u v => w (u, v))
        (cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1)) x y)
    (t131m_code_csi_lsc_gen (s19sv_cubThick_ann_isCompact p j))
    (s19sv_cubThick_ann_isCompact p j)
    (t131mbq_isClosed_cubThick (t131mBuf_pos j).le
      (HigherDimLFPP.DGZ.isClosed_cbox (0 : Space p.d) 1))
    ((t131mbq_isClosed_cubThick (t131mBuf_pos j).le
      (HigherDimLFPP.DGZ.isOpen_obox (0 : Space p.d) (2 * 1)).isClosed_compl).isOpen_compl) θ 1
    ((normLGFLaw p.d).map (t131mbEpiDil p N lam))
  exact h1.aemeasurable.comp_measurable (t131mb_measurable_epiDil p N lam)

/-! ## Real cutoffs from the dyadic dilated moments -/

/-- **Dyadic cutoffs, dilated base templates.** For each `θ > 0` and order `m` one finite `M` bounds the
`m`-th moment of the dilated dyadic base core, eventually in the buffer level and in `N`, uniformly over
`λ ∈ [1/2, 1]`. -/
def S19SV132DyadicMoments : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ∀ lam : ℝ, lam ∈ Icc (1 / 2 : ℝ) 1 →
        ∫⁻ h, s19svDilCore p ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

/-- **Real cutoffs on the base template, from Theorem 11.1 and the dilated dyadic moments**
(the proof of `t131m_prelimitCoreMomentsQ_of_dyadicMomentsEst`). -/
theorem s19sv_prelimit_of_dyadicEst (est : UniformEstimates p) (hdy : S19SV132DyadicMoments p) :
    S19SV132PrelimitMoments p := by
  intro ε hε m
  have hprob := s19_normLGFLaw_prob p
  have hd2 := s19_two_le_dim p
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨1, ENNReal.one_lt_top, Eventually.of_forall fun j =>
      Eventually.of_forall fun s => ?_⟩
    subst hm0
    simp only [Nat.cast_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one, le_refl]
  obtain ⟨Mq, hMq, hY⟩ := hdy ε hε (2 * m)
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hqc : ((2 * m : ℕ) : ℝ) = q := by rw [hqdef]; push_cast; ring
  obtain ⟨c₁, C₁, hc₁, hC₁, hratio⟩ := est.1 1 one_pos
  set Kr : ℝ := C₁ * (2 : ℝ) ^ |χ p + 1| with hKr
  have hKr0 : 0 < Kr := by positivity
  set t : ℝ := q * p.ξ.1 with htdef
  set Ce : ℝ := Real.exp (t ^ 2 / 2 * (Real.log 2 +
    (2 * sphEnergy p.d + 2 * Real.log (0 + 2)))) with hCe
  set M : ℝ≥0∞ := ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + Mq with hMdef
  refine ⟨M, ?_, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      hMq⟩
  filter_upwards [hY] with j hj
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hj
  have hsmall : ∀ᶠ s : Scale in smallScales, s.1 < (2 : ℝ) ^ (-(N₀ : ℝ)) := by
    have : Iio ((2 : ℝ) ^ (-(N₀ : ℝ))) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    exact Filter.preimage_mem_comap this
  filter_upwards [hsmall] with s hs
  have hs1 : s.1 ≤ 1 := by
    refine hs.le.trans ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  obtain ⟨N, T, lam, hNT, hTN, hsT, hlamI, hsl, hN₀N⟩ := t131mb_param s hs1
  have hNN : N₀ ≤ N := hN₀N N₀ hs
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlamI.1
  set μ := normLGFLaw p.d with hμ
  set Tm := s19NormalizedDilation p lam with hTm
  have hTmm : Measurable Tm := s19_measurable_normalizedDilation p lam
  have hmap : μ.map Tm = μ := s19_map_normalizedDilation p hlam0
  -- the normalizer ratio
  have hrN : a p (dyadicScale (N : ℝ≥0)) / a p s ≤ Kr := by
    have hle : (N : ℝ≥0) ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact hNT
    have h2 := (hratio (N : ℝ≥0) T hle).2
    rw [← hsT] at h2
    refine h2.trans ?_
    rw [hKr]
    gcongr
    · norm_num
    · rw [NNReal.coe_natCast]
      have h01 : 0 ≤ (T : ℝ) - N := by linarith
      have h11 : (T : ℝ) - N ≤ 1 := by linarith
      calc (χ p + 1) * ((T : ℝ) - N) ≤ |χ p + 1| * ((T : ℝ) - N) := by
            gcongr; exact le_abs_self _
        _ ≤ |χ p + 1| * 1 := by gcongr
        _ = |χ p + 1| := mul_one _
  have hrN0 : 0 ≤ a p (dyadicScale (N : ℝ≥0)) / a p s :=
    div_nonneg (a_pos p _).le (a_pos p s).le
  -- the factor's `q`-th power
  have hfac : ∀ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ≤
      ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) := by
    intro h
    rw [ENNReal.ofReal_rpow_of_nonneg (t131mb_factor_pos p hlam0 h).le hq.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold t131mbFactor
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have he : Real.exp (p.ξ.1 * sphereAvg h lam 0 * q) = Real.exp (t * sphereAvg h lam 0) := by
      rw [htdef]; ring_nf
    rw [he]
    gcongr
    calc a p (dyadicScale (N : ℝ≥0)) / a p s * lam ≤ a p (dyadicScale (N : ℝ≥0)) / a p s * 1 := by
          gcongr; exact hlamI.2
      _ ≤ Kr := by rw [mul_one]; exact hrN
  have hexpm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul t))
  have hexp : ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ ≤ ENNReal.ofReal Ce := by
    have h1 := GMCTilings.IsNormalizedLGF.lintegral_exp_sphereAvg_le hd2
      (s19_isNormalizedLGF_id p) t (R := 0) (z := 0) (by simp) hlam0 hlamI.2
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hlog : Real.log (1 / lam) ≤ Real.log 2 := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hlam0]
      linarith [hlamI.1]
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    gcongr
  have hfacm : Measurable fun h : Distribution p.d =>
      ENNReal.ofReal (t131mbFactor p s N lam h) ^ q := by
    unfold t131mbFactor
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((HigherDimLQGMetric.measurable_sphereAvg_left lam 0).const_mul _)))).pow_const q
  have hYT : ∫⁻ h, s19svDilCore p ε j N lam (Tm h) ^ q ∂μ ≤ Mq := by
    have hf : AEMeasurable (fun g => s19svDilCore p ε j N lam g ^ q) (μ.map Tm) := by
      rw [hmap]; exact (s19sv_dilCore_aemeasurable p ε j N lam).pow_const q
    rw [← lintegral_map' hf hTmm.aemeasurable, hmap, ← hqc]
    exact hN₀ N hNN lam hlamI
  calc ∫⁻ h, s19svPrelimitCore p ε j s h ^ (m : ℝ) ∂μ
      ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h) *
          s19svDilCore p ε j N lam (Tm h)) ^ (m : ℝ) ∂μ := by
        refine lintegral_mono fun h => ?_
        exact ENNReal.rpow_le_rpow (s19sv_prelimitCore_le_dilCore p ε j hlam0 hsl h)
          (Nat.cast_nonneg m)
    _ ≤ ∫⁻ h, (ENNReal.ofReal (t131mbFactor p s N lam h) ^ q +
          s19svDilCore p ε j N lam (Tm h) ^ q) ∂μ :=
        lintegral_mono fun h => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ∂μ +
          ∫⁻ h, s19svDilCore p ε j N lam (Tm h) ^ q ∂μ := lintegral_add_left hfacm _
    _ ≤ ENNReal.ofReal (Kr ^ q) * ENNReal.ofReal Ce + Mq := by
        refine add_le_add ?_ hYT
        calc ∫⁻ h, ENNReal.ofReal (t131mbFactor p s N lam h) ^ q ∂μ
            ≤ ∫⁻ h, ENNReal.ofReal (Kr ^ q) *
                ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ := lintegral_mono hfac
          _ = ENNReal.ofReal (Kr ^ q) *
                ∫⁻ h, ENNReal.ofReal (Real.exp (t * sphereAvg h lam 0)) ∂μ :=
              lintegral_const_mul _ hexpm
          _ ≤ _ := by gcongr

/-! ## The fine field against the pinned field (pathwise) -/

/-- **The fine-model dilated buffered base core**: the intrinsic core excess, for the fine-field prelimit
metric `D_N(ω)`, of the cubically buffered base template, hole and outer set, all scaled by `λ⁻¹`. -/
def s19svSrcDilCore (θ : ℝ) (j N : ℕ) (lam : ℝ) (ω : SrcΩ) : ℝ≥0∞ :=
  localCoreExcess
    (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
      (lam⁻¹ • cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1)))
    (lam⁻¹ • cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1))
    (lam⁻¹ • cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (lam⁻¹ • (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1))ᶜ)ᶜ) θ 1

theorem s19sv_t131mBuf_le_one (j : ℕ) : t131mBuf j ≤ 1 := by
  unfold t131mBuf
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- Points of the dilated buffered base template have coordinates at most `130`. -/
theorem s19sv_dil_coord (j : ℕ) {lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) {w : Space p.d}
    (hw : w ∈ lam⁻¹ • cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1)) (i : Fin p.d) :
    |w i| ≤ 130 := by
  obtain ⟨y, hy, hyw⟩ := Set.mem_smul_set.mp hw
  subst hyw
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
  have hb0 : 0 ≤ t131mBuf j := (t131mBuf_pos j).le
  have hb1 : t131mBuf j ≤ 1 := s19sv_t131mBuf_le_one j
  have hreg : s19svAnn (0 : Space p.d) 1 ⊆ HigherDimLFPP.DGZ.cbox (0 : Space p.d) (2 * 1) :=
    sdiff_subset
  have hsub : cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1) ⊆
      HigherDimLFPP.DGZ.cbox (0 : Space p.d) (2 * 1 + t131mBuf j) :=
    (t131mbq_cubThick_subset_of_subset _ hreg).trans (t131mbq_cubThick_cbox_subset hb0)
  have hy' : |y i - (0 : Space p.d) i| ≤ 2 * 1 + t131mBuf j := hsub hy i
  rw [PiLp.zero_apply, sub_zero] at hy'
  have hsm : (lam⁻¹ • y) i = lam⁻¹ * y i := rfl
  rw [hsm, abs_mul, abs_inv, abs_of_pos hlam0]
  have hinv : lam⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlam0 two_pos]; linarith [hlam.1]
  calc lam⁻¹ * |y i| ≤ 2 * (2 * 1 + t131mBuf j) := by
        apply mul_le_mul hinv hy' (abs_nonneg _) (by norm_num)
    _ ≤ 130 := by linarith

/-- **Pathwise fine-to-pinned comparison on the base template.** -/
theorem s19sv_dilCore_src_le (θ : ℝ) (j N : ℕ) {lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) {Rρ : ℝ}
    (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0) (ω : SrcΩ) :
    s19svDilCore p θ j N lam (srcField p.d ω) ≤
      ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        s19svSrcDilCore p (θ / Real.exp (2 * p.ξ.1 * t131mbZ p Rρ ω)) j N lam ω :=
  t131mbq_dil_src_le p _ _ _ θ N hlam (fun _ hw i => s19sv_dil_coord p j hlam hw i) hRρ0 hRρ ω

/-! ## Dyadic dilated moments from the source form -/

/-- **The source-form input on the base template** (§8's explicit-depth output shape, pinned units,
dilated templates): constants `L₀ C c` and exponents `C_q`; eventually in the buffer level, a measurable
family `Y_{N,L,λ}` with `q`-th moments `≤ e^{C_q L}` (uniformly in `N` and `λ ∈ [1/2, 1]`) such that,
eventually in `N`, the fine-model dilated base core at every coefficient `ε ≥ C 2^{-cL}` is at most
`a_{2^{-N}} Y_{N,L,λ}`. -/
def S19SV132SrcInput : Prop :=
  ∃ (L₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∃ Cq : ℝ → ℝ,
    ∀ᶠ j in atTop,
      ∃ Y : ℕ → ℕ → ℝ → SrcΩ → ℝ≥0∞, (∀ N L lam, Measurable (Y N L lam)) ∧
        (∀ q : ℝ, 0 < q → ∀ (N L : ℕ) (lam : ℝ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
          ∫⁻ ω, Y N L lam ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
        ∀ᶠ N in atTop, ∀ (L : ℕ) (lam ε : ℝ) (ω : SrcΩ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
          C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
          s19svSrcDilCore p ε j N lam ω ≤ ENNReal.ofReal (i07cNormalizer p N) * Y N L lam ω

/-- **The source form gives the dyadic dilated moments on the base template** (the proof of
`t131m_dyadicMomentsQ_of_srcPC`). -/
theorem s19sv_dyadic_of_src (hsrc : S19SV132SrcInput p) : S19SV132DyadicMoments p := by
  intro ε hε m
  obtain ⟨L₀, C, c, hC, hc, Cq, hY⟩ := hsrc
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hprob := s19_normLGFLaw_prob p
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨1, ENNReal.one_lt_top, Eventually.of_forall fun j =>
      Eventually.of_forall fun N lam _ => ?_⟩
    subst hm0
    simp only [Nat.cast_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one, le_refl]
  set q : ℝ := 2 * (m : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl : 0 < c * Real.log 2 := mul_pos hc hlog2
  set α : ℝ := 2 * p.ξ.1 / (c * Real.log 2) with hαdef
  have hα : 0 ≤ α := by positivity
  set L₁ : ℕ := L₀ + ⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ with hL₁
  set Zr : SrcΩ → ℝ := s10mZR p 130 Rρ with hZr
  have hZrm : Measurable Zr := s10m_measurable_ZR p 130 Rρ
  have hZexp : ∀ t : ℝ, 0 < t → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Zr ω)) ∂srcP < ⊤ :=
    fun t ht => s08_ZR_expMoment (p := p) (by linarith) ht
  -- the random-depth moments, uniform over every admissible variable, `N` and `λ`
  obtain ⟨MY, hMY, hMYb⟩ := t131mb_randomDepth_moments (P := srcP)
    (ι := {Y : ℕ → ℕ → ℝ → SrcΩ → ℝ≥0∞ // (∀ N L lam, Measurable (Y N L lam)) ∧
      ∀ q : ℝ, 0 < q → ∀ (N L : ℕ) (lam : ℝ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
        ∫⁻ ω, Y N L lam ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))} ×
      ℕ × Icc (1 / 2 : ℝ) 1)
    hZrm hZexp (Y := fun i L => i.1.1 i.2.1 L i.2.2)
    (fun i L => i.1.2.1 _ _ _) (L₀ := L₀)
    (fun q' hq' => ⟨Cq q', fun i L hL => i.1.2.2 q' hq' i.2.1 L i.2.2 i.2.2.2 hL⟩)
    hα (L₁ := L₁) (by omega) hq
  -- the exponential factor's moments
  set MZ : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((q * p.ξ.1 + 1) * Zr ω)) ∂srcP + 1 with hMZ
  have hMZtop : MZ < ⊤ := ENNReal.add_lt_top.mpr ⟨hZexp _ (by positivity), ENNReal.one_lt_top⟩
  have hexpZ : ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP ≤ MZ := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp ((q * p.ξ.1 + 1) * Zr ω)) + 1) ∂srcP := by
          refine lintegral_mono fun ω => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
          apply ENNReal.ofReal_le_ofReal
          have h := t131mb_exp_max_le (Z := Zr ω) (u := q * p.ξ.1) (u' := q * p.ξ.1 + 1)
            (by positivity) (by linarith)
          calc Real.exp (p.ξ.1 * t131mbZ p Rρ ω * q) = Real.exp (q * p.ξ.1 * max (Zr ω) 0) := by
                show Real.exp (p.ξ.1 * max (Zr ω) 0 * q) = _
                ring_nf
            _ ≤ _ := h
      _ = MZ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hexpm : Measurable fun ω => ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((t131mb_measurable_Z p Rρ).const_mul _))).pow_const q
  refine ⟨MZ + MY, ENNReal.add_lt_top.mpr ⟨hMZtop, hMY⟩, ?_⟩
  filter_upwards [hY] with j hj
  obtain ⟨Y, hYm, hYmom, hYdom⟩ := hj
  filter_upwards [hYdom] with N hN lam hlam
  -- the pathwise bound on the source model
  have hpath : ∀ ω, s19svDilCore p ε j N lam (srcField p.d ω) ≤
      ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
        Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω := by
    intro ω
    set Zp := t131mbZ p Rρ ω with hZp
    have hZpe : Zp = max (Zr ω) 0 := rfl
    have hZp0 : 0 ≤ Zp := le_max_right _ _
    set L : ℕ := L₁ + ⌈α * max (Zr ω) 0⌉₊ with hL
    have hcoef : C * Real.exp (-(c * Real.log 2) * L) ≤ ε / Real.exp (2 * p.ξ.1 * Zp) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hCe : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
      have hεe : ε = Real.exp (Real.log ε) := (Real.exp_log hε).symm
      rw [hCe, ← Real.exp_add, ← Real.exp_add]
      conv_rhs => rw [hεe]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log (C / ε) / (c * Real.log 2) ≤
          (⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : α * Zp ≤ (⌈α * max (Zr ω) 0⌉₊ : ℝ) := by rw [hZpe]; exact Nat.le_ceil _
      have hLr : (L : ℝ) = (L₀ : ℝ) + ⌈Real.log (C / ε) / (c * Real.log 2)⌉₊ +
          ⌈α * max (Zr ω) 0⌉₊ := by
        rw [hL, hL₁]; push_cast; ring
      have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
      have hLb : Real.log (C / ε) / (c * Real.log 2) + α * Zp ≤ (L : ℝ) := by
        rw [hLr]; linarith
      have hmul := mul_le_mul_of_nonneg_left hLb hcl.le
      have hexp : c * Real.log 2 * (Real.log (C / ε) / (c * Real.log 2) + α * Zp) =
          Real.log C - Real.log ε + 2 * p.ξ.1 * Zp := by
        rw [Real.log_div hC.ne' hε.ne', hαdef]
        field_simp
      rw [hexp] at hmul
      nlinarith
    have h := hN L lam (ε / Real.exp (2 * p.ξ.1 * Zp)) ω hlam (by omega) hcoef
    refine (s19sv_dilCore_src_le p ε j N hlam hRρ0.le hRρv ω).trans ?_
    rw [← hZp]
    calc ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * Zp)) *
          s19svSrcDilCore p (ε / Real.exp (2 * p.ξ.1 * Zp)) j N lam ω
        ≤ ENNReal.ofReal ((a p (dyadicScale (N : ℝ≥0)))⁻¹ * Real.exp (p.ξ.1 * Zp)) *
          (ENNReal.ofReal (i07cNormalizer p N) * Y N L lam ω) := mul_le_mul' le_rfl h
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * Zp)) * Y N L lam ω := by
          rw [t08vx_normalizer_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by
            have := a_pos p (dyadicScale (N : ℝ≥0)); positivity)]
          congr 2
          have := a_pos p (dyadicScale (N : ℝ≥0))
          field_simp
  -- moments
  have hlaw : srcP.map (srcField p.d) = normLGFLaw p.d := srcField_law p
  calc ∫⁻ h, s19svDilCore p ε j N lam h ^ (m : ℝ) ∂normLGFLaw p.d
      = ∫⁻ h, s19svDilCore p ε j N lam h ^ (m : ℝ) ∂(srcP.map (srcField p.d)) := by
        rw [hlaw]
    _ ≤ ∫⁻ ω, s19svDilCore p ε j N lam (srcField p.d ω) ^ (m : ℝ) ∂srcP :=
        lintegral_map_le _ (srcField_measurable p.d).aemeasurable
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) *
          Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω) ^ (m : ℝ) ∂srcP :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpath ω) (Nat.cast_nonneg m)
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q +
          Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω ^ q) ∂srcP :=
        lintegral_mono fun ω => t131mb_mul_rpow_le _ _ (Nat.cast_nonneg m)
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (p.ξ.1 * t131mbZ p Rρ ω)) ^ q ∂srcP +
          ∫⁻ ω, Y N (L₁ + ⌈α * max (Zr ω) 0⌉₊) lam ω ^ q ∂srcP := lintegral_add_left hexpm _
    _ ≤ MZ + MY := add_le_add hexpZ (hMYb (⟨Y, hYm, hYmom⟩, N, ⟨lam, hlam⟩))

/-! ## §8's Proposition 8.2 on two band templates -/

/-- The buffer is at most `1/10` from level `9` on. -/
theorem s19sv_t131mBuf_le (j : ℕ) (hj : 9 ≤ j) : t131mBuf j ≤ 1 / 10 := by
  unfold t131mBuf
  have : (9 : ℝ) ≤ j := by exact_mod_cast hj
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The sets of the dilated buffered base template against one band template** `(r₀, r₁, η)`: the band
lies in the dilated working set, the dilated hole in `cbox 0 r₀`, and `obox 0 r₁` in the dilated outer
set, as soon as the buffer is at most `1/10` and `λ r₀ ≥ 11/10`, `λ (r₀ − η) ≥ 1`, `λ r₁ ≤ 19/10`,
`λ (r₁ + η) ≤ 2`. -/
theorem s19sv_src_sets {j : ℕ} (hj : t131mBuf j ≤ 1 / 10) {lam r₀ r₁ η : ℝ} (hlam0 : 0 < lam)
    (h1 : 1 + 1 / 10 ≤ lam * r₀) (h2 : 1 ≤ lam * (r₀ - η)) (h3 : lam * r₁ ≤ 2 - 1 / 10)
    (h4 : lam * (r₁ + η) ≤ 2) :
    s08BandK (d := p.d) r₀ r₁ η ⊆ lam⁻¹ • cubThick (t131mBuf j) (s19svAnn (0 : Space p.d) 1) ∧
      lam⁻¹ • cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) ⊆
        HigherDimLFPP.DGZ.cbox (0 : Space p.d) r₀ ∧
      HigherDimLFPP.DGZ.obox (0 : Space p.d) r₁ ⊆
        lam⁻¹ • (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1))ᶜ)ᶜ := by
  have hb0 : 0 ≤ t131mBuf j := (t131mBuf_pos j).le
  have hsm : ∀ (c : ℝ) (x : Space p.d) (i : Fin p.d), (c • x) i = c * x i := fun _ _ _ => rfl
  have hback : ∀ x : Space p.d, lam⁻¹ • (lam • x) = x := fun x => by
    rw [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
  refine ⟨fun x hx => ?_, fun w hw => ?_, fun x hx => ?_⟩
  · -- the band lies in the dilated template
    obtain ⟨hxc, hxo⟩ := hx
    refine Set.mem_smul_set.mpr ⟨lam • x, self_subset_cubThick hb0 _ ⟨fun i => ?_, fun hyo => ?_⟩,
      hback x⟩
    · have hxi := hxc i
      simp only [PiLp.zero_apply, sub_zero] at hxi ⊢
      rw [hsm, abs_mul, abs_of_pos hlam0]
      calc lam * |x i| ≤ lam * (r₁ + η) := mul_le_mul_of_nonneg_left hxi hlam0.le
        _ ≤ 2 * 1 := by linarith
    · apply hxo
      intro i
      have hyi := hyo i
      simp only [PiLp.zero_apply, sub_zero] at hyi ⊢
      rw [hsm, abs_mul, abs_of_pos hlam0] at hyi
      by_contra hcon
      have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hlam0.le
      linarith
  · -- the dilated hole lies in `cbox 0 r₀`
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
    intro i
    have hy' := t131mbq_cubThick_cbox_subset hb0 hy i
    simp only [PiLp.zero_apply, sub_zero] at hy' ⊢
    rw [hsm, abs_mul, abs_inv, abs_of_pos hlam0, inv_mul_le_iff₀ hlam0]
    linarith
  · -- `obox 0 r₁` lies in the dilated outer set
    refine Set.mem_smul_set.mpr ⟨lam • x, fun hmem => ?_, hback x⟩
    obtain ⟨y', hy', hdist⟩ := hmem
    apply hy'
    intro i
    have hxi := hx i
    simp only [PiLp.zero_apply, sub_zero] at hxi ⊢
    have hci := t131mq_abs_le_cubicalRadius (lam • x - y') i
    have hsub : (lam • x - y') i = lam * x i - y' i := by rw [PiLp.sub_apply, hsm]
    rw [hsub] at hci
    have hlx : |lam * x i| < 2 - 1 / 10 := by
      rw [abs_mul, abs_of_pos hlam0]
      calc lam * |x i| < lam * r₁ := mul_lt_mul_of_pos_left hxi hlam0
        _ ≤ 2 - 1 / 10 := h3
    have htri : |y' i| ≤ |lam * x i| + |lam * x i - y' i| := by
      have := abs_sub_abs_le_abs_sub (y' i) (lam * x i)
      rw [abs_sub_comm (y' i)] at this
      linarith
    linarith

/-- **The source form on the base template, from `0 < Q p` alone**: Proposition 8.2
(`S11.s08od_regionCore_srcPinned`) on the band templates `(11/5, 5/2, 1/10)` for `λ ∈ [1/2, 3/4]` and
`(3/2, 9/5, 1/10)` for `λ ∈ (3/4, 1]`, with the larger constants. -/
theorem s19sv_srcInput_holds (hQ : 0 < Q p) : S19SV132SrcInput p := by
  obtain ⟨L₁, C₁, c₁, -, hC₁, hc₁, Cq₁, Y₁, hY₁m, hY₁mom, hY₁⟩ :=
    S11.s08od_regionCore_srcPinned (p := p) hQ (r₀ := 11 / 5) (r₁ := 5 / 2) (η := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L₂, C₂, c₂, -, hC₂, hc₂, Cq₂, Y₂, hY₂m, hY₂mom, hY₂⟩ :=
    S11.s08od_regionCore_srcPinned (p := p) hQ (r₀ := 3 / 2) (r₁ := 9 / 5) (η := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max L₁ L₂, max C₁ C₂, min c₁ c₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂,
    fun q => max (Cq₁ q) (Cq₂ q), ?_⟩
  -- moments and coefficients transfer to the combined constants
  have hmom : ∀ (Cq' q : ℝ) (L : ℕ), Cq' ≤ max (Cq₁ q) (Cq₂ q) →
      ENNReal.ofReal (Real.exp (Cq' * L)) ≤
        ENNReal.ofReal (Real.exp (max (Cq₁ q) (Cq₂ q) * L)) := by
    intro Cq' q L h
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)))
  have hcoef : ∀ (C' c' : ℝ) (L : ℕ) (ε : ℝ), C' ≤ max C₁ C₂ → min c₁ c₂ ≤ c' →
      max C₁ C₂ * Real.exp (-(min c₁ c₂ * Real.log 2) * L) ≤ ε →
      C' * Real.exp (-(c' * Real.log 2) * L) ≤ ε := by
    intro C' c' L ε hC' hc' h
    refine le_trans ?_ h
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have he : Real.exp (-(c' * Real.log 2) * L) ≤
        Real.exp (-(min c₁ c₂ * Real.log 2) * L) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hlog2.le) hL
      linarith
    exact mul_le_mul hC' he (Real.exp_pos _).le (le_trans hC₁.le (le_max_left _ _))
  filter_upwards [eventually_ge_atTop 9] with j hj
  have hb := s19sv_t131mBuf_le j hj
  refine ⟨fun N L lam ω => if lam ≤ 3 / 4 then Y₁ N L ω else Y₂ N L ω, fun N L lam => ?_,
    fun q hq N L lam _ hL => ?_, Eventually.of_forall fun N L lam ε ω hlam hL hε => ?_⟩
  · by_cases h : lam ≤ 3 / 4
    · simp only [h, ite_true]; exact hY₁m N L
    · simp only [h, ite_false]; exact hY₂m N L
  · by_cases h : lam ≤ 3 / 4
    · simp only [h, ite_true]
      exact (hY₁mom q hq N L ((le_max_left _ _).trans hL)).trans (hmom _ q L (le_max_left _ _))
    · simp only [h, ite_false]
      exact (hY₂mom q hq N L ((le_max_right _ _).trans hL)).trans (hmom _ q L (le_max_right _ _))
  · have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
    by_cases h : lam ≤ 3 / 4
    · simp only [h, ite_true]
      obtain ⟨s1, s2, s3⟩ := s19sv_src_sets p hb (lam := lam) (r₀ := 11 / 5) (r₁ := 5 / 2)
        (η := 1 / 10) hlam0 (by linarith [hlam.1]) (by linarith [hlam.1]) (by linarith)
        (by linarith)
      exact hY₁ _ _ _ s1 s2 s3 N L ε ω ((le_max_left _ _).trans hL)
        (hcoef C₁ c₁ L ε (le_max_left _ _) (min_le_left _ _) hε)
    · simp only [h, ite_false]
      have h' : 3 / 4 < lam := not_le.mp h
      obtain ⟨s1, s2, s3⟩ := s19sv_src_sets p hb (lam := lam) (r₀ := 3 / 2) (r₁ := 9 / 5)
        (η := 1 / 10) hlam0 (by linarith) (by linarith) (by linarith [hlam.2])
        (by linarith [hlam.2])
      exact hY₂ _ _ _ s1 s2 s3 N L ε ω ((le_max_right _ _).trans hL)
        (hcoef C₂ c₂ L ε (le_max_right _ _) (min_le_right _ _) hε)

/-- **(13.1)'s prelimit moments on the base patch template, from `0 < Q p` alone.** -/
theorem s19sv_prelimitMoments_holds (hQ : 0 < Q p) : S19SV132PrelimitMoments p :=
  s19sv_prelimit_of_dyadicEst p (s09_uniformEstimates_holds p hQ)
    (s19sv_dyadic_of_src p (s19sv_srcInput_holds p hQ))

end S19SV132Pre

end PositiveQMetric
