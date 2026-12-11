import PositiveQMetric.S19.S19SV132Path
import PositiveQMetric.S21.T131MQChain

/-!
# S19-SV132, base template: exact covariance and (13.1)'s moments for the canonical limit

The patch templates of the shell mesh are the cubical annuli `s19svAnn C r = cbox C (2r) \ obox C r`
(hole `cbox C r`, outer set `obox C (2r)`). This file proves:

* `s19sv_core_ae_eq`: for a strong rule `E`, almost surely the intrinsic core excess of the patch
  template at centre `c` and scale `r`, in the unit `s_r(c)`, equals the core of the **base template**
  `s19svAnn 0 1` (unit `1`) for the recentred field `g(c + r·) − g_r(c)` (exact covariance; the
  pattern of `t21r4_core_ae_eq`);
* `s19sv_baseCoreMoments`: for a canonical rule, the base core has every positive moment, from the
  transfer bundle `XferS11InputsA p` and the named prelimit input `S19SV132PrelimitMoments p`
  ((13.1)'s moment clause for the normalized LFPP metric on the cubically buffered base template).
  This is T13-ACM's `t13acm_unitCoreMoments_unifQ` with the base template in place of the unit
  annulus `annulusBox 0 1 64`; the deterministic limit passage is
  `t131m_localCoreExcess_le_liminfQ` (set-generic).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

attribute [local instance] epigraphBorel

/-! ## The base template -/

theorem s19sv_ann_isCompact {d : ℕ} (C : Space d) (r : ℝ) : IsCompact (s19svAnn C r) :=
  (HigherDimLQGMetric.DGZ.isCompact_cbox C (2 * r)).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

/-- The core of the base patch template `cbox 0 2 \ obox 0 1` (hole `cbox 0 1`, outer set
`obox 0 2`, unit `1`) for the rule `E` at the field `h`. -/
def s19svBaseCore (p : Parameters) (E : Rule p) (θ : ℝ) (h : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess (localRho (E h).toExtMetric (s19svAnn (0 : Space p.d) 1))
    (s19svAnn (0 : Space p.d) 1) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)
    (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1)) θ 1

/-- The base core read from an A.4 epigraph code. -/
def s19svCoreOfCode {d : ℕ} (θ : ℝ) (w : Appendix.EpigraphFun (Space d × Space d)) : ℝ≥0∞ :=
  localCoreExcess
    (fun x y => Appendix.constrainedSpeedInf (fun u v => w (u, v)) (s19svAnn (0 : Space d) 1) x y)
    (s19svAnn (0 : Space d) 1) (HigherDimLFPP.DGZ.cbox (0 : Space d) 1)
    (HigherDimLFPP.DGZ.obox (0 : Space d) (2 * 1)) θ 1

theorem s19sv_baseCore_eq_code (p : Parameters) (E : Rule p) (θ : ℝ) (h : Distribution p.d) :
    s19svBaseCore p E θ h = s19svCoreOfCode θ (epi (E h)) := by
  unfold s19svBaseCore s19svCoreOfCode
  congr 1
  funext x y
  rw [t21r2_localRho_eq_csi]
  rfl

/-- **The base core is a.e.-measurable** for every Borel rule. -/
theorem s19sv_baseCore_aemeasurable (p : Parameters) (E : Rule p) (hE : BorelRule E) (θ : ℝ) :
    AEMeasurable (s19svBaseCore p E θ) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h1 : AEMeasurable (s19svCoreOfCode (d := p.d) θ)
      ((normLGFLaw p.d).map (fun h => epi (E h))) :=
    (nullMeasurable_localCoreExcess
      (fun (w : Appendix.EpigraphFun (Space p.d × Space p.d)) (x y : Space p.d) =>
        Appendix.constrainedSpeedInf (fun u v => w (u, v)) (s19svAnn (0 : Space p.d) 1) x y)
      (t131m_code_csi_lsc_gen (s19sv_ann_isCompact 0 1)) (s19sv_ann_isCompact 0 1)
      (HigherDimLFPP.DGZ.isClosed_cbox _ _) (HigherDimLFPP.DGZ.isOpen_obox _ _) θ 1
      _).aemeasurable
  have h2 := h1.comp_measurable hE
  have heq : s19svBaseCore p E θ = s19svCoreOfCode θ ∘ fun h => epi (E h) :=
    funext fun h => s19sv_baseCore_eq_code p E θ h
  rw [heq]
  exact h2

/-! ## Exact covariance: every patch template is the base template of the recentred field -/

/-- **Exact covariance of the patch core.** For a strong rule, almost surely the core of the patch
template at centre `c` and scale `r`, normalized by `s_r(c)`, equals the base core of the recentred
field `g(c + r·) − g_r(c)`. -/
theorem s19sv_core_ae_eq (p : Parameters) (E : Rule p) (hS : Strong p E) (r : Scale)
    (c : Space p.d) (θ : ℝ) :
    ∀ᵐ h ∂normLGFLaw p.d,
      localCoreExcess (localRho (E h).toExtMetric (s19svAnn c r.1)) (s19svAnn c r.1)
          (HigherDimLFPP.DGZ.cbox c r.1) (HigherDimLFPP.DGZ.obox c (2 * r.1)) θ
          (s21Unit p r.1 c h) =
        s19svBaseCore p E θ (t21r4Recentre r c h) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hsim := S13.ae_strong_similarity p E hS.2.1 (Q p) (normLGFLaw p.d) id hnorm r c
    (hS.2.2 (normLGFLaw p.d) id hplus r c)
  filter_upwards [hsim] with h hh
  set φ := t21r4Dil r c with hφ
  set σ : ℝ := r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r.1 c) with hσdef
  have hσ : 0 < σ := mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hunit : s21Unit p r.1 c h = 1 * σ := by
    rw [one_mul, hσdef]; unfold s21Unit; rw [abs_of_pos r.2]
  have hφ0 : φ 0 = c := t21r4Dil_zero r c
  have hK : s19svAnn c r.1 = φ '' s19svAnn (0 : Space p.d) 1 := by
    unfold s19svAnn
    rw [image_sdiff φ.injective, t21r4_dil_image_cbox, t21r4_dil_image_obox, hφ0,
      show r.1 * (2 * 1) = 2 * r.1 by ring, mul_one]
  have hhole : HigherDimLFPP.DGZ.cbox c r.1 = φ '' HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1 := by
    rw [t21r4_dil_image_cbox, hφ0, mul_one]
  have houter : HigherDimLFPP.DGZ.obox c (2 * r.1) =
      φ '' HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1) := by
    rw [t21r4_dil_image_obox, hφ0, show r.1 * (2 * 1) = 2 * r.1 by ring]
  have he : ∀ x y, E h (φ.toEquiv x, φ.toEquiv y) =
      ENNReal.ofReal σ * E (t21r4Recentre r c h) (x, y) := fun x y => hh x y
  have hrho : (fun a b => localRho (E h).toExtMetric (φ '' s19svAnn (0 : Space p.d) 1) (φ a) (φ b)) =
      fun a b => ENNReal.ofReal σ *
        localRho (E (t21r4Recentre r c h)).toExtMetric (s19svAnn (0 : Space p.d) 1) a b := by
    funext a b
    exact S14.internal_image_of_dist_eq (E (t21r4Recentre r c h)) (E h) φ.toEquiv hσ0
      ENNReal.ofReal_ne_top he _ a b
  rw [hK, hhole, houter, t21r4_localCoreExcess_equiv, hrho,
    localCoreExcess_const_mul _ hσ0 ENNReal.ofReal_ne_top, hunit,
    localCoreExcess_unit_mul _ _ _ _ _ one_pos hσ, ← mul_assoc,
    ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one, one_mul]
  rfl

/-! ## The named prelimit input and §12's limit passage on the base template -/

/-- The cubically buffered prelimit core of the base template for the normalized LFPP metric. -/
def s19svPrelimitCore (p : Parameters) (θ : ℝ) (j : ℕ) (s : Scale) (h : Distribution p.d) :
    ℝ≥0∞ :=
  t131mBufCoreQ (contExtMetric (prelimitMetric p s h)) (s19svAnn (0 : Space p.d) 1)
    (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1)) θ j

/-- **(13.1)'s moment clause for the normalized LFPP metric on the base patch template**
(Proposition 8.2 for the band `1 ≤ |x|_∞ ≤ 2`, normalized by `a_s`, with cubical buffers): for every
`θ > 0` and order `m` one finite `M` bounds the `m`-th moment of the buffered prelimit core for all
large buffer levels and all small cutoffs. The analogue of field 2's `T13ACMPrelimitAnnulusMomentsQ`
for the ratio-2 template. -/
def S19SV132PrelimitMoments (p : Parameters) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ᶠ j in atTop, ∀ᶠ s in smallScales,
      ∫⁻ h, s19svPrelimitCore p θ j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

theorem s19sv_prelimitCore_eq_code (p : Parameters) (θ : ℝ) (j : ℕ) (s : Scale)
    (h : Distribution p.d) :
    s19svPrelimitCore p θ j s h = t131mBufCoreOfCodeQ (s19svAnn (0 : Space p.d) 1)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1))
      θ j (epiVal p s h) := by
  unfold s19svPrelimitCore t131mBufCoreQ t131mBufCoreOfCodeQ
  congr 1
  funext x y
  rw [t21r2_localRho_eq_csi]
  rfl

theorem s19sv_prelimitCore_aemeasurable (p : Parameters) (θ : ℝ) (j : ℕ) (s : Scale) :
    AEMeasurable (s19svPrelimitCore p θ j s) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h1 : AEMeasurable (t131mBufCoreOfCodeQ (s19svAnn (0 : Space p.d) 1)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1))
      θ j) ((normLGFLaw p.d).map (epiVal p s)) :=
    (t131m_bufCoreOfCodeQ_nullMeasurable (s19sv_ann_isCompact 0 1)
      (HigherDimLFPP.DGZ.isClosed_cbox _ _) (HigherDimLFPP.DGZ.isOpen_obox _ _) θ j _).aemeasurable
  have h2 := h1.comp_measurable (measurable_epiVal p s)
  have heq : s19svPrelimitCore p θ j s = t131mBufCoreOfCodeQ (s19svAnn (0 : Space p.d) 1)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1))
      θ j ∘ epiVal p s :=
    funext fun h => s19sv_prelimitCore_eq_code p θ j s h
  rw [heq]
  exact h2

/-- **§12's limit passage on a realization, base template.** -/
theorem s19sv_coreOfCode_le_liminf (p : Parameters) (θ : ℝ) (ρ : S11Realization p.d)
    (εs : ℕ → Scale) (hs : ℕ → Distribution p.d)
    (hρ : ∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) :
    s19svCoreOfCode θ ρ.E ≤
      liminf (fun j => liminf (fun n => s19svPrelimitCore p θ j (εs n) (hs n)) atTop) atTop := by
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  have hcode : (fun x y => Appendix.constrainedSpeedInf (fun u v => ρ.E (u, v))
      (s19svAnn (0 : Space p.d) 1) x y) =
        localRho (ρ.metric hd).toExtMetric (s19svAnn (0 : Space p.d) 1) := by
    funext x y
    rw [t21r2_localRho_eq_csi]
    congr 1
    funext u v
    exact ((ρ.prop_12_3 hd).2.2.2.1 (u, v)).symm
  have hmain := t131m_localCoreExcess_le_liminfQ (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => continuous_contExtMetric_val _) (ρ.pathRecovery hd)
    (s19sv_ann_isCompact (0 : Space p.d) 1) (hole := HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)
    (outer := HigherDimLFPP.DGZ.obox (0 : Space p.d) (2 * 1)) θ
  unfold s19svCoreOfCode
  rw [hcode]
  refine hmain.trans (le_of_eq ?_)
  congr 1
  funext j
  congr 1
  funext n
  unfold s19svPrelimitCore S11Realization.Dext
  rw [hρ n]

/-- **(13.1)'s moments on the base template for a canonical rule** (T13-ACM's
`t13acm_unitCoreMoments_unifQ`, base template): every positive moment of the base core is finite. -/
theorem s19sv_baseCoreMoments (p : Parameters) (H : XferS11InputsA p)
    (hpre : S19SV132PrelimitMoments p) (E : Rule p) (hE : Canonical p E) {θ : ℝ} (hθ : 0 < θ)
    {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∫⁻ h, s19svBaseCore p E θ h ^ q ∂normLGFLaw p.d ≤ M := by
  set m : ℕ := ⌈q⌉₊ with hmdef
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm0 : (0 : ℝ) < m := hq.trans_le hqm
  obtain ⟨M, hMtop, hall⟩ := hpre θ hθ m
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hall
  -- the prelimit masses, shifted past the buffer threshold
  set Y : ℕ → Scale → Distribution p.d → ℝ≥0∞ := fun j s => s19svPrelimitCore p θ (j + j₀) s
    with hYdef
  have hYm : ∀ j s, AEMeasurable (Y j s) (normLGFLaw p.d) := fun j s =>
    s19sv_prelimitCore_aemeasurable p θ (j + j₀) s
  have hYmom : ∀ j, ∀ᶠ s in smallScales, ∫⁻ h, Y j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M := fun j =>
    hj₀ (j + j₀) (Nat.le_add_left _ _)
  have hYdet : ∀ (ρ : S11Realization p.d) (εs : ℕ → Scale) (hs : ℕ → Distribution p.d),
      (∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) →
      s19svCoreOfCode θ ρ.E ≤ liminf (fun j => liminf (fun n => Y j (εs n) (hs n)) atTop) atTop :=
    fun ρ εs hs hρ => (s19sv_coreOfCode_le_liminf p θ ρ εs hs hρ).trans_eq
      (liminf_nat_add (fun j => liminf (fun n => s19svPrelimitCore p θ j (εs n) (hs n)) atTop)
        j₀).symm
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, ?_⟩
  obtain ⟨hDB, εc, C, hC, hDC⟩ := hE
  obtain ⟨I2⟩ := H.I2 εc hC.1
  obtain ⟨I8⟩ := H.I8 εc hC.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hSgood⟩ := S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  -- in the enhanced coupling, the limit metric is `E` of the limiting field
  have hSD : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (E (S.hlim ω)) := by
    let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
      {x | x.2 = epi (E x.1)}
    have hG : MeasurableSet G :=
      measurableSet_eq_fun measurable_snd ((by exact hDB : Measurable fun h => epi (E h)).comp
        measurable_fst)
    have hCG : ∀ᵐ ω ∂C.P, (C.field ω, epi (C.metric ω)) ∈ G := by
      filter_upwards [hDC] with ω hω
      change epi (C.metric ω) = epi (E (C.field ω))
      rw [hω]
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk (by exact S.measurable_epiLim)
    have hm : Measurable fun ω => (C.field ω, epi (C.metric ω)) :=
      hC.2.2.2.1.prodMk (by exact hC.2.2.2.2.2.1)
    have h2 : ∀ᵐ x ∂C.P.map (fun ω => (C.field ω, epi (C.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hC] at h2
    exact (ae_map_iff hmS.aemeasurable hG).mp h2
  have hεs : Tendsto (fun n => εc (S.φ n)) atTop smallScales :=
    hC.1.comp S.mono.tendsto_atTop
  -- the retained double liminf on the coupling (measurable modifications of the masses)
  let Ym : ℕ → ℕ → Distribution p.d → ℝ≥0∞ := fun j n => (hYm j (εc (S.φ n))).mk
  have hYmm : ∀ j n, Measurable (Ym j n) := fun j n => (hYm j _).measurable_mk
  let X : ℕ → ℕ → S.Ω → ℝ≥0∞ := fun j n ω => Ym j n (S.hk n ω)
  have hX : ∀ j n, Measurable (X j n) := fun j n => (hYmm j n).comp (S.measurable_hk n)
  have hXeq : ∀ᵐ ω ∂S.P, ∀ j n, Y j (εc (S.φ n)) (S.hk n ω) = X j n ω := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => ?_
    have h1 : Y j (εc (S.φ n)) =ᵐ[S.P.map (S.hk n)] Ym j n := by
      rw [S.hk_law n]
      exact (hYm j _).ae_eq_mk
    exact ae_of_ae_map (S.measurable_hk n).aemeasurable h1
  have hdom : ∀ᵐ ω ∂S.P, s19svBaseCore p E θ (S.hlim ω) ≤
      liminf (fun j => liminf (fun n => X j n ω) atTop) atTop := by
    filter_upwards [hSgood, hSD, hXeq] with ω hω hωD hωX
    rw [s19sv_baseCore_eq_code, ← hωD]
    have h := hYdet (S.realizationAt k₀ ω hω) (fun n => εc (S.φ n)) (fun n => S.hk n ω)
      (fun n => rfl)
    simp only [hωX] at h
    exact h
  have hXmom : ∀ j, ∀ᶠ n in atTop, ∫⁻ ω, X j n ω ^ (m : ℝ) ∂S.P ≤ M := by
    intro j
    filter_upwards [hεs.eventually (hYmom j)] with n hn
    have hmap : ∫⁻ ω, X j n ω ^ (m : ℝ) ∂S.P =
        ∫⁻ h, Ym j n h ^ (m : ℝ) ∂(S.P.map (S.hk n)) :=
      (lintegral_map ((hYmm j n).pow_const _) (S.measurable_hk n)).symm
    rw [hmap, S.hk_law n]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hn
    filter_upwards [(hYm j (εc (S.φ n))).ae_eq_mk] with h hh
    rw [hh]
  have hlim : ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P ≤ M :=
    t131m_lintegral_liminf2_rpow_le S.P X hX hm0 hXmom
  -- the core's `m`-th moment under the pinned law
  have hcore : ∫⁻ h, s19svBaseCore p E θ h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M := by
    have hlaw : normLGFLaw p.d = S.P.map S.hlim := S.hlim_law.symm
    calc ∫⁻ h, s19svBaseCore p E θ h ^ (m : ℝ) ∂normLGFLaw p.d
        = ∫⁻ h, s19svBaseCore p E θ h ^ (m : ℝ) ∂(S.P.map S.hlim) := by rw [← hlaw]
      _ ≤ ∫⁻ ω, s19svBaseCore p E θ (S.hlim ω) ^ (m : ℝ) ∂S.P :=
          lintegral_map_le _ S.measurable_hlim.aemeasurable
      _ ≤ ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hdom] with ω hω
          exact ENNReal.rpow_le_rpow hω hm0.le
      _ ≤ M := hlim
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  calc ∫⁻ h, s19svBaseCore p E θ h ^ q ∂normLGFLaw p.d
      ≤ ∫⁻ h, (1 + s19svBaseCore p E θ h ^ (m : ℝ)) ∂normLGFLaw p.d :=
        lintegral_mono fun h => t131m_rpow_le_one_add hq hqm
    _ = 1 + ∫⁻ h, s19svBaseCore p E θ h ^ (m : ℝ) ∂normLGFLaw p.d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ 1 + M := by gcongr

end PositiveQMetric
