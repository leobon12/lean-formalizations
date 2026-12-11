import PositiveQMetric.S21.T21R4
import PositiveQMetric.S21.T21R2
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# T13-1M: (13.1)'s clipped unit-scale core moments for the canonical limit metric

Target: `T21R4Input p` (`S21/T21R4.lean`): for every canonical strong rule `E`,
`T21UnitClippedCoreMoments p E` — for each `ε > 0` and `q > 0` one finite `M` such that for every
clip `cappedConstraint z R` (`R > 0`) the intrinsic core excess `t21r4UnitCore p E z R ε` of the
clipped unit annulus `(cbox 0 64 \ obox 0 1) ∩ K_{z,R}` is dominated a.s. by an a.e.-measurable
`Y` with `∫ Y^q ≤ M`.

This file proves the target from the transfer bundle `XferS11InputsA` and **one named input**,
`T131MPrelimitCoreMoments` (end of the file): for each `ε > 0` and moment order `m` one finite
`M` bounds the `m`-th moments, under the pinned field law, of the *buffered prelimit cores*
`t131mPrelimitCore p z R ε j s` (S15's intrinsic core excess of the normalized LFPP metric
`prelimitMetric p s h` on the closed `1/(j+1)`-neighbourhood of the clip), for every clip with
`8R ≥ 63`, every large buffer level `j` and every small cutoff `s`. This is the prelimit (§8)
half of (13.1) only. Final results: `t131m_t21r4Input_of_prelimit` (the target) and
`t131m_chainCoreMoments_canonical_of_prelimit` (IF-15's consumer form).

The route is the paper's own, §12's "retain each random core mass as a separate coordinate;
tightness and Fatou pass its moments" (text 2380–2395), in two steps:

1. (first half of the file) the target from the intermediate input `T131MLimitPassageInput`:
   measurable prelimit masses `Y j s h` with uniform moments that dominate, on every realization of
   §§12.1–12.4 with normalized LFPP prelimit metrics, the clipped limit core by
   `liminf_j liminf_n Y j (εs n) (hs n)`;
2. (section `T131MPhase2`) that input from `T131MPrelimitCoreMoments`, with
   `Y j = t131mPrelimitCore (j + j₀)`. The domination is §12's limit passage, proved here
   deterministically (`t131m_localCoreExcess_le_liminf`): finite-path recovery of the two limiting
   arms inside the open buffer, the prelimit core bound gives a short prelimit connection inside
   the closed buffer, and the varying-set connector limit (`t131m_networkConnection_limit_var`, a
   copy of SV-11.22's `B_networkConnection_limit`) carries it to a limit connection inside the
   clip. Small clips (`8R < 63`) carry no arm (`t131m_no_arm_of_small`).

Everything else in step 1 is proved here:

* `t131m_unitCore_aemeasurable`: the clipped unit core is a.e.-measurable for every Borel rule.
  It is a function of the A.4 epigraph code (`t131m_unitCore_eq_code`, via T21-R2's
  `t21r2_localRho_eq_csi`), the code-level core is null-measurable for every finite law
  (S15's `nullMeasurable_localCoreExcess`, with A.2's jointly lower semicontinuous constrained
  speed infimum), and `epi ∘ E` is Borel;
* `t131m_lintegral_liminf2_rpow_le`: two Fatou passages for the double liminf;
* `t131m_unitClippedCoreMoments`: on the standard-Borel enhanced coupling of SV-11.2 for the
  rule's own cutoff sequence (`xfer_exists_lfppCoupling_sbA`), the retained limit epigraph is
  `epi (E h_lim)` a.s. (projection, `xfer_projection_lawA`); on the good event the realization
  `realizationAt` has prelimit metrics `prelimitMetric p (ε (φ k)) (h_k)`, so the limit core is
  dominated by the double liminf; the prelimit fields have the pinned law, so Fatou bounds the
  `m`-th moment by `M`; the limit field has the pinned law, so the core itself (now known to be
  a.e.-measurable) is the dominating variable. Orders `q ≤ m = ⌈q⌉₊` use `x^q ≤ 1 + x^m`.
  Only `Canonical` is used (not `Strong`);
* `t131m_t21r4Input`, `t131m_chainCoreMoments_canonical`: the target and its IF-15 consumer form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

attribute [local instance] epigraphBorel

/-! ## The clipped unit core is a function of the epigraph code -/

section Measurability

variable {d : ℕ}

/-- The clipped unit annulus is compact. -/
theorem t131m_unitRegion_isCompact (z : Space d) (R : ℝ) :
    IsCompact (t21r4UnitRegion z R) :=
  (e24_isCompact_cappedConstraint z R).inter_left
    ((HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _))

/-- The clipped unit core read from an A.4 epigraph code `w`: S15's intrinsic core excess for
A.2's constrained speed infimum of `w` on the clipped region. -/
def t131mCoreOfCode (z : Space d) (R ε : ℝ) (w : Appendix.EpigraphFun (Space d × Space d)) :
    ℝ≥0∞ :=
  localCoreExcess
    (fun x y => Appendix.constrainedSpeedInf (fun u v => w (u, v)) (t21r4UnitRegion z R) x y)
    (t21r4UnitRegion z R) (HigherDimLFPP.DGZ.cbox (0 : Space d) 1)
    (HigherDimLFPP.DGZ.obox (0 : Space d) 64) ε 1

/-- The constrained speed infimum on the clipped region is jointly lower semicontinuous in
(code, endpoints). -/
theorem t131m_code_csi_lsc (z : Space d) (R : ℝ) :
    LowerSemicontinuous (fun q : Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
      (fun (w : Appendix.EpigraphFun (Space d × Space d)) (x y : Space d) =>
        Appendix.constrainedSpeedInf (fun u v => w (u, v)) (t21r4UnitRegion z R) x y)
        q.1 q.2.1 q.2.2) := by
  have hev : LowerSemicontinuous (fun w :
      Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
        w.1 (w.2.1, w.2.2)) := by
    have hc : Continuous (fun w :
        Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
          (w.1, (w.2.1, w.2.2))) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc
  exact Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (s : Appendix.EpigraphFun (Space d × Space d)) u v => s (u, v)) hev
    (t131m_unitRegion_isCompact z R)

/-- The code-level clipped core is null-measurable for every finite law on the code space. -/
theorem t131m_coreOfCode_nullMeasurable (z : Space d) (R ε : ℝ)
    (μ : Measure (Appendix.EpigraphFun (Space d × Space d))) [IsFiniteMeasure μ] :
    NullMeasurable (t131mCoreOfCode z R ε) μ :=
  nullMeasurable_localCoreExcess
    (fun (w : Appendix.EpigraphFun (Space d × Space d)) (x y : Space d) =>
      Appendix.constrainedSpeedInf (fun u v => w (u, v)) (t21r4UnitRegion z R) x y)
    (t131m_code_csi_lsc z R) (t131m_unitRegion_isCompact z R)
    (HigherDimLFPP.DGZ.isClosed_cbox _ _) (HigherDimLFPP.DGZ.isOpen_obox _ _) ε 1 μ

end Measurability

/-- The unit clipped core of a rule is the code-level core of its epigraph code. -/
theorem t131m_unitCore_eq_code (p : Parameters) (E : Rule p) (z : Space p.d) (R ε : ℝ)
    (h : Distribution p.d) : t21r4UnitCore p E z R ε h = t131mCoreOfCode z R ε (epi (E h)) := by
  unfold t21r4UnitCore t131mCoreOfCode
  congr 1
  funext x y
  rw [t21r2_localRho_eq_csi]
  rfl

/-- **The clipped unit core is a.e.-measurable** for every Borel rule. -/
theorem t131m_unitCore_aemeasurable (p : Parameters) (E : Rule p) (hE : BorelRule E)
    (z : Space p.d) (R ε : ℝ) :
    AEMeasurable (t21r4UnitCore p E z R ε) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h1 : AEMeasurable (t131mCoreOfCode z R ε) ((normLGFLaw p.d).map (fun h => epi (E h))) :=
    (t131m_coreOfCode_nullMeasurable z R ε _).aemeasurable
  have h2 := h1.comp_measurable hE
  have heq : t21r4UnitCore p E z R ε = t131mCoreOfCode z R ε ∘ fun h => epi (E h) :=
    funext fun h => t131m_unitCore_eq_code p E z R ε h
  rw [heq]
  exact h2

/-! ## Fatou for the double liminf -/

/-- `liminf` commutes with a positive power on `ℝ≥0∞`. -/
theorem t131m_liminf_rpow {α : Type*} {f : Filter α} (u : α → ℝ≥0∞) {m : ℝ} (hm : 0 < m) :
    liminf (fun x => u x ^ m) f = (liminf u f) ^ m := by
  change liminf (fun x => ENNReal.orderIsoRpow m hm (u x)) f =
    ENNReal.orderIsoRpow m hm (liminf u f)
  exact (ENNReal.orderIsoRpow m hm).liminf_apply.symm

/-- **Two Fatou passages.** If every `X j n` is measurable and, for each `j`, eventually in `n`
the `m`-th moment of `X j n` is at most `M`, then so is the `m`-th moment of
`liminf_j liminf_n X j n`. -/
theorem t131m_lintegral_liminf2_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ≥0∞) (hX : ∀ j n, Measurable (X j n)) {m : ℝ} (hm : 0 < m)
    {M : ℝ≥0∞} (hM : ∀ j, ∀ᶠ n in atTop, ∫⁻ ω, X j n ω ^ m ∂P ≤ M) :
    ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ m ∂P ≤ M := by
  have hin : ∀ j, ∫⁻ ω, (liminf (fun n => X j n ω) atTop) ^ m ∂P ≤ M := by
    intro j
    calc ∫⁻ ω, (liminf (fun n => X j n ω) atTop) ^ m ∂P
        = ∫⁻ ω, liminf (fun n => X j n ω ^ m) atTop ∂P := by
          congr 1; funext ω; exact (t131m_liminf_rpow _ hm).symm
      _ ≤ liminf (fun n => ∫⁻ ω, X j n ω ^ m ∂P) atTop :=
          lintegral_liminf_le fun n => (hX j n).pow_const m
      _ ≤ M := liminf_le_of_frequently_le' (hM j).frequently
  calc ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ m ∂P
      = ∫⁻ ω, liminf (fun j => (liminf (fun n => X j n ω) atTop) ^ m) atTop ∂P := by
        congr 1; funext ω; exact (t131m_liminf_rpow _ hm).symm
    _ ≤ liminf (fun j => ∫⁻ ω, (liminf (fun n => X j n ω) atTop) ^ m ∂P) atTop :=
        lintegral_liminf_le fun j => (Measurable.liminf fun n => hX j n).pow_const m
    _ ≤ M := liminf_le_of_frequently_le' (Frequently.of_forall hin)

/-- `x^q ≤ 1 + x^m` for `0 < q ≤ m`. -/
theorem t131m_rpow_le_one_add {x : ℝ≥0∞} {q m : ℝ} (hq : 0 < q) (hqm : q ≤ m) :
    x ^ q ≤ 1 + x ^ m := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hq.le).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le hqm).trans le_add_self

/-- Cutoff sequences tending to zero are eventually at most one. -/
theorem t131m_eventually_le_one {εs : ℕ → Scale} (hε : Tendsto εs atTop smallScales) :
    ∀ᶠ n in atTop, (εs n).1 ≤ 1 := by
  have h : Tendsto (fun n => (εs n).1) atTop (𝓝 (0 : ℝ)) := tendsto_comap_iff.mp hε
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn
  exact hn.le

/-! ## The named input: §8's prelimit masses and §12's deterministic limit passage -/

/-- **T13-1M's intermediate input: (13.1) on clipped unit templates, split into §8's prelimit
core masses and §12's deterministic limit passage** (discharged from the prelimit moments alone by
`t131m_limitPassageInput_of_prelimit` below). For every `ε > 0` and order `m` there is one
finite `M` such that for every clip `K_{z,R}` (`R > 0`) there are prelimit masses
`Y j s h` (buffer index `j`, cutoff `s`, field `h`) with

* a.e.-measurability in the field, and `m`-th moments at most `M` under the pinned field law
  for every `j` and all sufficiently small cutoffs `s` (§8, Proposition 8.2 in its clipped
  forms, normalized);
* on every realization `ρ` of §§12.1–12.4 whose prelimit metrics are the normalized LFPP metrics
  `prelimitMetric p (εs n) (hs n)` along cutoffs `εs → 0`, the clipped unit core of the retained
  limit metric `ρ.E` is at most `liminf_j liminf_n Y j (εs n) (hs n)` (§12, Lemma 12.9's
  common-mass passage for clipped templates; a deterministic statement).

The buffer index `j` lets a producer use prelimit cores of buffered clips shrinking to the clip
(`j → ∞`) without any rate relative to the recovery of limiting arms (`n → ∞`). -/
def T131MLimitPassageInput (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ (z : Space p.d) (R : ℝ), 0 < R →
      ∃ Y : ℕ → Scale → Distribution p.d → ℝ≥0∞,
        (∀ j s, AEMeasurable (Y j s) (normLGFLaw p.d)) ∧
        (∀ j, ∀ᶠ s in smallScales, ∫⁻ h, Y j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M) ∧
        ∀ (ρ : S11Realization p.d) (εs : ℕ → Scale) (hs : ℕ → Distribution p.d),
          Tendsto εs atTop smallScales →
          (∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) →
          t131mCoreOfCode z R ε ρ.E ≤
            liminf (fun j => liminf (fun n => Y j (εs n) (hs n)) atTop) atTop

/-! ## The target -/

/-- **T13-1M: (13.1)'s clipped unit core moments for every canonical rule**, from the transfer
bundle and `T131MLimitPassageInput`. Only `Canonical` is used. -/
theorem t131m_unitClippedCoreMoments (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MLimitPassageInput p) (E : Rule p) (hE : Canonical p E) :
    T21UnitClippedCoreMoments p E := by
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
  intro ε hε q hq
  set m : ℕ := ⌈q⌉₊ with hmdef
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm0 : (0 : ℝ) < m := hq.trans_le hqm
  obtain ⟨M, hMtop, hall⟩ := hin ε hε m
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, fun z R hR => ?_⟩
  obtain ⟨Y, hYm, hYmom, hYdet⟩ := hall z R hR
  refine ⟨t21r4UnitCore p E z R ε, t131m_unitCore_aemeasurable p E hDB z R ε,
    ae_of_all _ fun _ => le_rfl, ?_⟩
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
  have hdom : ∀ᵐ ω ∂S.P, t21r4UnitCore p E z R ε (S.hlim ω) ≤
      liminf (fun j => liminf (fun n => X j n ω) atTop) atTop := by
    filter_upwards [hSgood, hSD, hXeq] with ω hω hωD hωX
    rw [t131m_unitCore_eq_code, ← hωD]
    have h := hYdet (S.realizationAt k₀ ω hω) (fun n => εc (S.φ n)) (fun n => S.hk n ω) hεs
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
  have hcore : ∫⁻ h, t21r4UnitCore p E z R ε h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M := by
    have hlaw : normLGFLaw p.d = S.P.map S.hlim := S.hlim_law.symm
    calc ∫⁻ h, t21r4UnitCore p E z R ε h ^ (m : ℝ) ∂normLGFLaw p.d
        = ∫⁻ h, t21r4UnitCore p E z R ε h ^ (m : ℝ) ∂(S.P.map S.hlim) := by rw [← hlaw]
      _ ≤ ∫⁻ ω, t21r4UnitCore p E z R ε (S.hlim ω) ^ (m : ℝ) ∂S.P :=
          lintegral_map_le _ S.measurable_hlim.aemeasurable
      _ ≤ ∫⁻ ω, (liminf (fun j => liminf (fun n => X j n ω) atTop) atTop) ^ (m : ℝ) ∂S.P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hdom] with ω hω
          exact ENNReal.rpow_le_rpow hω hm0.le
      _ ≤ M := hlim
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  calc ∫⁻ h, t21r4UnitCore p E z R ε h ^ q ∂normLGFLaw p.d
      ≤ ∫⁻ h, (1 + t21r4UnitCore p E z R ε h ^ (m : ℝ)) ∂normLGFLaw p.d :=
        lintegral_mono fun h => t131m_rpow_le_one_add hq hqm
    _ = 1 + ∫⁻ h, t21r4UnitCore p E z R ε h ^ (m : ℝ) ∂normLGFLaw p.d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ 1 + M := by gcongr

/-- **The target `T21R4Input p`**, from the transfer bundle and `T131MLimitPassageInput`. -/
theorem t131m_t21r4Input (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MLimitPassageInput p) : T21R4Input p :=
  fun E hC _ => t131m_unitClippedCoreMoments p H hin E hC

/-- **IF-15's consumer form** (`S21ChainCoreMoments` for the canonical rule, via T21-R4's
exact-covariance transport `t21r4_chainCoreMoments_canonical`). -/
theorem t131m_chainCoreMoments_canonical (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MLimitPassageInput p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ {C κc : ℝ}, 0 < C → 0 < κc → ∀ (δ₀ : ℝ) (ℓ : ℕ) {pH : ℝ}, 0 ≤ pH →
        ∃ M' : ℝ≥0∞, M' < ⊤ ∧ ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M' :=
  t21r4_chainCoreMoments_canonical p (t131m_t21r4Input p H hin)


/-! ## Phase 2: §12's limit passage proved; the named input reduced to prelimit moments

The deterministic half of `T131MLimitPassageInput` is proved below for an explicit choice of the
prelimit masses: the buffered prelimit cores `t131mPrelimitCore` (S15's intrinsic core excess of
the normalized LFPP metric on the closed `1/(j+1)`-neighbourhood of the clip, arms from the
`1/(j+1)`-neighbourhood of the hole to the `1/(j+1)`-neighbourhood of the outer complement).
The remaining named input is `T131MPrelimitCoreMoments`: moments of these prelimit cores only. -/

section T131MPhase2

open Metric LQGMetric.MetricGeometry

section Glue

variable {d : ℕ}

/-- **Glue A.** A finite `E`-curve on `[0,1]` inside `U` gives an arm code with a speed bound for
the internal metric of `U`, the same endpoints and image, and code length at most its length. -/
theorem t131m_code_of_curve (E : ExtMetric (Space d)) (hval : Continuous E.val)
    {U : Set (Space d)} {P : ℝ → Space d} (hP : E.IsCurve P 0 1) (hlen : E.len P 0 1 < ∞)
    (hU : MapsTo P (Icc 0 1) U) :
    ∃ c : CurveCode d, c code0 = P 0 ∧ c code1 = P 1 ∧
      (∀ t, ∃ σ ∈ Icc (0 : ℝ) 1, c t = P σ) ∧ (∃ N : ℕ, IsLipCode (localRho E U) N c) ∧
      codeLen (localRho E U) c ≤ E.len P 0 1 := by
  obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve (X := E.Space) (P := E.pt ∘ P)
    zero_le_one hP.2
  have hfin : pathLength γ ≠ ∞ := by rw [hγlen]; exact hlen.ne
  obtain ⟨γ', hγ'len, hγ'range, hγ'lip⟩ := exists_lipschitz_path γ hfin
  set L : ℝ≥0 := (pathLength γ).toNNReal with hL
  have hLeq : (L : ℝ≥0∞) = E.len P 0 1 := by
    rw [hL, ENNReal.coe_toNNReal hfin, hγlen]; rfl
  let c : CurveCode d := ⟨fun t => E.val (γ' t), hval.comp γ'.continuous⟩
  have hmem : ∀ t, ∃ σ ∈ Icc (0 : ℝ) 1, c t = P σ := by
    intro t
    obtain ⟨σ, hσ, hσe⟩ := hγrange (hγ'range (mem_range_self t))
    exact ⟨σ, hσ, by change E.val (γ' t) = P σ; rw [← hσe]; rfl⟩
  have hmemU : ∀ u, E.val (γ' u) ∈ U := by
    intro u
    obtain ⟨σ, hσ, hσe⟩ := hmem u
    change c u ∈ U
    rw [hσe]; exact hU hσ
  have hPlip : ∀ s t : unitInterval, localRho E U (c s) (c t) ≤ (L : ℝ≥0∞) * edist s t := by
    have hext : LipschitzOnWith L γ'.extend (Icc (0 : ℝ) 1) := by
      intro s hs t ht
      rw [γ'.extend_apply hs, γ'.extend_apply ht]
      exact hγ'lip ⟨s, hs⟩ ⟨t, ht⟩
    have hmaps : MapsTo γ'.extend (Icc (0 : ℝ) 1) (E.pt '' U) := by
      intro s hs
      rw [γ'.extend_apply hs]
      exact ⟨E.val (γ' ⟨s, hs⟩), hmemU _, rfl⟩
    have key : ∀ s t : unitInterval, (s : ℝ) ≤ t → localRho E U (c s) (c t) ≤
        (L : ℝ≥0∞) * edist s t := by
      intro s t hst
      have h := internalEDist_le_of_lipschitzOn (Y := E.pt '' U) hst
        (hext.mono (Icc_subset_Icc s.2.1 t.2.2)) (hmaps.mono_left (Icc_subset_Icc s.2.1 t.2.2))
      rw [γ'.extend_apply s.2, γ'.extend_apply t.2] at h
      change internalEDist (E.pt '' U) (γ' s) (γ' t) ≤ _
      convert h using 2
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hst)]
    intro s t
    rcases le_total (s : ℝ) t with hst | hts
    · exact key s t hst
    · rw [edist_comm s t]
      change internalEDist (E.pt '' U) (γ' s) (γ' t) ≤ _
      rw [internalEDist_comm]
      exact key t s hts
  refine ⟨c, ?_, ?_, hmem, ⟨⌈(L : ℝ)⌉₊, fun s t => (hPlip s t).trans ?_⟩, ?_⟩
  · change E.val (γ' 0) = P 0
    rw [γ'.source]; rfl
  · change E.val (γ' 1) = P 1
    rw [γ'.target]; rfl
  · gcongr
    have h1 : (L : ℝ) ≤ (⌈(L : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ≥0∞) = ENNReal.ofReal (L : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [h2, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [← hLeq]
    unfold codeLen
    have hsp := s6b_curveLengthWith_le_of_speed (δ := localRho E U)
      (P := IccExtend zero_le_one c) (a := 0) (b := 1) (L := (L : ℝ)) L.coe_nonneg
      (fun u v hu huv hv => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
        have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
        rw [IccExtend_of_mem zero_le_one c hu', IccExtend_of_mem zero_le_one c hv']
        have h := hPlip ⟨u, hu'⟩ ⟨v, hv'⟩
        have he : edist (⟨u, hu'⟩ : unitInterval) ⟨v, hv'⟩ = ENNReal.ofReal (v - u) := by
          rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (by linarith)]
        rw [he, ← ENNReal.ofReal_coe_nnreal] at h
        rw [ENNReal.ofReal_mul L.coe_nonneg]
        exact h)
    refine hsp.trans (le_of_eq ?_)
    rw [sub_zero, mul_one, ENNReal.ofReal_coe_nnreal]

/-- **Glue B.** A strict bound on the constrained code distance for the internal metric of `U`
gives a connection inside `U` between points of the two codes. -/
theorem t131m_connection_of_codeSetDist (E : ExtMetric (Space d)) {U : Set (Space d)}
    (c₁ c₂ : CurveCode d) {X : ℝ≥0∞} (h : codeSetDist (localRho E U) U c₁ c₂ < X) :
    ∃ u v : Icc (0 : ℝ) 1, ∃ c < X, NetworkConnection E U (c₁ u) (c₂ v) c := by
  unfold codeSetDist at h
  obtain ⟨uv, huv⟩ := iInf_lt_iff.mp h
  have h2 := (internal_le_constrainedSpeedInf E (subset_refl U) (c₁ uv.1) (c₂ uv.2)).trans_lt huv
  unfold internalEDist at h2
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp h2
  refine ⟨uv.1, uv.2, pathLength γ.1, hγ, γ.1, fun t => ?_, le_rfl⟩
  obtain ⟨z, hz, hze⟩ := γ.2 t
  rw [← hze]
  exact hz

/-- **Glue C.** A connection inside `K` bounds A.2's constrained speed infimum for the internal
metric of `K`. -/
theorem t131m_csi_le_of_connection (D : ExtMetric (Space d)) {K : Set (Space d)}
    {x y : Space d} {c : ℝ≥0∞} (h : NetworkConnection D K x y c) :
    Appendix.constrainedSpeedInf (localRho D K) K x y ≤ c := by
  obtain ⟨γ, hγK, hγlen⟩ := h
  exact (constrainedSpeedInf_le_internal D (subset_refl K) x y).trans
    ((internalEDist_le_pathLength (Y := D.pt '' K) γ
      fun t => ⟨D.val (γ t), hγK t, rfl⟩).trans hγlen)

end Glue

/-- **Connector limit with varying working sets** (`B_networkConnection_limit` with the working set
allowed to depend on the index; the limit lies in every set `Klim` that contains all limits of
points of the working sets along subsequences). -/
theorem t131m_networkConnection_limit_var {X : Type*} [MetricSpace X]
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val)
    {K0 : Set X} (hK0 : IsCompact K0) (Ks : ℕ → Set X) (hKs : ∀ n, Ks n ⊆ K0) {Klim : Set X}
    (hKlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (zs : ℕ → X) (z : X), (∀ k, zs k ∈ Ks (φ k)) →
      Tendsto zs atTop (𝓝 z) → z ∈ Klim)
    {xn yn : ℕ → X} {x y : X} (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y))
    {cn : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : Tendsto cn atTop (𝓝 c))
    (C : ℝ≥0) (hC : ∀ n, cn n ≤ C)
    (hconn : ∀ n, NetworkConnection (Dn n) (Ks n) (xn n) (yn n) (cn n)) :
    NetworkConnection D.toExtMetric Klim x y c := by
  classical
  choose γ hγK hγlen using hconn
  have hγfin (n : ℕ) : pathLength (γ n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top ((hγlen n).trans (hC n))
  choose δ hδlen hδrange hδlip using fun n => exists_lipschitz_path (γ n) (hγfin n)
  let Pn : ℕ → C(unitInterval, X) := fun n =>
    ⟨(Dn n).val ∘ δ n, (hval n).comp (δ n).continuous⟩
  have hPnKs : ∀ n t, Pn n t ∈ Ks n := by
    intro n t
    obtain ⟨s, hs⟩ := hδrange n (mem_range_self t)
    change (Dn n).val (δ n t) ∈ Ks n
    rw [← hs]
    exact hγK n s
  have hPnK : ∀ n t, Pn n t ∈ K0 := fun n t => hKs n (hPnKs n t)
  have hM : ∀ n s t, Dn n (Pn n s, Pn n t) ≤ ENNReal.ofReal (C * dist s t) := by
    intro n s t
    have h := hδlip n s t
    rw [ENNReal.coe_toNNReal (hγfin n)] at h
    change Dn n (Pn n s, Pn n t) ≤ pathLength (γ n) * edist s t at h
    refine h.trans ?_
    rw [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul ((hγlen n).trans (hC n)) le_rfl bot_le bot_le
  obtain ⟨φ, hφ, Q, hunif, -, hQspeed⟩ :=
    compact_prelimit_path_subsequence D Dn hD hK0 Pn C hPnK hM
  have hQK : ∀ t, Q t ∈ Klim := fun t =>
    hKlim φ hφ (fun k => Pn (φ k) t) (Q t) (fun k => hPnKs (φ k) t) (hunif.tendsto_at t)
  have hzero (n : ℕ) : Pn n 0 = xn n := by
    change (Dn n).val (δ n 0) = xn n
    rw [Path.source]
    rfl
  have hone (n : ℕ) : Pn n 1 = yn n := by
    change (Dn n).val (δ n 1) = yn n
    rw [Path.target]
    rfl
  have hQ0 : Q 0 = x := by
    apply tendsto_nhds_unique (hunif.tendsto_at 0)
    simpa only [hzero, Function.comp_def] using hx.comp hφ.tendsto_atTop
  have hQ1 : Q 1 = y := by
    apply tendsto_nhds_unique (hunif.tendsto_at 1)
    simpa only [hone, Function.comp_def] using hy.comp hφ.tendsto_atTop
  have hQl : LipschitzWith C (fun t => D.toExtMetric.pt (Q t)) := by
    intro s t
    change D (Q s, Q t) ≤ (C : ℝ≥0∞) * edist s t
    have h := (hQspeed s t).1.trans (hQspeed s t).2
    simpa only [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal] using h
  let Γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y) :=
    ⟨⟨fun t => D.toExtMetric.pt (Q t), hQl.continuous⟩,
      congrArg D.toExtMetric.pt hQ0, congrArg D.toExtMetric.pt hQ1⟩
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => (Dn (φ n)).val ((δ (φ n)).extend t)) atTop
        (𝓝 (D.toExtMetric.val (Γ.extend t))) := by
    intro t ht
    simp only [Path.extend_apply _ ht]
    change Tendsto (fun n => Pn (φ n) ⟨t, ht⟩) atTop (𝓝 (Q ⟨t, ht⟩))
    exact hunif.tendsto_at ⟨t, ht⟩
  have hlower := length_le_liminf_of_epigraph D.toExtMetric (fun n => Dn (φ n))
    (hD.comp_strictMono hφ) hconv
  have hupper : liminf (fun n => (Dn (φ n)).len
      (fun t => (Dn (φ n)).val ((δ (φ n)).extend t)) 0 1) atTop ≤ c := by
    calc
      _ ≤ liminf (fun n => cn (φ n)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => by
          change pathLength (δ (φ n)) ≤ cn (φ n)
          rw [hδlen]
          exact hγlen (φ n))
      _ = c := (hc.comp hφ.tendsto_atTop).liminf_eq
  exact ⟨Γ, fun t => hQK t, hlower.trans hupper⟩

/-- The buffer radii `1/(j+1)`. -/
def t131mBuf (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem t131mBuf_pos (j : ℕ) : 0 < t131mBuf j := by unfold t131mBuf; positivity

theorem t131mBuf_anti {i j : ℕ} (h : i ≤ j) : t131mBuf j ≤ t131mBuf i := by
  unfold t131mBuf
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

theorem t131mBuf_tendsto {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k => t131mBuf (φ k)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact h0.comp hφ.tendsto_atTop

/-- The buffered prelimit core: S15's intrinsic core excess of `E` on the closed `1/(j+1)`-
neighbourhood of `K`, for arms from the closed `1/(j+1)`-neighbourhood of `hole` to the closed
`1/(j+1)`-neighbourhood of the complement of `outer`. -/
def t131mBufCore {d : ℕ} (E : ExtMetric (Space d)) (K hole outer : Set (Space d)) (ε : ℝ)
    (j : ℕ) : ℝ≥0∞ :=
  localCoreExcess (localRho E (cthickening (t131mBuf j) K)) (cthickening (t131mBuf j) K)
    (cthickening (t131mBuf j) hole) (cthickening (t131mBuf j) outerᶜ)ᶜ ε 1

theorem t131m_isLipCode_mono {d : ℕ} {ρ : Space d → Space d → ℝ≥0∞} {M N : ℕ} (h : M ≤ N)
    {c : CurveCode d} (hc : IsLipCode ρ M c) : IsLipCode ρ N c := fun s t =>
  (hc s t).trans (by gcongr)

/-- **§12's limit passage for the intrinsic core, with shrinking buffers (deterministic).** If
`D_n → D` in the lower-semicontinuous sense, with Euclidean-continuous point maps and finite-path
recovery, then for every compact `K` the intrinsic core excess of `D` on `K` is at most
`liminf_j liminf_n` of the buffered prelimit cores. -/
theorem t131m_localCoreExcess_le_liminf {d : ℕ} (D : LSCMetric (Space d))
    (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val)
    (hrec : B_FinitePathRecoveryInput D.toExtMetric Dn)
    {K hole outer : Set (Space d)} (hK : IsCompact K) (ε : ℝ) :
    localCoreExcess (localRho D.toExtMetric K) K hole outer ε 1 ≤
      liminf (fun j => liminf (fun n => t131mBufCore (Dn n) K hole outer ε j) atTop) atTop := by
  classical
  set Y : ℕ → ℕ → ℝ≥0∞ := fun j n => t131mBufCore (Dn n) K hole outer ε j with hYdef
  set L : ℝ≥0∞ := liminf (fun j => liminf (fun n => Y j n) atTop) atTop with hLdef
  set ρK := localRho D.toExtMetric K with hρK
  refine iSup₂_le fun x hx => ?_
  obtain ⟨⟨P, Q⟩, M⟩ := x
  obtain ⟨hPa, hQa, hPl, hQl⟩ := hx
  change (codeSetDist ρK K P Q - ENNReal.ofReal ε * (codeLen ρK P + codeLen ρK Q)) /
    ENNReal.ofReal 1 ≤ L
  rw [ENNReal.ofReal_one, div_one, tsub_le_iff_right]
  rcases eq_or_ne L ⊤ with hLtop | hLtop
  · rw [hLtop, top_add]; exact le_top
  -- the limiting arms as curves
  set P' : ℝ → Space d := IccExtend zero_le_one P with hP'
  set Q' : ℝ → Space d := IccExtend zero_le_one Q with hQ'
  have hP'c : Continuous P' := P.continuous.Icc_extend'
  have hQ'c : Continuous Q' := Q.continuous.Icc_extend'
  have hspeed : ∀ (R : CurveCode d), IsLipCode ρK M R → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ρK (IccExtend zero_le_one R u) (IccExtend zero_le_one R v) ≤
        ENNReal.ofReal ((M : ℝ) * (v - u)) := by
    intro R hR u v hu huv hv
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
    rw [IccExtend_of_mem zero_le_one R hu', IccExtend_of_mem zero_le_one R hv']
    have h := hR ⟨u, hu'⟩ ⟨v, hv'⟩
    have he : edist (⟨u, hu'⟩ : Icc (0 : ℝ) 1) ⟨v, hv'⟩ = ENNReal.ofReal (v - u) := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    rw [he, ← ENNReal.ofReal_natCast] at h
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact h
  have hcodeLen_le : ∀ (R : CurveCode d), IsLipCode ρK M R → codeLen ρK R ≤ M := by
    intro R hR
    unfold codeLen
    refine (s6b_curveLengthWith_le_of_speed (Nat.cast_nonneg M) (hspeed R hR)).trans
      (le_of_eq ?_)
    rw [sub_zero, mul_one, ENNReal.ofReal_natCast]
  have hcurve : ∀ (R : CurveCode d), IsLipCode ρK M R →
      D.toExtMetric.IsCurve (IccExtend zero_le_one R) 0 1 ∧
        D.toExtMetric.len (IccExtend zero_le_one R) 0 1 ≤ codeLen ρK R := by
    intro R hR
    have hlip : LipschitzOnWith (M : ℝ≥0) (D.toExtMetric.pt ∘ IccExtend zero_le_one R)
        (Icc (0 : ℝ) 1) := by
      intro u hu v hv
      change D.toExtMetric (IccExtend zero_le_one R u, IccExtend zero_le_one R v) ≤ _
      rw [IccExtend_of_mem zero_le_one R hu, IccExtend_of_mem zero_le_one R hv]
      refine (le_localRho D.toExtMetric K _ _).trans ((hR ⟨u, hu⟩ ⟨v, hv⟩).trans (le_of_eq ?_))
      rw [Subtype.edist_eq]
      rfl
    refine ⟨⟨zero_le_one, hlip.continuousOn⟩, ?_⟩
    unfold codeLen ExtMetric.len
    rw [← curveLengthWith_edist]
    change curveLengthWith (fun x y : Space d => D.toExtMetric (x, y)) (IccExtend zero_le_one R)
      0 1 ≤ _
    exact curveLengthWith_mono fun u v _ _ _ => le_localRho D.toExtMetric K _ _
  obtain ⟨hPcurve, hPlen⟩ := hcurve P hPl
  obtain ⟨hQcurve, hQlen⟩ := hcurve Q hQl
  have hPfin : D.toExtMetric.len P' 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hPlen.trans (hcodeLen_le P hPl))
  have hQfin : D.toExtMetric.len Q' 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hQlen.trans (hcodeLen_le Q hQl))
  have hP'K : ∀ t ∈ Icc (0 : ℝ) 1, P' t ∈ K := fun t ht => by
    rw [hP', IccExtend_of_mem zero_le_one P ht]; exact hPa.1 _
  have hQ'K : ∀ t ∈ Icc (0 : ℝ) 1, Q' t ∈ K := fun t ht => by
    rw [hQ', IccExtend_of_mem zero_le_one Q ht]; exact hQa.1 _
  -- recovery at every buffer level
  have hrecP : ∀ j, ∃ Pn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Pn n) 0 1 ∧ (Dn n).len (Pn n) 0 1 < ∞ ∧
        MapsTo (Pn n) (Icc 0 1) (thickening (t131mBuf j) K)) ∧
      TendstoUniformlyOn Pn P' atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Pn n) 0 1) atTop (𝓝 (D.toExtMetric.len P' 0 1)) := by
    intro j
    obtain ⟨Pn, h1, h2, h3, -, -⟩ := hrec P' 0 1 hPcurve (lt_top_iff_ne_top.mpr hPfin)
      (thickening (t131mBuf j) K) isOpen_thickening
      (fun t ht => self_subset_thickening (t131mBuf_pos j) K (hP'K t ht))
    exact ⟨Pn, h1, h2, h3⟩
  have hrecQ : ∀ j, ∃ Qn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Qn n) 0 1 ∧ (Dn n).len (Qn n) 0 1 < ∞ ∧
        MapsTo (Qn n) (Icc 0 1) (thickening (t131mBuf j) K)) ∧
      TendstoUniformlyOn Qn Q' atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Qn n) 0 1) atTop (𝓝 (D.toExtMetric.len Q' 0 1)) := by
    intro j
    obtain ⟨Qn, h1, h2, h3, -, -⟩ := hrec Q' 0 1 hQcurve (lt_top_iff_ne_top.mpr hQfin)
      (thickening (t131mBuf j) K) isOpen_thickening
      (fun t ht => self_subset_thickening (t131mBuf_pos j) K (hQ'K t ht))
    exact ⟨Qn, h1, h2, h3⟩
  choose PR hPRall hPRunif hPRlen using hrecP
  choose QR hQRall hQRunif hQRlen using hrecQ
  -- slack
  set η : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / ((k : ℝ) + 1)) with hηdef
  have hηpos : ∀ k, 0 < η k := fun k => ENNReal.ofReal_pos.mpr (by positivity)
  have hηtop : ∀ k, η k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hηle : ∀ k, η k ≤ 1 := fun k => by
    rw [hηdef]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hηtend : Tendsto η atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  -- buffer levels along which the inner liminf is close to `L`
  have hfreqj : ∀ k : ℕ, ∃ᶠ j in atTop, liminf (fun n => Y j n) atTop < L + η k := fun k =>
    frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right hLtop (hηpos k).ne')
  obtain ⟨ψ, hψ, hψL⟩ := extraction_forall_of_frequently hfreqj
  -- prelimit indices
  have hfreqn : ∀ k : ℕ, ∃ᶠ n in atTop,
      (∀ t ∈ Icc (0 : ℝ) 1, dist (P' t) (PR (ψ k) n t) < t131mBuf (ψ k)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist (Q' t) (QR (ψ k) n t) < t131mBuf (ψ k)) ∧
      (Dn n).len (PR (ψ k) n) 0 1 < D.toExtMetric.len P' 0 1 + η k ∧
      (Dn n).len (QR (ψ k) n) 0 1 < D.toExtMetric.len Q' 0 1 + η k ∧
      Y (ψ k) n < liminf (fun n => Y (ψ k) n) atTop + η k := by
    intro k
    have hlimfin : liminf (fun n => Y (ψ k) n) atTop ≠ ⊤ :=
      ne_top_of_lt ((hψL k).trans (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr hLtop, lt_top_iff_ne_top.mpr (hηtop k)⟩))
    have hf : ∃ᶠ n in atTop, Y (ψ k) n < liminf (fun n => Y (ψ k) n) atTop + η k :=
      frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right hlimfin (hηpos k).ne')
    have e1 := Metric.tendstoUniformlyOn_iff.mp (hPRunif (ψ k)) _ (t131mBuf_pos (ψ k))
    have e2 := Metric.tendstoUniformlyOn_iff.mp (hQRunif (ψ k)) _ (t131mBuf_pos (ψ k))
    have e3 := (hPRlen (ψ k)).eventually (gt_mem_nhds (ENNReal.lt_add_right hPfin (hηpos k).ne'))
    have e4 := (hQRlen (ψ k)).eventually (gt_mem_nhds (ENNReal.lt_add_right hQfin (hηpos k).ne'))
    exact (((e1.and e2).and (e3.and e4)).and_frequently hf).mono
      fun n ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨ν, hν, hνgood⟩ := extraction_forall_of_frequently hfreqn
  -- budgets
  set B : ℝ≥0∞ := ENNReal.ofReal ε * (D.toExtMetric.len P' 0 1 + D.toExtMetric.len Q' 0 1) + L
    with hBdef
  set cst : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ε *
    ((D.toExtMetric.len P' 0 1 + η k) + (D.toExtMetric.len Q' 0 1 + η k)) + (L + η k + η k)
    with hcstdef
  -- prelimit connections
  have hstep : ∀ k, ∃ σ ∈ Icc (0 : ℝ) 1, ∃ τ ∈ Icc (0 : ℝ) 1,
      NetworkConnection (Dn (ν k)) (cthickening (t131mBuf (ψ k)) K)
        (PR (ψ k) (ν k) σ) (QR (ψ k) (ν k) τ) (cst k) := by
    intro k
    obtain ⟨hdP, hdQ, hlP, hlQ, hYk⟩ := hνgood k
    set j := ψ k
    set n := ν k
    obtain ⟨hPc, hPf, hPm⟩ := hPRall j n
    obtain ⟨hQc, hQf, hQm⟩ := hQRall j n
    have hPm' : MapsTo (PR j n) (Icc 0 1) (cthickening (t131mBuf j) K) :=
      hPm.mono_right (thickening_subset_cthickening _ _)
    have hQm' : MapsTo (QR j n) (Icc 0 1) (cthickening (t131mBuf j) K) :=
      hQm.mono_right (thickening_subset_cthickening _ _)
    obtain ⟨c₁, h10, h11, h1img, ⟨N₁, hN₁⟩, h1len⟩ :=
      t131m_code_of_curve (Dn n) (hval n) hPc hPf hPm'
    obtain ⟨c₂, h20, h21, h2img, ⟨N₂, hN₂⟩, h2len⟩ :=
      t131m_code_of_curve (Dn n) (hval n) hQc hQf hQm'
    have hP0 : P' 0 ∈ hole := by
      rw [hP', IccExtend_of_mem zero_le_one P ⟨le_rfl, zero_le_one⟩]; exact hPa.2.1
    have hP1 : P' 1 ∈ outerᶜ := by
      rw [hP', IccExtend_of_mem zero_le_one P ⟨zero_le_one, le_rfl⟩]; exact hPa.2.2
    have hQ0 : Q' 0 ∈ hole := by
      rw [hQ', IccExtend_of_mem zero_le_one Q ⟨le_rfl, zero_le_one⟩]; exact hQa.2.1
    have hQ1 : Q' 1 ∈ outerᶜ := by
      rw [hQ', IccExtend_of_mem zero_le_one Q ⟨zero_le_one, le_rfl⟩]; exact hQa.2.2
    have harm : ∀ (c : CurveCode d) (R : ℝ → Space d) (R' : ℝ → Space d),
        c code0 = R 0 → c code1 = R 1 → (∀ t, ∃ σ ∈ Icc (0 : ℝ) 1, c t = R σ) →
        MapsTo R (Icc 0 1) (cthickening (t131mBuf j) K) →
        (∀ t ∈ Icc (0 : ℝ) 1, dist (R' t) (R t) < t131mBuf j) → R' 0 ∈ hole → R' 1 ∈ outerᶜ →
        IsArmCode (cthickening (t131mBuf j) K) (cthickening (t131mBuf j) hole)
          (cthickening (t131mBuf j) outerᶜ)ᶜ c := by
      intro c R R' hc0 hc1 himg hRm hdist hR0 hR1
      refine ⟨fun t => ?_, ?_, ?_⟩
      · obtain ⟨σ, hσ, hσe⟩ := himg t
        rw [hσe]; exact hRm hσ
      · rw [hc0]
        refine mem_cthickening_of_dist_le _ (R' 0) _ _ hR0 ?_
        rw [dist_comm]; exact (hdist 0 ⟨le_rfl, zero_le_one⟩).le
      · rw [hc1, Set.notMem_compl_iff]
        refine mem_cthickening_of_dist_le _ (R' 1) _ _ hR1 ?_
        rw [dist_comm]; exact (hdist 1 ⟨zero_le_one, le_rfl⟩).le
    have hadm : AdmissiblePair (localRho (Dn n) (cthickening (t131mBuf j) K))
        (cthickening (t131mBuf j) K) (cthickening (t131mBuf j) hole)
        (cthickening (t131mBuf j) outerᶜ)ᶜ ((c₁, c₂), max N₁ N₂) :=
      ⟨harm c₁ (PR j n) P' h10 h11 h1img hPm' hdP hP0 hP1,
        harm c₂ (QR j n) Q' h20 h21 h2img hQm' hdQ hQ0 hQ1,
        t131m_isLipCode_mono (le_max_left _ _) hN₁, t131m_isLipCode_mono (le_max_right _ _) hN₂⟩
    have hval_le : coreExcessValue (localRho (Dn n) (cthickening (t131mBuf j) K))
        (cthickening (t131mBuf j) K) ε 1 c₁ c₂ ≤ Y j n :=
      le_iSup₂ (f := fun (x : (CurveCode d × CurveCode d) × ℕ) (_ : AdmissiblePair
        (localRho (Dn n) (cthickening (t131mBuf j) K)) (cthickening (t131mBuf j) K)
        (cthickening (t131mBuf j) hole) (cthickening (t131mBuf j) outerᶜ)ᶜ x) =>
          coreExcessValue (localRho (Dn n) (cthickening (t131mBuf j) K))
            (cthickening (t131mBuf j) K) ε 1 x.1.1 x.1.2) ((c₁, c₂), max N₁ N₂) hadm
    unfold coreExcessValue at hval_le
    rw [ENNReal.ofReal_one, div_one, tsub_le_iff_right] at hval_le
    have hlt : codeSetDist (localRho (Dn n) (cthickening (t131mBuf j) K))
        (cthickening (t131mBuf j) K) c₁ c₂ < cst k := by
      refine hval_le.trans_lt ?_
      have hA : ENNReal.ofReal ε * (codeLen (localRho (Dn n) (cthickening (t131mBuf j) K)) c₁ +
          codeLen (localRho (Dn n) (cthickening (t131mBuf j) K)) c₂) ≤
          ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + η k) +
            (D.toExtMetric.len Q' 0 1 + η k)) := by
        gcongr
        · exact h1len.trans hlP.le
        · exact h2len.trans hlQ.le
      have hAfin : ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + η k) +
          (D.toExtMetric.len Q' 0 1 + η k)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨hPfin, hηtop k⟩, ENNReal.add_ne_top.mpr ⟨hQfin, hηtop k⟩⟩)
      have hYlt : Y j n < L + η k + η k :=
        hYk.trans (ENNReal.add_lt_add_right (hηtop k) (hψL k))
      calc Y j n + ENNReal.ofReal ε * (codeLen (localRho (Dn n) (cthickening (t131mBuf j) K)) c₁ +
            codeLen (localRho (Dn n) (cthickening (t131mBuf j) K)) c₂)
          < (L + η k + η k) + ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + η k) +
            (D.toExtMetric.len Q' 0 1 + η k)) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hAfin hA) hYlt hA
        _ = cst k := by rw [hcstdef]; ring
    obtain ⟨u, v, c', hc', γ, hγK, hγlen⟩ := t131m_connection_of_codeSetDist (Dn n) c₁ c₂ hlt
    obtain ⟨σ, hσ, hσe⟩ := h1img u
    obtain ⟨τ, hτ, hτe⟩ := h2img v
    refine ⟨σ, hσ, τ, hτ, ?_⟩
    rw [← hσe, ← hτe]
    exact ⟨γ, hγK, hγlen.trans hc'.le⟩
  choose σ hσ τ hτ hnet using hstep
  -- limiting contact parameters
  obtain ⟨⟨σs, τs⟩, ⟨hσs, hτs⟩, φ', hφ', hconv⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun k => (σ k, τ k)) (fun k => ⟨hσ k, hτ k⟩)
  have hσconv : Tendsto (fun k => σ (φ' k)) atTop (𝓝 σs) := hconv.fst_nhds
  have hτconv : Tendsto (fun k => τ (φ' k)) atTop (𝓝 τs) := hconv.snd_nhds
  have hψφ : StrictMono (fun k => ψ (φ' k)) := hψ.comp hφ'
  have hx : Tendsto (fun k => PR (ψ (φ' k)) (ν (φ' k)) (σ (φ' k))) atTop (𝓝 (P' σs)) := by
    refine ((hP'c.tendsto σs).comp hσconv).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (t131mBuf_tendsto hψφ)
    exact ((hνgood (φ' k)).1 _ (hσ (φ' k))).le
  have hy : Tendsto (fun k => QR (ψ (φ' k)) (ν (φ' k)) (τ (φ' k))) atTop (𝓝 (Q' τs)) := by
    refine ((hQ'c.tendsto τs).comp hτconv).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (t131mBuf_tendsto hψφ)
    exact ((hνgood (φ' k)).2.1 _ (hτ (φ' k))).le
  have hcst : Tendsto (fun k => cst (φ' k)) atTop (𝓝 B) := by
    have hη' : Tendsto (fun k => η (φ' k)) atTop (𝓝 0) := hηtend.comp hφ'.tendsto_atTop
    have h1 : Tendsto (fun k => ENNReal.ofReal ε *
        ((D.toExtMetric.len P' 0 1 + η (φ' k)) + (D.toExtMetric.len Q' 0 1 + η (φ' k)))) atTop
        (𝓝 (ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + 0) +
          (D.toExtMetric.len Q' 0 1 + 0)))) :=
      ENNReal.Tendsto.const_mul ((tendsto_const_nhds.add hη').add (tendsto_const_nhds.add hη'))
        (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun k => L + η (φ' k) + η (φ' k)) atTop (𝓝 (L + 0 + 0)) :=
      (tendsto_const_nhds.add hη').add hη'
    have h3 := h1.add h2
    simp only [add_zero] at h3
    exact h3
  set C0 : ℝ≥0∞ := ENNReal.ofReal ε * ((D.toExtMetric.len P' 0 1 + 1) +
    (D.toExtMetric.len Q' 0 1 + 1)) + (L + 1 + 1) with hC0
  have hC0fin : C0 ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hPfin, ENNReal.one_ne_top⟩,
        ENNReal.add_ne_top.mpr ⟨hQfin, ENNReal.one_ne_top⟩⟩),
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.one_ne_top⟩,
        ENNReal.one_ne_top⟩⟩
  have hcstC : ∀ k, cst (φ' k) ≤ (C0.toNNReal : ℝ≥0∞) := by
    intro k
    rw [ENNReal.coe_toNNReal hC0fin, hcstdef, hC0]
    have := hηle (φ' k)
    dsimp only
    gcongr
  have hconn := t131m_networkConnection_limit_var D (fun k => Dn (ν (φ' k)))
    (hD.comp_strictMono (hν.comp hφ')) (fun k => hval _) (hK.cthickening (r := t131mBuf 0))
    (fun k => cthickening (t131mBuf (ψ (φ' k))) K)
    (fun k => cthickening_mono (t131mBuf_anti (Nat.zero_le _)) K) (Klim := K)
    (by
      intro φ'' hφ'' zs z hzs hz
      have hidx : StrictMono (fun k => ψ (φ' (φ'' k))) := hψφ.comp hφ''
      have hbound : ∀ k, Metric.infEDist z K ≤
          ENNReal.ofReal (t131mBuf (ψ (φ' (φ'' k)))) + edist z (zs k) := by
        intro k
        exact (Metric.infEDist_le_infEDist_add_edist (y := zs k)).trans
          (add_le_add_left (Metric.mem_cthickening_iff.mp (hzs k)) _)
      have hlim : Tendsto (fun k => ENNReal.ofReal (t131mBuf (ψ (φ' (φ'' k)))) + edist z (zs k))
          atTop (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ ?_
        · rw [← ENNReal.ofReal_zero]
          exact ENNReal.tendsto_ofReal (t131mBuf_tendsto hidx)
        · have := (tendsto_iff_edist_tendsto_0.mp hz)
          simpa only [edist_comm] using this
      rw [add_zero] at hlim
      have h0 : Metric.infEDist z K ≤ 0 := ge_of_tendsto' hlim hbound
      have hcl : z ∈ closure K := Metric.mem_closure_iff_infEDist_zero.mpr (le_antisymm h0 bot_le)
      rwa [hK.isClosed.closure_eq] at hcl)
    hx hy hcst C0.toNNReal hcstC (fun k => hnet (φ' k))
  have hcsi := t131m_csi_le_of_connection D.toExtMetric hconn
  have hPσ : P' σs = P ⟨σs, hσs⟩ := IccExtend_of_mem zero_le_one P hσs
  have hQτ : Q' τs = Q ⟨τs, hτs⟩ := IccExtend_of_mem zero_le_one Q hτs
  rw [hPσ, hQτ] at hcsi
  calc codeSetDist ρK K P Q ≤ Appendix.constrainedSpeedInf ρK K (P ⟨σs, hσs⟩) (Q ⟨τs, hτs⟩) :=
        iInf_le (fun uv : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
          Appendix.constrainedSpeedInf ρK K (P uv.1) (Q uv.2)) (⟨σs, hσs⟩, ⟨τs, hτs⟩)
    _ ≤ B := hcsi
    _ ≤ L + ENNReal.ofReal ε * (codeLen ρK P + codeLen ρK Q) := by
        rw [hBdef, add_comm]
        gcongr

/-! ## The buffered prelimit core: measurability and the realization step -/

section Prelimit

/-- A.2's constrained speed infimum of an A.4 code on a compact set is jointly lower
semicontinuous in (code, endpoints). -/
theorem t131m_code_csi_lsc_gen {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun q : Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
      (fun (w : Appendix.EpigraphFun (Space d × Space d)) (x y : Space d) =>
        Appendix.constrainedSpeedInf (fun u v => w (u, v)) K x y) q.1 q.2.1 q.2.2) := by
  have hev : LowerSemicontinuous (fun w :
      Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
        w.1 (w.2.1, w.2.2)) := by
    have hc : Continuous (fun w :
        Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
          (w.1, (w.2.1, w.2.2))) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc
  exact Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (s : Appendix.EpigraphFun (Space d × Space d)) u v => s (u, v)) hev hK

/-- The buffered core read from an A.4 epigraph code. -/
def t131mBufCoreOfCode {d : ℕ} (K hole outer : Set (Space d)) (ε : ℝ) (j : ℕ)
    (w : Appendix.EpigraphFun (Space d × Space d)) : ℝ≥0∞ :=
  localCoreExcess
    (fun x y => Appendix.constrainedSpeedInf (fun u v => w (u, v)) (cthickening (t131mBuf j) K) x y)
    (cthickening (t131mBuf j) K) (cthickening (t131mBuf j) hole)
    (cthickening (t131mBuf j) outerᶜ)ᶜ ε 1

/-- The code-level buffered core is null-measurable for every finite law on the code space
(the buffered sets are compact, closed and open, as S15's measurability theorem needs). -/
theorem t131m_bufCoreOfCode_nullMeasurable {d : ℕ} {K : Set (Space d)} (hK : IsCompact K)
    (hole outer : Set (Space d)) (ε : ℝ) (j : ℕ)
    (μ : Measure (Appendix.EpigraphFun (Space d × Space d))) [IsFiniteMeasure μ] :
    NullMeasurable (t131mBufCoreOfCode K hole outer ε j) μ :=
  nullMeasurable_localCoreExcess
    (fun (w : Appendix.EpigraphFun (Space d × Space d)) (x y : Space d) =>
      Appendix.constrainedSpeedInf (fun u v => w (u, v)) (cthickening (t131mBuf j) K) x y)
    (t131m_code_csi_lsc_gen hK.cthickening) hK.cthickening isClosed_cthickening
    isClosed_cthickening.isOpen_compl ε 1 μ

/-- **The buffered prelimit core** of the clipped unit annulus: for the normalized LFPP metric
`prelimitMetric p s h`, S15's intrinsic core excess on the closed `1/(j+1)`-neighbourhood of
`(cbox 0 64 \ obox 0 1) ∩ K_{z,R}`, arms from the closed `1/(j+1)`-neighbourhood of `cbox 0 1` to
the closed `1/(j+1)`-neighbourhood of the complement of `obox 0 64`. -/
def t131mPrelimitCore (p : Parameters) (z : Space p.d) (R ε : ℝ) (j : ℕ) (s : Scale)
    (h : Distribution p.d) : ℝ≥0∞ :=
  t131mBufCore (contExtMetric (prelimitMetric p s h)) (t21r4UnitRegion z R)
    (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j

theorem t131m_prelimitCore_eq_code (p : Parameters) (z : Space p.d) (R ε : ℝ) (j : ℕ)
    (s : Scale) (h : Distribution p.d) :
    t131mPrelimitCore p z R ε j s h = t131mBufCoreOfCode (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j
      (epiVal p s h) := by
  unfold t131mPrelimitCore t131mBufCore t131mBufCoreOfCode
  congr 1
  funext x y
  rw [t21r2_localRho_eq_csi]
  rfl

/-- **The buffered prelimit core is a.e.-measurable** under the pinned field law. -/
theorem t131m_prelimitCore_aemeasurable (p : Parameters) (z : Space p.d) (R ε : ℝ) (j : ℕ)
    (s : Scale) : AEMeasurable (t131mPrelimitCore p z R ε j s) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h1 : AEMeasurable (t131mBufCoreOfCode (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j)
      ((normLGFLaw p.d).map (epiVal p s)) :=
    (t131m_bufCoreOfCode_nullMeasurable (t131m_unitRegion_isCompact z R) _ _ ε j _).aemeasurable
  have h2 := h1.comp_measurable (measurable_epiVal p s)
  have heq : t131mPrelimitCore p z R ε j s = t131mBufCoreOfCode (t21r4UnitRegion z R)
      (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j
      ∘ epiVal p s :=
    funext fun h => t131m_prelimitCore_eq_code p z R ε j s h
  rw [heq]
  exact h2

/-- **§12's limit passage on a realization.** On every realization of §§12.1–12.4 whose prelimit
metrics are the normalized LFPP metrics, the clipped unit core of the retained limit epigraph is
at most `liminf_j liminf_n` of the buffered prelimit cores. -/
theorem t131m_coreOfCode_le_liminf (p : Parameters) (z : Space p.d) (R ε : ℝ)
    (ρ : S11Realization p.d) (εs : ℕ → Scale) (hs : ℕ → Distribution p.d)
    (hρ : ∀ n, ρ.Dn n = prelimitMetric p (εs n) (hs n)) :
    t131mCoreOfCode z R ε ρ.E ≤
      liminf (fun j => liminf (fun n => t131mPrelimitCore p z R ε j (εs n) (hs n)) atTop)
        atTop := by
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  have hcode : (fun x y => Appendix.constrainedSpeedInf (fun u v => ρ.E (u, v))
      (t21r4UnitRegion z R) x y) = localRho (ρ.metric hd).toExtMetric (t21r4UnitRegion z R) := by
    funext x y
    rw [t21r2_localRho_eq_csi]
    congr 1
    funext u v
    exact ((ρ.prop_12_3 hd).2.2.2.1 (u, v)).symm
  have hmain := t131m_localCoreExcess_le_liminf (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => continuous_contExtMetric_val _) (ρ.pathRecovery hd)
    (t131m_unitRegion_isCompact z R) (hole := HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1)
    (outer := HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε
  unfold t131mCoreOfCode
  rw [hcode]
  refine hmain.trans (le_of_eq ?_)
  congr 1
  funext j
  congr 1
  funext n
  unfold t131mPrelimitCore S11Realization.Dext
  rw [hρ n]

/-- **Small clips carry no arm.** An arm of the clipped unit annulus joins `cbox 0 1` to the
complement of `obox 0 64` (sup-distance at least `63`) inside `cbox z (4R)` (sup-diameter `8R`). -/
theorem t131m_no_arm_of_small {d : ℕ} (z : Space d) {R : ℝ} (hR : 8 * R < 63) (P : CurveCode d) :
    ¬ IsArmCode (t21r4UnitRegion z R) (HigherDimLFPP.DGZ.cbox (0 : Space d) 1)
      (HigherDimLFPP.DGZ.obox (0 : Space d) 64) P := by
  rintro ⟨hK, h0, h1⟩
  have hcap : ∀ t i, |P t i - z i| ≤ 4 * R := by
    intro t i
    have h := (hK t).2.2
    unfold cubicalRadius at h
    refine le_trans (le_of_eq ?_)
      ((norm_le_pi_norm (fun j : Fin d => ((P t : Space d) - z) j) i).trans h)
    rw [Real.norm_eq_abs]
    simp
  simp only [HigherDimLFPP.DGZ.obox, Set.mem_ofPred_eq, not_forall, not_lt] at h1
  obtain ⟨i, hi⟩ := h1
  have hi0 := h0 i
  simp only [PiLp.zero_apply, sub_zero] at hi hi0
  have ha := abs_le.mp (hcap code0 i)
  have hb := abs_le.mp (hcap code1 i)
  have hc := abs_le.mp hi0
  rcases le_abs'.mp hi with h | h <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- The clipped unit core of any code vanishes on small clips. -/
theorem t131m_coreOfCode_eq_zero_of_small {d : ℕ} (z : Space d) {R : ℝ} (hR : 8 * R < 63)
    (ε : ℝ) (w : Appendix.EpigraphFun (Space d × Space d)) : t131mCoreOfCode z R ε w = 0 :=
  le_antisymm (iSup₂_le fun _ hx => absurd hx.1 (t131m_no_arm_of_small z hR _)) bot_le

/-- **The named input (§8's prelimit half of (13.1)).** For each `ε > 0` and moment order `m`
one finite `M` bounds, for every clip `K_{z,R}` with an arm (`8R ≥ 63`; smaller clips have none,
`t131m_no_arm_of_small`), every large enough buffer level `j` and every small enough cutoff `s`,
the `m`-th moment of the buffered prelimit core under the pinned field law. -/
def T131MPrelimitCoreMoments (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → ∀ᶠ j in atTop, ∀ᶠ s in smallScales,
      ∫⁻ h, t131mPrelimitCore p z R ε j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

/-- The prelimit moments give the limit-passage input. -/
theorem t131m_limitPassageInput_of_prelimit (p : Parameters)
    (hin : T131MPrelimitCoreMoments p) : T131MLimitPassageInput p := by
  intro ε hε m
  obtain ⟨M, hM, hall⟩ := hin ε hε m
  refine ⟨M + 1, ENNReal.add_lt_top.mpr ⟨hM, ENNReal.one_lt_top⟩, fun z R _ => ?_⟩
  rcases lt_or_ge (8 * R) 63 with hsmall | hbig
  · -- small clips: no arm, the core is `0`
    have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
    obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
    have := hprob
    refine ⟨fun _ _ _ => 0, fun _ _ => aemeasurable_const, fun _ => Eventually.of_forall
      fun _ => ?_, fun ρ εs hs _ _ => ?_⟩
    · calc ∫⁻ _, (0 : ℝ≥0∞) ^ (m : ℝ) ∂normLGFLaw p.d ≤ ∫⁻ _, 1 ∂normLGFLaw p.d := by
            refine lintegral_mono fun _ => ?_
            rcases Nat.eq_zero_or_pos m with hm | hm
            · rw [hm, Nat.cast_zero, ENNReal.rpow_zero]
            · rw [ENNReal.zero_rpow_of_pos (by exact_mod_cast hm)]; exact zero_le_one
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
        _ ≤ M + 1 := le_add_self
    · rw [t131m_coreOfCode_eq_zero_of_small z hsmall ε ρ.E]
      exact bot_le
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hall z R hbig)
  refine ⟨fun j => t131mPrelimitCore p z R ε (j + j₀),
    fun j s => t131m_prelimitCore_aemeasurable p z R ε (j + j₀) s,
    fun j => (hj₀ (j + j₀) (Nat.le_add_left _ _)).mono fun _ h => h.trans le_self_add,
    fun ρ εs hs _ hρ => ?_⟩
  exact (t131m_coreOfCode_le_liminf p z R ε ρ εs hs hρ).trans_eq
    (liminf_nat_add (fun j => liminf (fun n => t131mPrelimitCore p z R ε j (εs n) (hs n)) atTop)
      j₀).symm

/-- **T13-1M, conditional on the prelimit moments only.** -/
theorem t131m_t21r4Input_of_prelimit (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MPrelimitCoreMoments p) : T21R4Input p :=
  t131m_t21r4Input p H (t131m_limitPassageInput_of_prelimit p hin)

end Prelimit

/-- **IF-15's consumer form, conditional on the prelimit moments only.** -/
theorem t131m_chainCoreMoments_canonical_of_prelimit (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MPrelimitCoreMoments p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ {C κc : ℝ}, 0 < C → 0 < κc → ∀ (δ₀ : ℝ) (ℓ : ℕ) {pH : ℝ}, 0 ≤ pH →
        ∃ M' : ℝ≥0∞, M' < ⊤ ∧ ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M' :=
  t21r4_chainCoreMoments_canonical p (t131m_t21r4Input_of_prelimit p H hin)

end T131MPhase2

end PositiveQMetric

#print axioms PositiveQMetric.t131m_unitRegion_isCompact
#print axioms PositiveQMetric.t131m_coreOfCode_nullMeasurable
#print axioms PositiveQMetric.t131m_unitCore_eq_code
#print axioms PositiveQMetric.t131m_unitCore_aemeasurable
#print axioms PositiveQMetric.t131m_lintegral_liminf2_rpow_le
#print axioms PositiveQMetric.t131m_unitClippedCoreMoments
#print axioms PositiveQMetric.t131m_t21r4Input
#print axioms PositiveQMetric.t131m_chainCoreMoments_canonical
#print axioms PositiveQMetric.t131m_code_of_curve
#print axioms PositiveQMetric.t131m_connection_of_codeSetDist
#print axioms PositiveQMetric.t131m_csi_le_of_connection
#print axioms PositiveQMetric.t131m_networkConnection_limit_var
#print axioms PositiveQMetric.t131m_localCoreExcess_le_liminf
#print axioms PositiveQMetric.t131m_prelimitCore_aemeasurable
#print axioms PositiveQMetric.t131m_coreOfCode_le_liminf
#print axioms PositiveQMetric.t131m_no_arm_of_small
#print axioms PositiveQMetric.t131m_limitPassageInput_of_prelimit
#print axioms PositiveQMetric.t131m_t21r4Input_of_prelimit
#print axioms PositiveQMetric.t131m_chainCoreMoments_canonical_of_prelimit
