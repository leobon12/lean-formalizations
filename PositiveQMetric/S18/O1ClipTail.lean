import PositiveQMetric.S18.O1ClipSucc
import PositiveQMetric.S21.T131MQChain
import PositiveQMetric.S08.Prop82CubeExtMargin0Field2

/-!
# O1-Clip, part 2: the clipped core at every scale, centre and clip, with one tail for all

Field 2 (closed: `s01_prelimitCoreMomentsQ_of_Q_margin0`, the cube-exterior Proposition 8.2) gives, through §12's limit
passage (`t131m_limitPassageInput_of_prelimitQ`), the unit-scale clipped core moments
(`t131m_unitClippedCoreMoments`). Its moment bound is chosen **before** the canonical rule; `o1clip_unitCore_unif`
records this (the proof of `t131m_unitClippedCoreMoments` with the quantifiers reordered).

`o1clip_coreTail`: for a canonical rule `E` with a rescaling profile `c`, for every `β > 0` one `Hc` such that the
clipped core of `(cbox v (64 s) \ obox v s) ∩ cappedConstraint W Rc` in the raw unit `c(s) e^{ξ h_s(v)}` exceeds
`Hc` with probability at most `β`, for **every** centre `v`, scale `s`, clip centre `W` and clip radius `Rc`. The
transport is the profile identity at `(v, s)` (`E h (v + s·x, v + s·y) = σ E'(T h)(x, y)`, as in `o1ann_codeTail`)
and the homeomorphism invariance of the intrinsic core (`t21r4_localCoreExcess_equiv`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S11

attribute [local instance] epigraphBorel

/-- **The unit-scale clipped core moments, one bound for every canonical rule** (the proof of
`t131m_unitClippedCoreMoments` with the bound chosen before the rule). -/
theorem o1clip_unitCore_unif (p : Parameters) (H : XferS11InputsA p)
    (hin : T131MLimitPassageInput p) :
    ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ E : Rule p, Canonical p E →
      ∀ (z : Space p.d) (R : ℝ), 0 < R →
        ∫⁻ h, t21r4UnitCore p E z R ε h ^ q ∂normLGFLaw p.d ≤ M := by
  intro ε hε q hq
  set m : ℕ := ⌈q⌉₊ with hmdef
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm0 : (0 : ℝ) < m := hq.trans_le hqm
  obtain ⟨M, hMtop, hall⟩ := hin ε hε m
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, fun E hE z R hR => ?_⟩
  obtain ⟨hDB, εc, C, hC, hDC⟩ := hE
  obtain ⟨I2⟩ := H.I2 εc hC.1
  obtain ⟨I8⟩ := H.I8 εc hC.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hSgood⟩ := S.ae_good H.hQ hC.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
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
  obtain ⟨Y, hYm, hYmom, hYdet⟩ := hall z R hR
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

/-! ## The placed clipped core -/

section Placed

variable {d : ℕ}

/-- The clipped band `(cbox v (64 s) \ obox v s) ∩ K_{W, Rc}`. -/
def o1clipK (v : Space d) (s : ℝ) (W : Space d) (Rc : ℝ) : Set (Space d) :=
  (cbox v (64 * s) \ obox v s) ∩ cappedConstraint W Rc

/-- The clipped core of `A` on `o1clipK v s W Rc` in the unit `u` (coefficient `1`). -/
def o1clipCore (A : ExtMetric (Space d)) (v : Space d) (s : ℝ) (W : Space d) (Rc u : ℝ) : ℝ≥0∞ :=
  localCoreExcess (localRho A (o1clipK v s W Rc)) (o1clipK v s W Rc) (cbox v s) (obox v (64 * s)) 1 u

end Placed

/-- **The placed clipped core is the unit clipped core of the profile's rule at the transported field**
(almost surely; profile identity at `(v, s)`). -/
theorem o1clip_core_ae_eq (p : Parameters) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {s : ℝ} (hs : 0 < s) (v : Space p.d) :
    ∃ E' : Rule p, Canonical p E' ∧ ∀ (W : Space p.d) (Rc : ℝ),
      ∀ᵐ h ∂i11Law p, o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) =
        t21r4UnitCore p E' ((t21r4Dil ⟨s, hs⟩ v).symm W) (Rc / s) 1
          (s19NormalizedDilation p s (tlShift v h)) := by
  obtain ⟨hcr, E', hE'c, -, hid⟩ := hc s hs
  refine ⟨E', hE'c, fun W Rc => ?_⟩
  set T : Distribution p.d → Distribution p.d := fun h => s19NormalizedDilation p s (tlShift v h)
    with hT
  have hidT : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E (tlShift v h) (s • x, s • y) = ENNReal.ofReal (c s) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift v h) s 0)) *
          E' (s19NormalizedDilation p s (tlShift v h)) (x, y)) := by
    have h1 : ∀ᵐ g ∂(i11Law p).map (tlShift v), ∀ x y : Space p.d,
        E g (s • x, s • y) = ENNReal.ofReal (c s) *
          (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g s 0)) *
            E' (s19NormalizedDilation p s g) (x, y)) := by
      change ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d).map (tlShift v), _
      rw [tl_map_shift p v]
      exact hid
    exact ae_of_ae_map (tl_measurable_shift v).aemeasurable h1
  filter_upwards [tl_canonical_shift p hE v, hidT, tl_ae_sphereAvg_shift p v v hs] with h hsh hpr havg
  set φ := t21r4Dil ⟨s, hs⟩ v with hφ
  set σ : ℝ := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) *
    (c s * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift v h) s 0)) with hσdef
  have hσ : 0 < σ := mul_pos (Real.exp_pos _) (mul_pos hcr (Real.exp_pos _))
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hunit : i11RawUnit p c s v h = 1 * σ := by
    rw [one_mul, hσdef, i11RawUnit, havg, sub_self, mul_add, Real.exp_add]
    ring
  have he : ∀ x y, E h (φ.toEquiv x, φ.toEquiv y) = ENNReal.ofReal σ * E' (T h) (x, y) := by
    intro x y
    have e1 := hsh (s • x) (s • y)
    have e2 := hpr x y
    change E h (v + s • x, v + s • y) = _
    rw [add_comm v, add_comm v, e1, e2, hσdef, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul hcr.le]
    simp only [mul_assoc]
    rfl
  set z' : Space p.d := φ.symm W with hz'
  set K' : Set (Space p.d) := t21r4UnitRegion z' (Rc / s) with hK'
  have hφ0 : φ 0 = v := t21r4Dil_zero _ v
  have hφz : φ z' = W := φ.apply_symm_apply W
  have hK : o1clipK v s W Rc = φ '' K' := by
    rw [hK', t21r4UnitRegion, image_inter φ.injective, image_sdiff φ.injective,
      t21r4_dil_image_cbox, t21r4_dil_image_obox, t21r4_dil_image_capped, hφ0, hφz]
    simp only [o1clipK, mul_one]
    rw [mul_comm s 64, mul_div_cancel₀ Rc hs.ne']
  have hhole : cbox v s = φ '' HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1 := by
    rw [t21r4_dil_image_cbox, hφ0, mul_one]
  have houter : obox v (64 * s) = φ '' HigherDimLFPP.DGZ.obox (0 : Space p.d) 64 := by
    rw [t21r4_dil_image_obox, hφ0, mul_comm]
  have hrho : (fun a b => localRho (E h).toExtMetric (φ '' K') (φ a) (φ b)) =
      fun a b => ENNReal.ofReal σ * localRho (E' (T h)).toExtMetric K' a b := by
    funext a b
    exact S14.internal_image_of_dist_eq (E' (T h)) (E h) φ.toEquiv hσ0
      ENNReal.ofReal_ne_top he K' a b
  unfold o1clipCore
  rw [hK, hhole, houter, t21r4_localCoreExcess_equiv, hrho,
    localCoreExcess_const_mul _ hσ0 ENNReal.ofReal_ne_top, hunit,
    localCoreExcess_unit_mul _ _ _ _ _ one_pos hσ, ← mul_assoc,
    ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one, one_mul]
  rfl

/-- The transport map preserves the law. -/
theorem o1clip_map_T (p : Parameters) {s : ℝ} (hs : 0 < s) (v : Space p.d) :
    Measurable (fun h => s19NormalizedDilation p s (tlShift v h)) ∧
      (i11Law p).map (fun h => s19NormalizedDilation p s (tlShift v h)) = i11Law p := by
  refine ⟨(s19_measurable_normalizedDilation p s).comp (tl_measurable_shift v), ?_⟩
  rw [show (fun h => s19NormalizedDilation p s (tlShift v h)) =
      s19NormalizedDilation p s ∘ tlShift v from rfl,
    ← Measure.map_map (s19_measurable_normalizedDilation p s) (tl_measurable_shift v)]
  change ((HigherDimLQGMetric.normLGFLaw p.d).map (tlShift v)).map _ = _
  rw [tl_map_shift p v, s19_map_normalizedDilation p hs]

/-- **The clipped core events are null-measurable.** -/
theorem o1clip_core_nullMeasurable (p : Parameters) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {s : ℝ} (hs : 0 < s) (v W : Space p.d) (Rc Hc : ℝ) :
    NullMeasurableSet {h | o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) ≤
      ENNReal.ofReal Hc} (i11Law p) := by
  obtain ⟨E', hE', hae⟩ := o1clip_core_ae_eq p hE hc hs v
  obtain ⟨hTm, hTmap⟩ := o1clip_map_T p hs v
  have hY := t131m_unitCore_aemeasurable p E' hE'.1 ((t21r4Dil ⟨s, hs⟩ v).symm W) (Rc / s) 1
  have hset : NullMeasurableSet {g | t21r4UnitCore p E' ((t21r4Dil ⟨s, hs⟩ v).symm W) (Rc / s) 1 g ≤
      ENNReal.ofReal Hc} (i11Law p) :=
    (measurableSet_le hY.measurable_mk (measurable_const (a := ENNReal.ofReal Hc))).nullMeasurableSet.congr
      (hY.ae_eq_mk.mono fun g hg => by simp only [mem_ofPred_eq, hg])
  have hpre : NullMeasurableSet ((fun h => s19NormalizedDilation p s (tlShift v h)) ⁻¹'
      {g | t21r4UnitCore p E' ((t21r4Dil ⟨s, hs⟩ v).symm W) (Rc / s) 1 g ≤ ENNReal.ofReal Hc})
      (i11Law p) := by
    refine hset.preimage ?_
    exact ⟨hTm, by rw [hTmap]⟩
  refine hpre.congr ?_
  filter_upwards [hae W Rc] with h hh
  rw [mem_preimage, mem_ofPred_eq, hh]

/-- **The clipped core tail, one bound for every centre, scale and clip** (Lemma 12.14's clipped connector cost,
uniformly in scale and in all boundary geometries). -/
theorem o1clip_coreTail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {β : ℝ} (hβ : 0 < β) :
    ∃ Hc : ℝ, 0 < Hc ∧ ∀ (v W : Space p.d) (s Rc : ℝ), 0 < s → 0 < Rc →
      i11Law p {h | ¬ o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) ≤
        ENNReal.ofReal Hc} ≤ ENNReal.ofReal β := by
  have hs' : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs'
  obtain ⟨M, hMtop, hM⟩ := o1clip_unitCore_unif p H
    (t131m_limitPassageInput_of_prelimitQ p (s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ)) 1 one_pos
    1 one_pos
  set Hc : ℝ := M.toReal / β + 1 with hHc
  have hHc0 : 0 < Hc := by positivity
  refine ⟨Hc, hHc0, fun v W s Rc hs hRc => ?_⟩
  obtain ⟨E', hE', hae⟩ := o1clip_core_ae_eq p hE hc hs v
  obtain ⟨hTm, hTmap⟩ := o1clip_map_T p hs v
  set z' := (t21r4Dil ⟨s, hs⟩ v).symm W
  set U : Set (Distribution p.d) := {g | ENNReal.ofReal Hc ≤ t21r4UnitCore p E' z' (Rc / s) 1 g}
  have hY := t131m_unitCore_aemeasurable p E' hE'.1 z' (Rc / s) 1
  have hmark : i11Law p U ≤ M / ENNReal.ofReal Hc := by
    refine (meas_ge_le_lintegral_div hY (by simpa using hHc0) ENNReal.ofReal_ne_top).trans ?_
    gcongr
    have := hM E' hE' z' (Rc / s) (div_pos hRc hs)
    simpa only [ENNReal.rpow_one] using this
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ {h | ¬ o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) ≤
      ENNReal.ofReal Hc} → h ∈ (fun h => s19NormalizedDilation p s (tlShift v h)) ⁻¹' U := by
    filter_upwards [hae W Rc] with h hh hbad
    simp only [not_le] at hbad
    rw [hh] at hbad
    exact hbad.le
  calc _ ≤ i11Law p ((fun h => s19NormalizedDilation p s (tlShift v h)) ⁻¹' U) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (fun h => s19NormalizedDilation p s (tlShift v h)) U :=
        Measure.le_map_apply hTm.aemeasurable U
    _ = i11Law p U := by rw [hTmap]
    _ ≤ M / ENNReal.ofReal Hc := hmark
    _ ≤ ENNReal.ofReal β := by
        rw [ENNReal.div_le_iff (by simpa using hHc0) ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_toReal hMtop.ne, ← ENNReal.ofReal_mul hβ.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hHc, mul_add, mul_one, mul_div_cancel₀ _ hβ.ne']
        linarith

end PositiveQMetric

#print axioms PositiveQMetric.o1clip_unitCore_unif
#print axioms PositiveQMetric.o1clip_core_ae_eq
#print axioms PositiveQMetric.o1clip_core_nullMeasurable
#print axioms PositiveQMetric.o1clip_coreTail
