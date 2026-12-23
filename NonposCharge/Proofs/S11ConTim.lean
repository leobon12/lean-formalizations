import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S09StaA

/-!
# `prop:contract`, part 1: a binding bump stays binding under a small change of the weight (Step 3)

`admissible_change`: if `P` is `f`-admissible for `e^{ξh} · D`, then `P ∘ β⁻¹` is `f`-admissible for `D`, where `β(s) = ∫_0^s e^{-ξh(P(r))} dr`. The function `h ∘ P` is continuous on the whole interval, so the case distinction of the
text (the components of the set of times with `P(s) ∈ C_16 \ C°_1`) is not needed. `binding_tilt`: Step 3 of the proof, with free constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con

variable {d : ℕ}

theorem continuous_tilt (ξ : ℝ) {h : Space d → ℝ} (hh : Continuous h) : Continuous fun x => Real.exp (ξ * h x) := by fun_prop

theorem tilt_regular {ξ : ℝ} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {h : Space d → ℝ} (hh : Continuous h) : IsLocallyRegular (tiltMet ξ h D) :=
  weylMet_isLocallyRegular hD (continuous_tilt ξ hh) fun _ => Real.exp_pos _

theorem arclength_unit {Y : Type*} [EMetricSpace Y] {P : ℝ → Y} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ∞)
    (hu : ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b → curveLength P s s' = ENNReal.ofReal (s' - s)) :
    curveArclengthMeasure P hab hP hL = volume.restrict (Ioc a b) := by
  have hfin : IsFiniteMeasure (curveArclengthMeasure P hab hP hL) := ⟨by rw [curveArclengthMeasure_univ]; exact lt_top_iff_ne_top.2 hL⟩
  refine Measure.ext_of_Ioc _ _ fun s t _ => ?_
  have h1 : curveArclengthMeasure P hab hP hL (Ioc s t) = curveArclengthMeasure P hab hP hL (Ioc s t ∩ Ioc a b) := by
    rw [curveArclengthMeasure, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc), inter_assoc, inter_self]
  rw [h1, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
  rcases le_total (min t b) (max s a) with h | h
  · rw [Ioc_eq_empty (not_lt.2 h), measure_empty, measure_empty]
  · have h2 : max s a ∈ Icc a b := ⟨le_max_right _ _, h.trans (min_le_right _ _)⟩
    have h3 : min t b ∈ Icc a b := ⟨(le_max_right _ _).trans h, min_le_right _ _⟩
    rw [curveArclengthMeasure_Ioc _ _ _ _ h2 h3 h, Real.volume_Ioc]
    exact hu _ _ h2.1 h h3.2

/-- Where the parameter is the length, `∫_P w` is the time integral of `w ∘ P`. -/
theorem arcIntegral_unit {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞)
    (hu : ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b → X.len P s s' = ENNReal.ofReal (s' - s)) (w : Space d → ℝ) :
    arcIntegral X w P hP hL = ∫⁻ t in Ioc a b, ENNReal.ofReal (w (P t)) :=
  congrArg (fun μ => ∫⁻ t, ENNReal.ofReal (w (P t)) ∂μ) (arclength_unit (P := X.pt ∘ P) hP.1 hP.2 hL hu)

/-- The length for `X^{-h}`, `X = f`-weighted `D^h`, is the length for the `f`-weighted `D`. -/
theorem disc_tilt {ξ : ℝ} {f h : Space d → ℝ} (hf : Continuous f) (hh : Continuous h) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    discMet ξ f (tiltMet ξ h D) = tiltMet ξ h (discMet ξ f D) := by
  have hf' : Continuous fun x => Real.exp (-ξ * f x) := by fun_prop
  rw [discMet, tiltMet, tiltMet, discMet, weylMet_weylMet hD (continuous_tilt ξ hh) (fun _ => Real.exp_pos _) hf' fun _ => Real.exp_pos _,
    weylMet_weylMet hD hf' (fun _ => Real.exp_pos _) (continuous_tilt ξ hh) fun _ => Real.exp_pos _]
  simp only [mul_comm]

theorem tilt_tilt {ξ : ℝ} {g h : Space d → ℝ} (hg : Continuous g) (hh : Continuous h) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    tiltMet ξ h (tiltMet ξ g D) = tiltMet ξ (fun x => g x + h x) D := by
  rw [tiltMet, tiltMet, tiltMet, weylMet_weylMet hD (continuous_tilt ξ hg) (fun _ => Real.exp_pos _) (continuous_tilt ξ hh) fun _ => Real.exp_pos _]
  simp only [← Real.exp_add]
  congr 1; funext x; ring_nf

theorem tilt_zero (ξ : ℝ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : tiltMet ξ (fun _ => 0) D = D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [tiltMet]
  simp only [mul_zero, Real.exp_zero]
  rw [hD.weylMet_apply continuous_const (fun _ => one_pos), weyl_const D hD.isLength one_pos, ENNReal.ofReal_one, one_mul]

theorem tilt_neg {ξ : ℝ} {h : Space d → ℝ} (hh : Continuous h) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    tiltMet ξ (fun x => -h x) (tiltMet ξ h D) = D := by
  rw [tilt_tilt hh (h := fun x => -h x) hh.neg hD]
  simp only [add_neg_cancel]
  exact tilt_zero ξ hD

/-- The clock `β(s) = ∫_0^s ρ`. -/
theorem exists_clock {ρ : ℝ → ℝ} (hρ : Continuous ρ) {m M : ℝ} (hm : 0 < m) (h1 : ∀ r, m ≤ ρ r) (h2 : ∀ r, ρ r ≤ M) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ ∀ s s' : ℝ, s ≤ s' → m * (s' - s) ≤ e s' - e s ∧ e s' - e s ≤ M * (s' - s) ∧
      ENNReal.ofReal (e s' - e s) = ∫⁻ r in Ioc s s', ENNReal.ofReal (ρ r) := by
  have hi : ∀ s s' : ℝ, IntervalIntegrable ρ volume s s' := fun s s' => hρ.intervalIntegrable s s'
  set β : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, ρ r with hβ
  have hd : ∀ s s', β s' - β s = ∫ r in s..s', ρ r := fun s s' => intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have hlo : ∀ s s', s ≤ s' → m * (s' - s) ≤ β s' - β s := fun s s' h => by
    rw [hd]
    have := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := m)) (hi s s') fun r _ => h1 r
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hup : ∀ s s', s ≤ s' → β s' - β s ≤ M * (s' - s) := fun s s' h => by
    rw [hd]
    have := intervalIntegral.integral_mono_on h (hi s s') (intervalIntegrable_const (c := M)) fun r _ => h2 r
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hmono : StrictMono β := fun s s' h => by
    have := hlo s s' h.le
    have := mul_pos hm (sub_pos.2 h)
    linarith
  have hcont : Continuous β := intervalIntegral.continuous_primitive hi 0
  have h0 : β 0 = 0 := intervalIntegral.integral_same
  have hsurj : Function.Surjective β := by
    refine hcont.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hm)
      filter_upwards [eventually_ge_atTop 0] with s hs
      have := hlo 0 s hs
      simpa [h0] using this
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hm)
      filter_upwards [eventually_le_atBot 0] with s hs
      have := hlo s 0 hs
      rw [h0] at this
      simp only [id]; linarith
  refine ⟨hmono.orderIsoOfSurjective β hsurj, h0, fun s s' h => ⟨hlo s s' h, hup s s' h, ?_⟩⟩
  change ENNReal.ofReal (β s' - β s) = _
  rw [hd, intervalIntegral.integral_of_le h, ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (hi s s'))]
  exact Eventually.of_forall fun r => hm.le.trans (h1 r)

theorem mapsTo_symm (e : ℝ ≃o ℝ) (s s' : ℝ) : MapsTo e.symm (Icc s s') (Icc (e.symm s) (e.symm s')) :=
  fun _ ht => ⟨e.symm.monotone ht.1, e.symm.monotone ht.2⟩

/-- **Step 3**, the change of time. -/
theorem admissible_change {ξ : ℝ} {f h : Space d → ℝ} (hf : IsBump f) (hh : Continuous h) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D)
    {P : ℝ → Space d} {T : ℝ} (hP : IsAdmissible ξ f (tiltMet ξ h D) P T) {e : ℝ ≃o ℝ} (e0 : e 0 = 0)
    (he : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ T → ENNReal.ofReal (e s' - e s) = ∫⁻ r in Ioc s s', ENNReal.ofReal (Real.exp (ξ * -h (P r)))) :
    IsAdmissible ξ f D (P ∘ e.symm) (e T) := by
  have hDh := tilt_regular (ξ := ξ) hD hh
  have es0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, e0]
  have esT : e.symm (e T) = T := e.symm_apply_apply T
  have hsc : Continuous e.symm := e.symm.continuous
  refine ⟨hP.continuousOn.comp hsc.continuousOn ?_, ?_, ?_, ?_, ?_⟩
  · have := mapsTo_symm e 0 (e T); rwa [es0, esT] at this
  · rw [Function.comp_apply, es0]; exact hP.start
  · rw [Function.comp_apply, esT]; exact hP.stop
  · obtain ⟨s, hs, hPs⟩ := hP.meets
    exact ⟨e s, ⟨e0 ▸ e.monotone hs.1, e.monotone hs.2⟩, by rw [Function.comp_apply, e.symm_apply_apply]; exact hPs⟩
  · intro s s' h0 h1 h2 hmap
    have a0 : 0 ≤ e.symm s := es0 ▸ e.symm.monotone h0
    have a1 : e.symm s ≤ e.symm s' := e.symm.monotone h1
    have a2 : e.symm s' ≤ T := esT ▸ e.symm.monotone h2
    have hmap' : MapsTo P (Icc (e.symm s) (e.symm s')) (cbox 0 16 \ obox 0 1) := fun r hr => by
      have := hmap (x := e r) ⟨by simpa using e.monotone hr.1, by simpa using e.monotone hr.2⟩
      rwa [Function.comp_apply, e.symm_apply_apply] at this
    have hU := Bind.unitPath_of_admissible hP a0 a1 a2 hmap'
    have hL := hU.len_ne_top hf hDh
    have hcD := (weylMet_curve_iff hD (continuous_tilt ξ hh) (fun _ => Real.exp_pos _) P _ _).1 ⟨hU.curve, hL⟩
    refine ⟨⟨h1, hcD.1.2.comp hsc.continuousOn (mapsTo_symm e s s')⟩, ?_⟩
    have hre : (discMet ξ f D).len (P ∘ e.symm) s s' = (discMet ξ f D).len P (e.symm s) (e.symm s') := by
      have := eVariationOn.comp_eq_of_monotoneOn ((discMet ξ f D).pt ∘ P) e.symm (t := Icc s s') (e.symm.monotone.monotoneOn _)
      rw [OrderIso.image_Icc] at this
      exact this
    have hX := weylMet_isLocallyRegular hDh (Bind.continuous_wt (ξ := ξ) hf) fun _ => Real.exp_pos _
    have hXc := (weylMet_curve_iff hDh (Bind.continuous_wt (ξ := ξ) hf) (fun _ => Real.exp_pos _) P _ _).2 ⟨hU.curve, hL⟩
    have hback : discMet ξ f D = weylMet (discMet ξ f (tiltMet ξ h D)) fun x => Real.exp (ξ * -h x) := by
      rw [disc_tilt hf.continuous hh hD]
      exact (tilt_neg hh (weylMet_isLocallyRegular hD (Bind.continuous_wt (ξ := ξ) hf) fun _ => Real.exp_pos _)).symm
    rw [hre, hback]
    refine (weylMet_len hX (continuous_tilt ξ (h := fun x => -h x) hh.neg) (fun _ => Real.exp_pos _) P _ _ hXc.1 hXc.2).trans ?_
    refine (arcIntegral_unit hXc.1 hXc.2 hU.unit _).trans ?_
    rw [← he _ _ a0 a1 a2, e.apply_symm_apply, e.apply_symm_apply]

/-- **Step 3**: if `f` is `(c,b,e)`-binding for `(D,E)` and `|h| ≤ ε`, then `f` is `(c',b',e')`-binding for `(D^h,E^h)`. -/
theorem binding_tilt {ξ ε c b e c' b' e' : ℝ} (hξ : 0 < ξ) {f h : Space d → ℝ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E)
    (hh : Continuous h) (hε : ∀ x, |h x| ≤ ε) (H : IsBinding ξ f c b e D E) (hc' : c' ∈ Ioo (0 : ℝ) 1) (hb' : 0 < b')
    (hcc : Real.exp (ξ * ε) * Real.exp (ξ * ε) * c ≤ c') (hbb : Real.exp (ξ * ε) * b' ≤ b) (hee : Real.exp (ξ * ε) * e ≤ e') :
    IsBinding ξ f c' b' e' (tiltMet ξ h D) (tiltMet ξ h E) := by
  set M := Real.exp (ξ * ε) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hf := H.bump
  have hw : ∀ x, Real.exp (ξ * h x) ≤ M := fun x => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hε x)).2 hξ.le)
  refine ⟨hc', hb', (mul_pos hM0 H.eps_pos).trans_le hee, hf, fun P T hP tm tp htm htp => ?_⟩
  have hT : 0 ≤ T := by obtain ⟨s, hs, -⟩ := hP.meets; exact hs.1.trans hs.2
  -- the clock
  set ρ : ℝ → ℝ := fun r => Real.exp (ξ * -h (P (projIcc 0 T hT r))) with hρ
  have hρc : Continuous ρ := by
    have h1 : Continuous fun r : ℝ => P (projIcc 0 T hT r) :=
      hP.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun r => (projIcc 0 T hT r).2
    have := hh.comp h1
    exact Real.continuous_exp.comp (continuous_const.mul this.neg)
  have hρ1 : ∀ r, M⁻¹ ≤ ρ r := fun r => by
    rw [hM, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (abs_le.1 (hε _)).2) hξ.le
  have hρ2 : ∀ r, ρ r ≤ M := fun r => by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le)
    linarith [(abs_le.1 (hε (P (projIcc 0 T hT r)))).1]
  obtain ⟨β, β0, hβ⟩ := exists_clock hρc (inv_pos.2 hM0) hρ1 hρ2
  have hadm := admissible_change hf hh hD hP β0 fun s s' h0 h1 h2 => by
    rw [(hβ s s' h1).2.2]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [hρ, projIcc_of_mem hT (show r ∈ Icc 0 T from ⟨h0.trans hr.1.le, hr.2.trans h2⟩)]
  have s0 : β.symm 0 = 0 := by rw [β.symm_apply_eq, β0]
  have sT : β.symm (β T) = T := β.symm_apply_apply T
  have hdiff : ∀ s s', s ≤ s' → s' - s ≤ M * (β.symm s' - β.symm s) := fun s s' h => by
    simpa using (hβ _ _ (β.symm.monotone h)).2.1
  have hmemS : ∀ s, s ∈ {s | s ∈ Icc 0 (β T) ∧ (P ∘ β.symm) s ∈ tsupport f} ↔ β.symm s ∈ {s | s ∈ Icc 0 T ∧ P s ∈ tsupport f} := fun s => by
    have e1 : 0 ≤ s ↔ 0 ≤ β.symm s := by rw [← β.symm.le_iff_le (x := 0), s0]
    have e2 : s ≤ β T ↔ β.symm s ≤ T := by rw [← β.symm.le_iff_le (x := s), sT]
    simp only [mem_ofPred_eq, mem_Icc, Function.comp_apply, e1, e2]
  have hm' : IsLeast {s | s ∈ Icc 0 (β T) ∧ (P ∘ β.symm) s ∈ tsupport f} (β tm) :=
    ⟨(hmemS _).2 (by rw [β.symm_apply_apply]; exact htm.1), fun s hs => by simpa using β.monotone (htm.2 ((hmemS s).1 hs))⟩
  have hp' : IsGreatest {s | s ∈ Icc 0 (β T) ∧ (P ∘ β.symm) s ∈ tsupport f} (β tp) :=
    ⟨(hmemS _).2 (by rw [β.symm_apply_apply]; exact htp.1), fun s hs => by simpa using β.monotone (htp.2 ((hmemS s).1 hs))⟩
  have hdE := weylMet_isLocallyRegular hE (Bind.continuous_wt (ξ := ξ) hf) fun _ => Real.exp_pos _
  rcases H.alt _ _ hadm _ _ hm' hp' with ⟨s₁, s₂, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨s₁, s₂, h1, h2, h3, h4, h5, h6, h7⟩
  · refine Or.inl ⟨β.symm s₁, β.symm s₂, s0 ▸ β.symm.monotone h1, β.symm.strictMono h2, sT ▸ β.symm.monotone h3, h4, h5, ?_, ?_⟩
    · rw [disc_tilt hf.continuous hh hE]
      refine (intDist_weylMet_le_mul hdE (continuous_tilt ξ hh) (fun _ => Real.exp_pos _) hM0 (fun z _ => hw z) _ _).trans ?_
      refine (mul_le_mul' le_rfl h6).trans ?_
      rw [← ENNReal.ofReal_mul hM0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 := hdiff s₁ s₂ h2.le
      have k2 : 0 ≤ β.symm s₂ - β.symm s₁ := sub_nonneg.2 (β.symm.monotone h2.le)
      calc M * (c * (s₂ - s₁)) ≤ M * (c * (M * (β.symm s₂ - β.symm s₁))) := by have := H.c_mem.1; gcongr
        _ = M * M * c * (β.symm s₂ - β.symm s₁) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcc k2
    · have hlip : LipschitzWith M.toNNReal β := LipschitzWith.of_dist_le_mul fun s s' => by
        rw [Real.coe_toNNReal _ hM0.le, Real.dist_eq, Real.dist_eq]
        rcases le_total s s' with h | h
        · have := hβ s s' h
          rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 (β.monotone h)), abs_of_nonneg (sub_nonneg.2 h)]
          exact this.2.1
        · have := hβ s' s h
          rw [abs_of_nonneg (sub_nonneg.2 (β.monotone h)), abs_of_nonneg (sub_nonneg.2 h)]
          exact this.2.1
      have k1 := (hlip.lipschitzOnWith (s := {s | s ∈ Icc (β.symm s₁) (β.symm s₂) ∧ P s ∈ ringR})).hausdorffMeasure_image_le (d := 1) zero_le_one
      rw [hausdorffMeasure_real, ENNReal.rpow_one] at k1
      have k2 : {s | s ∈ Icc s₁ s₂ ∧ (P ∘ β.symm) s ∈ ringR} ⊆ β '' {s | s ∈ Icc (β.symm s₁) (β.symm s₂) ∧ P s ∈ ringR} := fun s hs =>
        ⟨β.symm s, ⟨mapsTo_symm β _ _ hs.1, hs.2⟩, β.apply_symm_apply s⟩
      have k3 := h7.trans ((measure_mono k2).trans k1)
      have hM1 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM0).ne'
      refine (ENNReal.mul_le_mul_iff_right hM1 ENNReal.ofReal_ne_top).1 (le_trans ?_ k3)
      rw [← ENNReal.ofReal_mul hM0.le]
      exact ENNReal.ofReal_le_ofReal hbb
  · refine Or.inr ⟨β.symm s₁, β.symm s₂, s0 ▸ β.symm.monotone h1, by simpa using β.symm.monotone h2, by simpa using β.symm.monotone h3,
      sT ▸ β.symm.monotone h4, h5, h6, ?_⟩
    refine (intDist_weylMet_le_mul hE (continuous_tilt ξ hh) (fun _ => Real.exp_pos _) hM0 (fun z _ => hw z) _ _).trans ?_
    refine (mul_le_mul' le_rfl h7).trans ?_
    rw [← ENNReal.ofReal_mul hM0.le]
    exact ENNReal.ofReal_le_ofReal hee

end NonposCharge.Proofs.Con
