import ChargeContinuity.C3Meas
import ChargeContinuity.C5

/-!
# `C6`, part 1: the objective under a change of the metric by a weight (deterministic)

* `mass_weyl`: `𝓜_{φD}(G) = ∫ φ d mass_D(G)`, `φ` positive and continuous, `w` continuous on `V`, `G` in `V`;
* `obj_le`: for two states with `E(x') = e^{tf}·E(x)`, `f = y_L`: `obj_{x'}(G) ≤ ∫ e^{tf} d mass_x(G) + e^{Cλ‖y‖}·(penalties of G at x)`;
* `g_le_of_F_le`: `F(x') ≤ e^a F(x)`, `a ≥ 0`, gives `g(x') ≤ g(x) + a`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg weylMet_curve len_weylMet)
open NonposCharge (weylMet)
open NonposCharge.Proofs (isCurve_continuousOn)
open NonposCharge.Proofs.Mean (Fld kf)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal RealInnerProductSpace

namespace ChargeContinuity.C6
variable {d : ℕ} {D : ExtMetric (Space d)} {w φ : Space d → ℝ} {P : ℝ → Space d} {u v : ℝ} {V : Set (Space d)}

/-! ### Paths and graphs -/

theorem isPath_weyl (hD : Reg D) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) : IsPath (weylMet D φ) P u v ↔ IsPath D P u v := by
  have h := weylMet_curve (P := P) (a := u) (b := v) hD hφ hpos
  exact ⟨fun h1 => ⟨(h.1 ⟨h1.curve, h1.finite⟩).1, (h.1 ⟨h1.curve, h1.finite⟩).2⟩, fun h1 => ⟨(h.2 ⟨h1.curve, h1.finite⟩).1, (h.2 ⟨h1.curve, h1.finite⟩).2⟩⟩

theorem isGr_weyl (hD : Reg D) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) {G : Gr d} (h : IsGr D V G) : IsGr (weylMet D φ) V G :=
  ⟨fun i => (isPath_weyl hD hφ hpos).2 (h.path i), h.cont, h.sub, h.conn⟩

/-- the arclength of `φ·D` -/
theorem al_weyl (hD : Reg D) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) (h : IsPath D P u v) (h' : IsPath (weylMet D φ) P u v) :
    C3.al h' = (C3.al h).withDensity fun s => ENNReal.ofReal (φ (P s)) := by
  have hI : ∀ s t, u ≤ s → s ≤ t → t ≤ v → ((C3.al h).withDensity fun s => ENNReal.ofReal (φ (P s))) (Ioc s t) = (weylMet D φ).len P s t := fun s t hs hst ht => by
    have h1 := A7.isPath_sub h hs hst ht
    have h2 : C3.al h1 = (C3.al h).restrict (Ioc s t) := NonposCharge.Proofs.arclengthMeasure_sub h.curve.1 h.curve.2 h.finite hs hst ht h1.curve.2 h1.finite
    rw [withDensity_apply _ measurableSet_Ioc, ← h2, len_weylMet hD hφ hpos h1.curve h1.finite]; rfl
  have h0 : ((C3.al h).withDensity fun s => ENNReal.ofReal (φ (P s))).restrict (Ioc u v) = (C3.al h).withDensity fun s => ENNReal.ofReal (φ (P s)) := by
    rw [restrict_withDensity measurableSet_Ioc, C3.al_restrict]
  have hfin : IsFiniteMeasure ((C3.al h).withDensity fun s => ENNReal.ofReal (φ (P s))) := ⟨by
    rw [← h0, Measure.restrict_apply_univ, hI u v le_rfl h.curve.1 le_rfl]; exact lt_top_iff_ne_top.2 h'.finite⟩
  exact (C3.arclen_unique h' h0 hI).symm

theorem aemeasurable_al (hD : Reg D) (h : IsPath D P u v) : AEMeasurable P (C3.al h) := by
  rw [← C3.al_restrict]
  exact ((isCurve_continuousOn hD h.curve).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc

theorem aemeasurable_comp_al (hD : Reg D) (h : IsPath D P u v) (hw : ContinuousOn w V) (hV : MapsTo P (Icc u v) V) : AEMeasurable (fun s => ENNReal.ofReal (w (P s))) (C3.al h) := by
  rw [← C3.al_restrict]
  exact (((hw.comp (isCurve_continuousOn hD h.curve) hV).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal

/-- the integral of a continuous function against the measure of a path -/
theorem lintegral_pathMeas (hD : Reg D) (h : IsPath D P u v) (hw : ContinuousOn w V) (hV : MapsTo P (Icc u v) V) {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂pathMeas D w P u v = ∫⁻ s, F (P s) * ENNReal.ofReal (w (P s)) ∂C3.al h := by
  rw [C3.pathMeas_eq, lintegral_map' hF.aemeasurable (C3.aemeasurable_tm hD h), C3.tm_eq h]
  refine (lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_comp_al hD h hw hV) (hF.comp_aemeasurable (aemeasurable_al hD h))).trans ?_
  exact lintegral_congr fun s => mul_comm _ _

theorem pathMeas_weyl (hD : Reg D) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) (h : IsPath D P u v) (hw : ContinuousOn w V) (hV : MapsTo P (Icc u v) V) :
    pathMeas (weylMet D φ) w P u v univ = ∫⁻ x, ENNReal.ofReal (φ x) ∂pathMeas D w P u v := by
  have h' := (isPath_weyl hD hφ hpos).2 h
  rw [lintegral_pathMeas hD h hw hV (by fun_prop), ← lintegral_one, lintegral_pathMeas (hD.weyl hφ hpos) h' hw hV measurable_const, al_weyl hD hφ hpos h h',
    lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_comp_al hD h hφ.continuousOn (mapsTo_univ _ _)) (by simpa using aemeasurable_comp_al hD h hw hV)]
  simp

theorem lintegral_mass (G : Gr d) (F : Space d → ℝ≥0∞) : ∫⁻ x, F x ∂G.mass D w = ∑ i, ∫⁻ x, F x ∂pathMeas D w (G.P i) (G.u i) (G.v i) := by
  rw [Gr.mass, lintegral_finsetSum_measure]

theorem mapsTo_of_isGr {G : Gr d} (h : IsGr D V G) (i : Fin G.n) : MapsTo (G.P i) (Icc (G.u i) (G.v i)) V := fun _ hs => h.sub (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩)

/-- **the weighted length for the metric `φ·D`** -/
theorem mass_weyl (hD : Reg D) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) (hw : ContinuousOn w V) {G : Gr d} (h : IsGr D V G) :
    G.mass (weylMet D φ) w univ = ∫⁻ x, ENNReal.ofReal (φ x) ∂G.mass D w := by
  rw [lintegral_mass, Gr.mass, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => pathMeas_weyl hD hφ hpos (h.path i) hw (mapsTo_of_isGr h i)

/-- the measure of a graph lives on `V` -/
theorem mass_compl (hD : Reg D) {G : Gr d} (h : IsGr D V G) (hV : MeasurableSet V) : G.mass D w Vᶜ = 0 := by
  rw [Gr.mass, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C3.pathMeas_inter hD (h.path i) hV.compl hV (mapsTo_of_isGr h i), compl_inter_self, measure_empty]

/-! ### The capped logarithm -/

theorem min_facts {Q : Par d} (hl : 0 ≤ Q.lam) (x : St d) : 0 < (min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap))).toReal ∧ min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := by
  have h1 : min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  exact ⟨ENNReal.toReal_pos (lt_min (two_pos.trans_le (Q.two_le_F hl x)) (ENNReal.ofReal_pos.2 (Real.exp_pos _))).ne' h1, h1⟩

theorem g_le_of_F_le {Q : Par d} (hl : 0 ≤ Q.lam) {x x' : St d} {a : ℝ} (ha : 0 ≤ a) (h : Q.F x' ≤ ENNReal.ofReal (Real.exp a) * Q.F x) : Q.g x' ≤ Q.g x + a := by
  obtain ⟨h1, h2⟩ := min_facts hl x
  obtain ⟨h1', h2'⟩ := min_facts hl x'
  have h3 : min (Q.F x') (ENNReal.ofReal (Real.exp Q.cap)) ≤ ENNReal.ofReal (Real.exp a) * min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) := by
    rw [mul_min]
    refine min_le_min h ?_
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ha))
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h4
  rw [Par.g, Par.g]
  refine (Real.log_le_log h1' h4).trans ?_
  rw [Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp, add_comm]

/-- `g ≤ log F` where `F < ∞` -/
theorem g_le_log {Q : Par d} (hl : 0 ≤ Q.lam) {x : St d} {c : ℝ} (hc : 0 < c) (h : Q.F x ≤ ENNReal.ofReal c) : Q.g x ≤ Real.log c := by
  refine Real.log_le_log (min_facts hl x).1 ?_
  exact ENNReal.toReal_le_of_le_ofReal hc.le ((min_le_left _ _).trans h)

/-- below the cap `g = log F` -/
theorem g_eq_log {Q : Par d} {x : St d} (h : Q.g x < Q.cap) : Q.g x = Real.log (Q.F x).toReal := by
  rw [Par.g, min_eq_left (Q.lt_exp_of_g_lt le_rfl h).le]

/-! ### The objective after a shift -/

variable [NeZero d] {K : NoiseKernel d}

/-- the penalty part of the objective -/
def pens (Q : Par d) (x : St d) (A : Set (Space d)) : ℝ≥0∞ := ∑ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i x.2 A).toReal))

omit [NeZero d] in
theorem obj_eq (Q : Par d) (x : St d) (G : Gr d) : Q.obj x G = G.mass (Q.E x) Q.w univ + pens Q x G.im := rfl

omit [NeZero d] in
theorem pens_ne_top (Q : Par d) (x : St d) (A : Set (Space d)) : pens Q x A ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

omit [NeZero d] in
/-- `|v_L(x)| ≤ √L ‖v‖` -/
theorem abs_kf_le (K : NoiseKernel d) (v : WhiteNoiseIndex d) (L : ℕ) (x : Space d) : |kf K v L x| ≤ √L * ‖v‖ := by
  rw [NonposCharge.Proofs.Mean.kf_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [NonposCharge.Proofs.norm_bandKer K (Nat.cast_nonneg _), sub_zero, mul_comm]
  gcongr
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.log_two_lt_d9.le.trans (by norm_num))

/-- **the good event at a state `x₀`**: the metric is regular, and the Weyl rule holds for every continuous function -/
structure WeylAll (Q : Par d) (x : St d) : Prop where
  reg : Reg (Q.E x)
  weyl : ∀ f : C(Space d, ℝ), (Q.D (addF x.1 f)).toExtMetric = weylMet (Q.E x) fun z => Real.exp (Q.t * f z)

variable {Q : Par d} {x : St d}

omit [NeZero d] in
/-- two shifted states -/
theorem E_shift (h : WeylAll Q x) (L : ℕ) (v v' : WhiteNoiseIndex d) :
    Reg (Q.E (addSt K v L x)) ∧ Q.E (addSt K v' L x) = weylMet (Q.E (addSt K v L x)) fun z => Real.exp (Q.t * kf K (v' - v) L z) := by
  have hc : ∀ v : WhiteNoiseIndex d, Continuous fun z => Real.exp (Q.t * kf K v L z) := fun v => by fun_prop
  have h1 : ∀ v : WhiteNoiseIndex d, Q.E (addSt K v L x) = weylMet (Q.E x) fun z => Real.exp (Q.t * kf K v L z) := fun v => h.weyl (kf K v L)
  refine ⟨h1 v ▸ h.reg.weyl (hc v) fun _ => Real.exp_pos _, ?_⟩
  rw [h1 v, h1 v', Tkt.weylMet_mul h.reg (hc v) (fun _ => Real.exp_pos _) (hc _) fun _ => Real.exp_pos _]
  congr 1; funext z
  rw [← Real.exp_add, ← mul_add, NonposCharge.Proofs.Mean.kf_apply, NonposCharge.Proofs.Mean.kf_apply, NonposCharge.Proofs.Mean.kf_apply, inner_sub_left, sub_add_cancel]

omit [NeZero d] in
/-- **the objective of a fixed graph after a shift** -/
theorem obj_shift {C : ℝ} (hC : C5.LipC K C) (h : WeylAll Q x) (hl : 0 ≤ Q.lam) (hw : ContinuousOn Q.w (V3 d)) (L : ℕ) (v v' : WhiteNoiseIndex d) {G : Gr d}
    (hG : IsGr (Q.E (addSt K v L x)) (V3 d) G) :
    IsGr (Q.E (addSt K v' L x)) (V3 d) G ∧ Q.obj (addSt K v' L x) G ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp (Q.t * kf K (v' - v) L z)) ∂G.mass (Q.E (addSt K v L x)) Q.w + ENNReal.ofReal (Real.exp (C * Q.lam * ‖v' - v‖)) * pens Q (addSt K v L x) G.im := by
  obtain ⟨h1, h2⟩ := E_shift (K := K) h L v v'
  have hc : Continuous fun z => Real.exp (Q.t * kf K (v' - v) L z) := by fun_prop
  refine ⟨h2 ▸ isGr_weyl h1 hc (fun _ => Real.exp_pos _) hG, ?_⟩
  rw [obj_eq, h2, mass_weyl h1 hc (fun _ => Real.exp_pos _) hw hG]
  exact add_le_add le_rfl (C5.sum_exp_le hC Q hl x G.im v' v L L)

/-- **`g` is Lipschitz** on `state + 𝓗` -/
theorem g_lip {C : ℝ} (hC0 : 0 < C) (hC : C5.LipC K C) (h : WeylAll Q x) (ht : 0 < Q.t) (hl : 0 ≤ Q.lam) (hw : ContinuousOn Q.w (V3 d)) (L : ℕ) (v v' : WhiteNoiseIndex d) :
    Q.g (addSt K v' L x) ≤ Q.g (addSt K v L x) + (Q.t * √L + C * Q.lam) * ‖v' - v‖ := by
  have ha : 0 ≤ (Q.t * √L + C * Q.lam) * ‖v' - v‖ := by positivity
  refine g_le_of_F_le hl ha ?_
  have h0 : ENNReal.ofReal (Real.exp ((Q.t * √L + C * Q.lam) * ‖v' - v‖)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [Par.F, Par.F, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun G => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hG => ?_
  obtain ⟨hG', ho⟩ := obj_shift hC h hl hw L v v' hG
  refine (iInf₂_le G hG').trans (ho.trans ?_)
  rw [obj_eq, mul_add]
  refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  · rw [← setLIntegral_univ, ← setLIntegral_const]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := (le_abs_self _).trans (abs_kf_le K (v' - v) L z)
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    have h3 : 0 ≤ C * Q.lam * ‖v' - v‖ := by positivity
    linarith
  · have h3 : 0 ≤ Q.t * √L * ‖v' - v‖ := by positivity
    linarith

end ChargeContinuity.C6
