import ChargeContinuity.SkelCB
import ChargeContinuity.A6Defs
import ChargeContinuity.C10Tilt

/-!
# `StC11`, the deterministic half: the punctured distance under a similarity and under a bounded change of the field

* `wlen_dom`: if the pieces of `P'` have at most `c` times the `D`-length of the pieces of `P`, and `w' ≤ κw` along the paths, then the weighted length grows at most by the factor `cκ`.
* `punD_map`: the same for the punctured distance, under a map `T` which multiplies Euclidean distances by `ρ`; the punctures of size `a` become punctures of size `ρa`.
* `isPath_weyl`, `isPath_sim`: the hypothesis on paths for `D' = e^f·D`, `|f| ≤ log c`, and for `D'(Tx,Ty) = c D(x,y)`.
* `covX_le`: `C_X(x,z) ≤ C_{X_k}(x',z') + C` for `k ≤ 1`, if `0 < |x'-z'| ≤ r₁|x-z|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence LQGMetric.MetricGeometry
open NonposCharge (weylMet IsKernelRadius)
open NonposCharge.Proofs (covInt covInt_le_log covInt_nonneg covInt_add covInt_le log_sub_covInt_le exists_isKernelRadius)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal NNReal

namespace ChargeContinuity.C11

variable {d : ℕ}

/-! ### Weighted lengths -/

/-- the arclength measure is monotone in the lengths of the pieces -/
theorem arclength_le {Y Z : Type*} [EMetricSpace Y] [EMetricSpace Z] {P : ℝ → Y} {Q : ℝ → Z} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    (hQ : ContinuousOn Q (Icc a b)) (hLP : curveLength P a b ≠ ∞) (hLQ : curveLength Q a b ≠ ∞) {c : ℝ≥0}
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → curveLength Q s t ≤ c * curveLength P s t) : curveArclengthMeasure Q hab hQ hLQ ≤ c • curveArclengthMeasure P hab hP hLP := by
  have hsubP : ∀ {s t : ℝ}, a ≤ s → t ≤ b → curveLength P s t ≠ ∞ := fun hs ht => ne_top_of_le_ne_top hLP (curveLength_mono P hs ht)
  have hsubQ : ∀ {s t : ℝ}, a ≤ s → t ≤ b → curveLength Q s t ≠ ∞ := fun hs ht => ne_top_of_le_ne_top hLQ (curveLength_mono Q hs ht)
  set FP := curveArclengthClock P hab hP hLP with hFP
  set FQ := curveArclengthClock Q hab hQ hLQ with hFQ
  -- the difference of the two clocks is a clock
  let G : StieltjesFunction ℝ :=
    { toFun := fun t => c * FP t - FQ t
      mono' := by
        have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → c * FP s - FQ s ≤ c * FP t - FQ t := fun s hs t ht hst => by
          rw [hFP, hFQ, curveArclengthClock_on_interval P hab hP hLP hs, curveArclengthClock_on_interval P hab hP hLP ht, curveArclengthClock_on_interval Q hab hQ hLQ hs,
            curveArclengthClock_on_interval Q hab hQ hLQ ht, ← curveLength_add P hs.1 hst, ← curveLength_add Q hs.1 hst, ENNReal.toReal_add (hsubP le_rfl hs.2) (hsubP hs.1 ht.2),
            ENNReal.toReal_add (hsubQ le_rfl hs.2) (hsubQ hs.1 ht.2)]
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hsubP hs.1 ht.2)) (h s t hs.1 hst ht.2)
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h1
          linarith
        have e1 : ∀ t, FP t = FP (projIcc a b hab t) := fun t => by
          change variationOnFromTo P (Icc a b) a (projIcc a b hab t) = variationOnFromTo P (Icc a b) a (projIcc a b hab (projIcc a b hab t : ℝ)); rw [projIcc_val]
        have e2 : ∀ t, FQ t = FQ (projIcc a b hab t) := fun t => by
          change variationOnFromTo Q (Icc a b) a (projIcc a b hab t) = variationOnFromTo Q (Icc a b) a (projIcc a b hab (projIcc a b hab t : ℝ)); rw [projIcc_val]
        intro s t hst
        change c * FP s - FQ s ≤ c * FP t - FQ t
        rw [e1 s, e1 t, e2 s, e2 t]
        exact key _ (projIcc a b hab s).2 _ (projIcc a b hab t).2 (monotone_projIcc hab hst)
      right_continuous' := fun x => ((FP.right_continuous x).const_mul (c : ℝ)).sub (FQ.right_continuous x) }
  have h1 : c • FP = FQ + G := StieltjesFunction.ext fun t => by
    change (c : ℝ) * FP t = FQ t + (c * FP t - FQ t); ring
  have h2 : FQ.measure ≤ c • FP.measure := by
    rw [← StieltjesFunction.measure_smul, h1, StieltjesFunction.measure_add]; exact Measure.le_add_right le_rfl
  rw [curveArclengthMeasure, curveArclengthMeasure, ← Measure.restrict_smul]
  exact Measure.restrict_mono le_rfl h2

/-- the pieces of `P'` are at most `c` times as long as the pieces of `P` -/
structure Dom (D D' : ExtMetric (Space d)) (P P' : ℝ → Space d) (u v : ℝ) (c : ℝ≥0) : Prop where
  path : IsPath D' P' u v
  le : ∀ s t, u ≤ s → s ≤ t → t ≤ v → D'.len P' s t ≤ c * D.len P s t

theorem wlen_dom {D D' : ExtMetric (Space d)} {w w' : Space d → ℝ} {P P' : ℝ → Space d} {u v κ : ℝ} {c : ℝ≥0} (hκ : 0 ≤ κ) (hP : IsPath D P u v) (h : Dom D D' P P' u v c)
    (hw : ∀ s ∈ Icc u v, w' (P' s) ≤ κ * w (P s)) : wlen D' w' P' u v ≤ c * ENNReal.ofReal κ * wlen D w P u v := by
  rw [wlen, wlen, dite_eq_left h.path, dite_eq_left hP, NonposCharge.arcIntegral, NonposCharge.arcIntegral]
  have h1 := arclength_le (P := D.pt ∘ P) (Q := D'.pt ∘ P') hP.curve.1 hP.curve.2 h.path.curve.2 hP.finite h.path.finite h.le
  refine (lintegral_mono' h1 le_rfl).trans ?_
  change ∫⁻ s, ENNReal.ofReal (w' (P' s)) ∂((c : ℝ≥0∞) • curveArclengthMeasure (D.pt ∘ P) hP.curve.1 hP.curve.2 hP.finite) ≤ _
  rw [lintegral_smul_measure, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]
  refine mul_le_mul' le_rfl ?_
  have hmem : ∀ᵐ s ∂(curveArclengthMeasure (D.pt ∘ P) hP.curve.1 hP.curve.2 hP.finite), s ∈ Ioc u v := ae_restrict_mem measurableSet_Ioc
  refine lintegral_mono_ae (hmem.mono fun s hs => ?_)
  rw [← ENNReal.ofReal_mul hκ]
  exact ENNReal.ofReal_le_ofReal (hw s (Ioc_subset_Icc_self hs))

/-! ### The punctured distance -/

/-- **The punctured distance under a similarity `T` of ratio `ρ`.** -/
theorem punD_map {D D' : ExtMetric (Space d)} {w w' : Space d → ℝ} {F F' : Set (Space d)} {T : Space d → Space d} {z z' : Space d} {ρ a κ : ℝ} {c : ℝ≥0} (hκ : 0 < κ) (hc : 0 < c)
    (hT : ∀ x y, ‖T x - T y‖ = ρ * ‖x - y‖) (hρ : 0 < ρ) (hF : MapsTo T F F') (hP : ∀ P u v, IsPath D P u v → MapsTo P (Icc u v) F → Dom D D' P (T ∘ P) u v c)
    (hw : ∀ x ∈ F, x ∉ Metric.ball z (a / 2) → x ∉ Metric.ball z' (a / 2) → w' (T x) ≤ κ * w x) :
    punD D' w' F' (T z) (T z') (ρ * a) ≤ c * ENNReal.ofReal κ * punD D w F z z' a := by
  have hb : ∀ {q x : Space d}, x ∈ Metric.closedBall q a → T x ∈ Metric.closedBall (T q) (ρ * a) := fun {q x} hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    rw [hT]; exact mul_le_mul_of_nonneg_left hx hρ.le
  have hb' : ∀ {q x : Space d}, x ∉ Metric.ball q (a / 2) → T x ∉ Metric.ball (T q) (ρ * a / 2) := fun {q x} hx => by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx ⊢
    rw [hT, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx hρ.le
  have hct : (c : ℝ≥0∞) * ENNReal.ofReal κ ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  -- one path
  have key : ∀ x ∈ Metric.closedBall z a, ∀ y ∈ Metric.closedBall z' a, ∀ P u v, IsPath D P u v → MapsTo P (Icc u v) (F \ (Metric.ball z (a / 2) ∪ Metric.ball z' (a / 2))) → P u = x → P v = y →
      punD D' w' F' (T z) (T z') (ρ * a) ≤ c * ENNReal.ofReal κ * wlen D w P u v := by
    intro x hx y hy P u v h hm h0 h1
    have h2 := hP P u v h fun s hs => (hm hs).1
    have h3 : MapsTo (T ∘ P) (Icc u v) (F' \ (Metric.ball (T z) (ρ * a / 2) ∪ Metric.ball (T z') (ρ * a / 2))) := fun s hs =>
      ⟨hF (hm hs).1, fun h4 => h4.elim (hb' fun h5 => (hm hs).2 (Or.inl h5)) (hb' fun h5 => (hm hs).2 (Or.inr h5))⟩
    refine (iInf₂_le (T x) (hb hx)).trans ((iInf₂_le (T y) (hb hy)).trans ?_)
    have h4 := A6.wdist_le (w := w') h2.path h3
    rw [Function.comp_apply, Function.comp_apply, h0, h1] at h4
    exact h4.trans (wlen_dom hκ.le h h2 fun s hs => hw _ (hm hs).1 (fun h5 => (hm hs).2 (Or.inl h5)) fun h5 => (hm hs).2 (Or.inr h5))
  have h0 : (c : ℝ≥0∞) * ENNReal.ofReal κ ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 hc.ne') (ENNReal.ofReal_pos.2 hκ).ne'
  rw [← ENNReal.div_le_iff' h0 hct]
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_iInf₂ fun P u => le_iInf₂ fun v h => le_iInf₂ fun hm e0 => le_iInf fun e1 => ?_
  rw [ENNReal.div_le_iff' h0 hct]
  exact key x hx y hy P u v h hm e0 e1

/-! ### Paths for the changed metric -/

/-- `D' = e^f·D` with `e^f ≤ c` on `F`: the paths in `F` get longer at most by the factor `c` -/
theorem dom_weyl {D D' : ExtMetric (Space d)} (hD : Reg D) {f : Space d → ℝ} (hf : Continuous f) (hD' : ∀ x y, D' (x, y) = NonposCharge.weyl D (fun x => Real.exp (f x)) (x, y))
    {F : Set (Space d)} {c : ℝ≥0} (hc : ∀ x ∈ F, Real.exp (f x) ≤ c) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) (hm : MapsTo P (Icc u v) F) : Dom D D' P P u v c := by
  have hw : Continuous fun x => Real.exp (f x) := Real.continuous_exp.comp hf
  have e : D' = weylMet D fun x => Real.exp (f x) := ExtMetric.ext fun p => by
    rw [Tkt.weylMet_val hD hw (fun _ => Real.exp_pos _)]; exact hD' p.1 p.2
  subst e
  have h1 := (Tkt.weylMet_curve hD hw fun _ => Real.exp_pos _).2 ⟨hP.curve, hP.finite⟩
  refine ⟨⟨h1.1, h1.2⟩, fun s t hs hst ht => ?_⟩
  have h2 := A7.isPath_sub hP hs hst ht
  have h3 := (Tkt.len_weylMet_bounds (l := 0) hD hw (fun _ => Real.exp_pos _) h2.curve h2.finite (fun _ _ => (Real.exp_pos _).le) fun r hr => hc _ (hm ⟨hs.trans hr.1, hr.2.trans ht⟩)).2
  rwa [ENNReal.ofReal_coe_nnreal] at h3

/-- `D'(Tx,Ty) = c D(x,y)` -/
theorem dom_sim {D D' : ExtMetric (Space d)} {T : Space d → Space d} {c : ℝ≥0} (h : ∀ x y, D' (T x, T y) = c * D (x, y)) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) :
    Dom D D' P (T ∘ P) u v c := by
  let f : D.Space → D'.Space := fun p => D'.pt (T (D.val p))
  have hf : LipschitzWith c f := fun p q => (h (D.val p) (D.val q)).le
  have hl : ∀ s t, D'.len (T ∘ P) s t ≤ c * D.len P s t := fun s t => (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := D.pt ∘ P) (mapsTo_univ _ _)
  exact ⟨⟨⟨hP.curve.1, hf.continuous.comp_continuousOn hP.curve.2⟩, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hP.finite) (hl u v)⟩, fun s t _ _ _ => hl s t⟩

/-! ### The weights -/

theorem mul_div_cancel₀' {a b : ℝ} (hb : 0 < b) : b * (a / b) = a := by field_simp

theorem covX_nonneg (K : NoiseKernel d) (k : ℕ) (x z : Space d) (h : x ≠ z) : 0 ≤ covX K k x z := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have h0 : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hR0 : 0 < 2 * R := by linarith [hR.1]
  have ha : 0 < min (msh k) (‖x - z‖ / (2 * R)) := lt_min (msh_pos k) (by positivity)
  rw [covX, C10.covInt_zero_eq hR ha (min_le_left _ _)]
  · exact covInt_nonneg K _ ha (min_le_left _ _)
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hR0.le).trans_eq (mul_div_cancel₀' hR0)

/-- **The covariance under a similarity of bounded ratio**, starting depth `0` against `k ≤ 1` -/
theorem covX_le (K : NoiseKernel d) (r₁ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x z x' z' : Space d), k ≤ 1 → x ≠ z → x' ≠ z' → ‖x' - z'‖ ≤ r₁ * ‖x - z‖ → covX K 0 x z ≤ covX K k x' z' + C := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  have hR0 : 0 < 2 * R := by linarith [hR.1]
  have hlogR : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith [hR.1])
  set r := max r₁ 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  have hlr : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (2 * R) + Real.log (2 * r) + L / 2, by positivity, fun k x z x' z' hk hxz hxz' hle => ?_⟩
  have h0 : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have h0' : 0 < ‖x' - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz')
  have hle' : ‖x' - z'‖ ≤ r * ‖x - z‖ := hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  -- the upper bound
  have hu : covX K 0 x z ≤ Real.log (2 * R) + max 0 (Real.log (1 / ‖x - z‖)) := by
    have ha : 0 < min 1 (‖x - z‖ / (2 * R)) := lt_min one_pos (by positivity)
    rw [covX, msh_zero, C10.covInt_zero_eq hR ha (min_le_left _ _)]
    · exact covInt_le_log hR (sub_ne_zero.2 hxz) ha (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hR0.le).trans_eq (mul_div_cancel₀' hR0)
  have hnn := covX_nonneg K k x' z' hxz'
  have hm : 1 / 2 ≤ msh k := by
    have h3 : (2 : ℝ)⁻¹ ^ 1 ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    rw [msh]; linarith
  rcases le_total (Real.log (1 / ‖x - z‖)) 0 with h | h
  · rw [max_eq_left h] at hu; linarith
  rw [max_eq_right h] at hu
  rcases le_total (msh k) ‖x' - z'‖ with h1 | h1
  · -- `|x - z| ≥ 1/(2r)`
    have h2 : 1 / ‖x - z‖ ≤ 2 * r := by
      rw [div_le_iff₀ h0]; nlinarith
    have := Real.log_le_log (by positivity) h2
    linarith
  · -- the scales between `|x'-z'|` and `2^{-k}`
    have h2 := log_sub_covInt_le K hL0 (fun w => (hL w).2) x' z' h0' h1
    rw [show L * ‖x' - z'‖ ^ 2 / ‖x' - z'‖ ^ 2 / 2 = L / 2 by field_simp] at h2
    have h3 : covInt K (x' - z') ‖x' - z'‖ (msh k) ≤ covX K k x' z' := by
      set a := min ‖x' - z'‖ (‖x' - z'‖ / (2 * R)) with hadef
      have ha : 0 < a := lt_min h0' (by positivity)
      rw [covX, C10.covInt_zero_eq hR ha ((min_le_left _ _).trans h1), ← covInt_add K _ ha (min_le_left _ _) h1]
      · linarith [covInt_nonneg K (x' - z') ha (min_le_left _ _)]
      · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hR0.le).trans_eq (mul_div_cancel₀' hR0)
    have h4 : Real.log (1 / ‖x - z‖) ≤ Real.log (msh k / ‖x' - z'‖) + Real.log (2 * r) := by
      rw [← Real.log_mul (div_pos (msh_pos k) h0').ne' (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h0 h0']
      nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * r * ‖x - z‖)]
    linarith

/-- **The weights under a similarity of bounded ratio** -/
theorem Wb_le (K : NoiseKernel d) (r₁ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t β : ℝ), 0 ≤ t * β → ∀ (k : ℕ), k ≤ 1 → ∀ (T : Space d → Space d) (ρ : ℝ), 0 < ρ → ρ ≤ r₁ → (∀ x y, ‖T x - T y‖ = ρ * ‖x - y‖) →
    ∀ z z' x : Space d, x ≠ z → x ≠ z' → Wb K t β k (T z) (T z') (T x) ≤ Real.exp (t * β * C) * Wb K t β 0 z z' x := by
  obtain ⟨C, hC, h⟩ := covX_le K r₁
  refine ⟨2 * C, by positivity, fun t β htβ k hk T ρ hρ hρ1 hT z z' x hz hz' => ?_⟩
  have hne : ∀ {q}, x ≠ q → T x ≠ T q := fun {q} hq => by
    rw [← sub_ne_zero, ← norm_pos_iff, hT]; exact mul_pos hρ (norm_pos_iff.2 (sub_ne_zero.2 hq))
  have h1 : ∀ q, ‖T x - T q‖ ≤ r₁ * ‖x - q‖ := fun q => (hT x q).le.trans (mul_le_mul_of_nonneg_right hρ1 (norm_nonneg _))
  have h2 := h 0 x z (T x) (T z) zero_le_one hz (hne hz) (h1 z)
  have h3 := h k x z' (T x) (T z') hk hz' (hne hz') (h1 z')
  rw [Wb, Wb, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) htβ]

end ChargeContinuity.C11
