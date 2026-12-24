import ChargeContinuity.SkelR
import ChargeContinuity.D4All
import ChargeContinuity.P4

/-!
# The class of regular points contains all contacts of the shifted geodesics

`main : StR2b d`: `StD4`(b) (`D4.closed`) and the Weyl rule on one event for all continuous functions (`B9.ae_weylMet`).

* `isRun_shift` (deterministic): let `M' = φ·M` with `1/X ≤ φ ≤ X`, let `Q` minimize `w·M'` in `U`, `w ≥ 1`, and let `w ≤ 1` on `B ⊆ U`. Then `Q` is in `B` a guarded path for `M` itself, with `K' = X²` and the length `X ∫ w ds_{M'}`.
* `weight_mem`: the field `h + f` is pinned again at `(0,1)`, so the weight is `e^{t(f - ∫fη)}`; it is in `[Λ⁻², Λ²]`. So `X = Λ²`, `K' = Λ⁴` (the quotient of the weights would give `Λ²`; for `Φ ∈ 𝒯` this makes no difference).
* `main`: `ν = .pin (pinA d)`, `ρ = 2`, `u = 1/10`, `N = N(p)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.R2b

variable {d : ℕ}

/-! ### One realization -/

section Det
variable {M : ExtMetric (Space d)} {U B : Set (Space d)} {w φ : Space d → ℝ} {Q : ℝ → Space d} {u v X : ℝ}

/-- **a minimizing path of the changed metric is a guarded path of the metric itself** -/
theorem isRun_shift (hM : Reg M) (hφ : Continuous φ) (hX : 1 ≤ X) (hφX : ∀ x, X⁻¹ ≤ φ x ∧ φ x ≤ X) (hw : ContinuousOn w U) (hw1 : ∀ x ∈ U, 1 ≤ w x) (hBU : B ⊆ U) (hwB : ∀ x ∈ B, w x ≤ 1)
    (hQ : IsMin (weylMet M φ) w U Q u v) : IsRun M B B (X * X) Q (fun q => X * (wlen (weylMet M φ) w Q u q).toReal) u v := by
  have hX0 : 0 < X := one_pos.trans_le hX
  have hpos : ∀ x, 0 < φ x := fun x => (inv_pos.2 hX0).trans_le (hφX x).1
  have hwp : ∀ x ∈ U, 0 < w x := fun x hx => one_pos.trans_le (hw1 x hx)
  have hM' : Reg (weylMet M φ) := hM.weyl hφ hpos
  have hQM : IsPath M Q u v := have h := (Tkt.weylMet_curve hM hφ hpos).1 ⟨hQ.curve, hQ.finite⟩; ⟨h.1, h.2⟩
  have hfin : ∀ {t : ℝ}, u ≤ t → t ≤ v → wlen (weylMet M φ) w Q u t ≠ ∞ := fun hut ht =>
    (A6.wlen_lt_top hM' hw (A7.isPath_sub hQ.toIsPath le_rfl hut ht) (hQ.mapsTo.mono_left (Icc_subset_Icc le_rfl ht))).ne
  have hadd : ∀ {q e : ℝ}, u ≤ q → q ≤ e → e ≤ v → wlen (weylMet M φ) w Q u q + wlen (weylMet M φ) w Q q e = wlen (weylMet M φ) w Q u e := fun hq hqe he =>
    A6.wlen_add hM' hw hwp hQ.toIsPath hQ.mapsTo le_rfl hq hqe he
  have hdiff : ∀ {q e : ℝ}, u ≤ q → q ≤ e → e ≤ v → ENNReal.ofReal (X * (wlen (weylMet M φ) w Q u e).toReal - X * (wlen (weylMet M φ) w Q u q).toReal) = ENNReal.ofReal X * wlen (weylMet M φ) w Q q e := fun {q e} hq hqe he => by
    have h2 := hfin (hq.trans hqe) he
    have h3 : wlen (weylMet M φ) w Q q e ≠ ∞ := ne_top_of_le_ne_top h2 (hadd hq hqe he ▸ le_add_self)
    rw [← mul_sub, ENNReal.ofReal_mul hX0.le, ← hadd hq hqe he, ENNReal.toReal_add (hfin hq (hqe.trans he)) h3, add_sub_cancel_left, ENNReal.ofReal_toReal h3]
  refine ⟨hQ.curve.1, isCurve_continuousOn hM hQM.curve, fun q hq e he hqe => ?_, fun q e hq hqe he _ => ⟨A7.isPath_sub hQM hq hqe he, ?_⟩, fun q e hq hqe he h1 h2 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin he.1 he.2) (hadd hq.1 hqe he.2 ▸ le_self_add)) hX0.le
  · have h1 := A7.isPath_sub hQM hq hqe he
    have h2 := A7.isPath_sub hQ.toIsPath hq hqe he
    have h3 : ENNReal.ofReal X⁻¹ * M.len Q q e ≤ (weylMet M φ).len Q q e := (A6.le_wlen h1 fun t _ => (hφX _).1).trans_eq (A7.wlen_eq hM hφ hpos h1)
    have h4 : (weylMet M φ).len Q q e ≤ wlen (weylMet M φ) w Q q e := by
      simpa using A6.le_wlen (c := 1) h2 fun t ht => hw1 _ (hQ.mapsTo ⟨hq.trans ht.1, ht.2.trans he⟩)
    rw [hdiff hq hqe he]
    calc M.len Q q e = ENNReal.ofReal X * (ENNReal.ofReal X⁻¹ * M.len Q q e) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hX0.le, mul_inv_cancel₀ hX0.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr; exact h3.trans h4
  · have h3 : wdist (weylMet M φ) w U (Q q) (Q e) ≤ intDist (weylMet M φ) B (Q q) (Q e) := by
      simpa using P4.wdist_le_mul (D := weylMet M φ) hBU one_pos hwB (Q q) (Q e)
    have h4 : intDist (weylMet M φ) B (Q q) (Q e) ≤ ENNReal.ofReal X * intDist M B (Q q) (Q e) := by
      rw [← A6.wdist_eq_intDist hM hφ hpos (eqOn_refl φ B)]
      exact P4.wdist_le_mul Subset.rfl hX0 (fun y _ => (hφX y).2) _ _
    rw [hdiff hq hqe he, P4.wdist_sub hM' hw hwp hQ hq hqe he, ENNReal.ofReal_mul hX0.le, mul_assoc]
    gcongr
    exact h3.trans h4

/-- the whole length -/
theorem len_shift_le {c : ℝ} (hX : 0 ≤ X) (hc : 0 ≤ c) (h : wlen M w Q u v ≤ ENNReal.ofReal c) : X * (wlen M w Q u v).toReal - X * (wlen M w Q u u).toReal ≤ X * c := by
  have h1 : 0 ≤ X * (wlen M w Q u u).toReal := mul_nonneg hX ENNReal.toReal_nonneg
  have h2 := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hc h) hX
  linarith

end Det

/-- the weight of the shifted field, which is pinned again -/
theorem weight_mem {η : PinDensity (Space d)} {f : C(Space d, ℝ)} {t Λ : ℝ} (ht : 0 < t) (hΛ : 1 ≤ Λ) (hf : ∀ x, Λ⁻¹ ≤ Real.exp (t * f x) ∧ Real.exp (t * f x) ≤ Λ) (x : Space d) :
    (Λ ^ 2)⁻¹ ≤ Real.exp (t * B9.wt η f 0 1 x) ∧ Real.exp (t * B9.wt η f 0 1 x) ≤ Λ ^ 2 := by
  have h0 : 0 < Λ := one_pos.trans_le hΛ
  have h1 : ∀ y, |f y| ≤ Real.log Λ / t := fun y => by
    rw [le_div_iff₀ ht, show |f y| * t = |t * f y| by rw [abs_mul, abs_of_pos ht, mul_comm], abs_le]
    refine ⟨?_, (Real.le_log_iff_exp_le h0).2 (hf y).2⟩
    rw [← Real.log_inv]; exact (Real.log_le_iff_le_exp (inv_pos.2 h0)).2 (hf y).1
  have h2 : |B9.wt η f 0 1 x| ≤ 2 * (Real.log Λ / t) := B9.abs_wt_le (F := univ) (fun y _ => h1 _) (fun y _ => h1 _) x (mem_univ x)
  have h3 : |t * B9.wt η f 0 1 x| ≤ Real.log (Λ ^ 2) := by
    rw [abs_mul, abs_of_pos ht, Real.log_pow]
    refine (mul_le_mul_of_nonneg_left h2 ht.le).trans_eq ?_
    push_cast; field_simp
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have h6 : 0 < Λ ^ 2 := by positivity
  refine ⟨?_, (Real.le_log_iff_exp_le h6).1 h5⟩
  rw [← Real.log_inv] at h4
  exact (Real.log_le_iff_le_exp (inv_pos.2 h6)).1 h4

/-! ### The step -/

variable [NeZero d]

theorem exists_depth {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) : ∃ N : ℝ, 1 ≤ N ∧ C * Real.exp (-(c * N)) ≤ p := by
  have h : Tendsto (fun N : ℝ => C * Real.exp (-(c * N))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  obtain ⟨N, h1, h2⟩ := ((eventually_ge_atTop (1 : ℝ)).and (h.eventually_le_const hp)).exists
  exact ⟨N, h1, h2⟩

/-- the numbers: margin and depth as one function of `Λ` -/
theorem numbers {c₁ C N U₀ : ℝ} {Φ : ℝ → ℝ} (hc : 0 < c₁) (hc1 : c₁ ≤ 1) (hC : 0 < C) (hN : 1 ≤ N) (hU : 1 ≤ U₀) (hΦ : InT Φ) : ∃ Ψ : ℝ → ℝ, InT Ψ ∧ ∀ Λ : ℝ, 1 ≤ Λ →
    1 / Ψ Λ ≤ c₁ / (Λ ^ 2 * Λ ^ 2) ∧ C * (Λ ^ 2 * Λ ^ 2) * (N + Real.log (Λ ^ 2 * U₀) + Real.log (1 / (1 / 10))) + Φ (Λ ^ 2 * Λ ^ 2) ≤ Ψ Λ := by
  have hX : InT fun Λ : ℝ => Λ ^ 2 := InT.id.pow 2
  have hK : InT fun Λ : ℝ => Λ ^ 2 * Λ ^ 2 := hX.mul hX
  have h1 : InT fun Λ : ℝ => (1 / c₁) * (Λ ^ 2 * Λ ^ 2) := hK.const_mul (one_le_one_div hc hc1)
  have h2 : InT fun Λ : ℝ => (C + 1) * ((Λ ^ 2 * Λ ^ 2) * (N + U₀ * Λ ^ 2 + 10)) :=
    (hK.mul (((InT.const hN).add (hX.const_mul hU)).add (InT.const (by norm_num)))).const_mul (by linarith)
  refine ⟨_, (h1.add h2).add (hΦ.comp hK), fun Λ hΛ => ?_⟩
  have e1 := h1.one_le Λ hΛ
  have e2 := h2.one_le Λ hΛ
  have e3 := (hΦ.comp hK).one_le Λ hΛ
  have e4 : 0 < Λ ^ 2 * Λ ^ 2 := by positivity
  have e5 : Real.log (Λ ^ 2 * U₀) ≤ U₀ * Λ ^ 2 := by rw [mul_comm]; exact Real.log_le_self (by positivity)
  have e6 : Real.log (1 / (1 / 10)) ≤ 10 := by rw [one_div_one_div]; exact Real.log_le_self (by norm_num)
  beta_reduce at e1 e2 e3
  constructor
  · rw [show c₁ / (Λ ^ 2 * Λ ^ 2) = 1 / ((1 / c₁) * (Λ ^ 2 * Λ ^ 2)) by field_simp]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have e7 : C * (Λ ^ 2 * Λ ^ 2) * (N + Real.log (Λ ^ 2 * U₀) + Real.log (1 / (1 / 10))) ≤ (C + 1) * ((Λ ^ 2 * Λ ^ 2) * (N + U₀ * Λ ^ 2 + 10)) := by
      rw [show (C + 1) * ((Λ ^ 2 * Λ ^ 2) * (N + U₀ * Λ ^ 2 + 10)) = (C + 1) * (Λ ^ 2 * Λ ^ 2) * (N + U₀ * Λ ^ 2 + 10) by ring]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) e4.le) (by linarith) ?_ (by positivity)
      have : 0 ≤ Real.log (Λ ^ 2 * U₀) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) hU)
      have : 0 ≤ Real.log (1 / (1 / 10)) := Real.log_nonneg (by norm_num)
      linarith
    linarith

/-- **`StR2b`** -/
theorem main (hd : 2 ≤ d) : Skel.StR2b d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h4⟩ := D4.closed hd K
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ a b => ⟨0, fun D β θ R hW _ _ _ _ _ _ φ => ⟨0, fun w₀ p' _ hw₀ U₀ p hU₀ hp => ?_⟩⟩⟩
  obtain ⟨c₁, hc₁, hc₁1, h4⟩ := h4 χ D a b β θ R hW
  obtain ⟨C, c, Φ, hC, hc, hΦ, h4⟩ := h4 (.pin (pinA d)) φ 2 two_pos
  obtain ⟨N, hN, hNp⟩ := exists_depth (C := C) hc hp
  obtain ⟨Ψ, hΨ, hnum⟩ := numbers hc₁ hc₁1 hC hN hU₀ hΦ
  refine ⟨Ψ, hΨ, fun Λ hΛ t ht Ω _ μ S => ?_⟩
  have := S.isProbabilityMeasure
  have ht0 := hW.pos_of_mem ht
  refine ((h4 S t ht N hN).le hNp).of_ae ?_
  filter_upwards [B9.ae_weylMet hW.fam (countable_singleton t) (by rintro _ rfl; exact ht0) (P4.isAdmissible_nf hd S (.pin (pinA d)))] with ω hω hD f hf Q u₁ u₂ hQ hcol hlen τ hτ h65 h95
  obtain ⟨hreg, hweyl⟩ := hω t rfl
  have hΛ2 : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hdm : dm D t (S.h ω) f = weylMet (D t (nf S (.pin (pinA d)) ω)).toExtMetric fun x => Real.exp (t * B9.wt (pinA d) f 0 1 x) := by
    rw [dm, dz, B9.pinF_addF _ _ _ _ one_pos]; exact hweyl _
  rw [hdm] at hQ hlen
  obtain ⟨hA, hB⟩ := hcol
  rw [abs_le] at hA hB
  have hball : Metric.ball (Q τ) (1 / 10) ⊆ platA d := fun y hy => by
    rw [mem_ball_iff_norm] at hy
    have e1 := norm_sub_norm_le y (Q τ)
    have e2 := norm_sub_norm_le (Q τ) y
    rw [norm_sub_rev] at e2
    rw [mem_platA]; constructor <;> linarith
  have hsub : platA d ⊆ annA d := fun y hy => by
    rw [mem_platA] at hy; rw [mem_annA]; constructor <;> linarith [hy.1, hy.2]
  have hrun := isRun_shift hreg (by fun_prop) hΛ2 (weight_mem (η := pinA d) ht0 hΛ hf) (A6.bdy_cont hw₀) hw₀.one_le (hball.trans hsub) (fun y hy => (hw₀.plateau y (hball hy)).le) hQ
  have hx2 : Q τ ∈ Metric.closedBall (0 : Space d) 2 := by rw [mem_closedBall_zero_iff]; linarith
  have e1 := norm_sub_norm_le (Q τ) (Q u₁)
  have e2 := norm_sub_norm_le (Q u₂) (Q τ)
  rw [norm_sub_rev] at e1
  have hreg' := (hD (Λ ^ 2 * Λ ^ 2) (one_le_mul_of_one_le_of_one_le hΛ2 hΛ2) (Q τ) hx2 (1 / 10) (by norm_num) (by norm_num) Q _ u₁ u₂ hrun (by linarith) (by linarith)).2 (Λ ^ 2 * U₀) (one_le_mul_of_one_le_of_one_le hΛ2 hU₀)
    (len_shift_le (by linarith) (by linarith) hlen) (mem_image_of_mem Q hτ)
  obtain ⟨n1, n2⟩ := hnum Λ hΛ
  exact ⟨by linarith, by linarith, hreg'.mono n1 (zero_le_one.trans (hΨ.one_le Λ hΛ)) n2⟩

end ChargeContinuity.R2b
