import ChargeContinuity.SkelC
import ChargeContinuity.SkelCB
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Section 3, derivations, part 2 (the statements of the steps are hypotheses)

`c11h_of`: the halving step from `StC8`, `StC9`, `StC10`, `StC11t`, `StC11q`. `exists_weight`: the weight exists. `c11_of`: `StC11` from the halving step, with two facts of Part B (`NeedFin`, `NeedLow`), which `SkelCJoin3.lean` gets from `StB2`, `StB6`, `StB7`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open NonposCharge.Proofs.Mean (Fld lev kf hypInt)
open HigherDimLFPP.Perc (Zd)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelC
open Skel Skel.Sec3
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem prod_cond_le {μ ν : Measure (Space d)} [SFinite μ] [SFinite ν] {s t : Set (Space d)} {a : ℝ≥0∞} (h1 : a ≤ μ s) (h2 : a ≤ ν t) (A : Set (Space d × Space d)) :
    ((μ[|s]).prod (ν[|t])) A ≤ a⁻¹ * a⁻¹ * ((μ.restrict s).prod (ν.restrict t)) A := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  gcongr

omit [NeZero d] in
/-- the size of the bound: `A = τ₀ e^{D_* m} m` is fixed, `log R` is large -/
theorem size_le {A B M R q : ℝ} (hM0 : 0 < M) (hR : 1 ≤ R) (hB : M * B ≤ 1 / 4) (h2 : 4 * A ^ 2 ≤ Real.log R) (h3 : 2 * Real.log (8 * M) ≤ Real.log R) (hq : q = A * √(Real.log R)) :
    M * (2 * Real.exp q + R * B) ≤ R / 2 := by
  have hR0 : 0 < R := by linarith
  have hS0 : 0 ≤ Real.log R := (by positivity : (0 : ℝ) ≤ 4 * A ^ 2).trans h2
  have h1 : 2 * A ≤ √(Real.log R) := Real.le_sqrt_of_sq_le (by linarith [show (2 * A) ^ 2 = 4 * A ^ 2 by ring])
  have h4 : q ≤ Real.log R / 2 := by
    have h5 := Real.mul_self_sqrt hS0
    have h6 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log R))
    rw [hq]; linarith
  have h5 : 8 * M ≤ Real.exp (Real.log R / 2) := (Real.log_le_iff_le_exp (by positivity)).1 (by linarith)
  have h6 : Real.exp (Real.log R / 2) * Real.exp (Real.log R / 2) = R := by rw [← Real.exp_add, add_halves, Real.exp_log hR0]
  have h7 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hM0.le
  have h8 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (Real.log R / 2)).le
  have h9 := mul_le_mul_of_nonneg_left hB hR0.le
  linarith [show M * (2 * Real.exp q + R * B) = 2 * (M * Real.exp q) + R * (M * B) by ring]

/-- **From the unnormalized to the normalized edge law**: `P(edge law > R) ≤ P(a mass is ≤ a') + a'^{-2} E μ⊗μ'(…)`. -/
theorem up_of_unnormalized {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β t R a' B p₁ : ℝ} (ha' : 0 < a') (hB0 : 0 ≤ B) (hp : 0 ≤ p₁) (hB : a'⁻¹ * a'⁻¹ * B ≤ p₁ / 2)
    (hq : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' →
      Off P (p₁ / 4) fun ω => ENNReal.ofReal a' < chaosK S β 0 ω (sball 0 (0 : Zd d)) ∧ ENNReal.ofReal a' < chaosK S β k' ω (sball k' i'))
    (key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' →
      ∫⁻ ω, (((chaosK S β 0 ω).restrict (sball 0 0)).prod ((chaosK S β k' ω).restrict (sball k' i')))
        {p | ENNReal.ofReal R < intDist (D t (S.Hfine ω)).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) p.1 p.2} ∂P ≤ ENNReal.ofReal B) : Up K χ D β {t} R p₁ := by
  intro Ω _ P S k' i' he
  have := S.whiteNoise.isProbabilityMeasure
  have hsf : ∀ k ω, SFinite (chaosK S β k ω) := fun k ω => by
    have : IsLocallyFiniteMeasure (chaosK S β k ω) := LBMHigherDim.isLocallyFiniteMeasure_vagueLim _
    infer_instance
  have := hsf 0
  have := hsf k'
  have hsf' : ∀ k (i : Zd d) ω, SFinite (smeas S β k i ω) := fun k i ω => by
    have := hsf k ω
    unfold smeas ProbabilityTheory.cond; infer_instance
  have := hsf' k' i'
  have key := key S k' i' he
  obtain ⟨E, hE, hEp, hEq⟩ := (hq S k' i' he).exists_measurable
  set a : ℝ≥0∞ := ENNReal.ofReal a' with ha
  have hpw : ∀ ω, ((smeas S β 0 0 ω).prod (smeas S β k' i' ω)) (dear S χ D {t} R 0 0 ω) ≤
      a⁻¹ * a⁻¹ * (((chaosK S β 0 ω).restrict (sball 0 0)).prod ((chaosK S β k' ω).restrict (sball k' i')))
        {p | ENNReal.ofReal R < intDist (D t (S.Hfine ω)).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) p.1 p.2} + Eᶜ.indicator 1 ω := fun ω => by
    have hset : dear S χ D {t} R 0 0 ω = {p | ENNReal.ofReal R < intDist (D t (S.Hfine ω)).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) p.1 p.2} := by
      ext p; simp only [dear, mem_singleton_iff, exists_eq_left, ecost_zero]
    rw [hset]
    by_cases hω : ω ∈ E
    · obtain ⟨h1, h2⟩ := hEq ω hω
      exact (prod_cond_le h1.le h2.le _).trans le_self_add
    · rw [indicator_of_mem (show ω ∈ Eᶜ from hω)]
      refine le_trans ?_ le_add_self
      refine (measure_mono (subset_univ _)).trans ?_
      rw [← univ_prod_univ, Measure.prod_prod]
      have h3 : ∀ (μ : Measure (Space d)) (s : Set (Space d)), (μ[|s]) univ ≤ 1 := fun μ s => by
        rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]; exact ENNReal.inv_mul_le_one _
      exact mul_le_one' (h3 _ _) (h3 _ _)
  refine (lintegral_mono hpw).trans ?_
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 ha').ne'
  have hat : a⁻¹ * a⁻¹ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0) (ENNReal.inv_ne_top.2 ha0)
  rw [lintegral_add_right _ (measurable_one.indicator hE.compl), lintegral_const_mul' _ _ hat, lintegral_indicator_one hE.compl]
  refine (add_le_add (mul_le_mul_right key _) hEp).trans ?_
  have h12 : a⁻¹ * a⁻¹ = ENNReal.ofReal (a'⁻¹ * a'⁻¹) := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos ha']
  rw [h12, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- **The halving step from `StC8`, `StC9`, `StC10`, the transfer and the masses.** Order: `a'` (masses), `r` (failure of the punctured distance), `M`, `a₀` (transfer), `τ₀`, `ε`, `m`, then `S₀`. -/
theorem c11h_of (h8 : StC8 d) (h9 : StC9 d) (h10 : StC10 d) (ht : StC11t d) (hq : StC11q d) : StC11h d := by
  intro hd K
  obtain ⟨ps8, hps8, h8⟩ := h8 hd K
  obtain ⟨ps9, hps9, h9⟩ := h9 hd K
  obtain ⟨pst, hpst, ht⟩ := ht hd K
  refine ⟨min ps8 (min ps9 pst), lt_min hps8 (lt_min hps9 hpst), fun Y hY hp0 hp1 => ?_⟩
  obtain ⟨Ds, C8, hDs, hC8, h8⟩ := h8 Y hY (hp0.trans (min_le_left _ _)) (hp1.trans (min_le_left _ _))
  obtain ⟨τs, c, C9, hτs, hc, hC9, h9⟩ := h9 Y hY (hp0.trans ((min_le_right _ _).trans (min_le_left _ _))) (hp1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C10, hC10, h10⟩ := h10 hd K Y.β hY.beta_pos.le hY.beta_lt
  have hp1' := hY.p₁_pos
  obtain ⟨a', ha', hq⟩ := hq hd K Y.β hY.beta_pos.le hY.beta_lt (Y.p₁ / 4) (by positivity)
  set r : ℝ := a' ^ 2 * Y.p₁ / (2 * C10) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨M, a₀, hM, ha₀, ht⟩ := ht Y hY (hp0.trans ((min_le_right _ _).trans (min_le_right _ _))) (hp1.trans ((min_le_right _ _).trans (min_le_right _ _))) (r / 2) (by positivity)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  set τ₀ : ℝ := min τs (1 / 16) with hτ
  have hτ0 : 0 < τ₀ := lt_min hτs (by norm_num)
  obtain ⟨m₀, hm₀, h8⟩ := h8 (τ₀ * r / 8) τ₀ (by positivity) hτ0 ((min_le_right _ _).trans_lt (by norm_num))
  -- the choice of `m`
  have e1 : ∀ᶠ m : ℕ in atTop, C8 / √m < τ₀ * r / 8 := by
    have : Tendsto (fun m : ℕ => C8 / √(m : ℝ)) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C8
    exact this.eventually_lt_const (by positivity)
  have e2 : ∀ᶠ m : ℕ in atTop, C9 * Real.exp (-(c * m)) < min (r / 4) (1 / (4 * M)) := by
    have h1 : Tendsto (fun m : ℕ => Real.exp (-(c * m))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    have h2 := h1.const_mul C9
    rw [mul_zero] at h2
    exact h2.eventually_lt_const (by positivity)
  obtain ⟨m, hm1, hm2, hm⟩ := (e1.and (e2.and (eventually_ge_atTop m₀))).exists
  obtain ⟨S₀, hS₀, h8⟩ := h8 m hm
  set A : ℝ := τ₀ * Real.exp (Ds * m) * m with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max S₀ (max (4 * A ^ 2) (2 * Real.log (8 * M))), fun t htI R hR hup hSR => ?_⟩
  have hS1 := (le_max_left _ _).trans hSR
  have hS2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hSR
  have hS3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hSR
  obtain ⟨T, hT, h8⟩ := h8 t htI R hR hup hS1
  set lam : ℝ := Real.exp (Ds * m) * √(Real.log R) with hlam
  set cc : ℝ := 2 * Real.exp (τ₀ * (lam * m)) + C9 * R * Real.exp (-(c * m)) with hcc
  have hR0 : 0 < R := by linarith
  have hcc0 : 0 ≤ cc := by positivity
  have hbd : M * cc ≤ R / 2 := by
    have h1 : M * (C9 * Real.exp (-(c * m))) ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left (hm2.le.trans (min_le_right _ _)) hM0.le).trans_eq ?_
      field_simp
    have h2 := size_le (q := τ₀ * (lam * m)) hM0 hR h1 hS2 hS3 (by rw [hlam, hA]; ring)
    rw [hcc, show C9 * R * Real.exp (-(c * m)) = R * (C9 * Real.exp (-(c * m))) by ring]; exact h2
  -- the two centres
  have hroot : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P (r / 2) fun ω => ∀ a'' ∈ Ioc (0 : ℝ) (1 / 16),
      punD (Y.D t (S.Hfine ω)).toExtMetric (Wb K t Y.β 0 (T.z 0) (T.z 1)) (V3c d) (T.z 0) (T.z 1) a'' ≤ ENNReal.ofReal cc := fun {Ω _ P} S => by
    have g1 := h8 S
    have g2 := h9 t htI R hR hup m (hm₀.trans hm) τ₀ hτ0 (min_le_left _ _) T hT S
    refine ((g1.and g2 (by positivity) (by positivity)).le ?_).mono ?_
    · have h3 : (τ₀ * r / 8 + C8 / √m) / τ₀ ≤ r / 4 := by
        rw [div_le_iff₀ hτ0]; linarith
      linarith [hm2.le.trans (min_le_left _ _)]
    · rintro ω ⟨⟨G, hG, hGm, x, hx⟩, h4⟩ a'' ha''
      refine (h4 G hG x hx a'' ha'').trans ?_
      rw [hcc, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hGm le_rfl
  have h13 : a'⁻¹ * a'⁻¹ * (C10 * r) ≤ Y.p₁ / 2 := le_of_eq (by rw [hr]; field_simp)
  refine @up_of_unnormalized d _ K Y.χ Y.D Y.β t (R / 2) a' (C10 * r) Y.p₁ ha' (by positivity) hp1'.le h13 ?_ ?_
  · intro Ω _ P S k' i' he
    exact hq S k' i' he
  intro Ω _ P S k' i' he
  have hpt := fun z hz z' hz' a'' ha'' => ((ht t htI T hT cc (r / 2) hcc0 (by positivity) hroot S k' i' he z hz z' hz' a'' ha'').le (add_halves r).le).mono
    fun ω hω => hω.trans (ENNReal.ofReal_le_ofReal hbd)
  exact h10 t (Y.χ t) (Y.D t) (hY.a_pos.trans_le htI.1) (hY.fam t (hY.a_pos.trans_le htI.1)) S k' i' he (R / 2) r a₀ (by positivity) hr0.le ha₀ hpt

theorem infDist_ball {R : ℝ} {x : Space d} (hx : x ∈ Metric.ball (0 : Space d) R) : Metric.infDist x (Metric.ball (0 : Space d) R)ᶜ = R - ‖x‖ := by
  have hxR : ‖x‖ < R := by simpa using hx
  have hR : 0 < R := (norm_nonneg x).trans_lt hxR
  obtain ⟨e, he, hex⟩ : ∃ e : Space d, ‖e‖ = 1 ∧ ‖x‖ • e = x := by
    rcases eq_or_ne x 0 with rfl | h
    · have := NeZero.pos d
      exact ⟨EuclideanSpace.single ⟨0, this⟩ 1, by simp, by simp⟩
    · exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm h, by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]⟩
  have hmem : R • e ∈ (Metric.ball (0 : Space d) R)ᶜ := by simp [norm_smul, he, abs_of_pos hR]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨_, hmem⟩).2 fun y hy => ?_)
  · refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    nth_rewrite 1 [← hex]
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hxR)]
  · have hy' : R ≤ ‖y‖ := by simpa using hy
    rw [dist_comm, dist_eq_norm]; linarith [norm_sub_norm_le y x]

/-- **There is a weight** on `V` for every exponent `p ≥ 0`: `w = (1-ψ) + ψ·(6√d - |x|)^{-p}`, `ψ = 0` for `|x| ≤ 6√d - 1`, `ψ = 1` for `|x| ≥ 6√d - 1/2`. -/
theorem exists_weight (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) : ∃ w : Space d → ℝ, IsBdyWeight (V3 d) w p (Pl3 d) := by
  set R : ℝ := 6 * √d with hR
  have hd1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  set ψ : Space d → ℝ := fun x => Real.smoothTransition (2 * (‖x‖ - (R - 1))) with hψ
  have h0 : ∀ x : Space d, ‖x‖ ≤ R - 1 → ψ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ x : Space d, R - 1 / 2 ≤ ‖x‖ → ψ x = 1 := fun x hx => Real.smoothTransition.one_of_one_le (by linarith)
  have hge : ∀ x : Space d, R - 1 ≤ ‖x‖ → ‖x‖ < R → 1 ≤ (R - ‖x‖) ^ (-p) := fun x h2 h3 => Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  refine ⟨fun x => 1 - ψ x + ψ x * (R - ‖x‖) ^ (-p), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, 1 / 2, by norm_num, fun x hx h => ?_⟩
  · have hxR : ‖x‖ < R := by simpa [V3] using hx
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖x‖ (R - 1) with h2 | h2
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with y hy
      simp [h0 y (le_of_lt hy)]
    · have hne : x ≠ 0 := by rintro rfl; rw [norm_zero] at h2; linarith
      have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Space d => ‖y‖) x := contDiffAt_norm ℝ hne
      have hψ' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ x := Real.smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.mul (hn.sub contDiffAt_const))
      exact (contDiffAt_const.sub hψ').add (hψ'.mul ((contDiffAt_const.sub hn).rpow_const_of_ne (by linarith)))
  · have hxR : ‖x‖ < R := by simpa [V3] using hx
    have h01 : 0 ≤ ψ x := Real.smoothTransition.nonneg _
    rcases le_or_gt ‖x‖ (R - 1) with h2 | h2
    · simp [h0 x h2]
    · have := mul_le_mul_of_nonneg_left (hge x h2.le hxR) h01
      linarith
  · have hx' : ‖x‖ ≤ 3 * √d := by simpa [Pl3] using hx
    simp [h0 x (by linarith)]
  · rw [V3, infDist_ball hx] at h ⊢
    have h2 : ψ x = 1 := h1 x (by linarith)
    simp [h2, hR]

/-- needed from `StB6`(c), `StB7`(b): `R_t(β) < ∞` at every `t ∈ I` -/
def NeedFin (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β p₀ p₁ : ℝ), 0 < a → a ≤ b → 0 < p₀ → p₀ ≤ ps → 0 < p₁ → p₁ ≤ ps →
  IsFam K χ D → IsUnit2 K D (Icc a b) p₀ → 0 < β → β < √(2 * d) → (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc a b, κ ≤ chg χ t + β) → ∀ t ∈ Icc a b, Rq K χ D β p₁ t < ∞

/-- needed from `StB2`(b) with `StB7`(a): (3.1), uniformly in `t ∈ I` -/
def NeedLow (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b p₀ : ℝ), 0 < a → a ≤ b → 0 < p₀ → p₀ ≤ ps →
  IsFam K χ D → IsUnit2 K D (Icc a b) p₀ → ∃ b₁ : ℝ, 0 < b₁ ∧ HolderLow K D (Icc a b) b₁

/-- **`StC11` from the halving step**: if `R_t` is large, then `R_t ≤ (3/4) R_t`. The data `δ₀`, `b₁`, `pw`, `w` are chosen here. -/
theorem c11_of (hf : NeedFin d) (hl : NeedLow d) (h : StC11h d) : StC11 d := by
  intro hd K
  obtain ⟨ps1, hps1, hf⟩ := hf hd K
  obtain ⟨ps2, hps2, hl⟩ := hl hd K
  obtain ⟨ps3, hps3, h⟩ := h hd K
  refine ⟨min ps1 (min ps2 ps3), lt_min hps1 (lt_min hps2 hps3), fun χ D a b β p₀ p₁ ha hab h0 h0' h1 h1' hD hU hβ hβ' hκ => ?_⟩
  have hfin := hf χ D a b β p₀ p₁ ha hab h0 (h0'.trans (min_le_left _ _)) h1 (h1'.trans (min_le_left _ _)) hD hU hβ hβ' hκ
  obtain ⟨b₁, hb₁, hlow⟩ := hl χ D a b p₀ ha hab h0 (h0'.trans ((min_le_right _ _).trans (min_le_left _ _))) hD hU
  obtain ⟨κ, hκ0, hκ⟩ := hκ
  obtain ⟨w, hw⟩ := exists_weight hd (p := b₁ + 1) (by linarith)
  have hb : 0 < b := ha.trans_le hab
  let Y : Dat d := ⟨χ, D, a, b, β, p₀, p₁, min (κ / 2) (1 / (2 * b)), b₁, b₁ + 1, w⟩
  have hY : Y.Ok K :=
    { a_pos := ha, a_le := hab, p₀_pos := h0, p₁_pos := h1, fam := hD, unit := hU, beta_pos := hβ, beta_lt := hβ', del_pos := lt_min (by positivity) (by positivity)
      del_le := (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans_eq (by field_simp)
      marg := ⟨κ / 2, by positivity, fun t ht => by
        have := hκ t ht
        have h2 := min_le_left (κ / 2) (1 / (2 * b))
        change κ / 2 ≤ chg χ t - min (κ / 2) (1 / (2 * b)) + β
        linarith⟩
      b₁_pos := hb₁, low := hlow, lt_pw := lt_add_one b₁, weight := hw }
  obtain ⟨S₀, h⟩ := h Y hY (h0'.trans ((min_le_right _ _).trans (min_le_right _ _))) (h1'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set X : ℝ := max 2 (Real.exp S₀) with hX
  have hX2 : 2 ≤ X := le_max_left _ _
  have hXS : Real.exp S₀ ≤ X := le_max_right _ _
  refine ⟨X + 1, by linarith, fun t ht => (up_of_Rq_lt (lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_add_one X)))).2⟩
  by_contra hne
  have hft := (hfin t ht).ne
  set r := (Rq K χ D β p₁ t).toReal with hr
  have hrX : X < r := by
    rw [not_le] at hne
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hft).1 hne
  have hRr : Rq K χ D β p₁ t = ENNReal.ofReal r := (ENNReal.ofReal_toReal hft).symm
  have h2 : Rq K χ D β p₁ t < ENNReal.ofReal (3 / 2 * r) := by rw [hRr]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨h3, h4⟩ := up_of_Rq_lt h2
  have h5 : Up K χ D β {t} (3 / 2 * r / 2) p₁ := fun {_ _ _} S k' i' he => h t ht (3 / 2 * r) h3 (fun {_ _ _} S k' i' he => h4 S k' i' he) ((Real.le_log_iff_exp_le (by linarith)).2 (hXS.trans (by linarith))) S k' i' he
  have h6 := Rq_le (by linarith) (fun {_ _ _} S k' i' he => h5 S k' i' he)
  rw [hRr, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h6
  linarith

end ChargeContinuity.SkelC
