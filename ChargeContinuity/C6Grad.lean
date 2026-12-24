import ChargeContinuity.C6Mass
import ChargeContinuity.CanHiChaosOpen
import ChargeContinuity.StatementCheckAssignment
import ChargeContinuity.SkelC

/-!
# `C6`, part 2: the gradient of `g`, (3.10)

* `lim_facts`: a vague limit of subprobabilities on `V` is a subprobability on `V̄`;
* `F_shift_le`: `F(x + sy) ≤ F(x)·(∫ (e^{ts y_L} - 1) dν + e^{Cλ|s|‖y‖})` for every weak limit `ν` of near minimizers at `x`;
* `main_a`: `Skel.StC6a d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge (weylMet Setup)
open NonposCharge.Proofs.Mean (Fld kf)
open LBMHigherDim (IsVagueLimitSeq)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal RealInnerProductSpace

namespace ChargeContinuity.C6
variable {d : ℕ}

/-! ### Calculus -/

theorem deriv_le {φ : ℝ → ℝ} {δ A b M s₀ : ℝ} (h : HasDerivAt φ δ 0) (hs : 0 < s₀) (hb : ∀ s, 0 < s → s ≤ s₀ → φ s - φ 0 ≤ s * A + b * s + M * s ^ 2) : δ ≤ A + b := by
  have h1 := h.tendsto_slope_zero_right
  have h2 : Tendsto (fun s : ℝ => A + b + M * s) (𝓝[>] 0) (𝓝 (A + b)) := by
    have h3 : Tendsto (fun s : ℝ => A + b + M * s) (𝓝 0) (𝓝 (A + b + M * 0)) := (by fun_prop : Continuous fun s : ℝ => A + b + M * s).tendsto 0
    rw [mul_zero, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT hs] with s hs'
  rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hs'.1]
  refine (hb s hs'.1 hs'.2).trans_eq (by ring)

theorem deriv_abs_le {φ : ℝ → ℝ} {δ A b M s₀ : ℝ} (h : HasDerivAt φ δ 0) (hs : 0 < s₀) (hb : ∀ s, |s| ≤ s₀ → φ s - φ 0 ≤ s * A + b * |s| + M * s ^ 2) : |δ - A| ≤ b := by
  have h1 := deriv_le h hs fun s h0 h1 => by simpa [abs_of_pos h0] using hb s (by rwa [abs_of_pos h0])
  have h' : HasDerivAt (fun s => φ (-s)) (-δ) 0 := by
    have h2 : HasDerivAt φ δ (-0) := by rwa [neg_zero]
    have h3 := h2.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [mul_neg_one] at h3
    exact h3
  have h2 := deriv_le (A := -A) (b := b) (M := M) h' hs fun s h0 h1 => by
    have h3 := hb (-s) (by rwa [abs_neg, abs_of_pos h0])
    rw [abs_neg, abs_of_pos h0] at h3
    simp only [neg_zero]
    linarith [show -s * A = s * -A by ring, show (-s) ^ 2 = s ^ 2 by ring]
  rw [abs_le]; constructor <;> linarith

/-! ### Weak limits -/

theorem lim_facts {μs : ℕ → Measure (Space d)} {ν : Measure (Space d)} (h : IsVagueLimitSeq μs ν) (h1 : ∀ n, μs n univ ≤ 1) (h0 : ∀ n, μs n (V3 d)ᶜ = 0) : ν univ ≤ 1 ∧ ν (V3c d)ᶜ = 0 := by
  have hlf : ∀ n, IsLocallyFiniteMeasure (μs n) := fun n => by
    have : IsFiniteMeasure (μs n) := ⟨(h1 n).trans_lt ENNReal.one_lt_top⟩
    infer_instance
  have hU : (⋃ n : ℕ, Metric.ball (0 : Space d) n) = univ := Metric.iUnion_ball_nat 0
  have hm : Monotone fun n : ℕ => Metric.ball (0 : Space d) n := fun m n hmn => Metric.ball_subset_ball (by exact_mod_cast hmn)
  constructor
  · rw [← hU, hm.measure_iUnion]
    refine iSup_le fun n => (CanHi.vague_open_le hlf h Metric.isOpen_ball Metric.isBounded_ball).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall fun k => (measure_mono (subset_univ _)).trans (h1 k))).trans_eq (Tendsto.liminf_eq tendsto_const_nhds)
  · have h2 : (V3c d)ᶜ = ⋃ n : ℕ, (V3c d)ᶜ ∩ Metric.ball (0 : Space d) n := by rw [← inter_iUnion, hU, inter_univ]
    rw [h2, measure_iUnion_null_iff]
    intro n
    refine le_antisymm ((CanHi.vague_open_le hlf h (Metric.isClosed_closedBall.isOpen_compl.inter Metric.isOpen_ball) (Metric.isBounded_ball.subset inter_subset_right)).trans ?_) zero_le
    have h3 : ∀ k, μs k ((V3c d)ᶜ ∩ Metric.ball (0 : Space d) n) = 0 := fun k =>
      measure_mono_null (inter_subset_left.trans (compl_subset_compl.2 Metric.ball_subset_closedBall)) (h0 k)
    refine (le_of_eq (congrArg (fun u => liminf u atTop) (funext h3))).trans ?_
    exact (Tendsto.liminf_eq tendsto_const_nhds).le

/-- continuous functions of any growth may be used -/
theorem lim_integral {μs : ℕ → Measure (Space d)} {ν : Measure (Space d)} (h : IsVagueLimitSeq μs ν) (h1 : ∀ n, μs n univ ≤ 1) (h0 : ∀ n, μs n (V3 d)ᶜ = 0) {f : Space d → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ z, f z ∂μs n) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_closedBall (0 : Space d) (6 * √d)) (Metric.isOpen_ball (x := (0 : Space d)) (ε := 6 * √d + 1)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Metric.closedBall_subset_ball (by linarith)))
  have hs : HasCompactSupport fun z => χ z * f z := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (6 * √d + 1)) fun z hz =>
    Metric.ball_subset_closedBall (by_contra fun hn => hz (by simp [hχ0 hn]))
  have key : ∀ μ : Measure (Space d), μ (V3c d)ᶜ = 0 → ∫ z, χ z * f z ∂μ = ∫ z, f z ∂μ := fun μ hμ => by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hμ] with z hz
    rw [hχ1 hz, Pi.one_apply, one_mul]
  have h2 := h.2 (fun z => χ z * f z) (χ.continuous.mul hf) hs
  rw [key ν (lim_facts h h1 h0).2] at h2
  exact h2.congr fun n => key _ (measure_mono_null (compl_subset_compl.2 Metric.ball_subset_closedBall) (h0 n))

/-! ### The normalized mass of a competitor -/

/-- `ν_G` -/
def nu (Q : Par d) (x : St d) (G : Gr d) : Measure (Space d) := (Q.obj x G)⁻¹ • G.mass (Q.E x) Q.w

theorem nu_univ_le (Q : Par d) (x : St d) (G : Gr d) : nu Q x G univ ≤ 1 := by
  rw [nu, Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_right (le_add_of_nonneg_right zero_le) _).trans (ENNReal.inv_mul_le_one _)

theorem nu_compl {Q : Par d} {x : St d} {G : Gr d} (h : Reg (Q.E x)) (hG : IsGr (Q.E x) (V3 d) G) : nu Q x G (V3 d)ᶜ = 0 := by
  rw [nu, Measure.smul_apply, mass_compl h hG Metric.isOpen_ball.measurableSet, smul_zero]

variable [NeZero d] {K : NoiseKernel d} {Q : Par d} {x : St d}

/-- one near minimizer: `F(x+sy) ≤ obj·(∫ (e^{f}-1) dν_G + e)`, `f = t(v'-v)_L` -/
theorem F_shift_one {C : ℝ} (hC0 : 0 < C) (hC : C5.LipC K C) (h : WeylAll Q x) (hl : 0 ≤ Q.lam) (hw : ContinuousOn Q.w (V3 d)) (L : ℕ) (v v' : WhiteNoiseIndex d) {G : Gr d}
    (hG : IsGr (Q.E (addSt K v L x)) (V3 d) G) (ho : Q.obj (addSt K v L x) G ≠ ∞) :
    Q.F (addSt K v' L x) ≤ ENNReal.ofReal ((Q.obj (addSt K v L x) G).toReal *
      (∫ z, (Real.exp (Q.t * kf K (v' - v) L z) - 1) ∂nu Q (addSt K v L x) G + Real.exp (C * Q.lam * ‖v' - v‖))) := by
  obtain ⟨hG', hle⟩ := obj_shift hC h hl hw L v v' hG
  refine (iInf₂_le G hG').trans (hle.trans ?_)
  set x' := addSt K v L x
  set o := Q.obj x' G with ho'
  set ν := nu Q x' G with hν
  set e := Real.exp (C * Q.lam * ‖v' - v‖) with he
  set f : Space d → ℝ := fun z => Q.t * kf K (v' - v) L z with hf
  have hfc : Continuous f := by fun_prop
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have ho0 : o ≠ 0 := (two_pos.trans_le ((Q.two_le_F hl x').trans (iInf₂_le G hG))).ne'
  have hν1 : ν univ ≤ 1 := nu_univ_le Q x' G
  have hνf : IsFiniteMeasure ν := ⟨hν1.trans_lt ENNReal.one_lt_top⟩
  have hM : G.mass (Q.E x') Q.w = o • ν := by rw [hν, nu, smul_smul, ENNReal.mul_inv_cancel ho0 ho, one_smul]
  have hbd : ∀ z, |f z| ≤ |Q.t| * (√L * ‖v' - v‖) := fun z => by
    rw [hf, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_kf_le K _ L z) (abs_nonneg _)
  have hi : Integrable (fun z => Real.exp (f z)) ν := Integrable.of_bound (by fun_prop) (Real.exp (|Q.t| * (√L * ‖v' - v‖)))
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hbd z)))
  have hI : ∫⁻ z, ENNReal.ofReal (Real.exp (f z)) ∂G.mass (Q.E x') Q.w = o * ENNReal.ofReal (∫ z, Real.exp (f z) ∂ν) := by
    rw [hM, lintegral_smul_measure, smul_eq_mul, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (Real.exp_pos _).le)]
  have hsum : o * ν univ + pens Q x' G.im = o := by
    rw [← smul_eq_mul, ← Measure.smul_apply, ← hM]; rfl
  set p := pens Q x' G.im
  have hp : p ≠ ∞ := pens_ne_top _ _ _
  have hsum' : o.toReal * ν.real univ + p.toReal = o.toReal := by
    have h1 := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ho (measure_ne_top _ _)) hp, ENNReal.toReal_mul] at h1
  have ha1 : 0 ≤ ν.real univ := measureReal_nonneg
  have hJ : ∫ z, (Real.exp (f z) - 1) ∂ν = ∫ z, Real.exp (f z) ∂ν - ν.real univ := by
    rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, mul_one]
  have hor : 0 ≤ o.toReal := ENNReal.toReal_nonneg
  have hII : 0 ≤ ∫ z, Real.exp (f z) ∂ν := integral_nonneg fun z => (Real.exp_pos _).le
  rw [hI, ← ENNReal.ofReal_toReal ho, ← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_mul hor, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_ofReal hor, hJ]
  have h5 : p.toReal = o.toReal * (1 - ν.real univ) := by linarith
  rw [h5]
  have h6 : 0 ≤ o.toReal * (ν.real univ * (e - 1)) := by have := sub_nonneg.2 he1; positivity
  linarith

/-- **the bound for every weak limit** -/
theorem F_shift_le {C : ℝ} (hC0 : 0 < C) (hC : C5.LipC K C) (h : WeylAll Q x) (hl : 0 ≤ Q.lam) (hw : ContinuousOn Q.w (V3 d)) (L : ℕ) (v v' : WhiteNoiseIndex d)
    (hF : Q.F (addSt K v L x) ≠ ∞) {ν : Measure (Space d)} (hν : Q.IsLim (addSt K v L x) ν) :
    Q.F (addSt K v' L x) ≤ ENNReal.ofReal ((Q.F (addSt K v L x)).toReal * (∫ z, (Real.exp (Q.t * kf K (v' - v) L z) - 1) ∂ν + Real.exp (C * Q.lam * ‖v' - v‖))) := by
  obtain ⟨G, hG, hlim, hv⟩ := hν
  have hreg := (E_shift (K := K) h L v v).1
  have h1 := lim_integral (f := fun z => Real.exp (Q.t * kf K (v' - v) L z) - 1) hv (fun n => nu_univ_le Q _ (G n)) (fun n => nu_compl hreg (hG n)) (by fun_prop)
  have h2 := (ENNReal.tendsto_toReal hF).comp hlim
  refine ge_of_tendsto (ENNReal.tendsto_ofReal (h2.mul (h1.add_const (Real.exp (C * Q.lam * ‖v' - v‖))))) ?_
  filter_upwards [hlim.eventually_lt_const (lt_top_iff_ne_top.2 hF)] with n hn
  exact F_shift_one hC0 hC h hl hw L v v' (hG n) hn.ne

omit [NeZero d] in
theorem kf_smul (y : WhiteNoiseIndex d) (s : ℝ) (L : ℕ) (z : Space d) : kf K (s • y) L z = s * kf K y L z := by
  rw [NonposCharge.Proofs.Mean.kf_apply, NonposCharge.Proofs.Mean.kf_apply, real_inner_smul_left]

theorem exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1) : Real.exp u - 1 ≤ u + u ^ 2 := by
  linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu)).2]

/-- **(3.10)** at one state, for every weak limit -/
theorem grad {C : ℝ} (hC0 : 0 < C) (hC : C5.LipC K C) (h : WeylAll Q x) (ht : 0 < Q.t) (hl : 0 ≤ Q.lam) (hw : ContinuousOn Q.w (V3 d)) (L : ℕ) (v y : WhiteNoiseIndex d)
    (hg : Q.g (addSt K v L x) < Q.cap) {ν : Measure (Space d)} (hν : Q.IsLim (addSt K v L x) ν) {δ : ℝ} (hδ : HasDerivAt (fun s : ℝ => Q.g (addSt K (v + s • y) L x)) δ 0) :
    |δ - Q.t * ∫ z, kf K y L z ∂ν| ≤ C * Q.lam * ‖y‖ := by
  have hF : Q.F (addSt K v L x) ≠ ∞ := ne_top_of_lt (Q.lt_exp_of_g_lt le_rfl hg)
  have hν1 : ν univ ≤ 1 := by
    obtain ⟨G, hG, -, hv⟩ := hν
    exact (lim_facts hv (fun n => nu_univ_le Q _ (G n)) (fun n => nu_compl (E_shift (K := K) h L v v).1 (hG n))).1
  have hνf : IsFiniteMeasure ν := ⟨hν1.trans_lt ENNReal.one_lt_top⟩
  have hνr : ν.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1)
  set B := Q.t * (√L * ‖y‖) with hB
  set b := C * Q.lam * ‖y‖ with hb
  have hB0 : 0 ≤ B := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hs0 : 0 < (1 + B + b)⁻¹ := by positivity
  have hkf : ∀ z, |Q.t * kf K y L z| ≤ B := fun z => by rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (abs_kf_le K y L z) ht.le
  refine deriv_abs_le (M := B ^ 2 + b ^ 2) hδ hs0 fun s hs => ?_
  rw [← one_div, le_div_iff₀ (by positivity)] at hs
  have hsB : |s| * B ≤ 1 := by nlinarith [abs_nonneg s]
  have hsb : |s| * b ≤ 1 := by nlinarith [abs_nonneg s]
  have h1 := F_shift_le hC0 hC h hl hw L v (v + s • y) hF hν
  have he : v + s • y - v = s • y := by abel
  simp only [he, kf_smul, norm_smul, Real.norm_eq_abs] at h1
  set J := ∫ z, (Real.exp (Q.t * (s * kf K y L z)) - 1) ∂ν with hJ
  set e := Real.exp (C * Q.lam * (|s| * ‖y‖)) with hee
  have hF0 : 0 < (Q.F (addSt K v L x)).toReal := ENNReal.toReal_pos (two_pos.trans_le (Q.two_le_F hl _)).ne' hF
  have hc : 0 < (Q.F (addSt K v L x)).toReal * (J + e) := by
    by_contra hn
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hn)] at h1
    exact absurd ((Q.two_le_F hl _).trans h1) (by simp)
  have hc' : 0 < J + e := (mul_pos_iff_of_pos_left hF0).1 hc
  have h2 := g_le_log hl hc h1
  rw [Real.log_mul hF0.ne' hc'.ne', ← g_eq_log hg] at h2
  have h3 := Real.log_le_sub_one_of_pos hc'
  have h4 : e - 1 ≤ b * |s| + b ^ 2 * s ^ 2 := by
    have h5 := exp_sub_one_le (u := C * Q.lam * (|s| * ‖y‖)) (by rw [abs_of_nonneg (by positivity)]; linarith [show C * Q.lam * (|s| * ‖y‖) = |s| * b by rw [hb]; ring])
    rw [← sq_abs s]
    refine h5.trans_eq (by rw [hb]; ring)
  have h6 : J ≤ s * (Q.t * ∫ z, kf K y L z ∂ν) + B ^ 2 * s ^ 2 := by
    have hu : ∀ z, |Q.t * (s * kf K y L z)| ≤ |s| * B := fun z => by
      rw [show Q.t * (s * kf K y L z) = s * (Q.t * kf K y L z) by ring, abs_mul]; exact mul_le_mul_of_nonneg_left (hkf z) (abs_nonneg _)
    have hi : Integrable (fun z => Q.t * (s * kf K y L z)) ν := Integrable.of_bound (by fun_prop) (|s| * B) (ae_of_all _ hu)
    have hi2 : Integrable (fun z => Real.exp (Q.t * (s * kf K y L z)) - 1) ν := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (|s| * B) + 1) (ae_of_all _ fun z => (norm_sub_le _ _).trans ?_)
      rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact add_le_add (Real.exp_le_exp.2 ((le_abs_self _).trans (hu z))) le_rfl
    have h7 : J ≤ ∫ z, (Q.t * (s * kf K y L z) + (|s| * B) ^ 2) ∂ν := by
      refine integral_mono hi2 (hi.add (integrable_const _)) fun z => (exp_sub_one_le ((hu z).trans hsB)).trans ?_
      have h8 := pow_le_pow_left₀ (abs_nonneg _) (hu z) 2
      rw [sq_abs] at h8
      linarith
    rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at h7
    have h9 : ν.real univ * (|s| * B) ^ 2 ≤ 1 * (|s| * B) ^ 2 := mul_le_mul_of_nonneg_right hνr (by positivity)
    have h10 : (|s| * B) ^ 2 = B ^ 2 * s ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith [show Q.t * (s * ∫ z, kf K y L z ∂ν) = s * (Q.t * ∫ z, kf K y L z ∂ν) by ring]
  simp only [zero_smul, add_zero]
  linarith

/-- the Weyl rule on one event -/
theorem ae_weylAll {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {χ : ℝ} (hD : IsMetricAssignment K Q.t χ Q.D) : ∀ᵐ ω ∂P, WeylAll Q (stX S ω) := by
  have := S.whiteNoise.isProbabilityMeasure
  have hX := ST.isAdmissible_X S
  filter_upwards [A7.ae_reg hD P S.Hfine hX, hD.weyl P S.Hfine hX] with ω h1 h2
  refine ⟨h1, fun f => ExtMetric.ext fun p => ?_⟩
  exact (h2 f p.1 p.2).trans (h1.weylMet_apply (by fun_prop) (fun _ => Real.exp_pos _) p).symm

/-- **`C6`, part a** -/
theorem main_a (d : ℕ) [NeZero d] : Skel.StC6a d := by
  intro _ K
  obtain ⟨C, hC0, hC⟩ := C5.pen_lipschitz K
  refine ⟨C, hC0, fun χ pw Q ht hD hW hl {Ω _ P} S => ?_⟩
  have hl0 := zero_le_one.trans hl
  have hw := hW.smooth.continuousOn
  filter_upwards [ae_weylAll S hD] with ω h L v _
  refine ⟨fun v' _ => ?_, fun hg ν hν y _ δ hδ => grad hC0 hC h ht hl0 hw L v y hg hν hδ⟩
  have h1 := g_lip hC0 hC h ht hl0 hw L v v'
  have h2 := g_lip hC0 hC h ht hl0 hw L v' v
  rw [norm_sub_rev] at h1
  rw [abs_le]; constructor <;> linarith

end ChargeContinuity.C6
