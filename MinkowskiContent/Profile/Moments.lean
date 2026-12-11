import MinkowskiContent.Profile.Tilt
import MinkowskiContent.Profile.Star

/-!
# Gaussian facts and exponential moments of the profiles (blueprint C §C.12.P (P2), (P4); packet MC-5)

* **(P2)** `E(g(z) − g(z'))² ≤ L|z − z'|²`, `E(R(z) − R(z'))² ≤ L e^{−2L}|z − z'|²`, `E(g^{[L]}(z) − g^{[L]}(z'))² ≤ L|z−z'|²`
  (`L = bandL d`, uniform in `t`, `x`, the window length), and `R(0) = 0`.
* **(P4)** for every `l ≥ 0`: `sup_{t,x} E e^{l‖g_{t,x}‖} < ∞` (`exists_lintegral_exp_norm_prof_le`),
  `sup_{t,L,x} E e^{l e^L ‖R_{t,L,x}‖} < ∞` (`exists_lintegral_exp_norm_pastProf_le`),
  `sup_{t,L≥0,x} E e^{l‖g^{[L]}_{t,x}‖} < ∞` (`exists_lintegral_exp_norm_winProf_le`), and the same under the tilts
  `e^{λX_t(x) − λ²t/2}` of (P3), with the factor `e^{l|λ| C ρ²/2}` (`…_tilt_…`).

Route: the profiles are MA-2's rescaled coarse increments (`prof_eq_coarseIncr` with `θ = 1`,
`pastProf_eq_coarseIncr` with `θ = e^{-L}`), so (P4) is MA-2's (3.7) `exists_lintegral_exp_incr_le`, the sup norm on the
compact ball being attained (`exists_norm_eq_abs`); the window is `g − R`; the tilted versions follow from (P3) and
`‖m_t‖ ≤ C ρ²/2`, `‖m_t − m_L‖ ≤ C ρ² e^{−2L}/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec)
open HigherDimLQGMetric (kappa0)
open ConformalDimension.Chaos (bandField bandT bandL)
open MinkowskiContent.Coarse (coarseIncr)

namespace MinkowskiContent.Profile

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem prof_eq_coarseIncr (ρ t : ℝ) (x : Rd d) (ω : Ω) (z : PBall d ρ) :
    prof P W ρ t x ω z = coarseIncr P W t x 1 z ω := by
  simp only [prof_apply, coarseIncr, inv_one, one_mul]

theorem pastProf_eq_coarseIncr (ρ L t : ℝ) (x : Rd d) (ω : Ω) (z : PBall d ρ) :
    Real.exp L * pastProf P W ρ L t x ω z = coarseIncr P W (t - L) x (Real.exp (-L)) z ω := by
  have e : Real.exp (-L) * Real.exp (-(t - L)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [pastProf_apply, coarseIncr, e, Real.exp_neg L, inv_inv]

theorem pastProf_zero (ρ L t : ℝ) (x : Rd d) (ω : Ω) (hρ : 0 ≤ ρ) :
    pastProf P W ρ L t x ω ⟨0, mem_closedBall_self hρ⟩ = 0 := by
  simp only [pastProf_apply, smul_zero, add_zero, sub_self]

/-! ## (P2) -/

/-- **(P2)** `E(g_{t,x}(z) − g_{t,x}(z'))² ≤ L |z − z'|²`. -/
theorem integral_prof_sub_sq_le (hW : IsWhiteNoise P W) (ρ t : ℝ) (x : Rd d) (z z' : PBall d ρ) :
    ∫ ω, (prof P W ρ t x ω z - prof P W ρ t x ω z') ^ 2 ∂P ≤ bandL d * ‖(z : Rd d) - z'‖ ^ 2 := by
  simp_rw [prof_eq_coarseIncr]
  exact MinkowskiContent.Coarse.integral_coarseIncr_sub_sq_le hW t x one_pos z z'

/-- **(P2)** `E(R_{t,L,x}(z) − R_{t,L,x}(z'))² ≤ L e^{−2L} |z − z'|²`. -/
theorem integral_pastProf_sub_sq_le (hW : IsWhiteNoise P W) (ρ L t : ℝ) (x : Rd d) (z z' : PBall d ρ) :
    ∫ ω, (pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z') ^ 2 ∂P ≤
      Real.exp (-2 * L) * (bandL d * ‖(z : Rd d) - z'‖ ^ 2) := by
  have h := MinkowskiContent.Coarse.integral_coarseIncr_sub_sq_le hW (t - L) x (Real.exp_pos (-L)) z z'
  have e : ∀ ω, (pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z') ^ 2 = Real.exp (-2 * L) *
      (coarseIncr P W (t - L) x (Real.exp (-L)) z ω - coarseIncr P W (t - L) x (Real.exp (-L)) z' ω) ^ 2 := by
    intro ω
    rw [← pastProf_eq_coarseIncr, ← pastProf_eq_coarseIncr, ← mul_sub, mul_pow, ← mul_assoc, ← Real.exp_nat_mul,
      ← Real.exp_add]
    push_cast
    rw [show -2 * L + 2 * L = 0 by ring, Real.exp_zero, one_mul]
  simp_rw [e]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- **(P2)** for the window: `E(g^{[L]}(z) − g^{[L]}(z'))² ≤ L |z − z'|²`, uniformly in `0 ≤ L ≤ t`. -/
theorem integral_winProf_sub_sq_le (hW : IsWhiteNoise P W) (ρ : ℝ) {L t : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t)
    (x : Rd d) (z z' : PBall d ρ) :
    ∫ ω, (winProf P W ρ L t x ω z - winProf P W ρ L t x ω z') ^ 2 ∂P ≤ bandL d * ‖(z : Rd d) - z'‖ ^ 2 := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  have htL : 0 ≤ t - L := sub_nonneg.2 hLt
  set u : Rd d → WN d := fun y => bandVec (kappa0 d) (Real.exp (-t)) (Real.exp (-(t - L))) (x + Real.exp (-t) • y)
    with hu
  have hYW : ∀ y : Rd d, (fun ω => winIncr P W L t (x + Real.exp (-t) • y) ω) =ᵐ[P] W (u y) := fun y => by
    filter_upwards [hH.ae_eq t (x + Real.exp (-t) • y), hH.ae_eq (t - L) (x + Real.exp (-t) • y),
      hW.sub_ae (bandT t (x + Real.exp (-t) • y)) (bandT (t - L) (x + Real.exp (-t) • y))] with ω h1 h2 h3
    rw [winIncr, h1, h2, ← h3, ConformalDimension.Chaos.bandT_sub_bandT htL (by linarith)]
  have h := HigherDimLQGMetric.wns_integral_sub_sq hW hYW (z : Rd d) z'
  have e : ∀ ω, (winProf P W ρ L t x ω z - winProf P W ρ L t x ω z') ^ 2 =
      (winIncr P W L t (x + Real.exp (-t) • (z : Rd d)) ω - winIncr P W L t (x + Real.exp (-t) • (z' : Rd d)) ω) ^ 2 := by
    intro ω
    simp only [winProf_apply]
    ring
  simp_rw [e]
  rw [h, hu]
  refine (ConformalDimension.Chaos.norm_bandVec_sub_le (Real.exp_pos _) _ _ _).trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  field_simp

/-! ## (P4) -/

/-- **(P4) for the profile**: `sup_{t,x} E e^{l ‖g_{t,x}‖} < ∞` (every real `l`, `ρ ≥ 0`). -/
theorem exists_lintegral_exp_norm_prof_le (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Rd d),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖prof P W ρ t x ω‖)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := MinkowskiContent.Coarse.exists_lintegral_exp_incr_le hW
    (isBounded_closedBall (x := (0 : Rd d)) (r := ρ)) l
  refine ⟨C, hC, fun t x => (lintegral_mono fun ω => ?_).trans (h t x 1 one_pos)⟩
  obtain ⟨z, hz⟩ := exists_norm_eq_abs hρ (prof P W ρ t x ω)
  refine le_iSup₂_of_le (f := fun v (_ : v ∈ closedBall (0 : Rd d) ρ) =>
    ENNReal.ofReal (Real.exp (l * |coarseIncr P W t x 1 v ω|))) (z : Rd d) z.2
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  rw [hz, prof_eq_coarseIncr]

/-- **(P4) for the past**: `sup_{t,L,x} E e^{l e^L ‖R_{t,L,x}‖} < ∞`. -/
theorem exists_lintegral_exp_norm_pastProf_le (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L t : ℝ) (x : Rd d),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (Real.exp L * ‖pastProf P W ρ L t x ω‖))) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := MinkowskiContent.Coarse.exists_lintegral_exp_incr_le hW
    (isBounded_closedBall (x := (0 : Rd d)) (r := ρ)) l
  refine ⟨C, hC, fun L t x => (lintegral_mono fun ω => ?_).trans (h (t - L) x (Real.exp (-L)) (Real.exp_pos _))⟩
  obtain ⟨z, hz⟩ := exists_norm_eq_abs hρ (pastProf P W ρ L t x ω)
  refine le_iSup₂_of_le (f := fun v (_ : v ∈ closedBall (0 : Rd d) ρ) =>
    ENNReal.ofReal (Real.exp (l * |coarseIncr P W (t - L) x (Real.exp (-L)) v ω|))) (z : Rd d) z.2
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  rw [hz, ← pastProf_eq_coarseIncr, abs_mul, abs_of_pos (Real.exp_pos L)]

theorem norm_winProf_le (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (x : Rd d) (ω : Ω) :
    ‖winProf P W ρ L t x ω‖ ≤ ‖prof P W ρ t x ω‖ + Real.exp L * ‖pastProf P W ρ L t x ω‖ := by
  have e : winProf P W ρ L t x ω = prof P W ρ t x ω - pastProf P W ρ L t x ω := by
    rw [prof_eq_add P W ρ L t x ω, add_sub_cancel_right]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖pastProf P W ρ L t x ω‖ ≤ Real.exp L * ‖pastProf P W ρ L t x ω‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hL)
  linarith

/-- **(P4) for the window**: `sup_{t, L ≥ 0, x} E e^{l ‖g^{[L]}_{t,x}‖} < ∞`. -/
theorem exists_lintegral_exp_norm_winProf_le (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 ≤ ρ) {l : ℝ}
    (hl : 0 ≤ l) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L t : ℝ) (x : Rd d), 0 ≤ L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖winProf P W ρ L t x ω‖)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_exp_norm_prof_le (P := P) hW hρ (2 * l)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lintegral_exp_norm_pastProf_le (P := P) hW hρ (2 * l)
  refine ⟨C₁ + C₂, by positivity, fun L t x hL => ?_⟩
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (l * ‖winProf P W ρ L t x ω‖)) ≤
      ENNReal.ofReal (Real.exp (2 * l * ‖prof P W ρ t x ω‖)) +
        ENNReal.ofReal (Real.exp (2 * l * (Real.exp L * ‖pastProf P W ρ L t x ω‖))) := by
    intro ω
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (norm_winProf_le ρ hL t x ω) hl)).trans ?_)
    have := exp_add_le_exp_two_mul_add (l * ‖prof P W ρ t x ω‖) (l * (Real.exp L * ‖pastProf P W ρ L t x ω‖))
    have e1 : 2 * l * ‖prof P W ρ t x ω‖ = 2 * (l * ‖prof P W ρ t x ω‖) := by ring
    have e2 : 2 * l * (Real.exp L * ‖pastProf P W ρ L t x ω‖) =
        2 * (l * (Real.exp L * ‖pastProf P W ρ L t x ω‖)) := by ring
    rw [mul_add, e1, e2]
    exact this
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖winProf P W ρ L t x ω‖)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (2 * l * ‖prof P W ρ t x ω‖)) +
          ENNReal.ofReal (Real.exp (2 * l * (Real.exp L * ‖pastProf P W ρ L t x ω‖)))) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * l * ‖prof P W ρ t x ω‖)) ∂P +
          ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * l * (Real.exp L * ‖pastProf P W ρ L t x ω‖))) ∂P :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_norm.measurable.comp (measurable_prof ρ t x))))) _
    _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₂ := add_le_add (h₁ t x) (h₂ L t x)
    _ = ENNReal.ofReal (C₁ + C₂) := (ENNReal.ofReal_add hC₁ hC₂).symm

/-! ## (P4) under the tilts -/

/-- **(P4) under the tilt**, profile: `E[e^{λX_t(x) − λ²t/2} e^{l‖g_{t,x}‖}] ≤ e^{l|λ| C ρ²/2} E e^{l‖g_{t,x}‖}`. -/
theorem lintegral_tilt_exp_norm_prof_le (hW : IsWhiteNoise P W) (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d)
    (lam : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖prof P W ρ t x ω‖)) *
        ENNReal.ofReal (Real.exp (lam * bandField P W t x ω - lam ^ 2 * t / 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (l * (|lam| * (kkC d * ρ ^ 2 / 2)))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖prof P W ρ t x ω‖)) ∂P := by
  have hΨ : Measurable fun g : C(PBall d ρ, ℝ) => ENNReal.ofReal (Real.exp (l * ‖g‖)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul continuous_norm.measurable))
  rw [lintegral_mul_tilt_prof_only hW ρ ht x lam hΨ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_comm]
  gcongr
  exact norm_meanTC_le ht

/-- **(P4) under the tilt**, window and past jointly: for `0 ≤ L ≤ t`,
`E[e^{λX_t(x) − λ²t/2} e^{l‖g^{[L]}_{t,x}‖ + l' e^L‖R_{t,L,x}‖}] ≤ e^{(l + l')|λ| C ρ²/2} E e^{l‖g^{[L]}‖ + l' e^L ‖R‖}`. -/
theorem lintegral_tilt_exp_norm_win_past_le (hW : IsWhiteNoise P W) (ρ : ℝ) {t L : ℝ} (hL : 0 ≤ L)
    (hLt : L ≤ t) (x : Rd d) (lam : ℝ) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖winProf P W ρ L t x ω‖ +
        l' * (Real.exp L * ‖pastProf P W ρ L t x ω‖))) *
        ENNReal.ofReal (Real.exp (lam * bandField P W t x ω - lam ^ 2 * t / 2)) ∂P ≤
      ENNReal.ofReal (Real.exp ((l + l') * (|lam| * (kkC d * ρ ^ 2 / 2)))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖winProf P W ρ L t x ω‖ +
          l' * (Real.exp L * ‖pastProf P W ρ L t x ω‖))) ∂P := by
  have hΨ : Measurable fun q : ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) =>
      ENNReal.ofReal (Real.exp (l * ‖q.2.2‖ + l' * (Real.exp L * ‖q.2.1 - q.2.2‖))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (continuous_norm.measurable.comp measurable_snd.snd)).add
        (measurable_const.mul (measurable_const.mul (continuous_norm.measurable.comp
          (measurable_snd.fst.sub measurable_snd.snd))))))
  have hpast : ∀ ω, prof P W ρ t x ω - winProf P W ρ L t x ω = pastProf P W ρ L t x ω := fun ω => by
    rw [prof_eq_add P W ρ L t x ω, add_sub_cancel_left]
  have h := lintegral_mul_tilt_prof hW ρ hL hLt x lam hΨ
  simp only [hpast] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have e : prof P W ρ t x ω + lam • meanTC ρ t - (winProf P W ρ L t x ω + lam • meanTC ρ L) =
      pastProf P W ρ L t x ω + lam • (meanTC ρ t - meanTC ρ L) := by
    rw [← hpast ω, smul_sub]
    abel
  rw [e]
  have hm1 : ‖(lam • meanTC ρ L : C(PBall d ρ, ℝ))‖ ≤ |lam| * (kkC d * ρ ^ 2 / 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact norm_meanTC_le hL
  have hm2 : Real.exp L * ‖(lam • (meanTC ρ t - meanTC ρ L) : C(PBall d ρ, ℝ))‖ ≤ |lam| * (kkC d * ρ ^ 2 / 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_meanTC_sub_meanTC_le (ρ := ρ) (d := d) hL hLt
    have h2 : Real.exp L * Real.exp (-2 * L) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    have h0 : 0 ≤ kkC d * ρ ^ 2 := mul_nonneg kkC_nonneg (sq_nonneg _)
    calc Real.exp L * (|lam| * ‖(meanTC ρ t - meanTC ρ L : C(PBall d ρ, ℝ))‖)
        ≤ Real.exp L * (|lam| * (kkC d * ρ ^ 2 * Real.exp (-2 * L) / 2)) := by gcongr
      _ = |lam| * (kkC d * ρ ^ 2 / 2) * (Real.exp L * Real.exp (-2 * L)) := by ring
      _ ≤ |lam| * (kkC d * ρ ^ 2 / 2) * 1 := by gcongr
      _ = |lam| * (kkC d * ρ ^ 2 / 2) := mul_one _
  have n1 : ‖winProf P W ρ L t x ω + lam • meanTC ρ L‖ ≤ ‖winProf P W ρ L t x ω‖ + |lam| * (kkC d * ρ ^ 2 / 2) :=
    (norm_add_le _ _).trans (by linarith)
  have n2 : Real.exp L * ‖pastProf P W ρ L t x ω + lam • (meanTC ρ t - meanTC ρ L)‖ ≤
      Real.exp L * ‖pastProf P W ρ L t x ω‖ + |lam| * (kkC d * ρ ^ 2 / 2) := by
    have := norm_add_le (pastProf P W ρ L t x ω) (lam • (meanTC ρ t - meanTC ρ L))
    have h3 := mul_le_mul_of_nonneg_left this (Real.exp_pos L).le
    linarith
  nlinarith [mul_le_mul_of_nonneg_left n1 hl, mul_le_mul_of_nonneg_left n2 hl']

end MinkowskiContent.Profile
