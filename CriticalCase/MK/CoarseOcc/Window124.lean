import CriticalCase.MK.Crit.OscTilt
import CriticalCase.MK.Gauss.Comparison
import CriticalCase.MK.Killed.Sampled
import MinkowskiContent.CoarseOcc.Weights

/-!
# Theorem 12.1 at δ = 0: the tuple comparison, the killed one-point bounds and (12.4) (packet CO0)

Source: MK l. 1813–1856 (proof of Theorem 12.1: the omitted past (12.4), the absolute convergence of the killed sums);
graph nodes `MK:thm12.1#tuple-comparison`, `MK:thm12.1#sampled-green-phase`, `MK:eq12.4`, `MK:thm12.1#absolute-convergence`
(route A6 of `planning/PACKETS-MK.md`: OT's finite-tuple comparison and KC-A's sampled Green bound).
Notation: `Y^a_t(x) = height P W γ a t x = a + γt − X_t(x)`, `g = prof`, `g^{[L]} = winProf`, `R = pastProf = g − g^{[L]}`,
`f_T(y) = e^{−η|y − T|}`.

* `pairG`, `pairM`: the tuple `(g, e^L R)` as two fields `G₀(z) = X_t(x + e^{-t}z) − X_t(x)`,
  `G₁(z) = e^L(X_{t−L}(x + e^{-t}z) − X_{t−L}(x))`, and the means `γ(G_t(e^{-t}z) − t)`, `γe^L(G_{t−L}(e^{-t}z) − (t − L))`
  that the tilt `e^{γX_t(x) − γ²t/2}` adds; `pair_hypotheses`: the premises of OT for them (the omitted-past estimates of
  MK l. 1846: Lipschitz increments, path covariance `≤ C‖z − w‖` thanks to the factor `e^{u−t}`, base value `0`,
  bounded means).
* `lintegral_tilt_pair_le`: the Cameron–Martin tilt of a killed functional of `(Y, G₀, G₁)`.
* **`exists_tuple_comparison`** (`#tuple-comparison`): OT with `k = 2`, `σ = 1`, `μ = 0`, endpoint `f_T`.
* **`exists_point_killed_le`**: the killed one-point bounds (12.1)/(12.2) after freezing the mark, the tilt and the tuple
  comparison; the right side is the Wiener killed functional from `a + A`.
* **`tsum_killedFun_le`** (`#sampled-green-phase`): `Σ_n E[f_T(a + w_{t_n}); survival from a + A] ≤ 1 + C(a + A)`,
  uniformly in `T` (KC-A's phase bound `tsum_ite_ofReal_killedDens_le_crit`).
* killed generations `absGenK`, `difGenK`, `firstGensK`, `pastErrK`; **`lintegral_pastErrK_le`** (**(12.4)**:
  `E R_{T,L} ≤ C_{a,w} e^{−κL}`, uniform in `T`), `lintegral_tsum_absGenK_le` (`#absolute-convergence`),
  `lintegral_firstGensK_le`; on `E_a(K)` the killed and unkilled quantities agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)

namespace CriticalCase.MK.CoarseOcc

open MinkowskiContent
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Profile (PBall prof winProf pastProf ProfChar)
open ConformalDimension.Chaos (bandField bandG bandT)

variable {d : ℕ}

/-! ## The band kernel at the scale `e^{-t}`, with the factor `e^{u − t}` -/

/-- `|G_u(e^{-t} v) − G_u(e^{-t} w)| ≤ L e^{u − t} ‖v − w‖` for `0 ≤ u ≤ t` (GS's `exists_abs_bandG_sub_le` after
rescaling `e^{-t} v = e^{-u}(e^{u−t} v)`). -/
theorem exists_abs_bandG_sub_le_exp : ∃ L : ℝ, 0 ≤ L ∧ ∀ {u t : ℝ}, 0 ≤ u → u ≤ t → ∀ v w : Rd d,
    |bandG u (Real.exp (-t) • v) - bandG u (Real.exp (-t) • w)| ≤ L * (Real.exp (u - t) * ‖v - w‖) := by
  obtain ⟨L, hL0, hL⟩ := Crit.OscTilt.exists_abs_bandG_sub_le (d := d)
  refine ⟨L, hL0, fun {u t} hu _ v w => ?_⟩
  have e : ∀ y : Rd d, Real.exp (-t) • y = Real.exp (-u) • (Real.exp (u - t) • y) := fun y => by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [e v, e w]
  refine (hL hu le_rfl _ _).trans (le_of_eq ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-! ## The tuple `(g, e^L R)` -/

section Pair

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The two fields of the tuple comparison: `G₀(z) = X_t(x + e^{-t}z) − X_t(x)` (the profile `g_{t,x}`) and
`G₁(z) = e^L(X_{t−L}(x + e^{-t}z) − X_{t−L}(x))` (the rescaled past profile `e^L R_{t,L,x}`). -/
def pairG (P : Measure Ω) (W : WN d → Ω → ℝ) (t L : ℝ) (x : Rd d) : Fin 2 → Rd d → Ω → ℝ :=
  ![fun z ω => bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω,
    fun z ω => Real.exp L * (bandField P W (t - L) (x + Real.exp (-t) • z) ω - bandField P W (t - L) x ω)]

/-- The means that the tilt `e^{γX_t(x) − γ²t/2}` adds to the two fields. -/
def pairM (γ t L : ℝ) : Fin 2 → Rd d → ℝ :=
  ![fun z => γ * (bandG t (Real.exp (-t) • z) - t),
    fun z => γ * (Real.exp L * (bandG (t - L) (Real.exp (-t) • z) - (t - L)))]

@[simp] theorem pairG_zero (P : Measure Ω) (W : WN d → Ω → ℝ) (t L : ℝ) (x z : Rd d) (ω : Ω) :
    pairG P W t L x 0 z ω = bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω := rfl

@[simp] theorem pairG_one (P : Measure Ω) (W : WN d → Ω → ℝ) (t L : ℝ) (x z : Rd d) (ω : Ω) :
    pairG P W t L x 1 z ω =
      Real.exp L * (bandField P W (t - L) (x + Real.exp (-t) • z) ω - bandField P W (t - L) x ω) := rfl

@[simp] theorem pairM_zero (γ t L : ℝ) (z : Rd d) : pairM γ t L 0 z = γ * (bandG t (Real.exp (-t) • z) - t) := rfl

@[simp] theorem pairM_one (γ t L : ℝ) (z : Rd d) :
    pairM γ t L 1 z = γ * (Real.exp L * (bandG (t - L) (Real.exp (-t) • z) - (t - L))) := rfl

theorem pairG_at_zero (P : Measure Ω) (W : WN d → Ω → ℝ) (t L : ℝ) (x : Rd d) (i : Fin 2) (ω : Ω) :
    pairG P W t L x i 0 ω = 0 := by
  fin_cases i <;> simp

/-- `G₁` is MinkowskiContent's coarse increment at time `t − L` and scale `e^{−L}`. -/
theorem pairG_one_eq_coarseIncr (P : Measure Ω) (W : WN d → Ω → ℝ) (t L : ℝ) (x z : Rd d) (ω : Ω) :
    pairG P W t L x 1 z ω = Coarse.coarseIncr P W (t - L) x (Real.exp (-L)) z ω := by
  have e : Real.exp (-L) * Real.exp (-(t - L)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [pairG_one, Coarse.coarseIncr, e, Real.exp_neg L, inv_inv]

theorem measurable_pairG (t L : ℝ) (x : Rd d) (i : Fin 2) (z : Rd d) : Measurable (pairG P W t L x i z) := by
  fin_cases i
  · exact (Field.measurable_bandField t _).sub (Field.measurable_bandField t x)
  · exact measurable_const.mul ((Field.measurable_bandField _ _).sub (Field.measurable_bandField _ x))

theorem continuous_pairG (hW : IsWhiteNoise P W) (t L : ℝ) (x : Rd d) (i : Fin 2) (ω : Ω) :
    Continuous fun z => pairG P W t L x i z ω := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  fin_cases i
  · exact ((hH.continuous_space t ω).comp (by fun_prop)).sub continuous_const
  · exact continuous_const.mul (((hH.continuous_space (t - L) ω).comp (by fun_prop)).sub continuous_const)

/-- `(−X_·(x), G₀, G₁)` is jointly Gaussian. -/
theorem isGaussianProcess_pair (hW : IsWhiteNoise P W) (t L : ℝ) (x : Rd d) :
    IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin 2 × Rd d)) ω => Sum.elim (fun s : ℝ≥0 => -bandField P W s x ω)
      (fun p : Fin 2 × Rd d => pairG P W t L x p.1 p.2 ω) i) P := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  set F : Fin 2 → Rd d → WN d := ![fun z => bandT t (x + Real.exp (-t) • z) - bandT t x,
    fun z => Real.exp L • (bandT (t - L) (x + Real.exp (-t) • z) - bandT (t - L) x)] with hF
  refine (hW.isGaussianProcess_comp (Sum.elim (fun s : ℝ≥0 => (-1 : ℝ) • bandT (s : ℝ) x)
    (fun p : Fin 2 × Rd d => F p.1 p.2))).congr fun i => ?_
  rcases i with s | ⟨i, z⟩
  · filter_upwards [hW.smul_ae (-1) (bandT (s : ℝ) x), hH.ae_eq (s : ℝ) x] with ω h1 h2
    simp only [Sum.elim_inl] at h1 ⊢
    rw [h1, h2]
    ring
  · fin_cases i
    · filter_upwards [hW.sub_ae (bandT t (x + Real.exp (-t) • z)) (bandT t x),
        hH.ae_eq t (x + Real.exp (-t) • z), hH.ae_eq t x] with ω h1 h2 h3
      simp only [Sum.elim_inr, hF, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, pairG_zero] at h1 ⊢
      rw [h1, h2, h3]
    · filter_upwards [hW.smul_ae (Real.exp L) (bandT (t - L) (x + Real.exp (-t) • z) - bandT (t - L) x),
        hW.sub_ae (bandT (t - L) (x + Real.exp (-t) • z)) (bandT (t - L) x),
        hH.ae_eq (t - L) (x + Real.exp (-t) • z), hH.ae_eq (t - L) x] with ω h0 h1 h2 h3
      simp only [Sum.elim_inr, hF, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pairG_one] at h0 h1 ⊢
      rw [h0, h1, h2, h3]

theorem integral_pairG_eq_zero (hW : IsWhiteNoise P W) (t L : ℝ) (x : Rd d) (i : Fin 2) (z : Rd d) :
    ∫ ω, pairG P W t L x i z ω ∂P = 0 := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  fin_cases i
  · exact Crit.OscTilt.integral_osc_eq_zero hW t x z
  · simp only [Fin.mk_one, Fin.isValue, pairG_one]
    rw [integral_const_mul, integral_sub (hH.integrable hW _ _) (hH.integrable hW _ _), hH.integral_eq_zero hW,
      hH.integral_eq_zero hW, sub_zero, mul_zero]

theorem integral_pairG_sub_sq_le (hW : IsWhiteNoise P W) (t L : ℝ) (x : Rd d) (i : Fin 2) (z w : Rd d) :
    ∫ ω, (pairG P W t L x i z ω - pairG P W t L x i w ω) ^ 2 ∂P ≤
      ConformalDimension.Chaos.bandL d * dist z w ^ 2 := by
  fin_cases i
  · exact Crit.OscTilt.integral_osc_sub_sq_le hW t x z w
  · simp only [Fin.mk_one, Fin.isValue]
    simp_rw [pairG_one_eq_coarseIncr]
    rw [dist_eq_norm]
    exact Coarse.integral_coarseIncr_sub_sq_le hW (t - L) x (Real.exp_pos _) z w

/-- `E[(−X_s(x)) (X_u(y) − X_u(y'))] = −(G_{min(s,u)}(x − y) − G_{min(s,u)}(x − y'))`. -/
theorem integral_path_mul_sub (hW : IsWhiteNoise P W) (s u : ℝ) (x y y' : Rd d) :
    ∫ ω, -bandField P W s x ω * (bandField P W u y ω - bandField P W u y' ω) ∂P =
      -(bandG (min s u) (x - y) - bandG (min s u) (x - y')) := by
  have hP := hW.isProbabilityMeasure
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  have hm := fun (v : ℝ) (y : Rd d) => Coarse.memLp_bandField hW v y
  have hcov : ∀ y : Rd d, ∫ ω, bandField P W s x ω * bandField P W u y ω ∂P = bandG (min s u) (x - y) := by
    intro y
    have h := covariance_eq_sub (hm s x) (hm u y)
    rw [hH.covariance_eq hW, hH.integral_eq_zero hW, hH.integral_eq_zero hW, mul_zero, sub_zero] at h
    exact h.symm
  have hint : ∀ y : Rd d, Integrable (fun ω => bandField P W s x ω * bandField P W u y ω) P :=
    fun y => (hm s x).integrable_mul (hm u y)
  have e : ∀ ω, -bandField P W s x ω * (bandField P W u y ω - bandField P W u y' ω) =
      -(bandField P W s x ω * bandField P W u y ω - bandField P W s x ω * bandField P W u y' ω) := fun ω => by ring
  simp_rw [e]
  rw [integral_neg, integral_sub (hint _) (hint _), hcov, hcov]

/-- **The premises of OT for the tuple** (MK l. 1846, the omitted-past estimates): for `0 ≤ L ≤ t`, uniformly in `t`, `L`,
`x`: the fields vanish at `0`, are jointly Gaussian with the path `−X_·(x)` (a standard Brownian motion), centred and
continuous; their increments have variance `≤ Cc‖z − w‖²`, their covariance with the path is `≤ Cc‖z − w‖` at every
time, and the tilt means are bounded by `M₀` on `B̄(0, ρ)`. -/
theorem pair_hypotheses {γ : ℝ} (hγ : 0 ≤ γ) (ρ : ℝ) :
    ∃ Cc M₀ : ℝ, 0 ≤ Cc ∧ 0 ≤ M₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (t L : ℝ) (x : Rd d), 0 ≤ L → L ≤ t →
        (∀ i z w, ∫ ω, (pairG P W t L x i z ω - pairG P W t L x i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) ∧
        (∀ i z w (s : ℝ≥0), |∫ ω, -bandField P W s x ω * (pairG P W t L x i z ω - pairG P W t L x i w ω) ∂P| ≤
          Cc * dist z w) ∧
        (∀ i (z : Rd d), ‖z‖ ≤ ρ → |pairM γ t L i z| ≤ M₀) := by
  obtain ⟨Ck, hCk0, hCk⟩ := MinkowskiContent.Field.exists_one_sub_kk_le (d := d)
  obtain ⟨Lk, hLk0, hLk⟩ := exists_abs_bandG_sub_le_exp (d := d)
  have hR0 : 0 ≤ max ρ 0 := le_max_right _ _
  refine ⟨max (ConformalDimension.Chaos.bandL d) Lk, γ * (Ck * max ρ 0), hLk0.trans (le_max_right _ _),
    mul_nonneg hγ (mul_nonneg hCk0 hR0), ?_⟩
  intro Ω _ P W hW t L x hL hLt
  have ht : 0 ≤ t := hL.trans hLt
  have htL : 0 ≤ t - L := by linarith
  refine ⟨fun i z w => (integral_pairG_sub_sq_le hW t L x i z w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), fun i z w s => ?_, fun i z hz => ?_⟩
  · -- the path covariance
    have hb : ∀ u : ℝ, 0 ≤ u → u ≤ t → Real.exp L * Real.exp (u - t) ≤ Real.exp L * Real.exp (u - t) := fun _ _ _ =>
      le_rfl
    clear hb
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, pairG_zero, sub_sub_sub_cancel_right]
      rw [integral_path_mul_sub hW, abs_neg]
      set u := min (s : ℝ) t with hu
      have hu0 : 0 ≤ u := le_min s.2 ht
      have hut : u ≤ t := min_le_right _ _
      have e : ∀ v : Rd d, x - (x + Real.exp (-t) • v) = Real.exp (-t) • -v := fun v => by
        rw [smul_neg]; abel
      rw [e, e]
      refine (hLk hu0 hut _ _).trans ?_
      rw [neg_sub_neg, norm_sub_rev, ← dist_eq_norm]
      have h1 : Real.exp (u - t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc Lk * (Real.exp (u - t) * dist z w) ≤ Lk * (1 * dist z w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 dist_nonneg) hLk0
        _ ≤ max (ConformalDimension.Chaos.bandL d) Lk * dist z w := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · simp only [Fin.mk_one, Fin.isValue, pairG_one]
      have e1 : ∀ ω, -bandField P W s x ω * (Real.exp L * (bandField P W (t - L) (x + Real.exp (-t) • z) ω -
          bandField P W (t - L) x ω) - Real.exp L * (bandField P W (t - L) (x + Real.exp (-t) • w) ω -
          bandField P W (t - L) x ω)) = Real.exp L * (-bandField P W s x ω *
          (bandField P W (t - L) (x + Real.exp (-t) • z) ω - bandField P W (t - L) (x + Real.exp (-t) • w) ω)) :=
        fun ω => by ring
      simp_rw [e1]
      rw [integral_const_mul, integral_path_mul_sub hW, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
      set u := min (s : ℝ) (t - L) with hu
      have hu0 : 0 ≤ u := le_min s.2 htL
      have hut : u ≤ t := (min_le_right _ _).trans (by linarith)
      have e : ∀ v : Rd d, x - (x + Real.exp (-t) • v) = Real.exp (-t) • -v := fun v => by
        rw [smul_neg]; abel
      rw [e, e]
      have h2 := hLk hu0 hut (-z) (-w)
      rw [neg_sub_neg, norm_sub_rev, ← dist_eq_norm] at h2
      have h3 : Real.exp L * Real.exp (u - t) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have : u ≤ t - L := min_le_right _ _
        linarith
      calc Real.exp L * |bandG u (Real.exp (-t) • -z) - bandG u (Real.exp (-t) • -w)|
          ≤ Real.exp L * (Lk * (Real.exp (u - t) * dist z w)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Lk * ((Real.exp L * Real.exp (u - t)) * dist z w) := by ring
        _ ≤ Lk * (1 * dist z w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 dist_nonneg) hLk0
        _ ≤ max (ConformalDimension.Chaos.bandL d) Lk * dist z w := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · -- the means
    have hz' : ‖z‖ ≤ max ρ 0 := hz.trans (le_max_left _ _)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, pairM_zero]
      have hm := Coarse.bandG_sub_self_mem hCk0 hCk ht z
      rw [abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      rw [abs_le]
      constructor <;> nlinarith [norm_nonneg z]
    · simp only [Fin.mk_one, Fin.isValue, pairM_one]
      have e : Real.exp (-t) • z = Real.exp (-(t - L)) • (Real.exp (-L) • z) := by
        rw [smul_smul, ← Real.exp_add]; congr 2; ring
      have hm := Coarse.bandG_sub_self_mem hCk0 hCk htL (Real.exp (-L) • z)
      rw [← e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hm
      have hLL : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hEL := Real.exp_pos L
      have h0 : 0 ≤ Ck * (Real.exp (-L) * ‖z‖) := by positivity
      have h4 : |bandG (t - L) (Real.exp (-t) • z) - (t - L)| ≤ Ck * (Real.exp (-L) * ‖z‖) :=
        abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
      calc Real.exp L * |bandG (t - L) (Real.exp (-t) • z) - (t - L)|
          ≤ Real.exp L * (Ck * (Real.exp (-L) * ‖z‖)) := mul_le_mul_of_nonneg_left h4 hEL.le
        _ = Ck * ‖z‖ * (Real.exp L * Real.exp (-L)) := by ring
        _ ≤ Ck * max ρ 0 := by rw [hLL, mul_one]; exact mul_le_mul_of_nonneg_left hz' hCk0

end Pair

/-! ## The Cameron–Martin tilt of a killed functional of the tuple -/

section Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The tilt** `e^{γX_t(x) − γ²t/2}` of a killed functional of `(Y^a_·(x), G₀, G₁)` (MK l. 1835–1846): the height becomes
`a − X_s(x)` and the fields acquire the means `pairM`. Upper bound for any measurable event `E` inside the closed survival
event, with the closed killing condition. -/
theorem lintegral_tilt_pair_le (hW : IsWhiteNoise P W) (γ : ℝ) {t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (a : ℝ)
    (x : Rd d) {f : ℝ → ℝ} (hf : Measurable f) (lam ρ : ℝ) {E : Set Ω} (hE : MeasurableSet E)
    (hEsub : ∀ ω ∈ E, ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ a u x ω) :
    ∫⁻ ω in E, ENNReal.ofReal (f (height P W γ a t x ω)) *
        (∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|))) *
        ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P ≤
      ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ a}.indicator (fun ω =>
        ENNReal.ofReal (f (a - bandField P W t x ω)) * ∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ,
          ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω + pairM γ t L i z|))) ω ∂P := by
  have ht : 0 ≤ t := hL.trans hLt
  have htL : 0 ≤ t - L := by linarith
  have hLt' : t - L ≤ t := by linarith
  obtain ⟨S₁, hS₁s, hS₁c, hS₁d⟩ := Crit.OscTilt.exists_countable_dense_subset' (Icc (0 : ℝ) t)
  obtain ⟨S₂, hS₂s, hS₂c, hS₂d⟩ := Crit.OscTilt.exists_countable_dense_subset' (closedBall (0 : Rd d) ρ)
  set A : Set (ℝ × Rd d → ℝ) := {F | ∀ s ∈ S₁, F (s, x) ≤ a + γ * s} with hAdef
  set Φ : (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun F => A.indicator (fun F => ENNReal.ofReal (f (a + γ * t - F (t, x))) *
      ((⨆ v ∈ S₂, ENNReal.ofReal (Real.exp (lam * |F (t, x + Real.exp (-t) • v) - F (t, x)|))) *
        (⨆ v ∈ S₂, ENNReal.ofReal (Real.exp (lam * |Real.exp L * (F (t - L, x + Real.exp (-t) • v) -
          F (t - L, x))|))))) F with hΦdef
  have hset : MeasurableSet A := by
    have e : A = ⋂ s ∈ S₁, {F : ℝ × Rd d → ℝ | F (s, x) ≤ a + γ * s} := by ext F; simp [hAdef]
    rw [e]
    exact MeasurableSet.biInter hS₁c fun s _ => measurableSet_le (measurable_pi_apply _) measurable_const
  have hΦ : Measurable Φ := by
    refine Measurable.indicator ?_ hset
    refine (ENNReal.measurable_ofReal.comp (hf.comp (measurable_const.sub (measurable_pi_apply _)))).mul
      (Measurable.mul ?_ ?_)
    · refine Measurable.biSup S₂ hS₂c fun v _ => ?_
      have hm : Measurable fun F : ℝ × Rd d → ℝ => F (t, x + Real.exp (-t) • v) - F (t, x) :=
        (measurable_pi_apply _).sub (measurable_pi_apply _)
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm.abs))
    · refine Measurable.biSup S₂ hS₂c fun v _ => ?_
      have hm : Measurable fun F : ℝ × Rd d → ℝ =>
          Real.exp L * (F (t - L, x + Real.exp (-t) • v) - F (t - L, x)) :=
        measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm.abs))
  have hsup : ∀ (i : Fin 2) (ω : Ω), ⨆ z ∈ closedBall (0 : Rd d) ρ,
      ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|)) ≤
        ⨆ v ∈ S₂, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i v ω|)) := fun i ω =>
    Crit.OscTilt.biSup_ofReal_le_of_subset_closure (g := fun v => Real.exp (lam * |pairG P W t L x i v ω|))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pairG hW t L x i ω).abs)) hS₂d
  -- step 1: pointwise bound on `E`
  have h1 : ∫⁻ ω in E, ENNReal.ofReal (f (height P W γ a t x ω)) *
        (∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|))) *
        ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P ≤
      ∫⁻ ω, Φ (fun p => bandField P W p.1 p.2 ω) *
        ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P := by
    rw [← lintegral_indicator hE]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have hmem : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω) ∈ A := by
        intro s hs
        have := hEsub ω hω s (hS₁s hs)
        simp only [height] at this
        show bandField P W s x ω ≤ a + γ * s
        linarith
      simp only [hΦdef, indicator_of_mem hmem, Fin.prod_univ_two]
      exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (hsup 0 ω) (hsup 1 ω))) le_rfl
    · rw [indicator_of_notMem hω]
      positivity
  refine h1.trans ?_
  -- step 2: the Cameron–Martin tilt
  rw [Coarse.lintegral_mul_tilt_bandField hW ht x γ hΦ]
  -- step 3: evaluate the shifted functional
  refine lintegral_mono fun ω => ?_
  by_cases hω : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω + γ * bandG (min p.1 t) (p.2 - x)) ∈ A
  · have hall : ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ a := by
      refine Crit.OscTilt.forall_le_of_subset_closure (Filtration.continuous_bandField_time P W x ω) hS₁d
        fun s hs => ?_
      have h := hω s hs
      have hs' := hS₁s hs
      simp only [sub_self, min_eq_left hs'.2, ConformalDimension.Chaos.bandG_self hs'.1] at h
      linarith
    have hmem : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ a} := hall
    simp only [hΦdef, indicator_of_mem hω, indicator_of_mem hmem, Fin.prod_univ_two]
    refine mul_le_mul' (le_of_eq ?_) (mul_le_mul' ?_ ?_)
    · congr 2
      simp only [sub_self, min_self, ConformalDimension.Chaos.bandG_self ht]
      ring
    · refine le_trans (le_of_eq (iSup_congr fun v => iSup_congr fun _ => ?_)) (biSup_mono fun v hv => hS₂s hv)
      congr 4
      simp only [pairG_zero, pairM_zero, sub_self, min_self, ConformalDimension.Chaos.bandG_self ht,
        add_sub_cancel_left]
      ring
    · refine le_trans (le_of_eq (iSup_congr fun v => iSup_congr fun _ => ?_)) (biSup_mono fun v hv => hS₂s hv)
      congr 4
      simp only [pairG_one, pairM_one, sub_self, min_eq_left hLt', ConformalDimension.Chaos.bandG_self htL,
        add_sub_cancel_left]
      ring
  · simp only [hΦdef, indicator_of_notMem hω]
    positivity

end Tilt

/-! ## The tuple comparison (`MK:thm12.1#tuple-comparison`) -/

/-- The endpoint weight `f_T(y) = e^{−η|y − T|}` has an `η`-Lipschitz logarithm. -/
theorem abs_log_exp_neg_abs_sub_le (η T y y' : ℝ) (hη : 0 ≤ η) :
    |Real.log (Real.exp (-(η * |y - T|))) - Real.log (Real.exp (-(η * |y' - T|)))| ≤ η * |y - y'| := by
  rw [Real.log_exp, Real.log_exp]
  have h := abs_abs_sub_abs_le_abs_sub (y - T) (y' - T)
  rw [sub_sub_sub_cancel_right] at h
  calc |-(η * |y - T|) - -(η * |y' - T|)| = η * |(|y - T| - |y' - T|)| := by
        rw [show -(η * |y - T|) - -(η * |y' - T|) = -(η * (|y - T| - |y' - T|)) by ring, abs_neg, abs_mul,
          abs_of_nonneg hη]
    _ ≤ η * |y - y'| := mul_le_mul_of_nonneg_left h hη

/-- **`MK:thm12.1#tuple-comparison`** (MK l. 1846–1847): OT's finite-tuple comparison (6.2) for the tuple `(g, e^L R)`
after the tilt, with variance rate one, drift `0` and endpoint weight `f_T(y) = e^{−η|y − T|}`: the killed functional
with the profile weight is at most `C` times the killed endpoint functional of a rate-one Brownian motion from `a` with
the barrier enlarged by `A`, i.e. the Wiener killed functional from `a + A`. `A`, `C` depend only on `γ`, `ρ`, `λ`, `η`
(and `d`): not on `a`, `T`, `t`, `L`, `x`. -/
theorem exists_tuple_comparison {γ : ℝ} (hγ : 0 ≤ γ) {ρ : ℝ} (hρ : 0 ≤ ρ) {lam η : ℝ} (hlam : 0 < lam)
    (hη : 0 < η) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (t L a T : ℝ) (x : Rd d), 0 ≤ L → L ≤ t → 0 ≤ a →
        ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ a}.indicator (fun ω =>
          ENNReal.ofReal (Real.exp (-(η * |a - bandField P W t x ω - T|))) * ∏ i : Fin 2,
            ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω + pairM γ t L i z|))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw := by
  obtain ⟨Cc, M₀, hCc0, hM₀0, hph⟩ := pair_hypotheses (d := d) hγ ρ
  obtain ⟨A₀, C₀, hA₀, hC₀, hmain⟩ := Gauss.lintegral_exp_sup_killed_le (d := d) 2
    (fun _ => closedBall (0 : Rd d) ρ) (fun _ => isCompact_closedBall _ _) 1 0 Cc M₀ one_pos hlam hη
  refine ⟨A₀ + 1, max C₀ (Real.exp (2 * (lam * M₀))), by linarith,
    le_trans hC₀ (le_max_left _ _), ?_⟩
  intro Ω _ P W hW t L a T x hL hLt ha
  have hP := hW.isProbabilityMeasure
  have ht : 0 ≤ t := hL.trans hLt
  set f : ℝ → ℝ := fun y => Real.exp (-(η * |y - T|)) with hfdef
  have hf : Measurable f := Real.measurable_exp.comp ((measurable_const.mul (measurable_id.sub_const T).abs).neg)
  have hX0 : ∀ y ω, bandField P W 0 y ω = 0 := fun y ω =>
    ConformalDimension.Chaos.bandField_of_nonpos (le_refl (0 : ℝ)) y ω
  have hW1 : ∀ c : ℝ, c ≤ max C₀ (Real.exp (2 * (lam * M₀))) →
      ENNReal.ofReal c * ∫⁻ w in Killed.survSet (a + (A₀ + 1)) 0 t.toNNReal, ENNReal.ofReal (f (a + w t.toNNReal))
        ∂BouRabeeGwynne.realWienerLaw ≤ ENNReal.ofReal (max C₀ (Real.exp (2 * (lam * M₀)))) *
        ∫⁻ w in Killed.survSet (a + (A₀ + 1)) 0 t.toNNReal, ENNReal.ofReal (f (a + w t.toNNReal))
          ∂BouRabeeGwynne.realWienerLaw := fun c hc => mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl
  -- the product of the suprema is at most `e^{2λM₀}` when the fields vanish
  rcases ht.eq_or_lt with ht0 | ht0
  · -- `t = 0`
    subst ht0
    have hL0 : L = 0 := le_antisymm hLt hL
    subst hL0
    have hprod : ∀ ω, ∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ,
        ENNReal.ofReal (Real.exp (lam * |pairG P W 0 0 x i z ω + pairM γ 0 0 i z|)) ≤
          ENNReal.ofReal (Real.exp (2 * (lam * M₀))) := by
      intro ω
      have hb : ∀ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ,
          ENNReal.ofReal (Real.exp (lam * |pairG P W 0 0 x i z ω + pairM γ 0 0 i z|)) ≤
            ENNReal.ofReal (Real.exp (lam * M₀)) := by
        intro i
        refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hG : pairG P W 0 0 x i z ω = 0 := by
          fin_cases i <;> simp [hX0]
        rw [hG, zero_add]
        exact mul_le_mul_of_nonneg_left ((hph P W hW 0 0 x le_rfl le_rfl).2.2 i z
          (mem_closedBall_zero_iff.1 hz)) hlam.le
      rw [Fin.prod_univ_two]
      calc _ ≤ ENNReal.ofReal (Real.exp (lam * M₀)) * ENNReal.ofReal (Real.exp (lam * M₀)) :=
            mul_le_mul' (hb 0) (hb 1)
        _ = ENNReal.ofReal (Real.exp (2 * (lam * M₀))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hle : ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ) 0, bandField P W s x ω ≤ a}.indicator (fun ω =>
        ENNReal.ofReal (f (a - bandField P W 0 x ω)) * ∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ,
          ENNReal.ofReal (Real.exp (lam * |pairG P W 0 0 x i z ω + pairM γ 0 0 i z|))) ω ∂P ≤
        ENNReal.ofReal (Real.exp (2 * (lam * M₀))) * ENNReal.ofReal (f a) := by
      calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (Real.exp (2 * (lam * M₀))) * ENNReal.ofReal (f a) ∂P := by
            refine lintegral_mono fun ω => ?_
            refine (indicator_le_self _ _ ω).trans ?_
            simp only [hX0, sub_zero]
            rw [mul_comm]
            exact mul_le_mul' (hprod ω) le_rfl
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    refine hle.trans (le_trans ?_ (hW1 _ (le_max_right _ _)))
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (Crit.OscTilt.lintegral_indicator_le_survSet hW x (0 : ℝ).toNNReal a A₀ hf)
    have hall : ∀ ω, ω ∈ {ω | ∀ s ≤ (0 : ℝ).toNNReal, -A₀ ≤ a + 1 * (-bandField P W s x ω) + 0 * s} := by
      intro ω s hs
      rw [Real.toNNReal_zero, nonpos_iff_eq_zero] at hs
      subst hs
      simp only [NNReal.coe_zero, hX0, neg_zero, mul_zero, add_zero]
      linarith
    rw [lintegral_congr fun ω => indicator_of_mem (hall ω) _]
    simp only [Real.toNNReal_zero, NNReal.coe_zero, hX0, neg_zero, mul_zero, add_zero]
    rw [lintegral_const, measure_univ, mul_one]
  -- `t > 0`: OT with `k = 2`
  have hT : 0 < t.toNNReal := Real.toNNReal_pos.2 ht0
  have hTt : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht
  obtain ⟨hincr, hcross, hmK⟩ := hph P W hW t L x hL hLt
  have hOTapp := hmain P (fun s ω => -bandField P W s x ω) (pairG P W t L x) (pairM γ t L) (fun _ => 0) f a
    t.toNNReal ha hT (Crit.OscTilt.isBrownianReal_neg_bandField hW x) (isGaussianProcess_pair hW t L x)
    (fun i z => integral_pairG_eq_zero hW t L x i z) (fun i ω => (continuous_pairG hW t L x i ω).continuousOn)
    (fun _ => mem_closedBall_self hρ) (fun i z w _ _ => hincr i z w) (fun i z w s _ _ _ => hcross i z w s)
    (fun i => by simp only [pairG_at_zero]; simp [hCc0])
    (fun i s _ => by simp only [pairG_at_zero, mul_zero, integral_zero, abs_zero]; exact hCc0)
    (fun i z hz => hmK i z (mem_closedBall_zero_iff.1 hz)) (fun y => Real.exp_pos _)
    (fun y y' => abs_log_exp_neg_abs_sub_le η T y y' hη.le)
  refine le_trans ?_ ((hOTapp.trans (mul_le_mul' le_rfl
    (Crit.OscTilt.lintegral_indicator_le_survSet hW x t.toNNReal a A₀ hf))).trans
      (hW1 _ (le_max_left _ _)))
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ a}
  · have hmem : ω ∈ {ω | ∀ s ≤ t.toNNReal, 0 ≤ a + 1 * (-bandField P W s x ω) + 0 * s} := by
      intro s hs
      have hs' : (s : ℝ) ≤ t := by rw [← hTt]; exact_mod_cast hs
      have := hω s ⟨s.2, hs'⟩
      linarith
    rw [indicator_of_mem hω, indicator_of_mem hmem, mul_comm, hTt]
    simp only [one_mul, zero_mul, add_zero, ← sub_eq_add_neg, hfdef]
    exact le_rfl
  · rw [indicator_of_notMem hω]
    positivity

/-! ## The killed one-point bounds -/

section Point

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {ρ : ℝ}

/-- `e^{c‖g_{t,x}‖} ≤ sup_{|z| ≤ ρ} e^{c|G₀(z)|}`. -/
theorem ofReal_exp_norm_prof_le (hρ : 0 ≤ ρ) (c t L : ℝ) (x : Rd d) (ω : Ω) :
    ENNReal.ofReal (Real.exp (c * ‖prof P W ρ t x ω‖)) ≤
      ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (c * |pairG P W t L x 0 z ω|)) := by
  obtain ⟨z, hz⟩ := Profile.exists_norm_eq_abs hρ (prof P W ρ t x ω)
  refine le_iSup₂_of_le (z : Rd d) z.2 (le_of_eq ?_)
  rw [hz, Profile.prof_apply, pairG_zero]

/-- `e^{c e^L ‖R_{t,L,x}‖} ≤ sup_{|z| ≤ ρ} e^{c|G₁(z)|}`. -/
theorem ofReal_exp_norm_pastProf_le (hρ : 0 ≤ ρ) (c t L : ℝ) (x : Rd d) (ω : Ω) :
    ENNReal.ofReal (Real.exp (c * (Real.exp L * ‖pastProf P W ρ L t x ω‖))) ≤
      ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (c * |pairG P W t L x 1 z ω|)) := by
  obtain ⟨z, hz⟩ := Profile.exists_norm_eq_abs hρ (pastProf P W ρ L t x ω)
  refine le_iSup₂_of_le (z : Rd d) z.2 (le_of_eq ?_)
  rw [hz, Profile.pastProf_apply, pairG_one, abs_mul, abs_of_pos (Real.exp_pos L)]

/-- Each supremum of the tuple functional is at least `1` (the base point `z = 0`). -/
theorem one_le_iSup_pair (hρ : 0 ≤ ρ) (c t L : ℝ) (x : Rd d) (i : Fin 2) (ω : Ω) :
    1 ≤ ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (c * |pairG P W t L x i z ω|)) := by
  refine le_iSup₂_of_le (0 : Rd d) (mem_closedBall_self hρ) (le_of_eq ?_)
  rw [pairG_at_zero, abs_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]

/-- `e^{dt} e^{−γ(Y − T) − η|Y − T|} = e^{γ(T − a)} e^{−η|Y − T|} e^{γX − γ²t/2}` for `Y = a + γt − X` at `γ² = 2d`. -/
theorem exp_mul_exp_height_eq {γ : ℝ} (hγd : γ ^ 2 = 2 * d) (η a t T X : ℝ) :
    Real.exp (d * t) * Real.exp (-(γ * (a + γ * t - X - T)) - η * |a + γ * t - X - T|) =
      Real.exp (γ * (T - a)) * (Real.exp (-(η * |a + γ * t - X - T|)) * Real.exp (γ * X - γ ^ 2 * t / 2)) := by
  have hd : (d : ℝ) = γ ^ 2 / 2 := by linarith
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hd]
  congr 1
  ring

/-- The real pointwise bound behind (12.4): `C D^κ e^{C(n + N')} ≤ C e^{−κL} e^{λn} e^{λr}` for `D = e^{−L} r`,
`N' ≤ n + r`, `λ ≥ 2C`, `λ ≥ κ + C`. -/
theorem lip_real_le {C κ L lam D n r N' : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hr : 0 ≤ r) (hD : D = Real.exp (-L) * r)
    (hN' : N' ≤ n + r) (hl1 : 2 * C ≤ lam) (hl2 : κ + C ≤ lam) (hn : 0 ≤ n) :
    C * D ^ κ * Real.exp (C * (n + N')) ≤ C * Real.exp (-(κ * L)) * (Real.exp (lam * n) * Real.exp (lam * r)) := by
  have h1 : D ^ κ ≤ Real.exp (-(κ * L)) * Real.exp (κ * r) := by
    rw [hD, Real.mul_rpow (Real.exp_pos _).le hr, ← Real.exp_mul, show -L * κ = -(κ * L) by ring]
    exact mul_le_mul_of_nonneg_left (Profile.rpow_le_exp_mul hr hκ) (Real.exp_pos _).le
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  calc C * D ^ κ * Real.exp (C * (n + N'))
      ≤ C * (Real.exp (-(κ * L)) * Real.exp (κ * r)) * Real.exp (C * (n + (n + r))) := by
        gcongr
    _ = C * Real.exp (-(κ * L)) * Real.exp (2 * C * n + (κ + C) * r) := by
        have e1 : Real.exp (-(κ * L)) * Real.exp (κ * r) * Real.exp (C * (n + (n + r))) =
            Real.exp (-(κ * L)) * Real.exp (2 * C * n + (κ + C) * r) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        calc C * (Real.exp (-(κ * L)) * Real.exp (κ * r)) * Real.exp (C * (n + (n + r)))
            = C * (Real.exp (-(κ * L)) * Real.exp (κ * r) * Real.exp (C * (n + (n + r)))) := by ring
          _ = _ := by rw [e1]; ring
    _ ≤ C * Real.exp (-(κ * L)) * Real.exp (lam * n + lam * r) := by
        gcongr
    _ = _ := by rw [Real.exp_add]

/-- **Freezing a mark of the fine noise with the survival indicator**: `{t < τ_a(x)}`, `X_t(x)`, `g_{t,x}`,
`g^{[L]}_{t,x}` are `𝓕_t`-measurable, the mark is independent of `𝓕_t`. -/
theorem lintegral_freeze_alive (hW : IsWhiteNoise P W) (Q a ρ : ℝ) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (x : Rd d)
    {S : Set (Rd d)} {Zx : Ω → 𝒵} (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] Zx)
    {Ψ : (ℝ × ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (((alive P W Q a t x).indicator (fun _ => (1 : ℝ)) ω, bandField P W t x ω, prof P W ρ t x ω,
        winProf P W ρ L t x ω), Zx ω) ∂P =
      ∫⁻ ω, ∫⁻ z, Ψ (((alive P W Q a t x).indicator (fun _ => (1 : ℝ)) ω, bandField P W t x ω, prof P W ρ t x ω,
        winProf P W ρ L t x ω), z) ∂(P.map Zx) ∂P := by
  have := hW.isProbabilityMeasure
  have hVf : Measurable[Field.filt P W t] fun ω => ((alive P W Q a t x).indicator (fun _ => (1 : ℝ)) ω,
      bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) := by
    refine Measurable.prodMk (m := Field.filt P W t) ((measurable_const : Measurable[Field.filt P W t]
      fun _ : Ω => (1 : ℝ)).indicator (Filtration.measurableSet_alive_filt hW Q a ht le_rfl x)) ?_
    refine Measurable.prodMk (m := Field.filt P W t) (Field.measurable_bandField_filt hW le_rfl x) ?_
    exact Measurable.prodMk (m := Field.filt P W t) (Profile.measurable_prof_filt hW ρ le_rfl x)
      (Profile.measurable_winPair_filt hW ρ hL le_rfl x).snd
  have hV := hVf.mono (Field.filt_le t) le_rfl
  have hind := Occupation.indep_filt_comap_of_wnsSigma hW hZ
  have hVZ : IndepFun (fun ω => ((alive P W Q a t x).indicator (fun _ => (1 : ℝ)) ω, bandField P W t x ω,
      prof P W ρ t x ω, winProf P W ρ L t x ω)) Zx P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hVf.comap_le
  exact Filtration.lintegral_freeze hV (Occupation.measurable_of_wnsSigma hZ) hVZ hΨ

/-- **The killed one-point bounds (12.1)/(12.2) at δ = 0** (MK l. 1835–1848): for `0 ≤ L ≤ t`, `a ≥ 0` and a mark `Zx`
of the fine noise after `t` with law `ν`,
`E[e^{dt}|φ(Y − T, g, Zx)|; t < τ_a(x)] ≤ K e^{γ(T−a)} J_t` and
`E[e^{dt}|φ(Y − T, g, Zx) − φ(Y − T, g^{[L]}, Zx)|; t < τ_a(x)] ≤ K e^{−κL} e^{γ(T−a)} J_t`,
`J_t = E[e^{−η|a + w_t − T|}; a + A + w > 0 on [0, t]]` the Wiener killed functional (`exists_tuple_comparison`).
`A`, `K` depend only on `γ, ρ, η, κ, C` (and `d`). -/
theorem exists_point_killed_le {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 ≤ ρ) {ν : Measure 𝒵}
    {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hφ : ProfChar ν φ γ η κ C 1) (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (t L a T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ L → L ≤ t → 0 ≤ a →
        Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
        (∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
            |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω ∂P ≤
          ENNReal.ofReal (K * Real.exp (γ * (T - a))) * ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw) ∧
        (∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
            |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
              φ (height P W γ a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|)) ω ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) *
            ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
              ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw) := by
  set lam : ℝ := 2 * C + κ + 1 with hlamdef
  have hlam : 0 < lam := by positivity
  obtain ⟨A, Ct, hA, hCt, hcmp⟩ := exists_tuple_comparison (d := d) hγ.le hρ hlam hη
  refine ⟨A, C * Ct, hA, mul_nonneg hC hCt, ?_⟩
  intro Ω _ P W hW t L a T x S Zx hL hLt ha hZ hlaw
  have := hW.isProbabilityMeasure
  have ht : 0 ≤ t := hL.trans hLt
  have hφm := hφ.measurable
  set f : ℝ → ℝ := fun y => Real.exp (-(η * |y - T|)) with hfdef
  have hf : Measurable f := Real.measurable_exp.comp ((measurable_const.mul (measurable_id.sub_const T).abs).neg)
  set E := alive P W γ a t x with hEdef
  have hE : MeasurableSet E := Filtration.measurableSet_alive γ a ht x
  have hEsub : ∀ ω ∈ E, ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ a u x ω := fun ω hω u hu => (hω u hu).le
  set J := ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
    ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw with hJdef
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (f (height P W γ a t x ω)) *
    (∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|))) *
    ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) with hFdef
  have hFJ : ∫⁻ ω in E, F ω ∂P ≤ ENNReal.ofReal Ct * J :=
    (lintegral_tilt_pair_le hW γ hL hLt a x hf lam ρ hE hEsub).trans (hcmp P W hW t L a T x hL hLt ha)
  -- the integral of a pointwise bound on `E`
  have hint : ∀ (Ψ : (ℝ × ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 → ℝ≥0∞), Measurable Ψ →
      ∀ (c : ℝ), 0 ≤ c → (∀ ω ∈ E, ∫⁻ z, Ψ ((1, bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω), z) ∂ν ≤
        ENNReal.ofReal c * F ω) → (∀ ω ∉ E, ∀ q z, q.1 = 0 → Ψ (q, z) = 0) →
      ∫⁻ ω, Ψ (((alive P W γ a t x).indicator (fun _ => (1 : ℝ)) ω, bandField P W t x ω, prof P W ρ t x ω,
        winProf P W ρ L t x ω), Zx ω) ∂P ≤ ENNReal.ofReal (c * Ct) * J := by
    intro Ψ hΨ c hc hpt h0
    rw [lintegral_freeze_alive hW γ a ρ ht hL x hZ hΨ, hlaw]
    calc _ ≤ ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal c * F ω) ω ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ E
          · rw [indicator_of_mem hω, indicator_of_mem hω]
            exact hpt ω hω
          · have h00 : ∀ z, Ψ ((0, bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω), z) = 0 :=
              fun z => h0 ω hω _ z rfl
            have hω' : ω ∉ alive P W γ a t x := hω
            simp only [indicator_of_notMem hω', indicator_of_notMem hω, h00, lintegral_zero, le_refl]
      _ = ENNReal.ofReal c * ∫⁻ ω in E, F ω ∂P := by
          rw [lintegral_indicator hE, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal Ct * J) := mul_le_mul' le_rfl hFJ
      _ = ENNReal.ofReal (c * Ct) * J := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
  -- the exponent identity on `E`
  have hexp : ∀ ω (B : ℝ), 0 ≤ B → ENNReal.ofReal (Real.exp (d * t)) * ENNReal.ofReal (B *
      Real.exp (-(γ * (height P W γ a t x ω - T)) - η * |height P W γ a t x ω - T|)) =
      ENNReal.ofReal (Real.exp (γ * (T - a))) * (ENNReal.ofReal B * (ENNReal.ofReal (f (height P W γ a t x ω)) *
        ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)))) := by
    intro ω B hB
    have e := exp_mul_exp_height_eq hγd η a t T (bandField P W t x ω)
    simp only [height] at e ⊢
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    calc Real.exp (d * t) * (B * Real.exp (-(γ * (a + γ * t - bandField P W t x ω - T)) -
          η * |a + γ * t - bandField P W t x ω - T|))
        = B * (Real.exp (d * t) * Real.exp (-(γ * (a + γ * t - bandField P W t x ω - T)) -
          η * |a + γ * t - bandField P W t x ω - T|)) := by ring
      _ = _ := by rw [e]; ring
  -- the suprema
  have hS0 : ∀ ω (c : ℝ), c ≤ lam → ENNReal.ofReal (Real.exp (c * ‖prof P W ρ t x ω‖)) ≤
      ∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|)) := by
    intro ω c hc
    rw [Fin.prod_univ_two]
    calc ENNReal.ofReal (Real.exp (c * ‖prof P W ρ t x ω‖))
        ≤ ENNReal.ofReal (Real.exp (lam * ‖prof P W ρ t x ω‖)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
      _ ≤ (⨆ z ∈ closedBall (0 : Rd d) ρ, ENNReal.ofReal (Real.exp (lam * |pairG P W t L x 0 z ω|))) * 1 := by
          rw [mul_one]; exact ofReal_exp_norm_prof_le hρ lam t L x ω
      _ ≤ _ := mul_le_mul' le_rfl (one_le_iSup_pair hρ lam t L x 1 ω)
  refine ⟨?_, ?_⟩
  · -- the absolute bound
    set Ψ : (ℝ × ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (q.1.1 * (Real.exp (d * t) * |φ (a + γ * t - q.1.2.1 - T) q.1.2.2.1 q.2|)) with hΨdef
    have hΨ : Measurable Ψ := (measurable_fst.fst.mul (measurable_const.mul (hφm.comp
      (((measurable_const.sub measurable_fst.snd.fst).sub_const T).prodMk
        (measurable_fst.snd.snd.fst.prodMk measurable_snd))).abs)).ennreal_ofReal
    have e : ∀ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
        |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω =
        Ψ (((alive P W γ a t x).indicator (fun _ => (1 : ℝ)) ω, bandField P W t x ω, prof P W ρ t x ω,
          winProf P W ρ L t x ω), Zx ω) := by
      intro ω
      by_cases hω : ω ∈ alive P W γ a t x
      · simp only [hΨdef, indicator_of_mem hω, one_mul, height]
      · simp only [hΨdef, indicator_of_notMem hω, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr e]
    refine (hint Ψ hΨ (C * Real.exp (γ * (T - a))) (by positivity) (fun ω hω => ?_)
      (fun ω _ q z hq => by simp [hΨdef, hq])).trans (le_of_eq ?_)
    · set u := height P W γ a t x ω - T
      set g := prof P W ρ t x ω
      have hm : Measurable fun z => ENNReal.ofReal (|φ u g z| ^ (1 : ℝ)) :=
        ((hφ.measurable_apply u g).abs.pow_const _).ennreal_ofReal
      have e1 : ∀ z, Ψ ((1, bandField P W t x ω, g, winProf P W ρ L t x ω), z) =
          ENNReal.ofReal (Real.exp (d * t)) * ENNReal.ofReal (|φ u g z| ^ (1 : ℝ)) := fun z => by
        simp only [hΨdef, one_mul, Real.rpow_one, u, height]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [e1]
      rw [lintegral_const_mul _ hm]
      refine (mul_le_mul' le_rfl (hφ.bound u g)).trans ?_
      rw [hexp ω _ (by positivity), ENNReal.ofReal_mul (p := C) (q := Real.exp (C * ‖g‖)) hC,
        ENNReal.ofReal_mul (p := C) (q := Real.exp (γ * (T - a))) hC, hFdef]
      calc ENNReal.ofReal (Real.exp (γ * (T - a))) * (ENNReal.ofReal C * ENNReal.ofReal (Real.exp (C * ‖g‖)) *
            (ENNReal.ofReal (f (height P W γ a t x ω)) *
              ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2))))
          ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) * (ENNReal.ofReal C *
            (∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ,
              ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|))) *
            (ENNReal.ofReal (f (height P W γ a t x ω)) *
              ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)))) :=
            mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (hS0 ω C (by linarith))) le_rfl)
        _ = _ := by ring
    · congr 1
      ring_nf
  · -- the difference bound
    set Ψ : (ℝ × ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (q.1.1 * (Real.exp (d * t) * |φ (a + γ * t - q.1.2.1 - T) q.1.2.2.1 q.2 -
        φ (a + γ * t - q.1.2.1 - T) q.1.2.2.2 q.2|)) with hΨdef
    have hΨ : Measurable Ψ := by
      have hu : Measurable fun q : (ℝ × ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 => a + γ * t - q.1.2.1 - T :=
        (measurable_const.sub measurable_fst.snd.fst).sub_const T
      exact (measurable_fst.fst.mul (measurable_const.mul ((hφm.comp (hu.prodMk
        (measurable_fst.snd.snd.fst.prodMk measurable_snd))).sub (hφm.comp (hu.prodMk
          (measurable_fst.snd.snd.snd.prodMk measurable_snd)))).abs)).ennreal_ofReal
    have e : ∀ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
        |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
          φ (height P W γ a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|)) ω =
        Ψ (((alive P W γ a t x).indicator (fun _ => (1 : ℝ)) ω, bandField P W t x ω, prof P W ρ t x ω,
          winProf P W ρ L t x ω), Zx ω) := by
      intro ω
      by_cases hω : ω ∈ alive P W γ a t x
      · simp only [hΨdef, indicator_of_mem hω, one_mul, height]
      · simp only [hΨdef, indicator_of_notMem hω, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr e]
    refine (hint Ψ hΨ (C * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) (by positivity) (fun ω hω => ?_)
      (fun ω _ q z hq => by simp [hΨdef, hq])).trans (le_of_eq ?_)
    · set u := height P W γ a t x ω - T
      set g := prof P W ρ t x ω
      set g' := winProf P W ρ L t x ω
      set R := pastProf P W ρ L t x ω
      have hm : Measurable fun z => ENNReal.ofReal (|φ u g z - φ u g' z| ^ (1 : ℝ)) :=
        (((hφ.measurable_apply u g).sub (hφ.measurable_apply u g')).abs.pow_const _).ennreal_ofReal
      have e1 : ∀ z, Ψ ((1, bandField P W t x ω, g, g'), z) =
          ENNReal.ofReal (Real.exp (d * t)) * ENNReal.ofReal (|φ u g z - φ u g' z| ^ (1 : ℝ)) := fun z => by
        simp only [hΨdef, one_mul, Real.rpow_one, u, height]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [e1]
      rw [lintegral_const_mul _ hm]
      refine (mul_le_mul' le_rfl (hφ.lip u g g')).trans ?_
      have hgg : g - g' = R := by
        simp only [g, g', R]
        rw [Profile.prof_eq_add P W ρ L t x ω, add_sub_cancel_left]
      have hreal := lip_real_le (C := C) (κ := κ) (L := L) (lam := lam) (D := ‖g - g'‖) (n := ‖g‖)
        (r := Real.exp L * ‖R‖) (N' := ‖g'‖) hC hκ (by positivity)
        (by rw [hgg, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
        (Profile.norm_winProf_le ρ hL t x ω) (by linarith) (by linarith) (norm_nonneg _)
      have h0 : 0 ≤ C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) := by
        have := Real.rpow_nonneg (norm_nonneg (g - g')) κ
        positivity
      refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hreal (Real.exp_pos _).le))).trans ?_
      rw [hexp ω _ (by positivity), ENNReal.ofReal_mul (p := C * Real.exp (-(κ * L)))
        (q := Real.exp (lam * ‖g‖) * Real.exp (lam * (Real.exp L * ‖R‖))) (by positivity),
        ENNReal.ofReal_mul (p := C * Real.exp (-(κ * L))) (q := Real.exp (γ * (T - a))) (by positivity), hFdef]
      calc ENNReal.ofReal (Real.exp (γ * (T - a))) * (ENNReal.ofReal (C * Real.exp (-(κ * L))) *
            ENNReal.ofReal (Real.exp (lam * ‖g‖) * Real.exp (lam * (Real.exp L * ‖R‖))) *
            (ENNReal.ofReal (f (height P W γ a t x ω)) *
              ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2))))
          ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) * (ENNReal.ofReal (C * Real.exp (-(κ * L))) *
            (∏ i : Fin 2, ⨆ z ∈ closedBall (0 : Rd d) ρ,
              ENNReal.ofReal (Real.exp (lam * |pairG P W t L x i z ω|))) *
            (ENNReal.ofReal (f (height P W γ a t x ω)) *
              ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)))) := by
            refine mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Fin.prod_univ_two]
            exact mul_le_mul' (ofReal_exp_norm_prof_le hρ lam t L x ω)
              (ofReal_exp_norm_pastProf_le hρ lam t L x ω)
        _ = _ := by ring
    · congr 1
      ring_nf

end Point

/-! ## The sampled Green bound in the phase (`MK:thm12.1#sampled-green-phase`) -/

/-- **`MK:thm12.1#sampled-green-phase`** (MK l. 1847–1850): along the grid `t_n = t₀ + nℓ`, the killed endpoint
functionals of the driftless Brownian motion from `b > 0` with the weight `e^{−η|· − s|}` have a sum bounded uniformly in
the centre `s`: `Σ_n E[e^{−η|b + w_{t_n} − s|}; b + w > 0 on [0, t_n]] ≤ 1 + 8√2 b/(ℓη)`. Route: K1
(`Killed.setLIntegral_survSet_eq`) for `t_n ≥ ℓ`, KC-A's phase bound `tsum_ite_ofReal_killedDens_le_crit`
(`Σ_n p⁺_{t_n}(b, z) ≤ (2√2/ℓ) 2 min(b, z)`), `2 min(b, z) ≤ 2b` and `∫ e^{−η|z − s|} dz = 2/η`; the only generation with
`t_n < ℓ` is `n = 0`, bounded by `1`. -/
theorem tsum_killedFun_le {ℓ t₀ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) {b : ℝ} (hb : 0 < b) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∑' n : ℕ, ∫⁻ w in Killed.survSet b 0 (t₀ + n * ℓ).toNNReal,
        ENNReal.ofReal (Real.exp (-(η * |b + w (t₀ + n * ℓ).toNNReal - s|))) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (1 + 8 * √2 * b / (ℓ * η)) := by
  set g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-(η * |z - s|))) with hgdef
  have hg : Measurable g := Occupation.measurable_exp_neg_abs_sub η s
  have hg1 : ∀ z, g z ≤ 1 := fun z => by
    rw [hgdef, ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]; positivity
  set D : ℕ → ℝ → ℝ≥0∞ := fun n z =>
    if ℓ ≤ t₀ + n * ℓ then ENNReal.ofReal (Killed.killedDens (t₀ + n * ℓ) b z) else 0 with hDdef
  have hDm : ∀ n, Measurable (D n) := fun n => by
    by_cases h : ℓ ≤ t₀ + n * ℓ
    · simp only [hDdef, h, ↓reduceIte]; exact (Killed.measurable_killedDens _ _).ennreal_ofReal
    · simp only [hDdef, h, ↓reduceIte]; exact measurable_const
  have hterm : ∀ n : ℕ, ∫⁻ w in Killed.survSet b 0 (t₀ + n * ℓ).toNNReal,
      g (b + w (t₀ + n * ℓ).toNNReal) ∂BouRabeeGwynne.realWienerLaw ≤
        (∫⁻ z in Ioi 0, g z * D n z) + (if n = 0 then 1 else 0) := by
    intro n
    by_cases h : ℓ ≤ t₀ + n * ℓ
    · have ht : 0 < t₀ + n * ℓ := lt_of_lt_of_le hℓ h
      rw [Killed.setLIntegral_survSet_eq hb (Real.toNNReal_pos.2 ht) hg, Real.coe_toNNReal _ ht.le]
      calc ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (Killed.killedDens (t₀ + n * ℓ) b z)
          = ∫⁻ z in Ioi 0, g z * D n z :=
            setLIntegral_congr_fun measurableSet_Ioi fun z _ => by simp only [hDdef, h, ↓reduceIte]
        _ ≤ _ := le_self_add
    · have hn : n = 0 := by
        by_contra hn
        have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        exact h (by nlinarith)
      subst hn
      simp only [↓reduceIte]
      calc ∫⁻ w in Killed.survSet b 0 (t₀ + ((0 : ℕ) : ℝ) * ℓ).toNNReal,
            g (b + w (t₀ + ((0 : ℕ) : ℝ) * ℓ).toNNReal) ∂BouRabeeGwynne.realWienerLaw
          ≤ ∫⁻ _w, 1 ∂BouRabeeGwynne.realWienerLaw :=
            (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun w => hg1 _)
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
        _ ≤ _ := le_add_self
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add, tsum_ite_eq]
  have hsum : ∑' n : ℕ, ∫⁻ z in Ioi 0, g z * D n z ≤ ENNReal.ofReal (8 * √2 * b / (ℓ * η)) := by
    have hgD : ∀ n, AEMeasurable (fun z => g z * D n z) (volume.restrict (Ioi (0 : ℝ))) := fun n =>
      (show Measurable fun z => g z * D n z from hg.mul (hDm n)).aemeasurable
    rw [← lintegral_tsum hgD]
    simp_rw [ENNReal.tsum_mul_left]
    calc ∫⁻ z in Ioi 0, g z * ∑' n, D n z
        ≤ ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * √2 / ℓ * (2 * b)) * g z := by
          refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
          rw [mul_comm]
          refine mul_le_mul' ((Killed.tsum_ite_ofReal_killedDens_le_crit hℓ ht₀ hb.le (le_of_lt hz)).trans
            (ENNReal.ofReal_le_ofReal ?_)) le_rfl
          rw [Killed.resolventR0_def]
          have : min b z ≤ b := min_le_left _ _
          have h0 : 0 ≤ 2 * √2 / ℓ := by positivity
          nlinarith
      _ ≤ ∫⁻ z, ENNReal.ofReal (2 * √2 / ℓ * (2 * b)) * g z := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (2 * √2 / ℓ * (2 * b)) * ENNReal.ofReal (2 / η) := by
          rw [lintegral_const_mul _ hg, hgdef, Occupation.lintegral_exp_neg_abs_sub hη s]
      _ = ENNReal.ofReal (8 * √2 * b / (ℓ * η)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
  calc (∑' n : ℕ, ∫⁻ z in Ioi 0, g z * D n z) + 1 ≤ ENNReal.ofReal (8 * √2 * b / (ℓ * η)) + 1 :=
        add_le_add hsum le_rfl
    _ = ENNReal.ofReal (1 + 8 * √2 * b / (ℓ * η)) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_comm]

/-! ## The killed generations -/

section Gen

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {ρ : ℝ}

/-- One **killed** generation: `∫ e^{dt}|v(x)| |φ(Y^a_t(x) − T, g_{t,x}, Z(x))| 1{t < τ_a(x)} dx`. -/
def absGenK (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a ρ t T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Zx : Rd d → Ω → 𝒵) (v : Rd d → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v x| *
    |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω)|)) ω

/-- One **killed** generation of the omitted past. -/
def difGenK (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a ρ L t T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Zx : Rd d → Ω → 𝒵) (v : Rd d → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v x| *
    |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω) -
      φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx x ω)|)) ω

/-- **The killed first generations** `e^{−γT} Σ_{n<m} absGenK`. -/
def firstGensK (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a ρ t₀ ℓ T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Z : ℕ → Rd d → Ω → 𝒵) (v : Rd d → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m, absGenK P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω

/-- **The killed omitted past** `R_{T,L}` (MK l. 1835–1836), `L = mℓ`. -/
def pastErrK (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a ρ t₀ ℓ T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Z : ℕ → Rd d → Ω → 𝒵) (v : Rd d → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(γ * T))) *
    ∑' k : ℕ, difGenK P W Q a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) v ω

omit [MeasurableSpace 𝒵] in
/-- On `E_a(K)`, for `v` vanishing off `K`, a killed generation is the unkilled one. -/
theorem absGenK_eq_of_mem_barrier {Q a t T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {Zx : Rd d → Ω → 𝒵}
    {v : Rd d → ℝ} {K : Set (Rd d)} (hvK : ∀ x, x ∉ K → v x = 0) {ω : Ω}
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W Q a K) :
    absGenK P W Q a ρ t T φ Zx v ω = CoarseOcc.absGen P W Q a ρ t T φ Zx v ω := by
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem (MinkowskiContent.Chaos.mem_alive_of_mem_barrier hω hx t)]
  · simp [hvK x hx]

omit [MeasurableSpace 𝒵] in
theorem difGenK_eq_of_mem_barrier {Q a L t T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {Zx : Rd d → Ω → 𝒵}
    {v : Rd d → ℝ} {K : Set (Rd d)} (hvK : ∀ x, x ∉ K → v x = 0) {ω : Ω}
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W Q a K) :
    difGenK P W Q a ρ L t T φ Zx v ω = CoarseOcc.difGen P W Q a ρ L t T φ Zx v ω := by
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem (MinkowskiContent.Chaos.mem_alive_of_mem_barrier hω hx t)]
  · simp [hvK x hx]

omit [MeasurableSpace 𝒵] in
theorem firstGensK_eq_of_mem_barrier {γ Q a t₀ ℓ T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    {Z : ℕ → Rd d → Ω → 𝒵} {v : Rd d → ℝ} {K : Set (Rd d)} (hvK : ∀ x, x ∉ K → v x = 0) (m : ℕ) {ω : Ω}
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W Q a K) :
    firstGensK P W γ Q a ρ t₀ ℓ T φ Z v m ω = CoarseOcc.firstGens P W γ Q a ρ t₀ ℓ T φ Z v m ω := by
  simp only [firstGensK, CoarseOcc.firstGens, absGenK_eq_of_mem_barrier hvK hω]

omit [MeasurableSpace 𝒵] in
theorem pastErrK_eq_of_mem_barrier {γ Q a t₀ ℓ T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    {Z : ℕ → Rd d → Ω → 𝒵} {v : Rd d → ℝ} {K : Set (Rd d)} (hvK : ∀ x, x ∉ K → v x = 0) (m : ℕ) {ω : Ω}
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W Q a K) :
    pastErrK P W γ Q a ρ t₀ ℓ T φ Z v m ω = CoarseOcc.pastErr P W γ Q a ρ t₀ ℓ T φ Z v m ω := by
  simp only [pastErrK, CoarseOcc.pastErr, difGenK_eq_of_mem_barrier hvK hω]

/-- The killed integrand is jointly measurable. -/
theorem measurable_killed_uncurry (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {F : Rd d → Ω → ℝ≥0∞}
    (hF : Measurable fun p : Rd d × Ω => F p.1 p.2) :
    Measurable fun p : Rd d × Ω => (alive P W Q a t p.1).indicator (F p.1) p.2 :=
  hF.indicator (Filtration.measurableSet_alive_uncurry Q a ht)

theorem measurable_absGenK {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    {Zx : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) {v : Rd d → ℝ} (hv : Measurable v) :
    Measurable (absGenK P W Q a ρ t T φ Zx v) := by
  have h := measurable_killed_uncurry (P := P) (W := W) Q a ht (F := fun x ω => ENNReal.ofReal
    (Real.exp (d * t) * |v x| * |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω)|))
    (((measurable_const.mul (hv.comp measurable_fst).abs).mul
      (CoarseOcc.measurable_pval_uncurry hφ Q a t T hZ).abs).ennreal_ofReal)
  exact h.lintegral_prod_left'

theorem measurable_difGenK {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) (Q a L : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    {Zx : Rd d → Ω → 𝒵} (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) {v : Rd d → ℝ} (hv : Measurable v) :
    Measurable (difGenK P W Q a ρ L t T φ Zx v) := by
  have h := measurable_killed_uncurry (P := P) (W := W) Q a ht (F := fun x ω => ENNReal.ofReal
    (Real.exp (d * t) * |v x| * |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω) -
      φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx x ω)|))
    (((measurable_const.mul (hv.comp measurable_fst).abs).mul
      ((CoarseOcc.measurable_pval_uncurry hφ Q a t T hZ).sub
        (CoarseOcc.measurable_wval_uncurry hφ Q a L t T hZ)).abs).ennreal_ofReal)
  exact h.lintegral_prod_left'

/-- One killed generation with a weight: `E ∫ e^{dt}|v| F 1{t < τ} ≤ (∫|v|) B` from a uniform one-point bound `B`. -/
theorem lintegral_killedGen_le [SFinite P] (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {v : Rd d → ℝ} (hv : Measurable v)
    {F : Rd d → Ω → ℝ} (hF : Measurable fun p : Rd d × Ω => F p.1 p.2) {B : ℝ≥0∞}
    (hB : ∀ x, ∫⁻ ω, (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) * F x ω)) ω ∂P ≤ B) :
    ∫⁻ ω, (∫⁻ x, (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v x| * F x ω)) ω) ∂P ≤ (∫⁻ x, ENNReal.ofReal |v x|) * B := by
  have hm : Measurable fun p : Rd d × Ω => (alive P W Q a t p.1).indicator
      (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v p.1| * F p.1 ω)) p.2 :=
    measurable_killed_uncurry Q a ht (F := fun x ω => ENNReal.ofReal (Real.exp (d * t) * |v x| * F x ω))
      ((measurable_const.mul (hv.comp measurable_fst).abs).mul hF).ennreal_ofReal
  have hm' : Measurable fun p : Ω × Rd d => (alive P W Q a t p.2).indicator
      (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v p.2| * F p.2 ω)) p.1 := hm.comp measurable_swap
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  have e : ∀ x ω, (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v x| * F x ω)) ω =
      ENNReal.ofReal |v x| * (alive P W Q a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) * F x ω)) ω := by
    intro x ω
    by_cases hω : ω ∈ alive P W Q a t x
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1; ring
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  calc ∫⁻ x, ∫⁻ ω, (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t) * |v x| * F x ω)) ω ∂P
      = ∫⁻ x, ENNReal.ofReal |v x| * ∫⁻ ω, (alive P W Q a t x).indicator
          (fun ω => ENNReal.ofReal (Real.exp (d * t) * F x ω)) ω ∂P := by
        refine lintegral_congr fun x => ?_
        simp_rw [e x]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ x, ENNReal.ofReal |v x| * B := lintegral_mono fun x => mul_le_mul' le_rfl (hB x)
    _ = (∫⁻ x, ENNReal.ofReal |v x|) * B := lintegral_mul_const _ hv.abs.ennreal_ofReal

end Gen

/-! ## The expected killed errors -/

/-- The Wiener killed functional is at most the free one, `occKappa 0 a η t T ≤ e^{−ηT + ηa + η²t/2}`. -/
theorem killedFun_le_exp (a A : ℝ) {η : ℝ} (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) :
    ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
        ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (Real.exp (-(η * T) + (η * a + η ^ 2 * t / 2))) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have h := Occupation.occKappa_le_exp_neg (δ := 0) (a := a) hη ht T
  simp only [Occupation.occKappa, Occupation.driftExp, zero_mul, add_zero] at h
  exact h

section Expect

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {ρ γ a t₀ ℓ R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}

/-- The sum of the killed functionals along a grid, with the shift `a + w − T = (a + A) + w − (A + T)`. -/
theorem tsum_killedFun_shift_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (ha : 0 < a) {A : ℝ} (hA : 0 ≤ A) {η : ℝ}
    (hη : 0 < η) (T : ℝ) :
    ∑' k : ℕ, ∫⁻ w in Killed.survSet (a + A) 0 (t₀ + k * ℓ).toNNReal,
        ENNReal.ofReal (Real.exp (-(η * |a + w (t₀ + k * ℓ).toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (1 + 8 * √2 * (a + A) / (ℓ * η)) := by
  have hsh : ∀ y : ℝ, a + y - T = a + A + y - (A + T) := fun y => by ring
  simp only [hsh]
  exact tsum_killedFun_le hℓ ht₀ (by linarith) hη (A + T)

/-- **(12.4)** (`MK:eq12.4`; graph route A6): the killed omitted past `R_{T,L}`, `L = mℓ`, has
`E R_{T,L} ≤ (∫|v|) K e^{−γa} e^{−κL} (1 + 8√2(a + A)/(ℓη))`, **uniformly in `T`** (OT's tuple comparison in the one-point
bound `hpt`, KC-A's sampled Green bound in `tsum_killedFun_le`). -/
theorem lintegral_pastErrK_le [IsProbabilityMeasure P] (ha : 0 < a) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hZ : Occupation.IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η κ K A : ℝ} (hη : 0 < η)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hpt : ∀ (t L T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ L → L ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
            φ (height P W γ a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (K * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw)
    {v : Rd d → ℝ} (hv : Measurable v) (T : ℝ) (m : ℕ) :
    ∫⁻ ω, pastErrK P W γ γ a ρ t₀ ℓ T φ Z v m ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        (Real.exp (-(κ * (m * ℓ))) * (1 + 8 * √2 * (a + A) / (ℓ * η)))) := by
  have hL : 0 ≤ (m : ℝ) * ℓ := by positivity
  set Bv := ∫⁻ x, ENNReal.ofReal |v x|
  set Jf : ℝ → ℝ≥0∞ := fun t => ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
    ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw with hJf
  set c : ℝ := K * Real.exp (-(κ * (m * ℓ))) * Real.exp (γ * (T - a)) with hc
  have htk : ∀ k : ℕ, 0 ≤ t₀ + ((k + m : ℕ) : ℝ) * ℓ := fun k => by positivity
  have hgen : ∀ k : ℕ, ∫⁻ ω, difGenK P W γ a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) v ω ∂P ≤
      Bv * (ENNReal.ofReal c * Jf (t₀ + m * ℓ + k * ℓ)) := by
    intro k
    have hLt : (m : ℝ) * ℓ ≤ t₀ + ((k + m : ℕ) : ℝ) * ℓ := by
      rw [CoarseOcc.grid_add]; nlinarith [mul_nonneg (Nat.cast_nonneg k) hℓ.le]
    have h := lintegral_killedGen_le (P := P) (W := W) γ a (htk k) hv
      (F := fun x ω => |φ (height P W γ a (t₀ + ((k + m : ℕ) : ℝ) * ℓ) x ω - T)
          (prof P W ρ (t₀ + ((k + m : ℕ) : ℝ) * ℓ) x ω) (Z (k + m) x ω) -
        φ (height P W γ a (t₀ + ((k + m : ℕ) : ℝ) * ℓ) x ω - T)
          (winProf P W ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) x ω) (Z (k + m) x ω)|)
      ((CoarseOcc.measurable_pval_uncurry hφ γ a _ T (hZ.meas (k + m))).sub
        (CoarseOcc.measurable_wval_uncurry hφ γ a _ _ T (hZ.meas (k + m)))).abs
      (fun x => hpt _ (m * ℓ) T x hL hLt (hZ.loc (k + m) x) (hZ.law (k + m) x))
    have e : Jf (t₀ + ((k + m : ℕ) : ℝ) * ℓ) = Jf (t₀ + m * ℓ + k * ℓ) := by
      rw [CoarseOcc.grid_add]; ring_nf
    rw [← e]
    exact h
  unfold pastErrK
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum (fun k =>
    (measurable_difGenK hφ γ a _ (htk k) T (hZ.meas (k + m)) hv).aemeasurable)]
  calc ENNReal.ofReal (Real.exp (-(γ * T))) * ∑' k : ℕ,
        ∫⁻ ω, difGenK P W γ a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) v ω ∂P
      ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * ∑' k : ℕ, Bv * (ENNReal.ofReal c * Jf (t₀ + m * ℓ + k * ℓ)) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hgen)
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * (Bv * (ENNReal.ofReal c *
          ∑' k : ℕ, Jf (t₀ + m * ℓ + k * ℓ))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * (Bv * (ENNReal.ofReal c *
          ENNReal.ofReal (1 + 8 * √2 * (a + A) / (ℓ * η)))) := by
        gcongr
        exact tsum_killedFun_shift_le (by positivity) hℓ ha hA hη T
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * (Bv * ENNReal.ofReal (K * Real.exp (γ * (T - a)) *
          (Real.exp (-(κ * (m * ℓ))) * (1 + 8 * √2 * (a + A) / (ℓ * η))))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 3
        rw [hc]; ring
    _ = _ := CoarseOcc.ofReal_exp_mul_mul_eq _ K _ T

/-- **`MK:thm12.1#absolute-convergence`** (expectation form): for weights `ws` with `∫|ws_n| ≤ B`, every real `T`,
`E Σ_n killed generation ≤ B K e^{γ(T−a)} (1 + 8√2(a + A)/(ℓη))`. -/
theorem lintegral_tsum_absGenK_le [IsProbabilityMeasure P] (ha : 0 < a) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hZ : Occupation.IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η K A : ℝ} (hη : 0 < η)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw)
    {ws : ℕ → Rd d → ℝ} (hws : ∀ n, Measurable (ws n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ENNReal.ofReal |ws n x| ≤ B) (T : ℝ) :
    ∫⁻ ω, ∑' n : ℕ, absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P ≤
      B * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * (1 + 8 * √2 * (a + A) / (ℓ * η))) := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set Jf : ℝ → ℝ≥0∞ := fun t => ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
    ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw with hJf
  have hgen : ∀ n : ℕ, ∫⁻ ω, absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P ≤
      B * (ENNReal.ofReal (K * Real.exp (γ * (T - a))) * Jf (t₀ + n * ℓ)) := by
    intro n
    have h := lintegral_killedGen_le (P := P) (W := W) γ a (htn n) (hws n)
      (F := fun x ω => |φ (height P W γ a (t₀ + n * ℓ) x ω - T) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω)|)
      (CoarseOcc.measurable_pval_uncurry hφ γ a _ T (hZ.meas n)).abs
      (fun x => hpt _ T x (htn n) (hZ.loc n x) (hZ.law n x))
    exact h.trans (mul_le_mul' (hB n) le_rfl)
  rw [lintegral_tsum fun n => (measurable_absGenK hφ γ a (htn n) T (hZ.meas n) (hws n)).aemeasurable]
  calc ∑' n : ℕ, ∫⁻ ω, absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P
      ≤ ∑' n : ℕ, B * (ENNReal.ofReal (K * Real.exp (γ * (T - a))) * Jf (t₀ + n * ℓ)) :=
        ENNReal.tsum_le_tsum hgen
    _ = B * (ENNReal.ofReal (K * Real.exp (γ * (T - a))) * ∑' n : ℕ, Jf (t₀ + n * ℓ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ B * (ENNReal.ofReal (K * Real.exp (γ * (T - a))) * ENNReal.ofReal (1 + 8 * √2 * (a + A) / (ℓ * η))) := by
        gcongr
        exact tsum_killedFun_shift_le ht₀ hℓ ha hA hη T
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- **The killed first generations** (replacing (12.5) at δ = 0): `E firstGensK ≤ (∫|v|) K e^{−γa} m e^{−ηT + ηa + η²(t₀+mℓ)}`. -/
theorem lintegral_firstGensK_le [IsProbabilityMeasure P] (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hZ : Occupation.IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η K A : ℝ} (hη : 0 ≤ η)
    (hK : 0 ≤ K)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw)
    {v : Rd d → ℝ} (hv : Measurable v) (T : ℝ) (m : ℕ) :
    ∫⁻ ω, firstGensK P W γ γ a ρ t₀ ℓ T φ Z v m ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        (m * Real.exp (-(η * T) + η * a + η ^ 2 * (t₀ + m * ℓ)))) := by
  set G : ℝ := Real.exp (-(η * T) + η * a + η ^ 2 * (t₀ + m * ℓ)) with hG
  have hgen : ∀ n ∈ Finset.range m, ∫⁻ ω, absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * G) := by
    intro n hn
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    have h := lintegral_killedGen_le (P := P) (W := W) γ a htn hv
      (F := fun x ω => |φ (height P W γ a (t₀ + n * ℓ) x ω - T) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω)|)
      (CoarseOcc.measurable_pval_uncurry hφ γ a _ T (hZ.meas n)).abs
      (fun x => hpt _ T x htn (hZ.loc n x) (hZ.law n x))
    refine h.trans (mul_le_mul' le_rfl ?_)
    rw [ENNReal.ofReal_mul (p := K * Real.exp (γ * (T - a))) (by positivity)]
    refine mul_le_mul' le_rfl ((killedFun_le_exp a A hη htn T).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hG, Real.exp_le_exp]
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hn).le
    have h1 : t₀ + n * ℓ ≤ t₀ + m * ℓ := by nlinarith
    have h2 : η ^ 2 * (t₀ + n * ℓ) / 2 ≤ η ^ 2 * (t₀ + m * ℓ) := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
      have : 0 ≤ η ^ 2 * (t₀ + n * ℓ) := by positivity
      linarith
    linarith
  unfold firstGensK
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun n _ =>
    measurable_absGenK hφ γ a (by positivity) T (hZ.meas n) hv)]
  calc ENNReal.ofReal (Real.exp (-(γ * T))) *
        ∑ n ∈ Finset.range m, ∫⁻ ω, absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P
      ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m,
          (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * G) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum hgen)
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * ((∫⁻ x, ENNReal.ofReal |v x|) *
          ENNReal.ofReal (K * Real.exp (γ * (T - a)) * (m * G))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm (m : ℝ≥0∞),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 3
        ring
    _ = _ := CoarseOcc.ofReal_exp_mul_mul_eq _ K (m * G) T

/-- **One killed generation** (for the variable weights): `E[e^{−γT} absGenK_n] ≤ (∫|v|) K e^{−γa} e^{−ηT + ηa + η²t_n}`. -/
theorem lintegral_genK_le [IsProbabilityMeasure P] (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hZ : Occupation.IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η K A : ℝ} (hη : 0 ≤ η)
    (hK : 0 ≤ K)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw)
    {v : Rd d → ℝ} (hv : Measurable v) (T : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(γ * T))) * absGenK P W γ a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        Real.exp (-(η * T) + (η * a + η ^ 2 * (t₀ + n * ℓ) / 2))) := by
  have htn : 0 ≤ t₀ + n * ℓ := by positivity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := (lintegral_killedGen_le (P := P) (W := W) γ a htn hv
    (F := fun x ω => |φ (height P W γ a (t₀ + n * ℓ) x ω - T) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω)|)
    (CoarseOcc.measurable_pval_uncurry hφ γ a _ T (hZ.meas n)).abs
    (fun x => hpt _ T x htn (hZ.loc n x) (hZ.law n x))).trans
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (killedFun_le_exp a A hη htn T)))
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  exact (mul_le_mul' le_rfl h).trans (le_of_eq (CoarseOcc.ofReal_exp_mul_mul_eq _ K _ T))

end Expect

section Eq124

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-- **`MK:eq12.4`** at δ = 0 in the graph's contract form `E R_{T,L} ≤ C_{a,w} e^{−κL}`, uniform in `T` and `L = mℓ`:
under (12.1)–(12.2) at `r = 1`, the killed omitted past (killing at the original time `t_n`) satisfies
`E R_{T,mℓ} ≤ (∫|v|) C_a e^{−κmℓ}`, where `C_a` depends on neither `T`, `m` nor the weight `v`. -/
theorem eq12_4_crit {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hW : IsWhiteNoise P W) (hρ : 0 ≤ ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : Occupation.IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ}
    (hφ : ProfChar ν φ γ η κ C 1) (hη : 0 < η) (hκ : 0 < κ) (hC : 0 ≤ C) {a : ℝ} (ha : 0 < a) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ {v : Rd d → ℝ}, Measurable v → ∀ (T : ℝ) (m : ℕ),
      ∫⁻ ω, pastErrK P W γ γ a ρ t₀ ℓ T φ Z v m ω ∂P ≤
        (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (Ca * Real.exp (-(κ * (m * ℓ)))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨A₀, Kp, hA₀, hKp0, hpt⟩ := exists_point_killed_le (d := d) hγ hγd hρ hφ hη hκ hC
  refine ⟨Kp * Real.exp (-(γ * a)) * (1 + 8 * √2 * (a + A₀) / (ℓ * η)), by positivity, fun {v} hv T m => ?_⟩
  refine (lintegral_pastErrK_le ha ht₀ hℓ hZ hφ.measurable hη hKp0 hA₀
    (fun t L T x _ _ hL hLt hZx hlaw => (hpt P W hW t L a T x hL hLt ha.le hZx hlaw).2) hv T m).trans ?_
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

end Eq124

end CriticalCase.MK.CoarseOcc
