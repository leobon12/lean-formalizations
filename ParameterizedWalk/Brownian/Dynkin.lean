import ParameterizedWalk.Brownian.DynkinMartingale

/-!
# Dynkin's formula and formula (D)

Blueprint W5, proof of Lemma 9.9.A, formula (D): for `φ ∈ C²_c(ℝ^d)` and `M_t = φ(B_t) - φ(x) - ∫_0^t Δφ(B_s) ds`
(`dynkinProcess`), and for a stopping time `τ`:

* `martingale_dynkinProcess`, `martingale_dynkinProcess_sq`: `M` and `M² - 2 ∫_0^· |∇φ|²(B_s) ds` are martingales;
* `integral_sq_dynkinProcess`: `E[M_t²] = 2 E ∫_0^t |∇φ|²(B_s) ds`;
* `dynkin_formula`: `E[φ(B_{τ∧t})] = φ(x) + E ∫_0^{τ∧t} Δφ(B_s) ds`;
* `integral_sq_stoppedAt_dynkinProcess`: `E[M_{τ∧t}²] = 2 E ∫_0^{τ∧t} |∇φ|²(B_s) ds`;
* `lintegral_iSupSq_stoppedAt_dynkinProcess_le`: `E[sup_{t ≤ T} M_{τ∧t}²] ≤ 8 E ∫_0^{τ∧T} |∇φ|²(B_s) ds`;

and, for `E τ < ∞`, formula (D) itself:

* `dynkin_formula_of_lintegral_ne_top`: `E[φ(B_τ)] = φ(x) + E ∫_0^τ Δφ(B_s) ds`;
* `lintegral_iSup_iSupSq_le`: `E[sup_{t} M_{τ∧t}²] ≤ 8 E ∫_0^τ |∇φ|²(B_s) ds`;
* `integral_sq_dynkinProcess_stopping`: `E[M_τ²] = 2 E ∫_0^τ |∇φ|²(B_s) ds`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The Dynkin process `M_t = φ(B_t) - φ(x) - ∫_0^t Δφ(B_s) ds` under `P_x`. (With the constant `φ(x)`; `φ(B_0) = φ(x)`
holds almost surely.) -/
noncomputable def dynkinProcess (φ : Euc d → ℝ) (x : Euc d) (t : ℝ≥0) (ω : BrownianPath d) : ℝ :=
  φ (startAt x ω t) - φ x - timeIntegral (fun u => Δ φ (startAt x ω u)) t

/-- `|∇φ|²` along the path, as a process. -/
noncomputable def gradSqProcess (φ : Euc d → ℝ) (x : Euc d) (t : ℝ≥0) (ω : BrownianPath d) : ℝ :=
  ‖gradient φ (startAt x ω t)‖ ^ 2

/-- `∫_0^t |∇φ|²(B_s) ds`. -/
noncomputable def gradSqIntegral (φ : Euc d → ℝ) (x : Euc d) (t : ℝ≥0) (ω : BrownianPath d) : ℝ :=
  timeIntegral (fun u => gradSqProcess φ x u ω) t

section Facts

variable {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (x : Euc d)

include hφ

lemma continuous_dynkinProcess (ω : BrownianPath d) : Continuous fun t => dynkinProcess φ x t ω :=
  ((continuous_comp_startAt hφ.continuous x ω).sub continuous_const).sub
    (continuous_timeIntegral (continuous_comp_startAt (continuous_laplacian hφ) x ω))

lemma stronglyAdapted_dynkinProcess : StronglyAdapted (speedTwoFiltration d) (dynkinProcess φ x) :=
  fun t => ((((stronglyAdapted_comp_startAt hφ.continuous x t).measurable.sub
    measurable_const).sub (stronglyAdapted_timeIntegral
      (stronglyAdapted_comp_startAt (continuous_laplacian hφ) x)
      (continuous_comp_startAt (continuous_laplacian hφ) x) t).measurable)).stronglyMeasurable

lemma continuous_gradSqProcess (ω : BrownianPath d) : Continuous fun t => gradSqProcess φ x t ω :=
  continuous_comp_startAt (continuous_gradient_norm_sq hφ) x ω

lemma stronglyAdapted_gradSqProcess :
    StronglyAdapted (speedTwoFiltration d) (gradSqProcess φ x) :=
  stronglyAdapted_comp_startAt (continuous_gradient_norm_sq hφ) x

lemma continuous_gradSqIntegral (ω : BrownianPath d) : Continuous fun t => gradSqIntegral φ x t ω :=
  continuous_timeIntegral (continuous_gradSqProcess hφ x ω)

lemma stronglyAdapted_gradSqIntegral :
    StronglyAdapted (speedTwoFiltration d) (gradSqIntegral φ x) :=
  stronglyAdapted_timeIntegral (stronglyAdapted_gradSqProcess hφ x) (continuous_gradSqProcess hφ x)

include hs

lemma boundedOnBoundedTimes_dynkinProcess : BoundedOnBoundedTimes (dynkinProcess φ x) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hbV : BoundedOnBoundedTimes fun t ω => timeIntegral (fun u => Δ φ (startAt x ω u)) t :=
    (boundedOnBoundedTimes_comp_startAt (ψ := Δ φ) hL x).timeIntegral
  intro T
  obtain ⟨C, hC⟩ := hbV T
  refine ⟨M + |φ x| + C, fun t ht ω => ?_⟩
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hM _) le_rfl)) (hC t ht ω))

lemma exists_gradSq_bound : ∃ K, 0 ≤ K ∧ ∀ y, ‖gradient φ y‖ ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ := (hasCompactSupport_gradient_norm_sq hs).exists_bound_of_continuous
    (continuous_gradient_norm_sq hφ)
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun y => (le_abs_self _).trans (hK y)⟩

lemma boundedOnBoundedTimes_gradSqProcess : BoundedOnBoundedTimes (gradSqProcess φ x) := by
  obtain ⟨K, _, hK⟩ := exists_gradSq_bound hφ hs
  refine fun _ => ⟨K, fun t _ ω => ?_⟩
  rw [gradSqProcess, abs_of_nonneg (by positivity)]
  exact hK _

lemma boundedOnBoundedTimes_gradSqIntegral : BoundedOnBoundedTimes (gradSqIntegral φ x) :=
  (boundedOnBoundedTimes_gradSqProcess hφ hs x).timeIntegral

/-- `M` is a martingale (blueprint W5, Lemma 9.9.A, proof). -/
theorem martingale_dynkinProcess :
    Martingale (dynkinProcess φ x) (speedTwoFiltration d) (euclideanWienerLaw d) := by
  have h := (martingale_comp_sub_timeIntegral hφ hs x).sub
    (martingale_const (speedTwoFiltration d) (euclideanWienerLaw d) (φ x))
  have heq : dynkinProcess φ x = (fun t ω => φ (startAt x ω t) -
      timeIntegral (fun u => Δ φ (startAt x ω u)) t) - fun _ _ => φ x := by
    funext t ω
    simp only [dynkinProcess, Pi.sub_apply]
    ring
  rw [heq]
  exact h

omit hφ hs in
/-- `M_0 = 0` almost surely. -/
lemma ae_dynkinProcess_zero : ∀ᵐ ω ∂euclideanWienerLaw d, dynkinProcess φ x 0 ω = 0 := by
  filter_upwards [ae_startAt_zero x] with ω hω
  simp [dynkinProcess, hω]

/-- `M² - 2 ∫_0^· |∇φ|²(B_s) ds` is a martingale: the quadratic variation of `M`. -/
theorem martingale_dynkinProcess_sq :
    Martingale (fun t ω => dynkinProcess φ x t ω ^ 2 - 2 * gradSqIntegral φ x t ω)
      (speedTwoFiltration d) (euclideanWienerLaw d) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hsq : ContDiff ℝ 2 fun z => φ z ^ 2 := hφ.pow 2
  have hssq : HasCompactSupport fun z => φ z ^ 2 :=
    hs.mono fun y hy hy0 => hy (by simp [hy0])
  obtain ⟨L2, hL2⟩ := (hasCompactSupport_laplacian hssq).exists_bound_of_continuous
    (continuous_laplacian hsq)
  have h1 := martingale_comp_sub_timeIntegral hφ hs x
  have h2 := martingale_comp_sub_timeIntegral hsq hssq x
  have hmain := martingale_sq_sub_timeIntegral (φ x)
    (stronglyAdapted_comp_startAt hφ.continuous x) (continuous_comp_startAt hφ.continuous x)
    (boundedOnBoundedTimes_comp_startAt (ψ := φ) hM x)
    (stronglyAdapted_comp_startAt (continuous_laplacian hφ) x)
    (continuous_comp_startAt (continuous_laplacian hφ) x)
    (boundedOnBoundedTimes_comp_startAt (ψ := Δ φ) hL x)
    (stronglyAdapted_comp_startAt (continuous_laplacian hsq) x)
    (continuous_comp_startAt (continuous_laplacian hsq) x)
    (boundedOnBoundedTimes_comp_startAt (ψ := Δ fun z => φ z ^ 2) hL2 x) h1 h2
  have heq : (fun t ω => dynkinProcess φ x t ω ^ 2 - 2 * gradSqIntegral φ x t ω) =
      fun t ω => (φ (startAt x ω t) - φ x - timeIntegral (fun u => Δ φ (startAt x ω u)) t) ^ 2 -
        timeIntegral (fun u => Δ (fun z => φ z ^ 2) (startAt x ω u) -
          2 * φ (startAt x ω u) * Δ φ (startAt x ω u)) t := by
    funext t ω
    have hfun : (fun u => Δ (fun z => φ z ^ 2) (startAt x ω u) -
        2 * φ (startAt x ω u) * Δ φ (startAt x ω u)) = fun u => 2 * gradSqProcess φ x u ω := by
      funext u
      rw [laplacian_sq hφ, gradSqProcess]
      ring
    rw [hfun, timeIntegral_const_mul]
    rfl
  rw [heq]
  exact hmain

lemma memLp_dynkinProcess (t : ℝ≥0) : MemLp (dynkinProcess φ x t) 2 (euclideanWienerLaw d) := by
  obtain ⟨C, hC⟩ := boundedOnBoundedTimes_dynkinProcess hφ hs x t
  exact MemLp.of_bound ((stronglyAdapted_dynkinProcess hφ x t).mono
    ((speedTwoFiltration d).le t)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC t le_rfl ω)

private lemma boundedOnBoundedTimes_dynkinProcess_sq :
    BoundedOnBoundedTimes fun t ω => dynkinProcess φ x t ω ^ 2 - 2 * gradSqIntegral φ x t ω := by
  intro T
  obtain ⟨C, hC⟩ := boundedOnBoundedTimes_dynkinProcess hφ hs x T
  obtain ⟨D, hD⟩ := boundedOnBoundedTimes_gradSqIntegral hφ hs x T
  refine ⟨C ^ 2 + 2 * D, fun t ht ω => ?_⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC t ht ω) 2
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hD t ht ω]

omit hs in
private lemma continuous_dynkinProcess_sq (ω : BrownianPath d) :
    Continuous fun t => dynkinProcess φ x t ω ^ 2 - 2 * gradSqIntegral φ x t ω :=
  ((continuous_dynkinProcess hφ x ω).pow 2).sub
    (continuous_const.mul (continuous_gradSqIntegral hφ x ω))

/-- Optional stopping for `M`: `E[M_σ] = 0` for a bounded stopping time. -/
theorem integral_dynkinProcess_stopping {σ : BrownianPath d → ℝ≥0}
    (hσ : IsStoppingTime (speedTwoFiltration d) fun ω => (σ ω : ℝ≥0∞)) {N : ℝ≥0} (hN : ∀ ω, σ ω ≤ N) :
    ∫ ω, dynkinProcess φ x (σ ω) ω ∂euclideanWienerLaw d = 0 := by
  rw [integral_comp_stopping_eq (martingale_dynkinProcess hφ hs x) (continuous_dynkinProcess hφ x)
    (boundedOnBoundedTimes_dynkinProcess hφ hs x) hσ hN,
    integral_congr_ae (ae_dynkinProcess_zero x)]
  simp

omit hφ hs in
/-- Integrability of a stopped adapted continuous process, bounded on bounded time intervals. -/
private lemma integrable_stoppedAt_of_bounded {X : ℝ≥0 → BrownianPath d → ℝ}
    (ha : StronglyAdapted (speedTwoFiltration d) X) (hc : ∀ ω, Continuous fun t => X t ω)
    (hb : BoundedOnBoundedTimes X) {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ) (t : ℝ≥0) :
    Integrable (stoppedAt X τ t) (euclideanWienerLaw d) :=
  integrable_of_bounded (stronglyAdapted_stoppedAt ha hc hτ) (hb.stoppedAt τ) t

/-- `E[M_σ²] = 2 E ∫_0^σ |∇φ|²(B_s) ds` for a bounded stopping time. -/
theorem integral_sq_dynkinProcess_of_bounded {σ : BrownianPath d → ℝ≥0}
    (hσ : IsStoppingTime (speedTwoFiltration d) fun ω => (σ ω : ℝ≥0∞)) {N : ℝ≥0} (hN : ∀ ω, σ ω ≤ N)
    (hmM : Measurable fun ω => dynkinProcess φ x (σ ω) ω)
    (hmG : Measurable fun ω => gradSqIntegral φ x (σ ω) ω) :
    ∫ ω, dynkinProcess φ x (σ ω) ω ^ 2 ∂euclideanWienerLaw d =
      2 * ∫ ω, gradSqIntegral φ x (σ ω) ω ∂euclideanWienerLaw d := by
  have hZ := integral_comp_stopping_eq (martingale_dynkinProcess_sq hφ hs x)
    (continuous_dynkinProcess_sq hφ x) (boundedOnBoundedTimes_dynkinProcess_sq hφ hs x) hσ hN
  have h0 : (fun ω => dynkinProcess φ x 0 ω ^ 2 - 2 * gradSqIntegral φ x 0 ω) =ᵐ[euclideanWienerLaw d]
      fun _ => 0 := by
    filter_upwards [ae_dynkinProcess_zero x] with ω hω
    simp only [gradSqIntegral, timeIntegral_zero, mul_zero]
    norm_num
    exact hω
  rw [integral_congr_ae h0] at hZ
  obtain ⟨C, hC⟩ := boundedOnBoundedTimes_dynkinProcess hφ hs x N
  obtain ⟨D, hD⟩ := boundedOnBoundedTimes_gradSqIntegral hφ hs x N
  have i1 : Integrable (fun ω => dynkinProcess φ x (σ ω) ω ^ 2) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (hmM.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC _ (hN ω) ω) 2
  have i2 : Integrable (fun ω => gradSqIntegral φ x (σ ω) ω) (euclideanWienerLaw d) :=
    Integrable.of_bound hmG.aestronglyMeasurable D (Eventually.of_forall fun ω => hD _ (hN ω) ω)
  rw [integral_sub i1 (i2.const_mul 2), integral_const_mul] at hZ
  simp only [integral_zero] at hZ
  linarith

/-- `E[M_t²] = 2 E ∫_0^t |∇φ|²(B_s) ds` (blueprint W5, (D), at a fixed time). -/
theorem integral_sq_dynkinProcess (t : ℝ≥0) :
    ∫ ω, dynkinProcess φ x t ω ^ 2 ∂euclideanWienerLaw d =
      2 * ∫ ω, gradSqIntegral φ x t ω ∂euclideanWienerLaw d :=
  integral_sq_dynkinProcess_of_bounded hφ hs x (σ := fun _ => t)
    (isStoppingTime_const (speedTwoFiltration d) t) (fun _ => le_rfl)
    ((stronglyAdapted_dynkinProcess hφ x t).mono ((speedTwoFiltration d).le t)).measurable
    ((stronglyAdapted_gradSqIntegral hφ x t).mono ((speedTwoFiltration d).le t)).measurable

variable {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (speedTwoFiltration d) τ)

include hτ

omit hφ hs in
lemma measurable_stoppedAt_of_adapted_aux {X : ℝ≥0 → BrownianPath d → ℝ}
    (ha : StronglyAdapted (speedTwoFiltration d) X) (hc : ∀ ω, Continuous fun t => X t ω) (t : ℝ≥0) :
    Measurable fun ω => X (stopTimeAt τ t ω) ω :=
  ((stronglyAdapted_stoppedAt ha hc hτ t).mono ((speedTwoFiltration d).le t)).measurable

/-- `M_{τ∧t}` is a martingale. -/
theorem martingale_stoppedAt_dynkinProcess :
    Martingale (stoppedAt (dynkinProcess φ x) τ) (speedTwoFiltration d) (euclideanWienerLaw d) :=
  martingale_stoppedAt (martingale_dynkinProcess hφ hs x) (continuous_dynkinProcess hφ x)
    (boundedOnBoundedTimes_dynkinProcess hφ hs x) hτ

/-- **Dynkin's formula** with a stopping time: `E_x[φ(B_{τ∧t})] = φ(x) + E_x ∫_0^{τ∧t} Δφ(B_s) ds`. -/
theorem dynkin_formula (t : ℝ≥0) :
    ∫ ω, φ (startAt x ω (stopTimeAt τ t ω)) ∂euclideanWienerLaw d = φ x +
      ∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u)) (stopTimeAt τ t ω) ∂euclideanWienerLaw d := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hbV : BoundedOnBoundedTimes fun t ω => timeIntegral (fun u => Δ φ (startAt x ω u)) t :=
    (boundedOnBoundedTimes_comp_startAt (ψ := Δ φ) hL x).timeIntegral
  have hzero := integral_dynkinProcess_stopping hφ hs x (isStoppingTime_stopTimeAt hτ t)
    (fun ω => stopTimeAt_le τ t ω)
  have i1 : Integrable (fun ω => φ (startAt x ω (stopTimeAt τ t ω))) (euclideanWienerLaw d) :=
    integrable_stoppedAt_of_bounded (stronglyAdapted_comp_startAt hφ.continuous x)
      (continuous_comp_startAt hφ.continuous x)
      (boundedOnBoundedTimes_comp_startAt (ψ := φ) hM x) hτ t
  have i2 : Integrable (fun ω => timeIntegral (fun u => Δ φ (startAt x ω u)) (stopTimeAt τ t ω))
      (euclideanWienerLaw d) :=
    integrable_stoppedAt_of_bounded
      (stronglyAdapted_timeIntegral (stronglyAdapted_comp_startAt (continuous_laplacian hφ) x)
        (continuous_comp_startAt (continuous_laplacian hφ) x))
      (fun ω => continuous_timeIntegral (continuous_comp_startAt (continuous_laplacian hφ) x ω))
      hbV hτ t
  have i0 : Integrable (fun ω => φ (startAt x ω (stopTimeAt τ t ω)) - φ x) (euclideanWienerLaw d) :=
    i1.sub (integrable_const _)
  simp only [dynkinProcess] at hzero
  rw [integral_sub i0 i2, integral_sub i1 (integrable_const _)] at hzero
  simp only [integral_const, probReal_univ, one_smul] at hzero
  linarith

/-- `E[M_{τ∧t}²] = 2 E ∫_0^{τ∧t} |∇φ|²(B_s) ds`. -/
theorem integral_sq_stoppedAt_dynkinProcess (t : ℝ≥0) :
    ∫ ω, stoppedAt (dynkinProcess φ x) τ t ω ^ 2 ∂euclideanWienerLaw d =
      2 * ∫ ω, gradSqIntegral φ x (stopTimeAt τ t ω) ω ∂euclideanWienerLaw d :=
  integral_sq_dynkinProcess_of_bounded hφ hs x (isStoppingTime_stopTimeAt hτ t)
    (fun ω => stopTimeAt_le τ t ω)
    (measurable_stoppedAt_of_adapted_aux hτ (stronglyAdapted_dynkinProcess hφ x)
      (continuous_dynkinProcess hφ x) t)
    (measurable_stoppedAt_of_adapted_aux hτ (stronglyAdapted_gradSqIntegral hφ x)
      (continuous_gradSqIntegral hφ x) t)

/-- Formula (D) up to a bounded time: `E[sup_{t ≤ T} M_{τ∧t}²] ≤ 8 E ∫_0^{τ∧T} |∇φ|²(B_s) ds` (Doob). -/
theorem lintegral_iSupSq_stoppedAt_dynkinProcess_le (T : ℝ≥0) :
    ∫⁻ ω, iSupSq (stoppedAt (dynkinProcess φ x) τ) T ω ∂euclideanWienerLaw d ≤
      8 * ENNReal.ofReal (∫ ω, gradSqIntegral φ x (stopTimeAt τ T ω) ω ∂euclideanWienerLaw d) := by
  have hmart := martingale_stoppedAt_dynkinProcess hφ hs x hτ
  have hadapt := stronglyAdapted_stoppedAt (stronglyAdapted_dynkinProcess hφ x)
    (continuous_dynkinProcess hφ x) hτ
  have hbd := (boundedOnBoundedTimes_dynkinProcess hφ hs x).stoppedAt τ
  have hcont := continuous_stoppedAt (continuous_dynkinProcess hφ x) τ
  have hL : ∀ t, MemLp (stoppedAt (dynkinProcess φ x) τ t) 2 (euclideanWienerLaw d) := fun t => by
    obtain ⟨C, hC⟩ := hbd t
    exact MemLp.of_bound ((hadapt t).mono ((speedTwoFiltration d).le t)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC t le_rfl ω)
  refine (lintegral_iSupSq_le hmart hcont hL T).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hL T).integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _), integral_sq_stoppedAt_dynkinProcess hφ hs x hτ T,
    ENNReal.ofReal_mul (by norm_num)]
  rw [← mul_assoc]
  norm_num

/-! ### Stopping times with finite mean -/

omit hφ hs in
lemma ae_ne_top_of_lintegral_ne_top (h1 : ∫⁻ ω, τ ω ∂euclideanWienerLaw d ≠ ⊤) :
    ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤ := by
  have hm : Measurable τ := hτ.measurable'
  filter_upwards [ae_lt_top hm h1] with ω hω using hω.ne

omit hτ hφ hs in
lemma stopTimeAt_eq_toNNReal_of_le {τ : BrownianPath d → ℝ≥0∞} {ω : BrownianPath d} {t : ℝ≥0}
    (h : τ ω ≤ t) : stopTimeAt τ t ω = (τ ω).toNNReal := by
  rw [stopTimeAt, min_eq_left h]

omit hτ hφ hs in
/-- For `τ < ∞`, the times `τ ∧ n` are eventually equal to `τ`. -/
lemma eventually_stopTimeAt_eq {τ : BrownianPath d → ℝ≥0∞} {ω : BrownianPath d} (h : τ ω ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, stopTimeAt τ (n : ℝ≥0) ω = (τ ω).toNNReal := by
  obtain ⟨N, hN⟩ := exists_nat_ge (τ ω).toNNReal
  filter_upwards [eventually_ge_atTop N] with n hn
  refine stopTimeAt_eq_toNNReal_of_le ?_
  rw [← ENNReal.coe_toNNReal h]
  exact_mod_cast hN.trans (by exact_mod_cast hn)

omit hφ hs in
lemma integrable_toReal_stopping (h1 : ∫⁻ ω, τ ω ∂euclideanWienerLaw d ≠ ⊤) :
    Integrable (fun ω => (τ ω).toReal) (euclideanWienerLaw d) :=
  integrable_toReal_of_lintegral_ne_top hτ.measurable'.aemeasurable h1

omit hφ hs hτ in
/-- A joint measurability statement: `ω ↦ X_{τ(ω)}(ω)`, with `τ` measurable and `X` continuous in time and measurable. -/
lemma measurable_comp_toNNReal_aux {X : ℝ≥0 → BrownianPath d → ℝ}
    (hc : ∀ ω, Continuous fun t => X t ω) (hm : ∀ t, Measurable (X t))
    (hτm : Measurable τ) : Measurable fun ω => X (τ ω).toNNReal ω := by
  have hu : Measurable (Function.uncurry X) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact hu.comp ((ENNReal.measurable_toNNReal.comp hτm).prodMk measurable_id)

/-- **Dynkin's formula** at a stopping time with finite mean (blueprint W5, Lemma 9.9.A):
`E_x[φ(B_τ)] = φ(x) + E_x ∫_0^τ Δφ(B_s) ds`. -/
theorem dynkin_formula_of_lintegral_ne_top (h1 : ∫⁻ ω, τ ω ∂euclideanWienerLaw d ≠ ⊤) :
    ∫ ω, φ (startAt x ω (τ ω).toNNReal) ∂euclideanWienerLaw d = φ x +
      ∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u)) (τ ω).toNNReal ∂euclideanWienerLaw d := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hL' : ∀ y, |Δ φ y| ≤ L := hL
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL' 0)
  have hfin := ae_ne_top_of_lintegral_ne_top hτ h1
  have hτm : Measurable τ := hτ.measurable'
  have hτi := integrable_toReal_stopping hτ h1
  have hmX (r : ℝ≥0) : Measurable fun ω => φ (startAt x ω r) :=
    measurable_comp_startAt hφ.continuous x r
  have hmV (r : ℝ≥0) : Measurable fun ω => timeIntegral (fun u => Δ φ (startAt x ω u)) r :=
    ((stronglyAdapted_timeIntegral (stronglyAdapted_comp_startAt (continuous_laplacian hφ) x)
      (continuous_comp_startAt (continuous_laplacian hφ) x) r).mono
        ((speedTwoFiltration d).le r)).measurable
  have hcV : ∀ ω, Continuous fun r => timeIntegral (fun u => Δ φ (startAt x ω u)) r := fun ω =>
    continuous_timeIntegral (continuous_comp_startAt (continuous_laplacian hφ) x ω)
  have hl1 : Tendsto (fun n : ℕ => ∫ ω, φ (startAt x ω (stopTimeAt τ (n : ℝ≥0) ω)) ∂euclideanWienerLaw d)
      atTop (𝓝 (∫ ω, φ (startAt x ω (τ ω).toNNReal) ∂euclideanWienerLaw d)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (measurable_stoppedAt_of_adapted_aux hτ
        (stronglyAdapted_comp_startAt hφ.continuous x) (continuous_comp_startAt hφ.continuous x)
          _).aestronglyMeasurable)
      (integrable_const M) (fun n => Eventually.of_forall fun ω => hM _) ?_
    filter_upwards [hfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_stopTimeAt_eq hω] with n hn
    rw [hn]
  have hl2 : Tendsto (fun n : ℕ => ∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u))
      (stopTimeAt τ (n : ℝ≥0) ω) ∂euclideanWienerLaw d) atTop
      (𝓝 (∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u)) (τ ω).toNNReal ∂euclideanWienerLaw d)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => L * (τ ω).toReal)
      (fun n => (measurable_stoppedAt_of_adapted_aux hτ
        (stronglyAdapted_timeIntegral (stronglyAdapted_comp_startAt (continuous_laplacian hφ) x)
          (continuous_comp_startAt (continuous_laplacian hφ) x)) hcV _).aestronglyMeasurable)
      (hτi.const_mul L) (fun n => ?_) ?_
    · filter_upwards [hfin] with ω hω
      refine (abs_timeIntegral_le (C := L) fun u _ => hL' _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hL0
      have hle : stopTimeAt τ (n : ℝ≥0) ω ≤ (τ ω).toNNReal := by
        rw [← ENNReal.coe_le_coe, coe_stopTimeAt, ENNReal.coe_toNNReal hω]
        exact min_le_left _ _
      exact_mod_cast hle
    · filter_upwards [hfin] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_stopTimeAt_eq hω] with n hn
      rw [hn]
  have hl3 := hl2.const_add (φ x)
  simp only [fun n : ℕ => dynkin_formula hφ hs x hτ (n : ℝ≥0)] at hl1
  exact tendsto_nhds_unique hl1 hl3

/-- `∫_0^τ |∇φ|²` has a finite mean when `τ` has. -/
lemma integrable_gradSqIntegral_stopping (h1 : ∫⁻ ω, τ ω ∂euclideanWienerLaw d ≠ ⊤) :
    Integrable (fun ω => gradSqIntegral φ x (τ ω).toNNReal ω) (euclideanWienerLaw d) := by
  obtain ⟨K, hK0, hK⟩ := exists_gradSq_bound hφ hs
  have hτi := integrable_toReal_stopping hτ h1
  have hm : Measurable fun ω => gradSqIntegral φ x (τ ω).toNNReal ω :=
    measurable_comp_toNNReal_aux (continuous_gradSqIntegral hφ x)
      (fun t => ((stronglyAdapted_gradSqIntegral hφ x t).mono ((speedTwoFiltration d).le t)).measurable)
      hτ.measurable'
  refine (hτi.const_mul K).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  refine (abs_timeIntegral_le (C := K) fun u _ => ?_)
  rw [gradSqProcess, abs_of_nonneg (by positivity)]
  exact hK _

omit hτ hφ hs in
lemma gradSqIntegral_nonneg (t : ℝ≥0) (ω : BrownianPath d) : 0 ≤ gradSqIntegral φ x t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => by
    rw [gradSqProcess]
    positivity

omit hτ hs in
lemma gradSqIntegral_mono {s t : ℝ≥0} (hst : s ≤ t) (ω : BrownianPath d) :
    gradSqIntegral φ x s ω ≤ gradSqIntegral φ x t ω := by
  have hc := continuous_gradSqProcess hφ x ω
  have hsub := timeIntegral_sub hc s t
  have hnn : 0 ≤ ∫ u in (s : ℝ)..t, gradSqProcess φ x u.toNNReal ω :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst) fun _ _ => by
      rw [gradSqProcess]
      positivity
  rw [← hsub] at hnn
  change 0 ≤ gradSqIntegral φ x t ω - gradSqIntegral φ x s ω at hnn
  linarith

/-- **Formula (D)**, the maximal part (blueprint W5): for `E τ < ∞`,
`E[sup_{t} M_{τ∧t}²] ≤ 8 E ∫_0^τ |∇φ|²(B_s) ds`. -/
theorem lintegral_iSup_iSupSq_le (h1 : ∫⁻ ω, τ ω ∂euclideanWienerLaw d ≠ ⊤) :
    ∫⁻ ω, ⨆ T : ℕ, iSupSq (stoppedAt (dynkinProcess φ x) τ) (T : ℝ≥0) ω ∂euclideanWienerLaw d ≤
      8 * ENNReal.ofReal (∫ ω, gradSqIntegral φ x (τ ω).toNNReal ω ∂euclideanWienerLaw d) := by
  have hfin := ae_ne_top_of_lintegral_ne_top hτ h1
  have hadapt := stronglyAdapted_stoppedAt (stronglyAdapted_dynkinProcess hφ x)
    (continuous_dynkinProcess hφ x) hτ
  have hcont := continuous_stoppedAt (continuous_dynkinProcess hφ x) τ
  have hmono : Monotone fun (T : ℕ) ω => iSupSq (stoppedAt (dynkinProcess φ x) τ) (T : ℝ≥0) ω := by
    intro S T hST ω
    refine biSup_mono fun t ht => ?_
    exact (show t ≤ (S : ℝ≥0) from ht).trans (by exact_mod_cast hST)
  rw [lintegral_iSup (fun T => measurable_iSupSq hadapt hcont _) hmono]
  refine iSup_le fun T => (lintegral_iSupSq_stoppedAt_dynkinProcess_le hφ hs x hτ _).trans ?_
  gcongr 8 * ENNReal.ofReal ?_
  refine integral_mono_ae ?_ (integrable_gradSqIntegral_stopping hφ hs x hτ h1) ?_
  · obtain ⟨D, hD⟩ := boundedOnBoundedTimes_gradSqIntegral hφ hs x (T : ℝ≥0)
    exact Integrable.of_bound (measurable_stoppedAt_of_adapted_aux hτ
      (stronglyAdapted_gradSqIntegral hφ x) (continuous_gradSqIntegral hφ x) _).aestronglyMeasurable D
      (Eventually.of_forall fun ω => hD _ (stopTimeAt_le τ _ ω) ω)
  · filter_upwards [hfin] with ω hω
    refine gradSqIntegral_mono hφ x ?_ ω
    rw [← ENNReal.coe_le_coe, coe_stopTimeAt, ENNReal.coe_toNNReal hω]
    exact min_le_left _ _

/-- **Formula (D)**, the identity (blueprint W5): for `E τ < ∞`, `E[M_τ²] = 2 E ∫_0^τ |∇φ|²(B_s) ds`. -/
theorem integral_sq_dynkinProcess_stopping (h1 : ∫⁻ ω, τ ω ∂euclideanWienerLaw d ≠ ⊤) :
    ∫ ω, dynkinProcess φ x (τ ω).toNNReal ω ^ 2 ∂euclideanWienerLaw d =
      2 * ∫ ω, gradSqIntegral φ x (τ ω).toNNReal ω ∂euclideanWienerLaw d := by
  have hfin := ae_ne_top_of_lintegral_ne_top hτ h1
  obtain ⟨K, hK0, hK⟩ := exists_gradSq_bound hφ hs
  have hτi := integrable_toReal_stopping hτ h1
  -- the dominating function of the squares, from the maximal inequality
  let S : BrownianPath d → ℝ≥0∞ := fun ω =>
    ⨆ T : ℕ, iSupSq (stoppedAt (dynkinProcess φ x) τ) (T : ℝ≥0) ω
  have hadapt := stronglyAdapted_stoppedAt (stronglyAdapted_dynkinProcess hφ x)
    (continuous_dynkinProcess hφ x) hτ
  have hcont := continuous_stoppedAt (continuous_dynkinProcess hφ x) τ
  have hSm : Measurable S := Measurable.iSup fun T => measurable_iSupSq hadapt hcont _
  have hSfin : ∫⁻ ω, S ω ∂euclideanWienerLaw d ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (lintegral_iSup_iSupSq_le hφ hs x hτ h1)
  have hSi : Integrable (fun ω => (S ω).toReal) (euclideanWienerLaw d) :=
    integrable_toReal_of_lintegral_ne_top hSm.aemeasurable hSfin
  have hSae : ∀ᵐ ω ∂euclideanWienerLaw d, S ω ≠ ⊤ := by
    filter_upwards [ae_lt_top hSm hSfin] with ω hω using hω.ne
  have hle : ∀ (n : ℕ) ω, S ω ≠ ⊤ → stoppedAt (dynkinProcess φ x) τ (n : ℝ≥0) ω ^ 2 ≤ (S ω).toReal := by
    intro n ω hω
    have h0 : ENNReal.ofReal (stoppedAt (dynkinProcess φ x) τ (n : ℝ≥0) ω ^ 2) ≤ S ω :=
      (ofReal_sq_le_iSupSq _ le_rfl ω).trans (le_iSup (fun T : ℕ =>
        iSupSq (stoppedAt (dynkinProcess φ x) τ) (T : ℝ≥0) ω) n)
    exact (ENNReal.ofReal_le_iff_le_toReal hω).mp h0
  have hl1 : Tendsto (fun n : ℕ => ∫ ω, stoppedAt (dynkinProcess φ x) τ (n : ℝ≥0) ω ^ 2 ∂euclideanWienerLaw d)
      atTop (𝓝 (∫ ω, dynkinProcess φ x (τ ω).toNNReal ω ^ 2 ∂euclideanWienerLaw d)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (S ω).toReal)
      (fun n => (((hadapt _).mono ((speedTwoFiltration d).le _)).measurable.pow_const
        2).aestronglyMeasurable) hSi (fun n => ?_) ?_
    · filter_upwards [hSae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle n ω hω
    · filter_upwards [hfin] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_stopTimeAt_eq hω] with n hn
      simp only [stoppedAt, hn]
  have hl2 : Tendsto (fun n : ℕ => ∫ ω, gradSqIntegral φ x (stopTimeAt τ (n : ℝ≥0) ω) ω ∂euclideanWienerLaw d)
      atTop (𝓝 (∫ ω, gradSqIntegral φ x (τ ω).toNNReal ω ∂euclideanWienerLaw d)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => K * (τ ω).toReal)
      (fun n => (measurable_stoppedAt_of_adapted_aux hτ
        (stronglyAdapted_gradSqIntegral hφ x) (continuous_gradSqIntegral hφ x) _).aestronglyMeasurable)
      (hτi.const_mul K) (fun n => ?_) ?_
    · filter_upwards [hfin] with ω hω
      refine (abs_timeIntegral_le (C := K) fun u _ => ?_).trans ?_
      · rw [gradSqProcess, abs_of_nonneg (by positivity)]
        exact hK _
      · refine mul_le_mul_of_nonneg_left ?_ hK0
        have hle' : stopTimeAt τ (n : ℝ≥0) ω ≤ (τ ω).toNNReal := by
          rw [← ENNReal.coe_le_coe, coe_stopTimeAt, ENNReal.coe_toNNReal hω]
          exact min_le_left _ _
        exact_mod_cast hle'
    · filter_upwards [hfin] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_stopTimeAt_eq hω] with n hn
      rw [hn]
  simp only [fun n : ℕ => integral_sq_stoppedAt_dynkinProcess hφ hs x hτ (n : ℝ≥0)] at hl1
  exact tendsto_nhds_unique hl1 (hl2.const_mul 2)

end Facts

end ParameterizedWalk
