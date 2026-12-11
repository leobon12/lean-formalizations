import ParameterizedWalk.Brownian.SpeedTwo
import ParameterizedWalk.Brownian.QuadraticMartingale
import ParameterizedWalk.Analysis.GreenIdentity
import BouRabeeGwynne.BrownianTaylorBound
import BouRabeeGwynne.HessianTaylorRemainder
import BouRabeeGwynne.CoordinateLaplacian
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The Dynkin martingale of the speed-2 Brownian motion

Blueprint W5, proof of Lemma 9.9.A, and W5 notes (d), item M4: for `φ ∈ C²_c(ℝ^d)`,
`M_t = φ(B_t) - φ(x) - ∫_0^t Δφ(B_s) ds` is a continuous martingale under `P_x`, and `M_t² - 2 ∫_0^t |∇φ|²(B_s) ds` is a
martingale.

**Route (no Itô calculus).** Three ingredients:

1. *Generator estimate, uniform in space*: `P_h φ(y) = E[φ(y + W_{2h})]` satisfies `|P_h φ - φ - h Δφ| ≤ 2εdh + C h²`
   (`abs_speedTwoSemigroup_sub_le`), from BRG's `standardBrownianLaw_taylor_expectation_bound` and
   `uniform_taylor_remainder_of_contDiff_compactSupport`.
2. *Right derivative*: for `A ∈ F_s` and `r ≥ s`, the Markov property (`setIntegral_comp_startAt_add`) gives
   `E[φ(B_{r+h}); A] = E[P_h φ(B_r); A]`, so `r ↦ E[φ(B_r); A]` has the continuous right derivative `E[Δφ(B_r); A]`.
   A continuous function with a continuous right derivative is a primitive
   (`sub_eq_intervalIntegral_of_right_bound`, from Mathlib's `constant_of_has_deriv_right_zero`). With Fubini this is
   the martingale property (`martingale_comp_sub_timeIntegral`).
3. *Square*: `Δ(φ²) = 2 φ Δφ + 2 |∇φ|²` (`laplacian_sq`) and the abstract `martingale_sq_sub_timeIntegral` applied to `φ`
   and `φ²` give the second martingale (`martingale_dynkinProcess_sq`).
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### A primitive from a uniform right-derivative bound -/

/-- A continuous function whose right derivative is a given continuous function, in the quantitative form, is a primitive
of it. -/
theorem sub_eq_intervalIntegral_of_right_bound {g k : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hg : ContinuousOn g (Icc s t)) (hk : Continuous k)
    (hb : ∀ r ∈ Ico s t, ∀ c > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → |g (r + h) - g r - h * k r| ≤ c * h) :
    g t - g s = ∫ u in s..t, k u := by
  let P : ℝ → ℝ := fun r => ∫ u in s..r, k u
  have hP : ∀ r, HasDerivAt P (k r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun r => (hP r).continuousAt
  have hgd : ∀ r ∈ Ico s t, HasDerivWithinAt g (k r) (Ici r) r := by
    intro r hr
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hbd⟩ := hb r hr c hc
    have hmem : Ico r (r + δ) ∈ 𝓝[≥] r := Ico_mem_nhdsGE (by linarith)
    filter_upwards [hmem] with y hy
    rcases hy.1.eq_or_lt with rfl | hlt
    · simp
    · have h := hbd (y - r) (by linarith) (by linarith [hy.2])
      have hadd : r + (y - r) = y := by ring
      rw [hadd] at h
      simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] using h
  have hGd : ∀ r ∈ Ico s t, HasDerivWithinAt (fun r => g r - P r) 0 (Ici r) r := fun r hr =>
    ((hgd r hr).fun_sub (hP r).hasDerivWithinAt).congr_deriv (sub_self _)
  have hconst : g t - P t = g s - P s :=
    constant_of_has_deriv_right_zero (hg.sub hPc.continuousOn) hGd t ⟨hst, le_rfl⟩
  have hs0 : P s = 0 := by simp [P]
  rw [hs0, sub_zero] at hconst
  change g t - g s = P t
  linarith

/-! ### The Laplacian of a square -/

/-- `Δ(φ²) = 2 φ Δφ + 2 |∇φ|²`. -/
theorem laplacian_sq {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (y : Euc d) :
    Δ (fun z => φ z ^ 2) y = 2 * φ y * Δ φ y + 2 * ‖gradient φ y‖ ^ 2 := by
  have hsq : ContDiff ℝ 2 (fun z => φ z ^ 2) := hφ.pow 2
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hsq.contDiffOn (mem_univ y),
    laplacian_eq_sum_coordinate_second isOpen_univ hφ.contDiffOn (mem_univ y),
    ← real_inner_self_eq_norm_sq, inner_gradient_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set b := EuclideanSpace.basisFun (Fin d) ℝ i with hb
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h1 : (fun z => fderiv ℝ (fun w => φ w ^ 2) z b) = fun z => 2 * φ z * fderiv ℝ φ z b := by
    funext z
    have h := ((hd z).hasFDerivAt.pow 2).fderiv
    rw [h]
    simp [nsmul_eq_mul]
  have hD : Differentiable ℝ fun z => fderiv ℝ φ z b :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  have hA : DifferentiableAt ℝ (fun z => 2 * φ z) y := (hd y).const_mul 2
  rw [h1, fderiv_fun_mul hA (hD y), fderiv_const_mul (hd y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma continuous_gradient_norm_sq {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous fun y => ‖gradient φ y‖ ^ 2 := by
  have heq : (fun y => ‖gradient φ y‖ ^ 2) =
      fun y => (Δ (fun z => φ z ^ 2) y - 2 * φ y * Δ φ y) / 2 := by
    funext y
    rw [laplacian_sq hφ]
    ring
  rw [heq]
  exact ((continuous_laplacian (hφ.pow 2)).sub
    ((continuous_const.mul hφ.continuous).mul (continuous_laplacian hφ))).div_const 2

lemma hasCompactSupport_gradient_norm_sq {φ : Euc d → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport fun y => ‖gradient φ y‖ ^ 2 :=
  hs.mono' fun x hx => by
    by_contra h
    apply hx
    simp [gradient_eq_zero_of_notMem_tsupport h]

/-! ### Processes of the form `ψ(B_t)` -/

lemma stronglyAdapted_comp_startAt {ψ : Euc d → ℝ} (hψ : Continuous ψ) (x : Euc d) :
    StronglyAdapted (speedTwoFiltration d) fun t ω => ψ (startAt x ω t) := fun _ =>
  (hψ.measurable.comp (measurable_startAt_apply x le_rfl)).stronglyMeasurable

lemma continuous_comp_startAt {ψ : Euc d → ℝ} (hψ : Continuous ψ) (x : Euc d) (ω : BrownianPath d) :
    Continuous fun t => ψ (startAt x ω t) :=
  hψ.comp (startAt x ω).continuous

lemma boundedOnBoundedTimes_comp_startAt {ψ : Euc d → ℝ} {C : ℝ} (hC : ∀ y, |ψ y| ≤ C) (x : Euc d) :
    BoundedOnBoundedTimes fun t ω => ψ (startAt x ω t) :=
  fun _ => ⟨C, fun _ _ _ => hC _⟩

lemma measurable_comp_startAt {ψ : Euc d → ℝ} (hψ : Continuous ψ) (x : Euc d) (t : ℝ≥0) :
    Measurable fun ω : BrownianPath d => ψ (startAt x ω t) :=
  hψ.measurable.comp ((continuous_eval_const t).measurable.comp (measurable_startAt x))

/-- `E[ψ(B_u); A]` is continuous in the time `u`, for `ψ` continuous and bounded. -/
lemma continuous_setIntegral_comp_startAt {ψ : Euc d → ℝ} (hψ : Continuous ψ) {C : ℝ}
    (hC : ∀ y, |ψ y| ≤ C) (x : Euc d) (A : Set (BrownianPath d)) :
    Continuous fun u : ℝ => ∫ ω in A, ψ (startAt x ω u.toNNReal) ∂euclideanWienerLaw d := by
  refine continuous_of_dominated (bound := fun _ => C)
    (fun u => (measurable_comp_startAt hψ x u.toNNReal).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun ω => hC _) (integrable_const C)
    (Eventually.of_forall fun ω => ?_)
  exact (continuous_comp_startAt hψ x ω).comp continuous_real_toNNReal

/-! ### The semigroup and the generator estimate -/

/-- The heat semigroup of `B`: `P_h ψ(y) = E_y[ψ(B_h)] = E[ψ(y + W_{2h})]`. -/
noncomputable def speedTwoSemigroup (h : ℝ≥0) (ψ : Euc d → ℝ) (y : Euc d) : ℝ :=
  ∫ ω, ψ (y + ω (2 * h)) ∂euclideanWienerLaw d

lemma abs_speedTwoSemigroup_le {ψ : Euc d → ℝ} {C : ℝ} (hC : ∀ y, |ψ y| ≤ C) (h : ℝ≥0) (y : Euc d) :
    |speedTwoSemigroup h ψ y| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := euclideanWienerLaw d)
    (f := fun ω => ψ (y + ω (2 * h))) (C := C) (Eventually.of_forall fun ω => hC _)
  simpa [speedTwoSemigroup] using this

lemma measurable_speedTwoSemigroup {ψ : Euc d → ℝ} (hψ : Continuous ψ) (h : ℝ≥0) :
    Measurable (speedTwoSemigroup h ψ) := by
  have hm : Measurable fun p : Euc d × BrownianPath d => ψ (p.1 + p.2 (2 * h)) :=
    hψ.measurable.comp
      (measurable_fst.add ((continuous_eval_const (2 * h)).measurable.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := euclideanWienerLaw d)).measurable

/-- **Generator estimate**, uniform in space: `|P_h φ - φ - h Δφ| ≤ 2 ε d h + 12 C d² h²`. -/
theorem abs_speedTwoSemigroup_sub_le {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (h : ℝ≥0) (y : Euc d), |speedTwoSemigroup h φ y - φ y - (h : ℝ) * Δ φ y| ≤
      2 * ε * d * h + 12 * C * d ^ 2 * (h : ℝ) ^ 2 := by
  obtain ⟨C, hC, hR⟩ := uniform_taylor_remainder_of_contDiff_compactSupport hφ hs hε
  refine ⟨C, hC, fun h y => ?_⟩
  have := standardBrownianLaw_taylor_expectation_bound
    (isStandardBrownianLaw_euclideanWienerLaw d) (2 * h) hφ.continuous y hε.le hC (hR y)
  have hcoe : ((2 * h : ℝ≥0) : ℝ) = 2 * (h : ℝ) := by push_cast; rfl
  rw [hcoe] at this
  have e1 : 2 * (h : ℝ) / 2 * Δ φ y = (h : ℝ) * Δ φ y := by ring
  rw [e1] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The (weak) Markov property of `B` at a fixed time, for events of the past. -/
theorem setIntegral_comp_startAt_add {ψ : Euc d → ℝ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ y, |ψ y| ≤ C)
    (x : Euc d) (r h : ℝ≥0) {A : Set (BrownianPath d)} (hA : MeasurableSet[speedTwoFiltration d r] A) :
    ∫ ω in A, ψ (startAt x ω (r + h)) ∂euclideanWienerLaw d =
      ∫ ω in A, speedTwoSemigroup h ψ (startAt x ω r) ∂euclideanWienerLaw d := by
  classical
  have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ => ((r : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (speedTwoFiltration d) r
  have hms : hτ.measurableSpace = speedTwoFiltration d r :=
    IsStoppingTime.measurableSpace_const (speedTwoFiltration d) r
  have hAm : MeasurableSet A := (speedTwoFiltration d).le r _ hA
  let g : BrownianPath d → ℝ := A.indicator 1
  have hg : Measurable[hτ.measurableSpace] g := by
    rw [hms]
    exact (@measurable_const _ _ _ (speedTwoFiltration d r) (1 : ℝ)).indicator hA
  have hCg : ∀ ω, |g ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ A <;> simp [g, hω]
  have hF : Measurable fun f : BrownianPath d => ψ (f h) :=
    hψ.measurable.comp (continuous_eval_const h).measurable
  have hmain := integral_mul_shift_startAt hτ (Eventually.of_forall fun _ => ENNReal.coe_ne_top) x hg
    hCg hF (CF := C) (fun f => hC _)
  simp only [ENNReal.toNNReal_coe, shiftPath_apply, startAt_apply] at hmain
  have hind : ∀ f : BrownianPath d → ℝ, ∫ ω in A, f ω ∂euclideanWienerLaw d =
      ∫ ω, g ω * f ω ∂euclideanWienerLaw d := fun f => by
    rw [← integral_indicator hAm]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [g, hω]
  rw [hind, hind]
  simpa only [speedTwoSemigroup, startAt_apply] using hmain

/-! ### The martingale -/

/-- The right-derivative bound for `r ↦ E[φ(B_r); A]`. -/
private lemma abs_setIntegral_increment_le {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) {ε C : ℝ} (hC0 : 0 ≤ C) (hε : 0 < ε)
    (hC : ∀ (h : ℝ≥0) (y : Euc d), |speedTwoSemigroup h φ y - φ y - (h : ℝ) * Δ φ y| ≤
      2 * ε * d * h + 12 * C * d ^ 2 * (h : ℝ) ^ 2)
    (x : Euc d) (r h : ℝ≥0) {A : Set (BrownianPath d)} (hA : MeasurableSet[speedTwoFiltration d r] A) :
    |∫ ω in A, φ (startAt x ω (r + h)) ∂euclideanWienerLaw d -
        ∫ ω in A, φ (startAt x ω r) ∂euclideanWienerLaw d -
        (h : ℝ) * ∫ ω in A, Δ φ (startAt x ω r) ∂euclideanWienerLaw d| ≤
      2 * ε * d * h + 12 * C * d ^ 2 * (h : ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hM' : ∀ y, |φ y| ≤ M := hM
  have hL' : ∀ y, |Δ φ y| ≤ L := hL
  rw [setIntegral_comp_startAt_add hφ.continuous hM' x r h hA]
  have hB : Measurable fun ω : BrownianPath d => startAt x ω r :=
    (continuous_eval_const r).measurable.comp (measurable_startAt x)
  have i1 : Integrable (fun ω => speedTwoSemigroup h φ (startAt x ω r))
      ((euclideanWienerLaw d).restrict A) :=
    Integrable.of_bound ((measurable_speedTwoSemigroup hφ.continuous h).comp hB).aestronglyMeasurable M
      (Eventually.of_forall fun ω => abs_speedTwoSemigroup_le hM' h _)
  have i2 : Integrable (fun ω => φ (startAt x ω r)) ((euclideanWienerLaw d).restrict A) :=
    Integrable.of_bound (measurable_comp_startAt hφ.continuous x r).aestronglyMeasurable M
      (Eventually.of_forall fun ω => hM' _)
  have i3 : Integrable (fun ω => Δ φ (startAt x ω r)) ((euclideanWienerLaw d).restrict A) :=
    Integrable.of_bound (measurable_comp_startAt (continuous_laplacian hφ) x r).aestronglyMeasurable L
      (Eventually.of_forall fun ω => hL' _)
  have i3' : Integrable (fun ω => (h : ℝ) * Δ φ (startAt x ω r))
      ((euclideanWienerLaw d).restrict A) := i3.const_mul _
  have i12 : Integrable (fun ω => speedTwoSemigroup h φ (startAt x ω r) - φ (startAt x ω r))
      ((euclideanWienerLaw d).restrict A) := i1.sub i2
  have heq : ∫ ω in A, speedTwoSemigroup h φ (startAt x ω r) ∂euclideanWienerLaw d -
        ∫ ω in A, φ (startAt x ω r) ∂euclideanWienerLaw d -
        (h : ℝ) * ∫ ω in A, Δ φ (startAt x ω r) ∂euclideanWienerLaw d =
      ∫ ω in A, (speedTwoSemigroup h φ (startAt x ω r) - φ (startAt x ω r) -
        (h : ℝ) * Δ φ (startAt x ω r)) ∂euclideanWienerLaw d := by
    rw [integral_sub i12 i3', integral_sub i1 i2, integral_const_mul]
  rw [heq, ← Real.norm_eq_abs]
  have hbound := norm_integral_le_of_norm_le_const (μ := (euclideanWienerLaw d).restrict A)
    (f := fun ω => speedTwoSemigroup h φ (startAt x ω r) - φ (startAt x ω r) -
        (h : ℝ) * Δ φ (startAt x ω r)) (C := 2 * ε * d * h + 12 * C * d ^ 2 * (h : ℝ) ^ 2)
    (Eventually.of_forall fun ω => hC h _)
  refine hbound.trans ?_
  have hK : 0 ≤ 2 * ε * d * h + 12 * C * d ^ 2 * (h : ℝ) ^ 2 := by positivity
  have hmass : ((euclideanWienerLaw d).restrict A).real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_le_one
  nlinarith

/-- **The increment of `E[φ(B_t); A]`**: for `A ∈ F_s`, `E[φ(B_t) - φ(B_s); A] = E[∫_s^t Δφ(B_u) du; A]`. -/
theorem setIntegral_comp_startAt_sub {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ)
    (x : Euc d) {s t : ℝ≥0} (hst : s ≤ t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet[speedTwoFiltration d s] A) :
    ∫ ω in A, φ (startAt x ω t) ∂euclideanWienerLaw d - ∫ ω in A, φ (startAt x ω s) ∂euclideanWienerLaw d =
      ∫ ω in A, (timeIntegral (fun u => Δ φ (startAt x ω u)) t -
        timeIntegral (fun u => Δ φ (startAt x ω u)) s) ∂euclideanWienerLaw d := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hM' : ∀ y, |φ y| ≤ M := hM
  have hL' : ∀ y, |Δ φ y| ≤ L := hL
  let g : ℝ → ℝ := fun r => ∫ ω in A, φ (startAt x ω r.toNNReal) ∂euclideanWienerLaw d
  let k : ℝ → ℝ := fun r => ∫ ω in A, Δ φ (startAt x ω r.toNNReal) ∂euclideanWienerLaw d
  have hgc : Continuous g := continuous_setIntegral_comp_startAt hφ.continuous hM' x A
  have hkc : Continuous k := continuous_setIntegral_comp_startAt (continuous_laplacian hφ) hL' x A
  have hb : ∀ r ∈ Ico (s : ℝ) t, ∀ c > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ →
      |g (r + h) - g r - h * k r| ≤ c * h := by
    intro r hr c hc
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    obtain ⟨C, hC0, hC⟩ := abs_speedTwoSemigroup_sub_le hφ hs
      (ε := c / (4 * ((d : ℝ) + 1))) (by positivity)
    set K : ℝ := 12 * C * (d : ℝ) ^ 2 with hKdef
    have hK0 : 0 ≤ K := by positivity
    refine ⟨c / (2 * (K + 1)), by positivity, fun h hh hδ => ?_⟩
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1
    have hsr : s ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
      exact hr.1
    have hadd : (r + h).toNNReal = r.toNNReal + h.toNNReal := Real.toNNReal_add hr0 hh.le
    have hcoe : ((h.toNNReal : ℝ≥0) : ℝ) = h := Real.coe_toNNReal _ hh.le
    have hbase := abs_setIntegral_increment_le hφ hs hC0 (by positivity) hC x r.toNNReal h.toNNReal
      ((speedTwoFiltration d).mono hsr _ hA)
    rw [hcoe] at hbase
    change |∫ ω in A, φ (startAt x ω (r + h).toNNReal) ∂euclideanWienerLaw d -
      ∫ ω in A, φ (startAt x ω r.toNNReal) ∂euclideanWienerLaw d -
      h * ∫ ω in A, Δ φ (startAt x ω r.toNNReal) ∂euclideanWienerLaw d| ≤ c * h
    rw [hadd]
    refine hbase.trans ?_
    have h1 : 2 * (c / (4 * ((d : ℝ) + 1))) * d * h ≤ c / 2 * h := by
      have hle : 2 * (c / (4 * ((d : ℝ) + 1))) * d ≤ c / 2 := by
        rw [show 2 * (c / (4 * ((d : ℝ) + 1))) * d = c / 2 * ((d : ℝ) / ((d : ℝ) + 1)) by
          field_simp; ring]
        have : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one hd1).mpr (by linarith)
        nlinarith
      exact mul_le_mul_of_nonneg_right hle hh.le
    have h2 : K * h ^ 2 ≤ c / 2 * h := by
      have hKh : K * h ≤ c / 2 := by
        calc K * h ≤ K * (c / (2 * (K + 1))) := by gcongr
          _ ≤ c / 2 := by
            rw [show K * (c / (2 * (K + 1))) = c / 2 * (K / (K + 1)) by field_simp]
            have : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            nlinarith
      calc K * h ^ 2 = (K * h) * h := by ring
        _ ≤ c / 2 * h := mul_le_mul_of_nonneg_right hKh hh.le
    have h3 : 12 * C * (d : ℝ) ^ 2 * h ^ 2 = K * h ^ 2 := rfl
    rw [h3]
    linarith
  have hmain := sub_eq_intervalIntegral_of_right_bound (NNReal.coe_le_coe.mpr hst) hgc.continuousOn
    hkc hb
  have hgt : ∀ u : ℝ≥0, g u = ∫ ω in A, φ (startAt x ω u) ∂euclideanWienerLaw d := fun u => by
    simp [g]
  rw [hgt, hgt] at hmain
  rw [hmain]
  have hswap := integral_intervalIntegral_swap (ν := (euclideanWienerLaw d).restrict A)
    (F := fun u ω => Δ φ (startAt x ω u.toNNReal)) (s := s) (t := t) (C := L)
    (fun u => measurable_comp_startAt (continuous_laplacian hφ) x _)
    (fun ω => (continuous_comp_startAt (continuous_laplacian hφ) x ω).comp continuous_real_toNNReal)
    (fun u _ ω => hL' _)
  rw [← hswap]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact (timeIntegral_sub (a := fun u => Δ φ (startAt x ω u))
    (continuous_comp_startAt (continuous_laplacian hφ) x ω) s t).symm

/-- **The martingale problem**: `φ(B_t) - ∫_0^t Δφ(B_s) ds` is a martingale, for `φ ∈ C²_c`. -/
theorem martingale_comp_sub_timeIntegral {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) (x : Euc d) :
    Martingale (fun t ω => φ (startAt x ω t) - timeIntegral (fun u => Δ φ (startAt x ω u)) t)
      (speedTwoFiltration d) (euclideanWienerLaw d) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := (hasCompactSupport_laplacian hs).exists_bound_of_continuous
    (continuous_laplacian hφ)
  have hX := stronglyAdapted_comp_startAt hφ.continuous x
  have ha := stronglyAdapted_comp_startAt (continuous_laplacian hφ) x
  have hV := stronglyAdapted_timeIntegral ha (continuous_comp_startAt (continuous_laplacian hφ) x)
  have hbV : BoundedOnBoundedTimes fun t ω => timeIntegral (fun u => Δ φ (startAt x ω u)) t :=
    (boundedOnBoundedTimes_comp_startAt (ψ := Δ φ) hL x).timeIntegral
  have hbX : BoundedOnBoundedTimes fun t ω => φ (startAt x ω t) :=
    boundedOnBoundedTimes_comp_startAt (ψ := φ) hM x
  have hadapt : StronglyAdapted (speedTwoFiltration d)
      fun t ω => φ (startAt x ω t) - timeIntegral (fun u => Δ φ (startAt x ω u)) t := fun t =>
    ((hX t).measurable.sub (hV t).measurable).stronglyMeasurable
  have hbdd : BoundedOnBoundedTimes
      fun t ω => φ (startAt x ω t) - timeIntegral (fun u => Δ φ (startAt x ω u)) t := by
    intro T
    obtain ⟨C1, hC1⟩ := hbX T
    obtain ⟨C2, hC2⟩ := hbV T
    exact ⟨C1 + C2, fun t ht ω => (abs_sub _ _).trans (add_le_add (hC1 t ht ω) (hC2 t ht ω))⟩
  refine martingale_of_setIntegral_eq hadapt (integrable_of_bounded hadapt hbdd) fun s t hst A hA => ?_
  have hmain := setIntegral_comp_startAt_sub hφ hs x hst hA
  have hAm : MeasurableSet A := (speedTwoFiltration d).le s _ hA
  have iX : ∀ r, Integrable (fun ω => φ (startAt x ω r)) ((euclideanWienerLaw d).restrict A) := fun r =>
    (integrable_of_bounded (P := euclideanWienerLaw d) hX hbX r).integrableOn
  have iV : ∀ r, Integrable (fun ω => timeIntegral (fun u => Δ φ (startAt x ω u)) r)
      ((euclideanWienerLaw d).restrict A) := fun r =>
    (integrable_of_bounded (P := euclideanWienerLaw d) hV hbV r).integrableOn
  rw [integral_sub (iX t) (iV t), integral_sub (iX s) (iV s)]
  rw [integral_sub (iV t) (iV s)] at hmain
  linarith

/-- `E_x[φ(B_t)] = φ(x) + E_x ∫_0^t Δφ(B_s) ds`: the semigroup form of Dynkin's formula. -/
theorem integral_comp_startAt_eq {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ)
    (x : Euc d) (t : ℝ≥0) :
    ∫ ω, φ (startAt x ω t) ∂euclideanWienerLaw d = φ x +
      ∫ ω, timeIntegral (fun u => Δ φ (startAt x ω u)) t ∂euclideanWienerLaw d := by
  have h := setIntegral_comp_startAt_sub hφ hs x (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ, timeIntegral_zero, sub_zero] at h
  have h0 : ∫ ω, φ (startAt x ω 0) ∂euclideanWienerLaw d = φ x := by
    have : (fun ω => φ (startAt x ω 0)) =ᵐ[euclideanWienerLaw d] fun _ => φ x := by
      filter_upwards [ae_startAt_zero x] with ω hω
      rw [hω]
    rw [integral_congr_ae this]
    simp
  linarith

end ParameterizedWalk
