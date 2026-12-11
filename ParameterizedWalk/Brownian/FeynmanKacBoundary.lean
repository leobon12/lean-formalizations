import ParameterizedWalk.Brownian.FeynmanKacCorollaries

/-!
# Comparison of Feynman–Kac solutions on nested balls

Blueprint W5, Lemma 9.14, Remark 9.14.A; input (C2) of W4. The blueprint compares `u` and `u_η` by the maximum principle (Corollary 9.11)
for continuous weak solutions; here the comparison is probabilistic, by the strong Markov property at `τ_B`:

`u_η(z) = E_z[e^{-c A_T} u_η(B_T)]`, so `|u_η - u| ≤ sup_{∂B} |u_η - g|` on `B`.

* `fkValue_eq_integral_exit`: the strong Markov identity for the mollified problem;
* `abs_fkValue_sub_fkValue_le`, `abs_feynmanKacValue_sub_le_of_boundary`: the comparison on nested sets;
* `abs_feynmanKacValue_sub_le_sqrt`, Lemma 9.14, in the form of Remark 9.14.A.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Markov

variable {V g : Euc d → ℝ} {W W' : Set (Euc d)} {x : Euc d}

/-- `e^{-∫_0^τ V(B_s) ds}` is measurable at the stopping time `τ`, up to the null set `{τ = ∞}`. -/
lemma measurable_exp_timeIntegral_stopping (hV : Continuous V) (hW : IsOpen W) (x : Euc d) :
    Measurable[(isStoppingTime_pathExitTime hW x).measurableSpace] fun ω =>
      Real.exp (-stoppedValue (fun t ω => timeIntegral (fun s => V (startAt x ω s)) t)
        (fun ω => pathExitTime W (startAt x ω)) ω) := by
  have hprog : IsStronglyProgressive (speedTwoFiltration d)
      fun t ω => timeIntegral (fun s => V (startAt x ω s)) t :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (stronglyAdapted_timeIntegral (stronglyAdapted_comp_startAt hV x) (continuous_comp_startAt hV x))
      fun ω => continuous_timeIntegral (continuous_comp_startAt hV x ω)
  have := measurable_stoppedValue hprog (isStoppingTime_pathExitTime hW x)
  exact Real.measurable_exp.comp this.neg

/-- The value of `stoppedValue` at a finite time. -/
lemma stoppedValue_eq_toNNReal {Ω : Type*} {u : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} {ω : Ω} (h : τ ω ≠ ⊤) :
    stoppedValue u τ ω = u (τ ω).toNNReal ω := by
  lift τ ω to ℝ≥0 using h with t ht
  have e : ((t : WithTop ℝ≥0)).untopA = t := by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
    rfl
  simp only [stoppedValue, ← ht, ENNReal.toNNReal_coe]
  exact congrArg (fun r => u r ω) e

/-- **The strong Markov identity for the mollified problem**:
`u'(x) = E_x[e^{-∫_0^τ V(B_s) ds} u'(B_τ)]`, for `τ = τ_W`, `u' = u_V` on `W'`, `W̄ ⊆ W'`. -/
theorem fkValue_eq_integral_exit (hd : 1 ≤ d) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) (hg : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hW' : IsOpen W')
    (hWb' : Bornology.IsBounded W') (hsub : closure W ⊆ W') (hx : x ∈ W) :
    fkValue V g W' x = ∫ ω, Real.exp (-timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal) *
      fkValue V g W' (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) ∂euclideanWienerLaw d := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hτ := isStoppingTime_pathExitTime hW x
  have hfin := ae_pathExitTime_ne_top hd hWb x
  set γ : BrownianPath d → ℝ := fun ω => Real.exp (-stoppedValue (fun t ω => timeIntegral (fun s => V (startAt x ω s)) t)
    (fun ω => pathExitTime W (startAt x ω)) ω) with hγ
  have hγm : Measurable[hτ.measurableSpace] γ := measurable_exp_timeIntegral_stopping hV hW x
  have hnnI : ∀ (ω : BrownianPath d) (t : ℝ≥0), 0 ≤ timeIntegral (fun s => V (startAt x ω s)) t := fun ω t =>
    timeIntegral_nonneg_of_nonneg hV0 _ t
  have hγae : ∀ᵐ ω ∂euclideanWienerLaw d, γ ω =
      Real.exp (-timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal) := by
    filter_upwards [hfin] with ω hω
    simp only [hγ]
    rw [stoppedValue_eq_toNNReal (τ := fun ω => pathExitTime W (startAt x ω)) hω]
  -- `γ` is bounded by one: outside of the null set, by the formula; choose the clipped version
  set γ' : BrownianPath d → ℝ := fun ω => min 1 (γ ω) with hγ'
  have hγ'm : Measurable[hτ.measurableSpace] γ' :=
    (@measurable_const _ _ _ hτ.measurableSpace (1 : ℝ)).min hγm
  have hγ'b : ∀ ω, |γ' ω| ≤ 1 := fun ω => by
    have h0 : 0 < γ ω := Real.exp_pos _
    rw [abs_of_nonneg (le_min zero_le_one h0.le)]
    exact min_le_left _ _
  have hγ'ae : ∀ᵐ ω ∂euclideanWienerLaw d, γ' ω =
      Real.exp (-timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal) := by
    filter_upwards [hγae] with ω hω
    simp only [hγ', hω]
    exact min_eq_right (Real.exp_le_one_iff.2 (neg_nonpos.2 (hnnI ω _)))
  have hΦm := measurable_fkFunctional hV hg hW'
  have hΦb := abs_fkFunctional_le (W := W') hV0 hM
  have hmain := integral_mul_shift_startAt hτ hfin x hγ'm hγ'b hΦm hΦb
  have hxW' : x ∈ W' := hsub (subset_closure hx)
  rw [fkValue]
  calc ∫ ω, fkFunctional V g W' (startAt x ω) ∂euclideanWienerLaw d
      = ∫ ω, γ' ω * fkFunctional V g W' (shiftPath (pathExitTime W (startAt x ω)).toNNReal (startAt x ω))
          ∂euclideanWienerLaw d := by
        refine integral_congr_ae ?_
        filter_upwards [hγ'ae, hfin, ae_pathExitTime_ne_top hd hWb' x, ae_forall_le_exit_mem_closure hW hx,
          ae_startAt_exit_mem_frontier hd hW' hWb' hxW'] with ω h1 h2 h3 h4 h5
        set f := startAt x ω with hf
        set r : ℝ≥0 := (pathExitTime W f).toNNReal with hr
        have hrc : (r : ℝ≥0∞) = pathExitTime W f := ENNReal.coe_toNNReal h2
        have hlt : (r : ℝ≥0∞) < pathExitTime W' f := by
          by_contra hcon
          have hle := not_lt.mp hcon
          have hmem : f (pathExitTime W' f).toNNReal ∈ closure W := by
            refine h4 _ ?_
            rw [ENNReal.coe_toNNReal h3, ← hrc]
            exact hle
          rw [hW'.frontier_eq] at h5
          exact h5.2 (hsub hmem)
        rw [h1, fkFunctional_shiftPath hV hlt h3, fkFunctional, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ = ∫ ω, γ' ω * ∫ ω', fkFunctional V g W' (startAt (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) ω')
          ∂euclideanWienerLaw d ∂euclideanWienerLaw d := hmain
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hγ'ae] with ω h1
        rw [h1, fkValue]

/-- **Comparison on nested sets, mollified**: `|u'(x) - u(x)| ≤ sup_{∂W} |u' - g|`, for `x ∈ W`. -/
theorem abs_fkValue_sub_fkValue_le (hd : 1 ≤ d) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) (hg : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hW' : IsOpen W')
    (hWb' : Bornology.IsBounded W') (hsub : closure W ⊆ W') (hx : x ∈ W) {b : ℝ}
    (hb : ∀ y ∈ frontier W, |fkValue V g W' y - g y| ≤ b) :
    |fkValue V g W' x - fkValue V g W x| ≤ b := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hub := abs_fkValue_le (W := W') hV0 hM
  have hτm : Measurable fun ω => timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal :=
    measurable_comp_toNNReal_aux (τ := fun ω => pathExitTime W (startAt x ω))
      (X := fun t ω => timeIntegral (fun s => V (startAt x ω s)) t)
      (fun ω => continuous_timeIntegral (continuous_comp_startAt hV x ω))
      (fun t => (measurable_timeIntegral_path hV t).comp (measurable_startAt x))
      (isStoppingTime_pathExitTime hW x).measurable'
  have hpos := measurable_exit_position hW x
  have hu'm := measurable_fkValue (W := W') hV hg hW'
  have hexp : ∀ ω, ‖Real.exp (-timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal)‖ ≤ 1 :=
    fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (timeIntegral_nonneg_of_nonneg hV0 _ _))
  have hi₁ : Integrable (fun ω => Real.exp (-timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal) *
      fkValue V g W' (startAt x ω (pathExitTime W (startAt x ω)).toNNReal)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := 1 * M)
      (((Real.measurable_exp.comp hτm.neg).mul (hu'm.comp hpos)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul (hexp ω) (by rw [Real.norm_eq_abs]; exact hub _) (norm_nonneg _) zero_le_one
  have hi₂ : Integrable (fun ω => fkFunctional V g W (startAt x ω)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := M) ((measurable_fkFunctional hV hg hW).comp
      (measurable_startAt x)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_fkFunctional_le hV0 hM _
  rw [fkValue_eq_integral_exit hd hV hV0 hg hM hW hWb hW' hWb' hsub hx, fkValue, ← integral_sub hi₁ hi₂,
    ← Real.norm_eq_abs]
  have hbound : ∀ᵐ ω ∂euclideanWienerLaw d,
      ‖Real.exp (-timeIntegral (fun s => V (startAt x ω s)) (pathExitTime W (startAt x ω)).toNNReal) *
        fkValue V g W' (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) -
        fkFunctional V g W (startAt x ω)‖ ≤ b := by
    filter_upwards [ae_startAt_exit_mem_frontier hd hW hWb hx] with ω hω
    have hb' := hb _ hω
    rw [fkFunctional, mul_comm (g _), ← mul_sub, norm_mul]
    have hb0 : 0 ≤ b := (abs_nonneg _).trans hb'
    calc _ ≤ 1 * b := mul_le_mul (hexp ω) (by rw [Real.norm_eq_abs]; exact hb') (norm_nonneg _) zero_le_one
      _ = b := one_mul b
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbound

end Markov

section Limit

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C c : ℝ} {g : Euc d → ℝ} {q : Euc d}

/-- **Comparison on nested balls** (the use of Corollary 9.11 in Lemma 9.14): `|u'(x) - u(x)| ≤ sup_{∂B} |u' - g|`, `x ∈ B`. -/
theorem abs_feynmanKacValue_sub_le_of_boundary (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) (hc : 0 ≤ c) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hBD : closedBall q R' ⊆ D) {b : ℝ}
    (hb : ∀ y ∈ sphere q R, |feynmanKacValue (measurePCAF μ D) c g (ball q R') y - g y| ≤ b) {x : Euc d}
    (hx : x ∈ ball q R) :
    |feynmanKacValue (measurePCAF μ D) c g (ball q R') x - feynmanKacValue (measurePCAF μ D) c g (ball q R) x| ≤ b := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hsub' : ball q R' ⊆ D := ball_subset_closedBall.trans hBD
  have hsub : ball q R ⊆ D := (ball_subset_ball hRR'.le).trans hsub'
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμ h hc hg.continuous.measurable hM isOpen_ball hsub
  obtain ⟨e', he'0, he'⟩ := exists_abs_fkValue_sub_le hd hD hDb hμ h hc hg.continuous.measurable hM isOpen_ball hsub'
  have hcl : closure (ball q R) ⊆ ball q R' := by
    rw [closure_ball q hR.ne']
    exact closedBall_subset_ball hRR'
  have hxD : x ∈ D := hsub hx
  have hkey : ∀ k, |feynmanKacValue (measurePCAF μ D) c g (ball q R') x -
      feynmanKacValue (measurePCAF μ D) c g (ball q R) x| ≤ e' k + (e' k + b) + e k := by
    intro k
    have h1 := he' k x hxD
    have h2 := he k x hxD
    have h3 := abs_fkValue_sub_fkValue_le hd1 (continuous_fkPotential (μ := μ) (c := c) hd1 k)
      (fkPotential_nonneg hd1 hc k) hg.continuous.measurable hM isOpen_ball isBounded_ball isOpen_ball isBounded_ball
      hcl hx (b := e' k + b) (fun y hy => by
        rw [frontier_ball q hR.ne'] at hy
        have hyD : y ∈ D := hBD (sphere_subset_closedBall.trans (closedBall_subset_closedBall hRR'.le) hy)
        have h4 := he' k y hyD
        have h5 := hb y hy
        rw [abs_le] at h4 h5 ⊢
        constructor <;> linarith [h4.1, h4.2, h5.1, h5.2])
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hlim : Tendsto (fun k => e' k + (e' k + b) + e k) atTop (𝓝 (0 + (0 + b) + 0)) :=
    (he'0.add (he'0.add tendsto_const_nhds)).add he0
  simpa using ge_of_tendsto' hlim hkey

/-- `sup_z ∫ ‖z - y‖^{-(d-1)} μ(dy) < ∞` (Paper (9.10)). -/
theorem exists_lintegral_rpow_le [IsFiniteMeasure μ] {A : ℝ} (hd : 2 ≤ d) (hA : 0 ≤ A) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Euc d, ∫⁻ y, ENNReal.ofReal (‖z - y‖ ^ (-((d : ℝ) - 1))) ∂μ ≤ ENNReal.ofReal K := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := (d : ℝ) - δ with hs
  have hs0 : 0 < s := by simp only [hs]; linarith
  have hexp1 : s - ((d : ℝ) - 1) = 1 - δ := by simp only [hs]; ring
  set K₁ : ℝ := 2 ^ (((d : ℝ) - 1) + s) * A / (1 - (1 / 2 : ℝ) ^ (1 - δ)) with hK₁
  have hq1 : (1 / 2 : ℝ) ^ (1 - δ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hK₁0 : 0 ≤ K₁ := div_nonneg (by positivity) (by linarith)
  refine ⟨K₁ + μ.real univ, by positivity, fun z => ?_⟩
  set k : Euc d → ℝ≥0∞ := fun y => ENNReal.ofReal (‖z - y‖ ^ (-((d : ℝ) - 1))) with hk
  have hkm : Measurable k := ((continuous_const.sub continuous_id).norm.measurable.pow_const _).ennreal_ofReal
  have hinner := h.lintegral_ball_rpow_le hA hs0 (α := (d : ℝ) - 1) (ε := 1) (by linarith) (by rw [hs]; linarith)
    one_pos z
  rw [hexp1, Real.one_rpow, mul_one] at hinner
  have houter : ∫⁻ y in (ball z 1)ᶜ, k y ∂μ ≤ ENNReal.ofReal (μ.real univ) := by
    calc ∫⁻ y in (ball z 1)ᶜ, k y ∂μ ≤ ∫⁻ _ in (ball z 1)ᶜ, 1 ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
          have hz1 : 1 ≤ ‖z - y‖ := by
            have := hy
            rwa [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at this
          have : ‖z - y‖ ^ (-((d : ℝ) - 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
          simpa [hk] using this
      _ = μ.restrict (ball z 1)ᶜ univ := by simp
      _ ≤ μ univ := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (μ.real univ) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  rw [← lintegral_add_compl k measurableSet_ball (μ := μ)]
  refine (add_le_add hinner houter).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add hK₁0 (by positivity)]

/-- `E_z[A_{T_{B_{R'}(q)}}] ≲ R' - ‖z - q‖` (Paper Lemma 9.4, Lemma 9.5): the boundary estimate of the potential. -/
theorem greenPotential_ball_le [IsFiniteMeasure μ] {A : ℝ} (hd : 2 ≤ d) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) {K R' : ℝ} (hR' : 0 < R')
    (hK : ∀ z : Euc d, ∫⁻ y, ENNReal.ofReal (‖z - y‖ ^ (-((d : ℝ) - 1))) ∂μ ≤ ENNReal.ofReal K) {z : Euc d}
    (hz : z ∈ ball q R') :
    greenPotential (ball q R') μ z ≤ ENNReal.ofReal (4 / unitSphereArea d * (R' - ‖z - q‖) * K) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ := unitSphereArea_pos hd1
  have hs0 : 0 < (d : ℝ) - δ := by linarith
  have hgap : 0 ≤ R' - ‖z - q‖ := by
    have := mem_ball.mp hz
    rw [dist_eq_norm] at this
    linarith
  have hne : ∀ᵐ y ∂μ.restrict (ball q R'), y ≠ z :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs0 z))
  have hrpow : Measurable fun y : Euc d => ENNReal.ofReal (‖z - y‖ ^ (-((d : ℝ) - 1))) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).ennreal_ofReal
  calc greenPotential (ball q R') μ z
      ≤ ∫⁻ y in ball q R', ENNReal.ofReal (4 / unitSphereArea d * (R' - ‖z - q‖)) *
          ENNReal.ofReal (‖z - y‖ ^ (-((d : ℝ) - 1))) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne, ae_restrict_mem measurableSet_ball] with y hy hyB
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hv : z - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        have hG : domainGreen (ball q R') z y = ballGreen d q R' z y := by
          simp only [domainGreen, exitPotential, integral_fundamentalSolution_exit_ball hd hR' hz hyB, ballGreen]
        rw [hG]
        have h1 := ballGreen_le hd hR' (ball_subset_closedBall hz) (ball_subset_closedBall hyB) (Ne.symm hy)
        rw [norm_fundamentalGradient_rpow hd1 hv] at h1
        calc _ ≤ _ := h1
          _ = _ := by ring
    _ ≤ ENNReal.ofReal (4 / unitSphereArea d * (R' - ‖z - q‖)) *
          ∫⁻ y, ENNReal.ofReal (‖z - y‖ ^ (-((d : ℝ) - 1))) ∂μ := by
        rw [lintegral_const_mul _ hrpow]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ ENNReal.ofReal (4 / unitSphereArea d * (R' - ‖z - q‖)) * ENNReal.ofReal K := mul_le_mul_right (hK z) _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- `E_z‖B_T - z‖² = R'² - ‖z - q‖²`, for the exit time `T` of `B_{R'}(q)` (Paper (9.38)). -/
theorem integral_norm_exit_sub_sq (hd : 1 ≤ d) {R' : ℝ} {z : Euc d} (hz : z ∈ ball q R') :
    ∫ ω, ‖startAt z ω (pathExitTime (ball q R') (startAt z ω)).toNNReal - z‖ ^ 2 ∂euclideanWienerLaw d =
      R' ^ 2 - ‖z - q‖ ^ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ : ContDiff ℝ 2 fun y : Euc d => ‖y - z‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hmain := dynkin_formula_exit_top hd (isOpen_ball (x := q) (ε := R')) isBounded_ball isOpen_univ
    (subset_univ _) hφ.contDiffOn hz
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hmain
  rw [hmain]
  have hval : ∀ ω : BrownianPath d, timeIntegral (fun u => Δ (fun y : Euc d => ‖y - z‖ ^ 2) (startAt z ω u))
      (pathExitTime (ball q R') (startAt z ω)).toNNReal =
      2 * d * (pathExitTime (ball q R') (startAt z ω)).toReal := by
    intro ω
    simp only [laplacian_norm_sub_sq]
    rw [timeIntegral_const]
    rfl
  simp only [hval]
  rw [integral_const_mul, integral_toReal_pathExitTime_ball hd hz]
  field_simp

/-- **Paper Lemma 9.14, Remark 9.14.A** ((9.35–36) on a general ball; input (C2) of W4): for `B = B_R(q)`, `B^η = B_{R+η}(q)`,
`0 < η ≤ ρ₀ ≤ 1`, `closedBall q (R+ρ₀) ⊆ D`, and `u`, `u_η` the solutions on `B`, `B^η`:
`sup_{z ∉ B} |u_η(z) - g(z)| ≤ K √η` and `sup_z |u_η(z) - u(z)| ≤ K √η`. -/
theorem exists_abs_feynmanKacValue_sub_le_sqrt (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) (hc : 0 ≤ c) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {R : ℝ}
    (hR : 0 < R) {ρ₀ : ℝ} (hρ₀1 : ρ₀ ≤ 1) (hBD : closedBall q (R + ρ₀) ⊆ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ ρ₀ →
      (∀ z, z ∉ ball q R → |feynmanKacValue (measurePCAF μ D) c g (ball q (R + η)) z - g z| ≤ K * Real.sqrt η) ∧
      ∀ z, |feynmanKacValue (measurePCAF μ D) c g (ball q (R + η)) z -
        feynmanKacValue (measurePCAF μ D) c g (ball q R) z| ≤ K * Real.sqrt η := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hσ := unitSphereArea_pos hd1
  obtain ⟨hfin, R₀, A, hA, hR₀, hρ, hglobal⟩ := h.setup hd1 hDb hμ
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨L, hL⟩ := (hg.continuous_fderiv two_ne_zero).bounded_above_of_compact_support (hgc.fderiv (𝕜 := ℝ))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hLip : ∀ a b, |g a - g b| ≤ L * ‖a - b‖ := fun a b => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := g) (C := L)
      (fun y _ => hg.differentiable two_ne_zero y) (fun y _ => hL y) (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_lintegral_rpow_le hd hA.le h.2.1 hglobal
  set K : ℝ := L * Real.sqrt (2 * R + 1) + M * c * (4 / unitSphereArea d * K₂) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun η hη hηρ => ?_⟩
  have hη1 : η ≤ 1 := hηρ.trans hρ₀1
  have hsqrt0 : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hηsqrt : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
    have h2 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.2 hη1
    nlinarith
  set R' : ℝ := R + η with hR'
  have hR'0 : 0 < R' := by simp only [hR']; linarith
  have hBD' : closedBall q R' ⊆ D :=
    (closedBall_subset_closedBall (by simp only [hR']; linarith)).trans hBD
  have hball' : ball q R' ⊆ D := ball_subset_closedBall.trans hBD'
  have hfirst : ∀ z, z ∉ ball q R → |feynmanKacValue (measurePCAF μ D) c g (ball q R') z - g z| ≤ K * Real.sqrt η := by
    intro z hz
    by_cases hzB : z ∈ ball q R'
    · have hzD : z ∈ D := hball' hzB
      have hzq : R ≤ ‖z - q‖ := by
        rw [mem_ball, not_lt, dist_eq_norm] at hz
        exact hz
      have hzq' : ‖z - q‖ < R' := by
        rw [mem_ball, dist_eq_norm] at hzB
        exact hzB
      have hτ := isStoppingTime_pathExitTime (isOpen_ball (x := q) (ε := R')) z
      set T : BrownianPath d → ℝ≥0 := fun ω => (pathExitTime (ball q R') (startAt z ω)).toNNReal with hT
      have hTm : Measurable T := hτ.measurable'.ennreal_toNNReal
      set Y : BrownianPath d → Euc d := fun ω => startAt z ω (T ω) with hY
      have hYm : Measurable Y := measurable_exit_position isOpen_ball z
      set X : BrownianPath d → ℝ := fun ω => ‖Y ω - z‖ with hX
      have hXm : Measurable X := (hYm.sub_const z).norm
      have hae₁ : ∀ᵐ ω ∂euclideanWienerLaw d, Y ω ∈ closedBall q R' := ae_exit_mem_closedBall hd1 hR'0 (ball_subset_closedBall hzB)
      -- the second moment
      have hsec : ∫ ω, X ω ^ 2 ∂euclideanWienerLaw d = R' ^ 2 - ‖z - q‖ ^ 2 := integral_norm_exit_sub_sq hd1 hzB
      set s : ℝ := Real.sqrt (η * (2 * R + 1)) with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 = η * (2 * R + 1) := Real.sq_sqrt (by positivity)
      have hsval : s = Real.sqrt η * Real.sqrt (2 * R + 1) := Real.sqrt_mul hη.le _
      have hsecle : ∫ ω, X ω ^ 2 ∂euclideanWienerLaw d ≤ s ^ 2 := by
        rw [hsec, hs2]
        simp only [hR']
        nlinarith [pow_le_pow_left₀ hR.le hzq 2]
      have hXsqi : Integrable (fun ω => X ω ^ 2) (euclideanWienerLaw d) := by
        refine Integrable.of_bound (C := (2 * R') ^ 2) (hXm.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [hae₁] with ω hω
        rw [mem_closedBall, dist_eq_norm] at hω
        have h1 := norm_sub_le_norm_sub_add_norm_sub (Y ω) q z
        rw [norm_sub_rev q z] at h1
        have h2 : X ω ≤ 2 * R' := by
          simp only [hX]
          linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hX1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂euclideanWienerLaw d ≤ ENNReal.ofReal s := by
        have hint : Integrable (fun ω => X ω ^ 2 / (2 * s) + s / 2) (euclideanWienerLaw d) :=
          (hXsqi.div_const _).add (integrable_const _)
        calc _ ≤ ∫⁻ ω, ENNReal.ofReal (X ω ^ 2 / (2 * s) + s / 2) ∂euclideanWienerLaw d := by
              refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
              have : X ω ^ 2 / (2 * s) + s / 2 - X ω = (X ω - s) ^ 2 / (2 * s) := by
                field_simp
                ring
              have h3 : 0 ≤ (X ω - s) ^ 2 / (2 * s) := by positivity
              linarith
          _ = ENNReal.ofReal (∫ ω, (X ω ^ 2 / (2 * s) + s / 2) ∂euclideanWienerLaw d) :=
              (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by positivity)).symm
          _ ≤ ENNReal.ofReal s := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_add (hXsqi.div_const _) (integrable_const _), integral_div]
              simp only [integral_const, probReal_univ, one_smul]
              have : (∫ ω, X ω ^ 2 ∂euclideanWienerLaw d) / (2 * s) ≤ s ^ 2 / (2 * s) := by gcongr
              have e : s ^ 2 / (2 * s) = s / 2 := by
                field_simp
              linarith
      -- the PCAF
      have hAexit : ∫⁻ ω, (measurePCAF μ D (startAt z ω) (T ω) : ℝ≥0∞) ∂euclideanWienerLaw d ≤
          ENNReal.ofReal (4 / unitSphereArea d * η * K₂) := by
        refine (lintegral_measurePCAF_exit_le hd hρ hA.le h.1 h.2.1 hglobal hD hR₀ isOpen_ball hball' hzB).trans ?_
        refine (greenPotential_ball_le hd h.2.1 hglobal hR'0 hK₂ hzB).trans (ENNReal.ofReal_le_ofReal ?_)
        have hgap : R' - ‖z - q‖ ≤ η := by
          simp only [hR']
          linarith
        have : 0 ≤ 4 / unitSphereArea d := by positivity
        gcongr
      have hpw := measurePCAF_pathwise hd hρ hA.le h.1 h.2.1 hglobal hD hR₀ z hzD
      have hAm : AEMeasurable (fun ω => measurePCAF μ D (startAt z ω) (T ω)) (euclideanWienerLaw d) :=
        aemeasurable_comp_time (measurable_measurePCAF hd1 hD)
          (by filter_upwards [hpw] with ω hω using hω.2.2.1) hTm
      set F : BrownianPath d → ℝ := fun ω => g (Y ω) *
        Real.exp (-(c * (measurePCAF μ D (startAt z ω) (T ω) : ℝ))) with hF
      have hFi : Integrable F (euclideanWienerLaw d) := by
        refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun ω => ?_)
        · exact ((hg.continuous.measurable.comp hYm).aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
            ((hAm.coe_nnreal_real.const_mul c).neg))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, hF]
          simp only
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have h0 : 0 ≤ c * (measurePCAF μ D (startAt z ω) (T ω) : ℝ) := mul_nonneg hc (NNReal.coe_nonneg _)
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hM _)
      have hval : feynmanKacValue (measurePCAF μ D) c g (ball q R') z - g z =
          ∫ ω, (F ω - g z) ∂euclideanWienerLaw d := by
        rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul]
        rfl
      rw [hval, ← Real.norm_eq_abs]
      refine (norm_integral_le_lintegral_norm _).trans ?_
      have hbound : ∀ ω, ENNReal.ofReal ‖F ω - g z‖ ≤
          ENNReal.ofReal L * ENNReal.ofReal (X ω) +
            ENNReal.ofReal (M * c) * (measurePCAF μ D (startAt z ω) (T ω) : ℝ≥0∞) := by
        intro ω
        set a : ℝ := (measurePCAF μ D (startAt z ω) (T ω) : ℝ) with ha
        have ha0 : 0 ≤ a := NNReal.coe_nonneg _
        have hexp0 : Real.exp (-(c * a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hc ha0])
        have hexpP := Real.exp_pos (-(c * a))
        have h1 : 1 - Real.exp (-(c * a)) ≤ c * a := by
          have := Real.add_one_le_exp (-(c * a))
          linarith
        have hdiff : ‖F ω - g z‖ ≤ L * X ω + M * c * a := by
          have e1 : F ω - g z = (g (Y ω) - g z) * Real.exp (-(c * a)) + g z * (Real.exp (-(c * a)) - 1) := by
            simp only [hF, ha]
            ring
          rw [e1, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hexpP]
            exact (mul_le_of_le_one_right (abs_nonneg _) hexp0).trans (hLip _ _)
          · rw [abs_mul, abs_sub_comm (Real.exp _) 1, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-(c * a)))]
            calc _ ≤ M * (c * a) := mul_le_mul (hM z) h1 (by linarith) hM0
              _ = _ := by ring
        calc _ ≤ ENNReal.ofReal (L * X ω + M * c * a) := ENNReal.ofReal_le_ofReal hdiff
          _ = _ := by
              rw [ENNReal.ofReal_add (mul_nonneg hL0 (norm_nonneg _)) (by positivity),
                ENNReal.ofReal_mul hL0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      have htotal : ∫⁻ ω, ENNReal.ofReal ‖F ω - g z‖ ∂euclideanWienerLaw d ≤
          ENNReal.ofReal (L * s + M * c * (4 / unitSphereArea d * η * K₂)) := by
        calc _ ≤ ∫⁻ ω, (ENNReal.ofReal L * ENNReal.ofReal (X ω) +
              ENNReal.ofReal (M * c) * (measurePCAF μ D (startAt z ω) (T ω) : ℝ≥0∞)) ∂euclideanWienerLaw d :=
              lintegral_mono hbound
          _ = ENNReal.ofReal L * (∫⁻ ω, ENNReal.ofReal (X ω) ∂euclideanWienerLaw d) +
              ENNReal.ofReal (M * c) * ∫⁻ ω, (measurePCAF μ D (startAt z ω) (T ω) : ℝ≥0∞) ∂euclideanWienerLaw d := by
              rw [lintegral_add_left (hXm.ennreal_ofReal.const_mul _), lintegral_const_mul _ hXm.ennreal_ofReal,
                lintegral_const_mul'' _ hAm.coe_nnreal_ennreal]
          _ ≤ ENNReal.ofReal L * ENNReal.ofReal s + ENNReal.ofReal (M * c) *
              ENNReal.ofReal (4 / unitSphereArea d * η * K₂) := add_le_add (mul_le_mul_right hX1 _)
                (mul_le_mul_right hAexit _)
          _ = _ := by
              rw [← ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) htotal).trans ?_
      rw [hsval, hK, add_mul]
      refine add_le_add (le_of_eq (by ring)) ?_
      have hC0 : 0 ≤ M * c * (4 / unitSphereArea d * K₂) := by positivity
      calc M * c * (4 / unitSphereArea d * η * K₂) = M * c * (4 / unitSphereArea d * K₂) * η := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hηsqrt hC0
    · rw [feynmanKacValue_eq_of_notMem hzB, sub_self, abs_zero]
      positivity
  refine ⟨hfirst, fun z => ?_⟩
  by_cases hz : z ∈ ball q R
  · refine abs_feynmanKacValue_sub_le_of_boundary hd hD hDb hμ h hc hg hgc hR
      (by simp only [hR']; linarith) hBD' (fun y hy => hfirst y ?_) hz
    rw [mem_sphere] at hy
    rw [mem_ball, hy]
    exact lt_irrefl _
  · rw [feynmanKacValue_eq_of_notMem hz]
    exact hfirst z hz

/-- A closed ball in the open set `D` has a margin: `closedBall q (R + ρ₀) ⊆ D` for some `0 < ρ₀ ≤ 1`. -/
theorem exists_closedBall_add_subset (hD : IsOpen D) {R : ℝ} (hBD : closedBall q R ⊆ D) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ closedBall q (R + ρ₀) ⊆ D := by
  obtain ⟨κ, hκ, hsub⟩ := (isCompact_closedBall q R).exists_thickening_subset_open hD hBD
  by_cases hR : 0 ≤ R
  · refine ⟨min 1 (κ / 2), lt_min one_pos (half_pos hκ), min_le_left _ _, ?_⟩
    intro y hy
    refine hsub (mem_thickening_iff.2 ?_)
    rw [mem_closedBall, dist_eq_norm] at hy
    by_cases hyR : ‖y - q‖ ≤ R
    · exact ⟨y, by rwa [mem_closedBall, dist_eq_norm], by rw [dist_self]; exact hκ⟩
    · -- project `y` on the closed ball
      have hpos : 0 < ‖y - q‖ := lt_of_le_of_lt hR (not_le.mp hyR)
      refine ⟨q + (R / ‖y - q‖) • (y - q), ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        field_simp
        exact le_rfl
      · have hval : y - (q + (R / ‖y - q‖) • (y - q)) = (1 - R / ‖y - q‖) • (y - q) := by
          rw [sub_smul, one_smul]
          abel
        have hfrac : R / ‖y - q‖ ≤ 1 := (div_le_one hpos).2 (not_le.mp hyR).le
        rw [dist_eq_norm, hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have : (1 - R / ‖y - q‖) * ‖y - q‖ = ‖y - q‖ - R := by
          field_simp
        rw [this]
        have hmin : min 1 (κ / 2) ≤ κ / 2 := min_le_right _ _
        linarith [half_lt_self hκ]
  · -- a negative radius: the larger ball may be taken empty
    refine ⟨min 1 (-R / 2), lt_min one_pos (by linarith [not_le.mp hR]), min_le_left _ _, ?_⟩
    rw [closedBall_eq_empty.2 (by
      have hmin : min 1 (-R / 2) ≤ -R / 2 := min_le_right _ _
      linarith [not_le.mp hR])]
    exact empty_subset _

/-- **Lemma 9.14 for any PCAF, in the `ε`-`η₀` form** (input (C2) of W4): for a PCAF `A` of `μ` on `D` and a closed ball in `D`,
enlarging the ball by `η` changes `u` by at most `ε`, uniformly on `D`, and off the ball `u_η` is `ε`-close to `g`. -/
theorem exists_abs_feynmanKacValue_sub_le_of_isRevuzPCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hc : 0 ≤ c)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {R : ℝ} (hR : 0 < R) (hBD : closedBall q R ⊆ D) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (∀ x ∈ D, |feynmanKacValue A c g (ball q (R + η)) x - feynmanKacValue A c g (ball q R) x| ≤ ε) ∧
      ∀ x ∈ D, x ∉ ball q R → |feynmanKacValue A c g (ball q (R + η)) x - g x| ≤ ε := by
  obtain ⟨ρ₀, hρ₀, hρ₀1, hsub⟩ := exists_closedBall_add_subset hD hBD
  obtain ⟨K, hK0, hK⟩ := exists_abs_feynmanKacValue_sub_le_sqrt hd hD hDb hμ h hc hg hgc hR hρ₀1 hsub
  -- `K √η ≤ ε` for `η ≤ (ε/(K+1))²`
  set η₁ : ℝ := (ε / (K + 1)) ^ 2 with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  refine ⟨min ρ₀ η₁, lt_min hρ₀ hη₁0, fun η hη hηle => ?_⟩
  have hsq : K * Real.sqrt η ≤ ε := by
    have h1 : Real.sqrt η ≤ ε / (K + 1) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      exact hηle.trans (min_le_right _ _)
    calc K * Real.sqrt η ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ (K + 1) * (ε / (K + 1)) := by
          have : 0 ≤ ε / (K + 1) := by positivity
          nlinarith
      _ = ε := by field_simp
  obtain ⟨h1, h2⟩ := hK η hη (hηle.trans (min_le_left _ _))
  constructor
  · intro x hx
    rw [feynmanKacValue_eq_of_isRevuzPCAF hd hD hDb hμ h hA hx, feynmanKacValue_eq_of_isRevuzPCAF hd hD hDb hμ h hA hx]
    exact (h2 x).trans hsq
  · intro x hx hxB
    rw [feynmanKacValue_eq_of_isRevuzPCAF hd hD hDb hμ h hA hx]
    exact (h1 x hxB).trans hsq

end Limit

end ParameterizedWalk
