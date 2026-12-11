import ParameterizedWalk.Analysis.LaplacianProduct
import ParameterizedWalk.Coupling.BrownianStepCount

/-!
# The exit law of a ball does not charge the cuts

The proof of Paper Lemma 7.B uses that the exit position of `B` from a ball `B_ρ(γ)`, from an interior point, does not charge the cuts `H`. The blueprint cites the Poisson kernel, which is not
available. We prove it directly: the set `Q = ∂B_ρ(γ) ∩ {⟪e, y⟫ = c}` has codimension `2` and is polar, by an explicit barrier.

With `a = ⟪e, y⟫ - c`, `κ = c - ⟪e, γ⟫`, `b² = ρ² - κ²`, `u = (‖y - γ‖² - ρ² - 2 κ a) / (2 b)` and `F = a² + u²`, one has `{F = 0} = Q`, `|∇F|² = 4 F (1 + 2 u / b)`, `ΔF = 4 + (4 + 2 d) u / b`, so
`V = -½ log F - K √F - M ‖y - γ‖²` is superharmonic off `Q`, for `K = (d - 2) / b` and `M = K / (2 b)`. Dynkin's formula gives that `B` does not reach `Q` at the exit time.

* `laplacian_comp_real`: the chain rule for the Laplacian;
* `exit_null_of_barrier`: a superharmonic barrier blowing up on `{F = 0}` shows that `F(B_T) ≠ 0` a.s.;
* `ballExitAvoidsCuts`: `BallExitAvoidsCuts` holds, for `2 ≤ d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Laplacian RealInnerProductSpace
open InnerProductSpace

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

variable {d : ℕ}

/-- **The chain rule for the Laplacian**: `Δ(G ∘ F) = G''(F) |∇F|² + G'(F) ΔF`. -/
theorem laplacian_comp_real {W : Set (Euc d)} (hW : IsOpen W) {F : Euc d → ℝ} (hF : ContDiffOn ℝ 2 F W) {I : Set ℝ} (hI : IsOpen I)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 2 G I) (hFI : MapsTo F W I) {x : Euc d} (hx : x ∈ W) :
    Δ (fun y => G (F y)) x = deriv (deriv G) (F x) * ‖gradient F x‖ ^ 2 + deriv G (F x) * Δ F x := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : ContDiffOn ℝ 2 (fun y => G (F y)) W := hG.comp hF hFI
  have hF1 : ContDiffOn ℝ 1 F W := hF.of_le (by norm_num)
  have hdF : ∀ y ∈ W, DifferentiableAt ℝ F y := fun y hy =>
    (hF1.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hy)
  have hG1 : ContDiffOn ℝ 1 G I := hG.of_le (by norm_num)
  have hdG : ∀ t ∈ I, DifferentiableAt ℝ G t := fun t ht =>
    (hG1.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds ht)
  have hG' : ContDiffOn ℝ 1 (deriv G) I := by
    have h2 : ContDiffOn ℝ (1 + 1) G I := by rwa [one_add_one_eq_two]
    exact ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hI).mp h2).2.2
  have hddG : DifferentiableAt ℝ (deriv G) (F x) :=
    (hG'.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds (hFI hx))
  have key : ∀ i : Fin d, fderiv ℝ (fun y => fderiv ℝ (fun z => G (F z)) y (e i)) x (e i) =
      deriv (deriv G) (F x) * (fderiv ℝ F x (e i)) ^ 2 + deriv G (F x) * fderiv ℝ (fun y => fderiv ℝ F y (e i)) x (e i) := by
    intro i
    have hev : (fun y => fderiv ℝ (fun z => G (F z)) y (e i)) =ᶠ[𝓝 x] fun y => deriv G (F y) * fderiv ℝ F y (e i) := by
      filter_upwards [hW.mem_nhds hx] with y hy
      have hd : HasFDerivAt (fun z => G (F z)) (deriv G (F y) • fderiv ℝ F y) y :=
        (hdG _ (hFI hy)).hasDerivAt.comp_hasFDerivAt y (hdF y hy).hasFDerivAt
      rw [hd.fderiv]
      simp
    rw [hev.fderiv_eq]
    have hb : DifferentiableAt ℝ (fun y => fderiv ℝ F y (e i)) x :=
      ((contDiffOn_directional_fderiv hW hF (e i)).differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
    have ha : HasFDerivAt (fun y => deriv G (F y)) (deriv (deriv G) (F x) • fderiv ℝ F x) x :=
      hddG.hasDerivAt.comp_hasFDerivAt x (hdF x hx).hasFDerivAt
    have h1 : HasFDerivAt (fun y => deriv G (F y) * fderiv ℝ F y (e i))
        (deriv G (F x) • fderiv ℝ (fun y => fderiv ℝ F y (e i)) x + fderiv ℝ F x (e i) • (deriv (deriv G) (F x) • fderiv ℝ F x)) x :=
      ha.mul hb.hasFDerivAt
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_sum_coordinate_second hW hcomp hx, laplacian_eq_sum_coordinate_second hW hF hx,
    Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  have hsq : ‖gradient F x‖ ^ 2 = ⟪gradient F x, gradient F x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
  rw [hsq, inner_gradient_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The barrier argument -/

/-- **The barrier argument.** Let `F` be continuous on `ℝ^d`, and let `V` be measurable, `C²` and superharmonic on `{F > 0}`, with `L (F y) ≤ V y` on the closed ball, `-C ≤ L t` for
`0 < t ≤ F_max`, where `F ≤ F_max` on the closed ball, and `L t → ∞` as `t → 0+`. Then almost surely `F(B_T) ≠ 0`, for `T` the exit time from the ball, from an interior point `x` with
`F x > 0`. -/
theorem exit_null_of_barrier (hd : 1 ≤ d) {γ x : Euc d} {ρ : ℝ} (hx : x ∈ ball γ ρ) {F V : Euc d → ℝ} (hFc : Continuous F)
    (hFx : 0 < F x) (hVm : Measurable V) (hVc : ContDiffOn ℝ 2 V {y | 0 < F y}) (hVs : ∀ y, 0 < F y → Δ V y ≤ 0) {L : ℝ → ℝ} {C Fmax : ℝ}
    (hL : ∀ y ∈ closedBall γ ρ, 0 < F y → L (F y) ≤ V y) (hLC : ∀ t, 0 < t → t ≤ Fmax → -C ≤ L t)
    (hFmax : ∀ y ∈ closedBall γ ρ, F y ≤ Fmax) (hLtop : Tendsto L (𝓝[>] 0) atTop) :
    euclideanWienerLaw d {ω | F (startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal) = 0} = 0 := by
  set E : Set (BrownianPath d) := {ω | F (startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal) = 0} with hE
  -- the bound for each `ε`
  have hbound : ∀ ε : ℝ, 0 < ε → ε < F x → (euclideanWienerLaw d).real E * (L ε + C) ≤ V x + C := by
    intro ε hε hεx
    set U : Set (Euc d) := ball γ ρ ∩ {y | ε < F y} with hU
    have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const hFc)
    have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
    have hxU : x ∈ U := ⟨hx, hεx⟩
    set W : Set (Euc d) := {y | ε / 2 < F y} with hW
    have hWo : IsOpen W := isOpen_lt continuous_const hFc
    have hclU : closure U ⊆ closedBall γ ρ ∩ {y | ε ≤ F y} := by
      refine closure_minimal ?_ (isClosed_closedBall.inter (isClosed_le continuous_const hFc))
      exact fun y hy => ⟨ball_subset_closedBall hy.1, (show ε ≤ F y from le_of_lt hy.2)⟩
    have hUW : closure U ⊆ W := fun y hy => by
      have := (hclU hy).2
      change ε / 2 < F y
      change ε ≤ F y at this
      linarith
    have hWpos : W ⊆ {y | 0 < F y} := fun y hy => by
      change ε / 2 < F y at hy
      change 0 < F y
      linarith
    have hdyn := dynkin_formula_exit_top (U := U) (W := W) (φ := V) hd hUo hUb hWo hUW (hVc.mono hWpos) hxU
    -- the time integral is nonpositive
    have hti : ∫ ω, timeIntegral (fun u => Δ V (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal ∂euclideanWienerLaw d ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_forall_le_exit_mem_closure (x := x) hUo hxU] with ω hω
      suffices hneg : 0 ≤ ∫ s in (0 : ℝ)..((pathExitTime U (startAt x ω)).toNNReal : ℝ),
          -(Δ V (startAt x ω (Real.toNNReal s))) by
        rw [intervalIntegral.integral_neg] at hneg
        exact neg_nonneg.mp hneg
      refine intervalIntegral.integral_nonneg NNReal.zero_le_coe fun s hs => ?_
      refine neg_nonneg.mpr (hVs _ (hWpos (hUW (hω _ ?_))))
      have hs0 : 0 ≤ s := hs.1
      have hle : Real.toNNReal s ≤ (pathExitTime U (startAt x ω)).toNNReal := Real.toNNReal_le_iff_le_coe.mpr hs.2
      exact (ENNReal.coe_le_coe.mpr hle).trans ENNReal.coe_toNNReal_le_self
    -- the position at the exit time from `U`
    have hτ := isStoppingTime_pathExitTime hUo x
    have hBm : Measurable fun ω : BrownianPath d => startAt x ω (pathExitTime U (startAt x ω)).toNNReal :=
      (measurable_startAt_stopping hτ x).mono hτ.measurableSpace_le le_rfl
    have hBT : Measurable fun ω : BrownianPath d => startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal := by
      have hτ' := isStoppingTime_pathExitTime (U := ball γ ρ) isOpen_ball x
      exact (measurable_startAt_stopping hτ' x).mono hτ'.measurableSpace_le le_rfl
    have hEm : MeasurableSet E := (hFc.measurable.comp hBT) (measurableSet_singleton 0)
    have hfront := ae_startAt_exit_mem_frontier hd hUo hUb hxU
    -- the lower bound of `V` at the exit position
    have hlow : ∀ᵐ ω ∂euclideanWienerLaw d, -C ≤ V (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∧
        (ω ∈ E → L ε ≤ V (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) := by
      filter_upwards [hfront, ae_pathExitTime_ne_top hd (U := ball γ ρ) isBounded_ball x] with ω hω hTfin
      set τ := pathExitTime U (startAt x ω) with hτdef
      have hcl : startAt x ω τ.toNNReal ∈ closedBall γ ρ ∩ {y | ε ≤ F y} := hclU (frontier_subset_closure hω)
      have hFpos : 0 < F (startAt x ω τ.toNNReal) := lt_of_lt_of_le hε hcl.2
      refine ⟨(hLC _ hFpos (hFmax _ hcl.1)).trans (hL _ hcl.1 hFpos), fun hωE => ?_⟩
      -- on `E`, the exit from `U` occurs strictly before the exit from the ball, on `{F = ε}`
      have hmemball : startAt x ω τ.toNNReal ∈ ball γ ρ := by
        by_contra hnot
        have hle : pathExitTime (ball γ ρ) (startAt x ω) ≤ τ.toNNReal := continuousExitTime_le_of_not_mem (by simpa using hnot)
        have hsub : τ ≤ pathExitTime (ball γ ρ) (startAt x ω) := pathExitTime_le_of_subset inter_subset_left _
        have hτfin : τ ≠ ⊤ := ne_top_of_le_ne_top hTfin hsub
        have heq : pathExitTime (ball γ ρ) (startAt x ω) = τ :=
          le_antisymm (hle.trans ENNReal.coe_toNNReal_le_self) hsub
        have hzero : F (startAt x ω τ.toNNReal) = 0 := by
          rw [← heq]
          exact hωE
        rw [hzero] at hFpos
        exact lt_irrefl _ hFpos
      have hnotU : startAt x ω τ.toNNReal ∉ U := by
        rw [hUo.frontier_eq] at hω
        exact hω.2
      have heq : F (startAt x ω τ.toNNReal) = ε := by
        have hnle : ¬ ε < F (startAt x ω τ.toNNReal) := fun hlt => hnotU ⟨hmemball, hlt⟩
        exact le_antisymm (not_lt.mp hnle) hcl.2
      have := hL _ hcl.1 hFpos
      rwa [heq] at this
    -- integrability
    have hcpt : IsCompact (closure U) := hUb.isCompact_closure
    have hVcont : ContinuousOn V (closure U) := (hVc.continuousOn).mono (hUW.trans hWpos)
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hVcont
    have hint : Integrable (fun ω : BrownianPath d => V (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) (euclideanWienerLaw d) := by
      refine (integrable_const M).mono' (hVm.comp hBm).aestronglyMeasurable ?_
      filter_upwards [hfront] with ω hω
      exact hM _ (frontier_subset_closure hω)
    let g : BrownianPath d → ℝ := fun ω => -C + E.indicator (fun _ => L ε + C) ω
    have hgint : Integrable g (euclideanWienerLaw d) :=
      (integrable_const _).add ((integrable_const _).indicator hEm)
    have hgle : g ≤ᵐ[euclideanWienerLaw d] fun ω => V (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) := by
      filter_upwards [hlow] with ω hω
      by_cases hωE : ω ∈ E
      · simp only [g, indicator_of_mem hωE]
        have := hω.2 hωE
        linarith
      · simp only [g, indicator_of_notMem hωE]
        linarith [hω.1]
    have hgval : ∫ ω, g ω ∂euclideanWienerLaw d = -C + (euclideanWienerLaw d).real E * (L ε + C) := by
      simp only [g]
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hEm), integral_const, integral_indicator hEm,
        setIntegral_const]
      simp
    have hfinal := integral_mono_ae hgint hint hgle
    rw [hgval, hdyn] at hfinal
    linarith
  -- letting `ε → 0`
  have hpr : (euclideanWienerLaw d).real E = 0 := by
    by_contra hne
    have hp : 0 < (euclideanWienerLaw d).real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hev₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (V x + C) / (euclideanWienerLaw d).real E - C + 1 ≤ L ε := hLtop.eventually_ge_atTop _
    have hev₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < F x := by
      exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hFx))
    have hev₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    obtain ⟨ε, h₁, h₂, h₃⟩ := (hev₁.and (hev₂.and hev₃)).exists
    have hb := hbound ε h₃ h₂
    have hkey : V x + C < (euclideanWienerLaw d).real E * (L ε + C) := by
      have : (V x + C) / (euclideanWienerLaw d).real E < L ε + C := by linarith
      rwa [div_lt_iff₀' hp] at this
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hpr

/-! ### The function `F` -/

section SectionBarrier

variable (e γ : Euc d) (c ρ b : ℝ)

/-- `a = ⟪e, y⟫ - c`. -/
noncomputable def secA (y : Euc d) : ℝ := ⟪e, y⟫_ℝ - c

/-- `u = (‖y - γ‖² - ρ² - 2 κ a) / (2 b)`, with `κ = c - ⟪e, γ⟫`. -/
noncomputable def secU (y : Euc d) : ℝ := (‖y - γ‖ ^ 2 - ρ ^ 2 - 2 * (c - ⟪e, γ⟫_ℝ) * secA e c y) / (2 * b)

/-- `F = a² + u²`. -/
noncomputable def secF (y : Euc d) : ℝ := secA e c y * secA e c y + secU e γ c ρ b y * secU e γ c ρ b y

lemma contDiff_secA : ContDiff ℝ 2 (secA (d := d) e c) := (contDiff_const.inner ℝ contDiff_id).sub contDiff_const

lemma contDiff_secU : ContDiff ℝ 2 (secU e γ c ρ b) := by
  unfold secU
  refine ContDiff.div_const ?_ _
  exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).sub (contDiff_const.mul (contDiff_secA e c))

lemma contDiff_secF : ContDiff ℝ 2 (secF e γ c ρ b) := by
  unfold secF
  exact ((contDiff_secA e c).mul (contDiff_secA e c)).add ((contDiff_secU e γ c ρ b).mul (contDiff_secU e γ c ρ b))

lemma hasFDerivAt_secA (y : Euc d) : HasFDerivAt (secA e c) (innerSL ℝ e) y :=
  ((innerSL ℝ e).hasFDerivAt).sub_const c

lemma hasFDerivAt_norm_sub_sq (y : Euc d) : HasFDerivAt (fun z : Euc d => ‖z - γ‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (y - γ))) y := by
  have h := ((hasStrictFDerivAt_norm_sq (y - γ)).hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const γ)
  refine h.congr_fderiv ?_
  ext v
  simp

/-- The gradient of `u`, `w = (y - γ - κ e) / b`. -/
noncomputable def secW (y : Euc d) : Euc d := (1 / b) • ((y - γ) - (c - ⟪e, γ⟫_ℝ) • e)

lemma hasFDerivAt_secU (hb : b ≠ 0) (y : Euc d) : HasFDerivAt (secU e γ c ρ b) (innerSL ℝ (secW e γ c b y)) y := by
  have h₁ := hasFDerivAt_norm_sub_sq γ y
  have h₂ := hasFDerivAt_secA e c y
  have h := ((h₁.sub_const (ρ ^ 2)).sub (h₂.const_mul (2 * (c - ⟪e, γ⟫_ℝ)))).const_mul (1 / (2 * b))
  have hfun : secU e γ c ρ b = fun z => (1 / (2 * b)) * ((fun z => ‖z - γ‖ ^ 2 - ρ ^ 2) - fun z => 2 * (c - ⟪e, γ⟫_ℝ) * secA e c z) z := by
    funext z
    simp only [secU, Pi.sub_apply]
    ring
  rw [hfun]
  refine h.congr_fderiv ?_
  ext v
  simp only [secW, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left, smul_eq_mul,
    RCLike.conj_to_real]
  field_simp

lemma laplacian_secA (x : Euc d) : Δ (secA (d := d) e c) x = 0 := by
  have hc := (contDiff_secA (d := d) e c).contDiffOn (s := univ)
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hc (mem_univ x)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (fun y : Euc d => fderiv ℝ (secA e c) y (EuclideanSpace.basisFun (Fin d) ℝ i)) =
      fun _ => innerSL ℝ e (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    funext y
    rw [(hasFDerivAt_secA e c y).fderiv]
  rw [this]
  simp

lemma laplacian_secU (x : Euc d) : Δ (secU e γ c ρ b) x = d / b := by
  have hn : ContDiff ℝ 2 fun z : Euc d => ‖z - γ‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hA := contDiff_secA (d := d) e c
  have hn' : ContDiffAt ℝ 2 (fun z : Euc d => ‖z - γ‖ ^ 2) x := hn.contDiffAt
  have hc₁ : ContDiffAt ℝ 2 (fun _ : Euc d => ρ ^ 2) x := contDiffAt_const
  have hc₂ : ContDiffAt ℝ 2 ((2 * (c - ⟪e, γ⟫_ℝ)) • secA (d := d) e c) x :=
    show ContDiffAt ℝ 2 (fun y => (2 * (c - ⟪e, γ⟫_ℝ)) • secA (d := d) e c y) x from (hA.const_smul _).contDiffAt
  have heq : secU e γ c ρ b = ((1 / (2 * b)) • (((fun z : Euc d => ‖z - γ‖ ^ 2) - fun _ => ρ ^ 2) - (2 * (c - ⟪e, γ⟫_ℝ)) • secA e c)) := by
    funext y
    simp only [secU, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h₁₂ : ContDiffAt ℝ 2 ((fun z : Euc d => ‖z - γ‖ ^ 2) - fun _ => ρ ^ 2) x := hn'.sub hc₁
  have h₁₂₃ : ContDiffAt ℝ 2 (((fun z : Euc d => ‖z - γ‖ ^ 2) - fun _ => ρ ^ 2) - (2 * (c - ⟪e, γ⟫_ℝ)) • secA e c) x := h₁₂.sub hc₂
  rw [heq, laplacian_smul _ h₁₂₃, h₁₂.laplacian_sub hc₂, hn'.laplacian_sub hc₁, laplacian_smul _ hA.contDiffAt,
    laplacian_secA, laplacian_norm_sub_sq, laplacian_const]
  simp only [Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero]
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

lemma laplacian_secF (hb : b ≠ 0) (x : Euc d) :
    Δ (secF e γ c ρ b) x = 2 * ‖e‖ ^ 2 + 2 * secU e γ c ρ b x * (d / b) + 2 * ‖secW e γ c b x‖ ^ 2 := by
  have hA := contDiff_secA (d := d) e c
  have hU := contDiff_secU e γ c ρ b
  have heq : secF e γ c ρ b = (fun y => secA e c y * secA e c y) + fun y => secU e γ c ρ b y * secU e γ c ρ b y := rfl
  rw [heq, ContDiffAt.laplacian_add (hA.mul hA).contDiffAt (hU.mul hU).contDiffAt,
    laplacian_mul isOpen_univ hA.contDiffOn hA.contDiffOn (mem_univ x), laplacian_mul isOpen_univ hU.contDiffOn hU.contDiffOn (mem_univ x),
    laplacian_secA, laplacian_secU, gradient_eq_of_hasFDerivAt (hasFDerivAt_secA e c x),
    gradient_eq_of_hasFDerivAt (hasFDerivAt_secU e γ c ρ b hb x), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

lemma gradient_secF (hb : b ≠ 0) (x : Euc d) :
    gradient (secF e γ c ρ b) x = (2 * secA e c x) • e + (2 * secU e γ c ρ b x) • secW e γ c b x := by
  refine gradient_eq_of_hasFDerivAt ?_
  have hA := hasFDerivAt_secA e c x
  have hU := hasFDerivAt_secU e γ c ρ b hb x
  have h := (hA.mul hA).add (hU.mul hU)
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_add_left, inner_smul_left, smul_eq_mul,
    RCLike.conj_to_real]
  ring

lemma inner_secW (he : ‖e‖ = 1) (x : Euc d) : ⟪e, secW e γ c b x⟫_ℝ = secA e c x / b := by
  simp only [secW, secA, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he]
  ring

variable {ρ b}

lemma norm_secW_sq (he : ‖e‖ = 1) (hb : b ≠ 0) (hbsq : b ^ 2 = ρ ^ 2 - (c - ⟪e, γ⟫_ℝ) ^ 2) (x : Euc d) :
    ‖secW e γ c b x‖ ^ 2 = 1 + 2 * secU e γ c ρ b x / b := by
  have hexp : ‖(x - γ) - (c - ⟪e, γ⟫_ℝ) • e‖ ^ 2 =
      ‖x - γ‖ ^ 2 - 2 * (c - ⟪e, γ⟫_ℝ) * ⟪e, x - γ⟫_ℝ + (c - ⟪e, γ⟫_ℝ) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he, inner_smul_right, real_inner_comm e (x - γ)]
    ring
  have hinner : ⟪e, x - γ⟫_ℝ = secA e c x + (c - ⟪e, γ⟫_ℝ) := by
    simp only [secA, inner_sub_right]
    ring
  rw [secW, norm_smul, mul_pow, hexp, hinner, Real.norm_eq_abs, sq_abs]
  simp only [secU]
  field_simp
  rw [hbsq]
  ring

lemma norm_gradient_secF_sq (he : ‖e‖ = 1) (hb : b ≠ 0) (hbsq : b ^ 2 = ρ ^ 2 - (c - ⟪e, γ⟫_ℝ) ^ 2) (x : Euc d) :
    ‖gradient (secF e γ c ρ b) x‖ ^ 2 = 4 * secF e γ c ρ b x * (1 + 2 * secU e γ c ρ b x / b) := by
  rw [gradient_secF e γ c ρ b hb, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, he,
    norm_secW_sq e γ c he hb hbsq, real_inner_smul_left, real_inner_smul_right, inner_secW e γ c b he]
  simp only [secF]
  field_simp
  ring

end SectionBarrier

/-! ### The function `G` and the superharmonicity -/

/-- The profile of the barrier: `G(t) = -½ log t - K √t`. -/
noncomputable def barrierProfile (K t : ℝ) : ℝ := -(1 / 2) * Real.log t - K * Real.sqrt t

lemma contDiffOn_barrierProfile (K : ℝ) : ContDiffOn ℝ 2 (barrierProfile K) (Ioi 0) := by
  unfold barrierProfile
  refine (contDiffOn_const.mul ?_).sub (contDiffOn_const.mul ?_)
  · exact (contDiffOn_id.log fun t ht => ne_of_gt ht)
  · exact (contDiffOn_id.sqrt fun t ht => ne_of_gt ht)

lemma hasDerivAt_barrierProfile (K : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (barrierProfile K) (-(1 / (2 * t)) - K / (2 * Real.sqrt t)) t := by
  have h₁ := (Real.hasDerivAt_log ht.ne').const_mul (-(1 / 2) : ℝ)
  have h₂ := (Real.hasDerivAt_sqrt ht.ne').const_mul K
  have hval : -(1 / (2 * t)) - K / (2 * Real.sqrt t) = -(1 / 2) * t⁻¹ - K * (1 / (2 * Real.sqrt t)) := by
    rw [one_div, mul_inv, mul_one_div]
    ring
  rw [hval]
  exact h₁.sub h₂

lemma deriv_barrierProfile (K : ℝ) {t : ℝ} (ht : 0 < t) : deriv (barrierProfile K) t = -(1 / (2 * t)) - K / (2 * Real.sqrt t) :=
  (hasDerivAt_barrierProfile K ht).deriv

lemma deriv_deriv_barrierProfile (K : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (barrierProfile K)) t = 1 / (2 * t ^ 2) + K / (4 * t * Real.sqrt t) := by
  have hev : deriv (barrierProfile K) =ᶠ[𝓝 t] fun s => -(1 / (2 * s)) - K / (2 * Real.sqrt s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact deriv_barrierProfile K hs
  rw [hev.deriv_eq]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h₁ : HasDerivAt (fun s => 2 * s) (2 : ℝ) t := by simpa using (hasDerivAt_id t).const_mul 2
  have h₂ : HasDerivAt (fun s => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t := (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have h₃ := ((hasDerivAt_const t (1 : ℝ)).div h₁ (by positivity)).neg
  have h₄ := (hasDerivAt_const t K).div h₂ (by positivity)
  have h := h₃.sub h₄
  refine h.deriv.trans ?_
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  generalize Real.sqrt t = r at hs hsq ⊢
  subst hsq
  field_simp
  ring

/-- The algebra of the superharmonicity. -/
lemma barrier_algebra {D b u s : ℝ} (hD : 2 ≤ D) (hb : 0 < b) (hs : 0 < s) (hu : |u| ≤ s) :
    (1 / (2 * (s ^ 2) ^ 2) + ((D - 2) / b) / (4 * s ^ 2 * s)) * (4 * s ^ 2 * (1 + 2 * u / b)) +
      (-(1 / (2 * s ^ 2)) - ((D - 2) / b) / (2 * s)) * (2 + 2 * u * (D / b) + 2 * (1 + 2 * u / b)) ≤ 2 * D * ((D - 2) / b / (2 * b)) := by
  have hexpr : (1 / (2 * (s ^ 2) ^ 2) + ((D - 2) / b) / (4 * s ^ 2 * s)) * (4 * s ^ 2 * (1 + 2 * u / b)) +
      (-(1 / (2 * s ^ 2)) - ((D - 2) / b) / (2 * s)) * (2 + 2 * u * (D / b) + 2 * (1 + 2 * u / b)) =
      (D - 2) * (-u) / (b * s ^ 2) - ((D - 2) / b) / s + ((D - 2) / b) * D * (-u) / (b * s) := by
    field_simp
    ring
  have hnu : -u ≤ s := (neg_le_abs u).trans hu
  have hb₁ : (D - 2) * (-u) / (b * s ^ 2) ≤ ((D - 2) / b) / s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hD' : 0 ≤ D - 2 := by linarith
    have : (D - 2) * (-u) * s ≤ (D - 2) * s * s := by
      have := mul_le_mul_of_nonneg_left hnu hD'
      nlinarith
    field_simp
    nlinarith
  have hb₂ : ((D - 2) / b) * D * (-u) / (b * s) ≤ 2 * D * ((D - 2) / b / (2 * b)) := by
    have hD0 : 0 ≤ D := by linarith
    have hc0 : 0 ≤ (D - 2) / b * D := by
      have : 0 ≤ (D - 2) / b := div_nonneg (by linarith) hb.le
      positivity
    have h1 : ((D - 2) / b) * D * (-u) / (b * s) ≤ ((D - 2) / b) * D * s / (b * s) := by
      gcongr
    refine h1.trans (le_of_eq ?_)
    field_simp
  rw [hexpr]
  linarith

/-! ### The barrier -/

section Apply

variable (e γ : Euc d) (c : ℝ) {ρ b : ℝ}

/-- The barrier `V = -½ log F - K √F - M ‖y - γ‖²`, with `K = (d - 2) / b`, `M = K / (2 b)`. -/
noncomputable def secBarrier (ρ b : ℝ) (y : Euc d) : ℝ :=
  barrierProfile (((d : ℝ) - 2) / b) (secF e γ c ρ b y) - ((((d : ℝ) - 2) / b) / (2 * b)) * ‖y - γ‖ ^ 2

lemma secF_nonneg (y : Euc d) : 0 ≤ secF e γ c ρ b y := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma contDiffOn_comp_secF (K : ℝ) : ContDiffOn ℝ 2 (fun y => barrierProfile K (secF e γ c ρ b y)) {y | 0 < secF e γ c ρ b y} :=
  (contDiffOn_barrierProfile K).comp (contDiff_secF e γ c ρ b).contDiffOn fun _ hy => hy

lemma contDiffOn_secBarrier : ContDiffOn ℝ 2 (secBarrier e γ c ρ b) {y | 0 < secF e γ c ρ b y} := by
  have hn : ContDiff ℝ 2 fun z : Euc d => ‖z - γ‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (contDiffOn_comp_secF e γ c _).sub ((contDiff_const.mul hn).contDiffOn)

lemma isOpen_secF_pos : IsOpen {y : Euc d | 0 < secF e γ c ρ b y} :=
  isOpen_lt continuous_const (contDiff_secF e γ c ρ b).continuous

/-- `V` is superharmonic off `Q`. -/
theorem laplacian_secBarrier_nonpos (hd : 2 ≤ d) (he : ‖e‖ = 1) (hb : 0 < b) (hbsq : b ^ 2 = ρ ^ 2 - (c - ⟪e, γ⟫_ℝ) ^ 2) {x : Euc d}
    (hx : 0 < secF e γ c ρ b x) : Δ (secBarrier e γ c ρ b) x ≤ 0 := by
  set K := ((d : ℝ) - 2) / b with hK
  set W := {y : Euc d | 0 < secF e γ c ρ b y} with hW
  have hWo : IsOpen W := isOpen_secF_pos e γ c
  have hn : ContDiff ℝ 2 fun z : Euc d => ‖z - γ‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hG : ContDiffAt ℝ 2 (fun y => barrierProfile K (secF e γ c ρ b y)) x :=
    (contDiffOn_comp_secF e γ c K).contDiffAt (hWo.mem_nhds hx)
  have hM : ContDiffAt ℝ 2 ((K / (2 * b)) • fun z : Euc d => ‖z - γ‖ ^ 2) x :=
    show ContDiffAt ℝ 2 (fun z : Euc d => (K / (2 * b)) • ‖z - γ‖ ^ 2) x from (hn.const_smul _).contDiffAt
  have heq : secBarrier e γ c ρ b = (fun y => barrierProfile K (secF e γ c ρ b y)) - (K / (2 * b)) • fun z : Euc d => ‖z - γ‖ ^ 2 := rfl
  rw [heq, hG.laplacian_sub hM, laplacian_smul _ hn.contDiffAt, laplacian_norm_sub_sq,
    laplacian_comp_real hWo (contDiff_secF e γ c ρ b).contDiffOn isOpen_Ioi (contDiffOn_barrierProfile K) (fun y hy => hy) hx]
  set t := secF e γ c ρ b x with ht
  set u := secU e γ c ρ b x with hu
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr hx
  have htsq : t = Real.sqrt t ^ 2 := (Real.sq_sqrt hx.le).symm
  have hub : |u| ≤ Real.sqrt t := by
    refine Real.abs_le_sqrt ?_
    have : t = secA e c x * secA e c x + u * u := rfl
    nlinarith [mul_self_nonneg (secA e c x)]
  have hgrad := norm_gradient_secF_sq e γ c he hb.ne' hbsq x
  have hlap := laplacian_secF e γ c ρ b hb.ne' x
  rw [he, norm_secW_sq e γ c he hb.ne' hbsq x] at hlap
  rw [hgrad, hlap, deriv_barrierProfile K hx, deriv_deriv_barrierProfile K hx]
  obtain ⟨r, hr, htr, hur⟩ : ∃ r : ℝ, 0 < r ∧ t = r ^ 2 ∧ |u| ≤ r := ⟨Real.sqrt t, hs, htsq, hub⟩
  have halg := barrier_algebra (D := (d : ℝ)) (by exact_mod_cast hd) hb hr hur
  have hsq : Real.sqrt t = r := by rw [htr, Real.sqrt_sq hr.le]
  rw [hsq, htr]
  simp only [smul_eq_mul, one_pow, mul_one]
  have hgoal : (1 / (2 * (r ^ 2) ^ 2) + K / (4 * r ^ 2 * r)) * (4 * r ^ 2 * (1 + 2 * u / b)) +
      (-(1 / (2 * r ^ 2)) - K / (2 * r)) * (2 + 2 * u * (d / b) + 2 * (1 + 2 * u / b)) ≤ 2 * d * (K / (2 * b)) := halg
  have ht' : secF e γ c ρ b x = r ^ 2 := htr
  rw [ht', ← hu]
  linarith

end Apply

/-- The exit position avoids a section of the sphere by a hyperplane, for `2 ≤ d`: `Q = ∂B_ρ(γ) ∩ {⟪e, y⟫ = c}` is polar. -/
theorem exit_section_null (hd : 2 ≤ d) {e γ x : Euc d} (he : ‖e‖ = 1) (c : ℝ) {ρ : ℝ} (hx : x ∈ ball γ ρ) :
    euclideanWienerLaw d {ω | ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - γ‖ = ρ ∧
      ⟪e, startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal⟫_ℝ = c} = 0 := by
  have hd1 : 1 ≤ d := by omega
  set κ := c - ⟪e, γ⟫_ℝ with hκ
  have hxρ : ‖x - γ‖ < ρ := by simpa [dist_eq_norm] using hx
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hxρ
  -- on the section, `⟪e, y - γ⟫ = κ`
  have hinner : ∀ y : Euc d, ⟪e, y⟫_ℝ = c → ⟪e, y - γ⟫_ℝ = κ := fun y hy => by rw [inner_sub_right, hy]
  rcases lt_trichotomy (κ ^ 2) (ρ ^ 2) with hlt | heq | hgt
  · -- the main case
    set b := Real.sqrt (ρ ^ 2 - κ ^ 2) with hbdef
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hbsq : b ^ 2 = ρ ^ 2 - κ ^ 2 := Real.sq_sqrt (by linarith)
    set K := ((d : ℝ) - 2) / b with hK
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hK0 : 0 ≤ K := div_nonneg (by linarith) hb.le
    set M := K / (2 * b) with hM
    have hM0 : 0 ≤ M := div_nonneg hK0 (by positivity)
    have hFc : Continuous (secF e γ c ρ b) := (contDiff_secF e γ c ρ b).continuous
    obtain ⟨Fmax, hFmax⟩ := (isCompact_closedBall γ ρ).exists_bound_of_continuousOn hFc.continuousOn
    have hFmax' : ∀ y ∈ closedBall γ ρ, secF e γ c ρ b y ≤ Fmax := fun y hy => (le_abs_self _).trans (hFmax y hy)
    have hFx : 0 < secF e γ c ρ b x := by
      refine lt_of_le_of_ne (secF_nonneg e γ c x) fun h0 => ?_
      have hA : secA e c x = 0 := by
        have h₁ := mul_self_nonneg (secA e c x)
        have h₂ := mul_self_nonneg (secU e γ c ρ b x)
        have h₃ : secA e c x * secA e c x + secU e γ c ρ b x * secU e γ c ρ b x = 0 := h0.symm
        exact mul_self_eq_zero.mp (by linarith)
      have hU : secU e γ c ρ b x = 0 := by
        have h₁ := mul_self_nonneg (secA e c x)
        have h₂ := mul_self_nonneg (secU e γ c ρ b x)
        have h₃ : secA e c x * secA e c x + secU e γ c ρ b x * secU e γ c ρ b x = 0 := h0.symm
        exact mul_self_eq_zero.mp (by linarith)
      simp only [secU, hA, mul_zero, sub_zero] at hU
      have h2b : 2 * b ≠ 0 := by positivity
      have := (div_eq_zero_iff.mp hU).resolve_right h2b
      have hsq : ‖x - γ‖ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hxρ (norm_nonneg _) (by norm_num)
      linarith
    have hVm : Measurable (secBarrier e γ c ρ b) := by
      have hFm : Measurable (secF e γ c ρ b) := hFc.measurable
      have hprof : Measurable (barrierProfile K) :=
        (measurable_const.mul Real.measurable_log).sub (measurable_const.mul Real.continuous_sqrt.measurable)
      exact (hprof.comp hFm).sub (measurable_const.mul (((measurable_id.sub measurable_const).norm).pow_const 2))
    let L : ℝ → ℝ := fun t => -(1 / 2) * Real.log t - K * Real.sqrt Fmax - M * ρ ^ 2
    have hL : ∀ y ∈ closedBall γ ρ, 0 < secF e γ c ρ b y → L (secF e γ c ρ b y) ≤ secBarrier e γ c ρ b y := by
      intro y hy _
      have hy' : ‖y - γ‖ ≤ ρ := by simpa [dist_eq_norm] using hy
      have hsqrt : Real.sqrt (secF e γ c ρ b y) ≤ Real.sqrt Fmax := Real.sqrt_le_sqrt (hFmax' y hy)
      have hn2 : ‖y - γ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
      simp only [L, secBarrier, barrierProfile]
      have h₁ := mul_le_mul_of_nonneg_left hsqrt hK0
      have h₂ := mul_le_mul_of_nonneg_left hn2 hM0
      linarith
    let C : ℝ := |(1 / 2) * Real.log Fmax + K * Real.sqrt Fmax + M * ρ ^ 2|
    have hLC : ∀ t, 0 < t → t ≤ Fmax → -C ≤ L t := by
      intro t ht htF
      have hlog : Real.log t ≤ Real.log Fmax := Real.log_le_log ht htF
      have := neg_abs_le ((1 / 2) * Real.log Fmax + K * Real.sqrt Fmax + M * ρ ^ 2)
      simp only [L, C]
      have hle : (1 / 2) * Real.log Fmax + K * Real.sqrt Fmax + M * ρ ^ 2 ≤ |(1 / 2) * Real.log Fmax + K * Real.sqrt Fmax + M * ρ ^ 2| := le_abs_self _
      linarith
    have hLtop : Tendsto L (𝓝[>] 0) atTop := by
      have h₁ : Tendsto (fun t => -(1 / 2) * Real.log t) (𝓝[>] 0) atTop :=
        Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by norm_num)
      exact (tendsto_atTop_add_const_right _ (-K * Real.sqrt Fmax - M * ρ ^ 2) h₁).congr fun t => by simp only [L]; ring
    have hnull := exit_null_of_barrier hd1 hx hFc hFx hVm (contDiffOn_secBarrier e γ c)
      (fun y hy => laplacian_secBarrier_nonpos e γ c hd he hb hbsq hy) hL hLC hFmax' hLtop
    refine measure_mono_null ?_ hnull
    rintro ω ⟨h₁, h₂⟩
    have hA : secA e c (startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal) = 0 := sub_eq_zero.mpr h₂
    change secF e γ c ρ b _ = 0
    simp only [secF, secU, hA, mul_zero, sub_zero, h₁]
    simp
  · -- the tangent case: `Q` is one point
    set p := γ + κ • e with hp
    have hFc : Continuous fun y : Euc d => ‖y - p‖ ^ 2 := by fun_prop
    have hdist : ‖p - γ‖ = ρ := by
      have h1 : ‖p - γ‖ ^ 2 = ρ ^ 2 := by
        rw [hp, add_sub_cancel_left, norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs, one_pow, mul_one, heq]
      exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).mp h1
    have hFx : 0 < ‖x - p‖ ^ 2 := by
      have hne : x ≠ p := fun h => by
        rw [h, hdist] at hxρ
        exact lt_irrefl _ hxρ
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    obtain ⟨Fmax, hFmax⟩ := (isCompact_closedBall γ ρ).exists_bound_of_continuousOn hFc.continuousOn
    have hFmax' : ∀ y ∈ closedBall γ ρ, ‖y - p‖ ^ 2 ≤ Fmax := fun y hy => (le_abs_self _).trans (hFmax y hy)
    let V : Euc d → ℝ := fun y => barrierProfile 0 (‖y - p‖ ^ 2)
    have hVm : Measurable V :=
      ((measurable_const.mul Real.measurable_log).sub (measurable_const.mul Real.continuous_sqrt.measurable)).comp hFc.measurable
    have hFC : ContDiff ℝ 2 fun y : Euc d => ‖y - p‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
    have hVc : ContDiffOn ℝ 2 V {y | 0 < ‖y - p‖ ^ 2} :=
      (contDiffOn_barrierProfile 0).comp hFC.contDiffOn fun _ hy => hy
    have hVs : ∀ y, 0 < ‖y - p‖ ^ 2 → Δ V y ≤ 0 := by
      intro y hy
      have hWo : IsOpen {y : Euc d | 0 < ‖y - p‖ ^ 2} := isOpen_lt continuous_const hFc
      rw [show V = fun y => barrierProfile 0 (‖y - p‖ ^ 2) from rfl,
        laplacian_comp_real hWo hFC.contDiffOn isOpen_Ioi (contDiffOn_barrierProfile 0) (fun _ hy => hy) hy,
        deriv_barrierProfile 0 hy, deriv_deriv_barrierProfile 0 hy, laplacian_norm_sub_sq]
      have hgrad : gradient (fun y : Euc d => ‖y - p‖ ^ 2) y = (2 : ℝ) • (y - p) :=
        gradient_eq_of_hasFDerivAt (hasFDerivAt_norm_sub_sq p y)
      rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      set t := ‖y - p‖ ^ 2 with ht
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hval : (1 / (2 * t ^ 2) + 0 / (4 * t * Real.sqrt t)) * (2 ^ 2 * t) + (-(1 / (2 * t)) - 0 / (2 * Real.sqrt t)) * (2 * d) = (2 - d) / t := by
        have ht0 : t ≠ 0 := ne_of_gt hy
        simp only [zero_div, add_zero, sub_zero]
        field_simp
        ring
      rw [hval]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
    let L : ℝ → ℝ := fun t => -(1 / 2) * Real.log t
    have hL : ∀ y ∈ closedBall γ ρ, 0 < ‖y - p‖ ^ 2 → L (‖y - p‖ ^ 2) ≤ V y := by
      intro y _ _
      simp [L, V, barrierProfile]
    let C : ℝ := |(1 / 2) * Real.log Fmax|
    have hLC : ∀ t, 0 < t → t ≤ Fmax → -C ≤ L t := by
      intro t ht htF
      have hlog : Real.log t ≤ Real.log Fmax := Real.log_le_log ht htF
      have hle := le_abs_self ((1 / 2) * Real.log Fmax)
      simp only [L, C]
      linarith
    have hLtop : Tendsto L (𝓝[>] 0) atTop := Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by norm_num)
    have hnull := exit_null_of_barrier hd1 hx hFc hFx hVm hVc hVs hL hLC hFmax' hLtop
    refine measure_mono_null ?_ hnull
    rintro ω ⟨h₁, h₂⟩
    change ‖_ - p‖ ^ 2 = 0
    set y := startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal with hy
    have hip := hinner y h₂
    have : y - p = (y - γ) - κ • e := by
      rw [hp]
      abel
    rw [this, norm_sub_sq_real, h₁, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he, inner_smul_right, real_inner_comm e (y - γ), hip]
    linear_combination -heq
  · -- `Q` is empty
    refine measure_mono_null ?_ measure_empty
    rintro ω ⟨h₁, h₂⟩
    have hip := hinner _ h₂
    have hcs := abs_real_inner_le_norm e (startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - γ)
    rw [hip, he, h₁, one_mul] at hcs
    have : κ ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs κ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact absurd hgt (not_lt.mpr this)

/-- **The exit law from a ball does not charge the cuts**, for `2 ≤ d`: this replaces the Poisson kernel argument in the proof of Paper Lemma 7.B. -/
theorem ballExitAvoidsCuts (hd : 2 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) (𝔊 : Set (Euc d)) (ρ h : ℝ) :
    BallExitAvoidsCuts A 𝔊 ρ h := by
  intro γ _ z hz
  have hd1 : 1 ≤ d := by omega
  have hcuts : MeasurableSet (Prod.fst ⁻¹' gridCuts (d := d) h : Set (ChainState d)) :=
    (isClosed_gridCuts h).measurableSet.preimage measurable_fst
  rw [exitLaw, Measure.map_apply (measurable_ballVal hA isOpen_ball) hcuts, bmLaw,
    Measure.map_apply (measurable_startAt z) ((measurable_ballVal hA isOpen_ball) hcuts)]
  have hsections : ∀ (i : Fin d) (j : ℤ), ∀ᵐ ω ∂euclideanWienerLaw d,
      ¬ (‖startAt z ω (pathExitTime (ball γ ρ) (startAt z ω)).toNNReal - γ‖ = ρ ∧
        ⟪EuclideanSpace.basisFun (Fin d) ℝ i, startAt z ω (pathExitTime (ball γ ρ) (startAt z ω)).toNNReal⟫_ℝ = h * (j - 1 / 2)) := by
    intro i j
    rw [ae_iff]
    simpa using exit_section_null hd (e := EuclideanSpace.basisFun (Fin d) ℝ i) (by simp) (h * (j - 1 / 2)) hz
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hsections i j
  have hsphere := ae_startAt_exit_mem_frontier hd1 (U := ball γ ρ) isOpen_ball isBounded_ball hz
  have hne : ∀ᵐ ω ∂euclideanWienerLaw d, ¬ (ballVal A (ball γ ρ) (startAt z ω)).1 ∈ gridCuts h := by
    filter_upwards [hall, hsphere] with ω h₁ h₂ hmem
    obtain ⟨i, j, hij⟩ := hmem
    have hmemS := frontier_ball_subset_sphere h₂
    rw [mem_sphere, dist_eq_norm] at hmemS
    by_cases hh : h = 0
    · subst hh
      have hij' : (j : ℝ) = 1 / 2 := by simpa using hij
      have h2 : (2 * j : ℤ) = 1 := by
        have : ((2 * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
          push_cast
          rw [hij']
          norm_num
        exact_mod_cast this
      omega
    refine h₁ i j ⟨hmemS, ?_⟩
    rw [EuclideanSpace.basisFun_inner]
    have hij' : (ballVal A (ball γ ρ) (startAt z ω)).1 i / h + 1 / 2 = j := hij.symm
    change (ballVal A (ball γ ρ) (startAt z ω)).1 i = _
    have hval : (ballVal A (ball γ ρ) (startAt z ω)).1 i = h * ((ballVal A (ball γ ρ) (startAt z ω)).1 i / h) := by
      field_simp
    rw [hval]
    congr 1
    linarith
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hne)
  exact not_not.mpr hω

/-- **Paper Lemma 7.B**, with the exit law not charging the cuts proved: for `2 ≤ d`, fixed `h` and `m`, `lim_{n → ∞} sup_{z ∈ U} d^Pr(𝒴^{n,z}, 𝒴^z) = 0`. The remaining inputs are Paper Prop 6.2, (6.1)
(`ExitLawConvergence`) and blueprint (C4), Paper Cor 9.12 (`BallExitContinuous`). -/
theorem tendsto_chainVariable_uniform (D : WalkChainData d) (hd : 2 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) {h : ℝ} (hh : 0 < h)
    {𝔊 S U : Set (Euc d)} (hS : MeasurableSet S) (hUb : Bornology.IsBounded U) (h𝔊 : 𝔊.Finite) (hU𝔊 : ∀ z ∈ U, gridRound h z ∈ 𝔊)
    (hbd : ∀ n, ∀ γ ∈ 𝔊, (D.bd n γ).Nonempty)
    (hinV : ∀ n γ (v : D.V n), D.pos n v ∈ ball γ (gridRadius d h) → v ∈ D.inV n γ)
    (h61 : D.ExitLawConvergence A 𝔊 (gridRadius d h)) (hC4 : BallExitContinuous A 𝔊 (gridRadius d h))
    (s : ∀ n, Euc d → D.V n) (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ U, ‖D.pos n (s n z) - z‖ ≤ ε) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ U, levyProkhorovEDist
      (((D.𝓧 n).law (s n z)).map (D.walkVariable h 𝔊 S n (gridRound h z) (s n z) m))
      ((bmLaw z).map (bmVariable A h (gridRadius d h) 𝔊 S (gridRound h z) z m)) ≤ ENNReal.ofReal η :=
  forall_eventually_levyProkhorovEDist_chainVariable_le D (by omega) hA hadapted hh hS hUb h𝔊 hU𝔊 hbd hinV h61 hC4
    (ballExitAvoidsCuts hd hA 𝔊 _ h) s hs m hη

end ParameterizedWalk
