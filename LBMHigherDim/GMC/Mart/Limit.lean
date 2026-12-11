import LBMHigherDim.GMC.Mart.Cond

/-!
# The limit `δ → 0` of the conditional mollified masses (blueprint L1, proof of Proposition L1.10)

For a Gaussian martingale approximation and fixed `n`, `ω`:
* `Y_{ρ_{δ,x}}(ω) = ∫ h^{(n)}(ω, y) ρ_δ(x − y) dy → h^{(n)}(ω, x)` (continuity of `h^{(n)}`);
* `E Y²_{ρ_{δ,x}} → E h^{(n)}(x)²`, and `h^{(n)}(x)` is centred Gaussian (an a.s. limit of centred Gaussians,
  `hasLaw_gaussianReal_of_tendsto_ae`) — this also shows that `E h^{(n)}(x)²` in `martDensity` is a genuine second moment;
* `martFam(f n_δ)(ω) → ∫ f dµ_{(n)}(ω)` by dominated convergence in `x` (`tendsto_martFam`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `∫ U² = w` for `U ∼ N(0, w)`. -/
theorem integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {w : ℝ≥0}
    (hU : HasLaw U (gaussianReal 0 w) P) : ∫ ω, U ω ^ 2 ∂P = w := by
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    have h := integral_map (μ := P) hU.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [hU.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  rw [← variance_of_integral_eq_zero hU.aemeasurable hU0, ← variance_id_gaussianReal (μ := (0 : ℝ)) (v := w),
    ← hU.map_eq, variance_map aemeasurable_id hU.aemeasurable]
  rfl

/-- The mollifier average of a function bounded by `M` near `x` is bounded by `M`. -/
theorem abs_integral_mul_mollTest_le {g : Rd d → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) {x : Rd d} {M : ℝ}
    (hM : ∀ y, ‖y - x‖ < δ → |g y| ≤ M) : |∫ y, g y * mollTest δ x y| ≤ M := by
  have e : ∫ y, g y * mollTest δ x y = ∫ y, mollTest δ x y * g y := by
    congr 1; funext y; ring
  have hi : Integrable fun y => mollTest δ x y * g y := integrable_testOn_mul _ hg
  have := abs_integral_mollTest_sub_le (c := 0) hδ hi (fun y hy => by simpa using hM y hy)
  rwa [sub_zero, ← e] at this

/-- `∫ g(y) ρ_δ(x − y) dy → g(x)` for continuous `g`. -/
theorem tendsto_integral_mul_mollTest {g : Rd d → ℝ} (hg : Continuous g) (x : Rd d) :
    Tendsto (fun δ => ∫ y, g y * mollTest δ x y) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hηg⟩ := Metric.continuous_iff.1 hg x (ε / 2) (by positivity)
  refine ⟨η, hη, fun δ hδ hδη => ?_⟩
  have hδ0 : 0 < δ := hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδη
  have e : ∫ y, g y * mollTest δ x y = ∫ y, mollTest δ x y * g y := by
    congr 1; funext y; ring
  have hi : Integrable fun y => mollTest δ x y * g y := integrable_testOn_mul _ hg
  have := abs_integral_mollTest_sub_le (c := g x) (ε := ε / 2) hδ0 hi fun y hy => by
    have := hηg y (by rw [dist_eq_norm]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  rw [Real.dist_eq, e]
  linarith

section Approx

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}

omit [IsProbabilityMeasure P] in
theorem IsGaussMartApprox.tendsto_martPair (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ) (ω : Ω) (x : Rd d) :
    Tendsto (fun δ => martPair hn n (mollTest δ x) ω) (𝓝[>] 0) (𝓝 (hn n ω x)) :=
  tendsto_integral_mul_mollTest (happ.continuous n ω) x

/-- **`h^{(n)}(x)` is centred Gaussian and `E Y²_{ρ_{δ,x}} → E h^{(n)}(x)²`.** -/
theorem IsGaussMartApprox.hasLaw_hn_and_tendsto (hh : IsCovField h P) (happ : IsGaussMartApprox P h ℱ hn)
    (n : ℕ) (x : Rd d) :
    HasLaw (fun ω => hn n ω x) (gaussianReal 0 (∫ ω, hn n ω x ^ 2 ∂P).toNNReal) P ∧
      Tendsto (fun δ => ∫ ω, martPair hn n (mollTest δ x) ω ^ 2 ∂P) (𝓝[>] 0) (𝓝 (∫ ω, hn n ω x ^ 2 ∂P)) := by
  set δs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδs
  have hδs0 : Tendsto δs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => ?_⟩
    simp only [hδs, mem_Ioi]
    positivity
  -- the Gaussian limit along any sequence
  have key : ∀ δk : ℕ → ℝ, Tendsto δk atTop (𝓝[>] 0) →
      ∃ w : ℝ≥0, Tendsto (fun k => ((∫ ω, martPair hn n (mollTest (δk k) x) ω ^ 2 ∂P).toNNReal : ℝ)) atTop (𝓝 w) ∧
        HasLaw (fun ω => hn n ω x) (gaussianReal 0 w) P := by
    intro δk hδk
    obtain ⟨w, hw, hlaw⟩ := hasLaw_gaussianReal_of_tendsto_ae (U := fun k => martPair hn n (mollTest (δk k) x))
      (fun k => happ.hasLaw_martPair hh n _) (happ.measurable_hn n x).aemeasurable
      (ae_of_all _ fun ω => (happ.tendsto_martPair n ω x).comp hδk)
    exact ⟨w, NNReal.tendsto_coe.2 hw, hlaw⟩
  obtain ⟨w, -, hlaw⟩ := key δs hδs0
  have hw : ∫ ω, hn n ω x ^ 2 ∂P = w := integral_sq_of_hasLaw_gaussianReal hlaw
  refine ⟨by rw [hw, Real.toNNReal_coe]; exact hlaw, ?_⟩
  rw [tendsto_iff_seq_tendsto]
  intro δk hδk
  obtain ⟨w', hw', hlaw'⟩ := key δk hδk
  have hww : (w' : ℝ) = ∫ ω, hn n ω x ^ 2 ∂P := (integral_sq_of_hasLaw_gaussianReal hlaw').symm
  rw [← hww]
  refine hw'.congr fun k => ?_
  exact Real.coe_toNNReal _ (integral_nonneg fun ω => sq_nonneg _)

/-- **`martFam(f n_δ)(ω) → ∫ f w_β e^{βh^{(n)} − β² E h^{(n)2}/2}` as `δ → 0`, for every `ω`** (`f ≥ 0` in `C_c`). -/
theorem IsGaussMartApprox.tendsto_martFam (hd : 2 ≤ d) (hh : IsCovField h P) (happ : IsGaussMartApprox P h ℱ hn)
    (β : ℝ) (n : ℕ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (ω : Ω) :
    Tendsto (fun δ => martFam P hn β n δ (fun x => f x * nnK β δ x) ω) (𝓝[>] 0)
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x * gmcWeight d β x) *
        ENNReal.ofReal (Real.exp (β * hn n ω x - β ^ 2 / 2 * ∫ ω', hn n ω' x ^ 2 ∂P)))) := by
  unfold martFam
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfc
  have hA' : ∀ x, f x ≤ A := fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hA x)
  have hfR : ∀ x, ¬ ‖x‖ ≤ R → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx (by simpa using hR hm)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Rd d) (R + 1)).exists_bound_of_continuousOn
    (happ.continuous n ω).continuousOn
  set N : ℝ := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) with hN
  set bound : Rd d → ℝ≥0∞ := (Metric.closedBall (0 : Rd d) R).indicator
    fun _ => ENNReal.ofReal (A * N) * ENNReal.ofReal (Real.exp (|β| * M))
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine tendsto_lintegral_filter_of_dominated_convergence bound
    (hI.mono fun δ hδ => ?_) ?_ ?_ (ae_of_all _ fun x => ?_)
  · -- measurability
    have hY := (happ.measurable_martPair_mollTest' n hδ.1).comp (measurable_const.prodMk measurable_id)
      (f := fun x : Rd d => (ω, x))
    have hv := happ.measurable_integral_sq_martPair n hδ.1
    exact ((hf.mul (continuous_nnK hd β hδ.1)).measurable.ennreal_ofReal).mul
      (((hY.const_mul β).sub (hv.const_mul _)).exp.ennreal_ofReal)
  · filter_upwards [hI] with δ hδ
    refine ae_of_all _ fun x => ?_
    by_cases hx : ‖x‖ ≤ R
    · have hxb : x ∈ Metric.closedBall (0 : Rd d) R := by simpa using hx
      simp only [bound, indicator_of_mem hxb]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      · exact mul_le_mul (hA' x) (nnK_le hd β hδ.1 hδ.2 hx) (Real.exp_pos _).le ((hf0 x).trans (hA' x))
      · have hYb : |martPair hn n (mollTest δ x) ω| ≤ M := by
          refine abs_integral_mul_mollTest_le (happ.continuous n ω) hδ.1 fun y hy => ?_
          have hy' : y ∈ Metric.closedBall (0 : Rd d) (R + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                  have := norm_add_le (y - x) x; rwa [sub_add_cancel] at this
              _ ≤ R + 1 := by linarith [hδ.2]
          simpa [Real.norm_eq_abs] using hM y hy'
        have hv0 : 0 ≤ β ^ 2 / 2 * ∫ ω', martPair hn n (mollTest δ x) ω' ^ 2 ∂P :=
          mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
        have h1 : β * martPair hn n (mollTest δ x) ω ≤ |β| * M := by
          calc β * martPair hn n (mollTest δ x) ω ≤ |β * martPair hn n (mollTest δ x) ω| := le_abs_self _
            _ = |β| * |martPair hn n (mollTest δ x) ω| := abs_mul _ _
            _ ≤ |β| * M := mul_le_mul_of_nonneg_left hYb (abs_nonneg _)
        linarith
    · simp [hfR x hx]
  · simp only [bound]
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_closedBall_lt_top).ne
  · have h3 : Tendsto (fun δ => nnK β δ x) (𝓝[>] 0) (𝓝 (gmcWeight d β x)) := by
      rw [← qK_eq_gmcWeight]
      exact tendsto_nnK hd β x
    have h4 := (happ.hasLaw_hn_and_tendsto hh n x).2
    exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul h3)) (Or.inr ENNReal.ofReal_ne_top)
      (ENNReal.tendsto_ofReal (((happ.tendsto_martPair n ω x).const_mul β).sub (h4.const_mul _)).rexp)
      (Or.inr ENNReal.ofReal_ne_top)

end Approx

end LBMHigherDim
