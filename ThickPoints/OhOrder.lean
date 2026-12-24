import ThickPoints.SkelRT6
import ThickPoints.LhMain
import ThickPoints.LiMain
import ThickPoints.StatementBCheckNoise
import ThickPoints.StatementBCheckLogic

/-!
# Orders, medians, and the middle part of a path (for the steps L8d, L8e)

* `tendsto_of_orders`, `atLeast_of_tendsto`, `atMost_of_factor`: the orders "at most" and "at least" against limits of `log D_n / t_n`.
* `median_tendsto`: an almost sure limit is the limit of all medians. `isMedian_log_div`: the median convention for `log X / t`.
* `middle_part`: the distance of two sets is at most a constant times an inserted distance of two interior points.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.Oh

variable {d : ℕ}

/-! ### Orders -/

theorem tendsto_of_orders {D : ℕ → ℝ≥0∞} {c : ℝ} (hle : RT6.AtMost D c) (hge : RT6.AtLeast D c) :
    Tendsto (fun n : ℕ => Real.log (D n).toReal / bandTime n) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hle (ε / 2) (half_pos hε), hge (ε / 2) (half_pos hε), eventually_gt_atTop 0] with n h1 h2 hn
  have ht := ST2.bandTime_pos hn
  have hfin : D n ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h3 : (D n).toReal ≤ Real.exp ((c + ε / 2) * bandTime n) := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h1
  have h4 : Real.exp ((c - ε / 2) * bandTime n) ≤ (D n).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  have hpos : 0 < (D n).toReal := (Real.exp_pos _).trans_le h4
  have h5 := (div_le_iff₀ ht).2 ((Real.log_le_iff_le_exp hpos).2 h3)
  have h6 := (le_div_iff₀ ht).2 ((Real.le_log_iff_exp_le hpos).2 h4)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem atLeast_of_tendsto {D : ℕ → ℝ} {c : ℝ} (hpos : ∀ n, 0 < D n) (h : Tendsto (fun n : ℕ => Real.log (D n) / bandTime n) atTop (𝓝 c)) :
    RT6.AtLeast (fun n => ENNReal.ofReal (D n)) c := by
  intro ε hε
  filter_upwards [h.eventually_const_lt (show c - ε < c by linarith), eventually_gt_atTop 0] with n h1 hn
  exact ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le (hpos n)).1 ((lt_div_iff₀ (ST2.bandTime_pos hn)).1 h1).le)

/-- A bounded factor does not change the order. -/
theorem atMost_of_factor {D E : ℕ → ℝ≥0∞} {c B : ℝ} (h : RT6.AtMost D c) (hE : ∀ n, ENNReal.ofReal (Real.exp (-B)) * E n ≤ D n) : RT6.AtMost E c := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), Lh.tendsto_bandTime.eventually_ge_atTop (B / (ε / 2))] with n h1 h3
  have h4 := (div_le_iff₀ (half_pos hε)).1 h3
  have h5 : ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (-B)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  calc E n = ENNReal.ofReal (Real.exp B) * (ENNReal.ofReal (Real.exp (-B)) * E n) := by rw [← mul_assoc, h5, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp ((c + ε / 2) * bandTime n)) := mul_le_mul' le_rfl ((hE n).trans h1)
    _ ≤ ENNReal.ofReal (Real.exp ((c + ε) * bandTime n)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))

theorem atMost_of_le {D E : ℕ → ℝ≥0∞} {c : ℝ} (h : RT6.AtMost D c) (hE : ∀ n, E n ≤ D n) : RT6.AtMost E c :=
  fun ε hε => (h ε hε).mono fun n hn => (hE n).trans hn

/-- The limits of the logarithm and of the heights `J_n`. -/
theorem tendsto_height {ξ q : ℝ} (hξ : 0 < ξ) {f : ℕ → Space d → ℝ} {Γ : Set (Curve d)} (hpos : ∀ n, 0 < (passageDist ξ (f n) Γ).toReal) :
    Tendsto (fun n : ℕ => passageHeight ξ n (f n) Γ / bandTime n) atTop (𝓝 (-q)) ↔
      Tendsto (fun n : ℕ => Real.log (passageDist ξ (f n) Γ).toReal / bandTime n) atTop (𝓝 (-1 + ξ * q)) := by
  rw [← ST2.log_convention, ST2.exponent_convention hξ hpos]
  rfl

/-! ### Medians -/

section Median
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An almost sure limit is the limit of all medians. -/
theorem median_tendsto [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) {c : ℝ} (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 c))
    {m : ℕ → ℝ} (hm : ∀ᶠ n in atTop, IsMedian P (Y n) (m n)) : Tendsto m atTop (𝓝 c) := by
  have hP := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae (fun n => (hY n).aestronglyMeasurable) h)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm, (hP ε hε).eventually_lt_const (show (0 : ℝ≥0∞) < 2⁻¹ by simp)] with n h1 h2
  by_contra hfar
  rw [Real.dist_eq, not_lt, le_abs] at hfar
  rcases hfar with hf | hf
  · refine absurd (h1.2.trans (measure_mono fun ω (hω : m n ≤ Y n ω) => ?_)) (not_le.2 h2)
    exact (le_trans (by linarith) (le_abs_self _)).trans_eq (Real.dist_eq _ _).symm
  · refine absurd (h1.1.trans (measure_mono fun ω (hω : Y n ω ≤ m n) => ?_)) (not_le.2 h2)
    exact (le_trans (by linarith) (neg_le_abs _)).trans_eq (Real.dist_eq _ _).symm

/-- A median of `X > 0` is positive, and its logarithm is a median of the logarithm. -/
theorem isMedian_log_div {X : Ω → ℝ} (hX : ∀ ω, 0 < X ω) {m t : ℝ} (ht : 0 < t) (hm : IsMedian P X m) : IsMedian P (fun ω => Real.log (X ω) / t) (Real.log m / t) := by
  have hm0 : 0 < m := by
    obtain ⟨ω, hω⟩ : {ω | X ω ≤ m}.Nonempty := nonempty_of_measure_ne_zero (μ := P) fun h0 => by
      have := hm.1
      rw [h0] at this
      simp at this
    exact (hX ω).trans_le hω
  unfold IsMedian at hm ⊢
  simpa only [div_le_div_iff_of_pos_right ht, Real.log_le_log_iff (hX _) hm0, Real.log_le_log_iff hm0 (hX _)] using hm

/-- All medians of positive random variables with an almost sure exponent have this exponent. -/
theorem median_exponent [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hpos : ∀ n ω, 0 < X n ω) {c : ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (X n ω) / bandTime n) atTop (𝓝 c)) {m : ℕ → ℝ} (hm : ∀ n, IsMedian P (X n) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 c) := by
  rw [ST2.log_convention]
  refine median_tendsto (fun n => (Real.measurable_log.comp (hX n)).div_const _) h ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact isMedian_log_div (hpos n) (ST2.bandTime_pos hn) (hm n)

/-- The same for the heights `J_n / t_n`. -/
theorem median_div [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) {c : ℝ} (h : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Y n ω / bandTime n) atTop (𝓝 c))
    {m : ℕ → ℝ} (hm : ∀ n, IsMedian P (Y n) (m n)) : Tendsto (fun n : ℕ => m n / bandTime n) atTop (𝓝 c) := by
  refine median_tendsto (fun n => (hY n).div_const _) h ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := hm n
  unfold IsMedian at this ⊢
  simpa only [div_le_div_iff_of_pos_right (ST2.bandTime_pos hn)] using this

/-- The distance of two points in an open set is a random variable. -/
theorem measurable_points {F : Space d → Ω → ℝ} (hc : ∀ ω, Continuous fun z => F z ω) (hm : ∀ z, Measurable (F z)) (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) : Measurable fun ω => passageDist ξ (fun z => F z ω) (pathsBetween {x} {y} U) := by
  have h : ∀ ω, passageDist ξ (fun z => F z ω) (pathsBetween {x} {y} U) = ENNReal.ofReal (HigherDimLFPP.lfppDistOn (-ξ) (fun z => F z ω) U x y) := fun ω => by
    rw [ST2.passageDist_eq_weightedDistanceIn (hc ω) ξ hU]
    exact weightedDistanceIn_eq_ofReal (-ξ) (hc ω) (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected hU hUc.isPreconnected hx hy)
  simp only [h]
  exact (HigherDimLFPP.measurable_lfppDistOn hc hm hU (-ξ) x y).ennreal_ofReal

end Median

/-! ### The middle part of a path -/

/-- If the potential `g` is at most `M` outside the balls of radius `ρ` about `x` and `y`, the distance of two sets which contain these balls is at most `e^{ξβM}` times the distance of `x` and `y` for `f + βg`. -/
theorem middle_part {ξ β M ρ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ β) (hρ : 0 < ρ) {f g : Space d → ℝ} {x y : Space d} {A B : Set (Space d)} (V : Set (Space d))
    (hA : Metric.closedBall x ρ ⊆ A) (hB : Metric.closedBall y ρ ⊆ B) (hAB : Disjoint A B) (hg : ∀ z, ρ ≤ ‖z - x‖ → ρ ≤ ‖z - y‖ → g z ≤ M) :
    ENNReal.ofReal (Real.exp (-(ξ * (β * M)))) * passageDist ξ f (pathsBetween A B univ) ≤ passageDist ξ (fun z => f z + β * g z) (pathsBetween {x} {y} V) := by
  refine le_iInf₂ fun P hP => ?_
  set Q : ℝ → Space d := IccExtend zero_le_one P with hQ
  have hQc : Continuous Q := P.continuous.Icc_extend'
  have hQ0 : Q 0 = x := by rw [hQ, IccExtend_left]; exact hP.1
  have hQ1 : Q 1 = y := by rw [hQ, IccExtend_right]; exact hP.2.1
  have hnot : ∀ z ∈ A, ρ < ‖z - y‖ := fun z hz => by
    by_contra h
    exact Set.disjoint_left.1 hAB hz (hB (mem_closedBall_iff_norm.2 (not_lt.1 h)))
  have hyx : ρ < ‖y - x‖ := by
    by_contra h
    exact Set.disjoint_left.1 hAB (hA (mem_closedBall_iff_norm.2 (not_lt.1 h))) (hB (Metric.mem_closedBall_self hρ.le))
  obtain ⟨u, hu, hgu, hafter⟩ := HigherDimLQGMetric.exists_last_level (f := fun t => ‖Q t - x‖) (hQc.sub continuous_const).norm zero_le_one (by simpa [hQ0] using hρ.le) (by simpa [hQ1] using hyx)
  have huA : Q u ∈ A := hA (mem_closedBall_iff_norm.2 hgu.le)
  obtain ⟨v, hv, hgv, hbefore⟩ := Lh.exists_first_level (g := fun t => -‖Q t - y‖) (c := -ρ) (hQc.sub continuous_const).norm.neg hu.2 (neg_le_neg (hnot _ huA).le) (by simpa [hQ1] using hρ.le)
  have hvB : Q v ∈ B := hB (mem_closedBall_iff_norm.2 (neg_injective hgv).le)
  let P' : Curve d := ⟨fun t => Q (u + t * (v - u)), hQc.comp (by fun_prop)⟩
  have hP' : P' ∈ pathsBetween A B univ := ⟨by simpa [P'] using huA, by simpa [P'] using hvB, fun _ => mem_univ _⟩
  have hlen : passageLength ξ f P' = HigherDimLQGMetric.weightedLength (fun z => Real.exp (-ξ * f z)) Q u v := by
    rw [← HigherDimLQGMetric.weightedLength_affine hv.1]
    exact HigherDimLQGMetric.weightedLength_congr fun s hs => IccExtend_of_mem zero_le_one _ hs
  have hfac := coarse_factor_weightedLength ξ hξ.le (fun z => -(β * g z)) (fun z => -f z) (P := Q) (m := -(β * M)) hu.1 hv.1 hv.2 fun t ht =>
    neg_le_neg (mul_le_mul_of_nonneg_left (hg _ (hafter t ⟨ht.1, ht.2.trans hv.2⟩) (neg_le_neg_iff.1 (hbefore t ht))) hβ)
  have e1 : ξ * -(β * M) = -(ξ * (β * M)) := by ring
  have e2 : (fun z => Real.exp (ξ * (-(β * g z) + -f z))) = fun z => Real.exp (-ξ * (f z + β * g z)) := by funext z; congr 1; ring
  have e3 : (fun z => Real.exp (ξ * -f z)) = fun z => Real.exp (-ξ * f z) := by funext z; congr 1; ring
  simp only [e1, e2, e3] at hfac
  refine (mul_le_mul' le_rfl ((iInf₂_le P' hP').trans_eq hlen)).trans hfac

end ThickPoints.Oh
