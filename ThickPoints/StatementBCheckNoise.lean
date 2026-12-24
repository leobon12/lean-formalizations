import ThickPoints.StatementBCheckPath
import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckBall

/-!
# Checks: medians, bands, insertions, and uniqueness of the exponent

* `exists_isMedian`: every random variable has a median, so the statements about "all medians" are not empty.
* `exists_bands`: there are a probability space, a white noise and continuous versions of its bands for the ball kernel, so the hypotheses of Theorem 10.1 and Corollary 9.1 hold together.
* `measurable_passageDist`: the distances are random variables.
* `IsLFPPExponent.unique`: at most one number `Q` satisfies the definition of `Q̃_d(ξ)`, for `d ≥ 1` and `ξ ≠ 0`. So the definition is not empty, and the second half of `lfppExponent_spec` holds.
* `insertion_self`, `continuous_insertion`: the insertion at `x` has its peak `t_n` at `x`. `insertedHeight_isLUB`: `B_j(β;x,y,U)` is the supremum of a nonempty bounded set of heights; `insertedHeight_le`: it is at most the value at the endpoints.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.ST2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Medians -/

theorem exists_isMedian [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) : ∃ m, IsMedian P X m := by
  let Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (X ω))
  have hY : Measurable Y := (Real.measurable_exp.comp hX).ennreal_ofReal
  have h0 := (NonposCharge.lowerMed_pos (P := P) hY (ae_of_all _ fun ω => ENNReal.ofReal_pos.2 (Real.exp_pos _))).ne'
  have h1 := (NonposCharge.lowerMed_lt_top (P := P) (X := Y) (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)).ne
  obtain ⟨h2, h3⟩ := NonposCharge.isQuantileOf_lowerMed (P := P) hY
  rw [ENNReal.one_sub_inv_two] at h3
  have hr := ENNReal.toReal_pos h0 h1
  have key1 : ∀ ω, Y ω ≤ NonposCharge.lowerMed P Y ↔ X ω ≤ Real.log (NonposCharge.lowerMed P Y).toReal := fun ω => by
    rw [Real.le_log_iff_exp_le hr, ENNReal.ofReal_le_iff_le_toReal h1]
  have key2 : ∀ ω, NonposCharge.lowerMed P Y ≤ Y ω ↔ Real.log (NonposCharge.lowerMed P Y).toReal ≤ X ω := fun ω => by
    rw [Real.log_le_iff_le_exp hr, ENNReal.le_ofReal_iff_toReal_le h1 (Real.exp_pos _).le]
  simp only [key1] at h2
  simp only [key2] at h3
  exact ⟨_, h2, h3⟩

/-! ### Existence of the bands -/

theorem exists_bands (d : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
    IsWhiteNoise P W ∧ IsBandSequence P W (ballKernel d) H := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence ST.isBandKernel_ballKernel hW
  exact ⟨_, _, _, HigherDimLFPP.IsWhiteNoise.isProbabilityMeasure hW, W, H, hW, hH⟩

/-! ### Uniqueness of the exponent -/

theorem measurable_passageDist {F : Space d → Ω → ℝ} (hc : ∀ ω, Continuous fun z => F z ω) (hm : ∀ z, Measurable (F z)) (ξ : ℝ) (A B : Set (Space d)) :
    Measurable fun ω => passageDist ξ (fun z => F z ω) (pathsBetween A B univ) := by
  obtain ⟨t, hts, htc, hst⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (A ×ˢ B)).exists_countable_dense_subset
  let D : Ω → Space d × Space d → ℝ≥0∞ := fun ω p => NonposCharge.plDist (-ξ) (fun z => F z ω) p.1 p.2
  have hD : ∀ ω, Continuous (D ω) := fun ω => NonposCharge.continuous_plDist (-ξ) (hc ω)
  have h : ∀ ω, passageDist ξ (fun z => F z ω) (pathsBetween A B univ) = ⨅ p ∈ t, D ω p := fun ω => by
    rw [passageDist_sets_eq_setDist (hc ω), NonposCharge.setDist_eq_iInf_prod]
    refine le_antisymm (le_iInf₂ fun p hp => iInf₂_le p (hts hp)) (le_iInf₂ fun p hp => ?_)
    have hcl : IsClosed {q | ⨅ p ∈ t, D ω p ≤ D ω q} := isClosed_le continuous_const (hD ω)
    exact closure_minimal (fun q hq => iInf₂_le (f := fun p (_ : p ∈ t) => D ω p) q hq) hcl (hst hp)
  simp only [h]
  refine Measurable.biInf t htc fun p _ => ?_
  have h2 : (fun ω => D ω p) = fun ω => ENNReal.ofReal (HigherDimLFPP.lfppDistOn (-ξ) (fun z => F z ω) univ p.1 p.2) := funext fun ω => NonposCharge.plDist_eq_ofReal (-ξ) (hc ω) p.1 p.2
  rw [h2]
  exact (HigherDimLFPP.measurable_lfppDistOn hc hm isOpen_univ (-ξ) p.1 p.2).ennreal_ofReal

/-- **At most one number is the exponent.** -/
theorem _root_.ThickPoints.IsLFPPExponent.unique (hd : 1 ≤ d) {ξ : ℝ} (hξ : ξ ≠ 0) {Q Q' : ℝ} (h : IsLFPPExponent d ξ Q) (h' : IsLFPPExponent d ξ Q') : Q = Q' := by
  obtain ⟨Ω, _, P, _, W, H, hW, hH⟩ := exists_bands d
  let c : Space d := EuclideanSpace.single ⟨0, hd⟩ 4
  have hc : ‖c‖ = 4 := by simp [c]
  have hdis : Disjoint (Metric.closedBall (0 : Space d) 1) (Metric.closedBall c 1) :=
    Metric.closedBall_disjoint_closedBall (by rw [dist_zero_left, hc]; norm_num)
  have hint : ∀ z : Space d, (interior (Metric.closedBall z 1)).Nonempty := fun z => ⟨z, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
  choose m hm using fun n : ℕ => exists_isMedian (P := P) (measurable_passageDist (fun ω => (hH n).continuous ω) (hH n).measurable ξ (Metric.closedBall 0 1) (Metric.closedBall c 1)).ennreal_toReal
  have h1 := h P W hW H hH _ _ (isCompact_closedBall 0 1) (isCompact_closedBall c 1) hdis (hint 0) (hint c) m hm
  have h2 := h' P W hW H hH _ _ (isCompact_closedBall 0 1) (isCompact_closedBall c 1) hdis (hint 0) (hint c) m hm
  exact mul_left_cancel₀ hξ (add_left_cancel (tendsto_nhds_unique h1 h2))

/-- So any number with the property is `lfppExponent d ξ`. -/
theorem lfppExponent_eq (hd : 1 ≤ d) {ξ : ℝ} (hξ : ξ ≠ 0) {Q : ℝ} (h : IsLFPPExponent d ξ Q) : lfppExponent d ξ = Q :=
  IsLFPPExponent.unique hd hξ (Classical.epsilon_spec (p := IsLFPPExponent d ξ) ⟨Q, h⟩) h

/-! ### Insertions -/

theorem continuous_bandCov (n : ℕ) (x : Space d) : Continuous fun z : Space d => bandCov (ballKernel d) 0 n z x := by
  have hK : IsBandKernel (ballKernel d) := ST.isBandKernel_ballKernel
  have ha : (0 : ℝ) < 2 ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h1 : (fun z : Space d => bandCov (ballKernel d) 0 n z x) = fun z => inner ℝ (HigherDimLFPP.bandVec (ballKernel d) ((2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) z) (HigherDimLFPP.bandVec (ballKernel d) ((2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x) :=
    funext fun z => (ST.inner_bandVec hK ha _ z x).symm
  rw [h1]
  refine Continuous.inner ?_ continuous_const
  obtain ⟨ν, c, hν, hc0, hc⟩ := ST.exists_norm_sub_sq_le hK ha ((2 : ℝ) ^ (-(0 : ℝ)))
  refine continuous_iff_continuousAt.2 fun z₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun z : Space d => √(c * ‖z - z₀‖ ^ (2 * ν))) (𝓝 z₀) (𝓝 0) := by
    have h3 : Continuous fun z : Space d => √(c * ‖z - z₀‖ ^ (2 * ν)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr (by positivity))).sqrt
    have h4 := h3.tendsto z₀
    simpa [Real.zero_rpow (by positivity : 2 * ν ≠ 0)] using h4
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z => Real.le_sqrt_of_sq_le (hc z z₀)) h2

theorem continuous_insertion (n : ℕ) (x y : Space d) : Continuous (insertion n x y) := (continuous_bandCov n x).add (continuous_bandCov n y)

theorem bandCov_self_ball (n : ℕ) (x : Space d) : bandCov (ballKernel d) 0 n x x = bandTime n := by
  rw [ST.bandCov_self ST.isBandKernel_ballKernel (Nat.cast_nonneg n), sub_zero, bandTime]

theorem insertion_comm (n : ℕ) (x y z : Space d) : insertion n x y z = insertion n y x z := add_comm _ _

/-- `C_n(x,x) = t_n`: the insertion at `x` has the value `t_n` there. -/
theorem insertion_self (n : ℕ) (x y : Space d) : insertion n x y x = bandTime n + bandCov (ballKernel d) 0 n x y := by rw [insertion, bandCov_self_ball]

/-- `B_j(β;x,y,U)` is the least upper bound of a nonempty bounded set of heights. -/
theorem insertedHeight_isLUB {f : Space d → ℝ} (hf : Continuous f) (β : ℝ) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (j : ℕ) :
    IsLUB (height (fun z => f z + β * insertion j x y z) '' pathsBetween {x} {y} U) (insertedHeight β x y U j f) := by
  have hg : Continuous fun z => f z + β * insertion j x y z := hf.add (continuous_const.mul (continuous_insertion j x y))
  refine isLUB_csSup ?_ ⟨f x + β * insertion j x y x, ?_⟩
  · have := (hU.isConnected_iff_isPathConnected.1 hUc).joinedIn x hx y hy
    exact ⟨_, this.somePath.toContinuousMap, ⟨this.somePath.source, this.somePath.target, this.somePath_mem⟩, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    have h := ST.height_le hg P 0
    have h0 : P 0 = x := hP.1
    rwa [h0] at h

theorem insertedHeight_le {f : Space d → ℝ} (hf : Continuous f) (β : ℝ) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (j : ℕ) :
    insertedHeight β x y U j f ≤ f x + β * insertion j x y x :=
  (isLUB_le_iff (insertedHeight_isLUB hf β hU hUc hx hy j)).2 (by
    rintro _ ⟨P, hP, rfl⟩
    have h := ST.height_le (hf.add (continuous_const.mul (continuous_insertion j x y)) : Continuous fun z => f z + β * insertion j x y z) P 0
    have h0 : P 0 = x := hP.1
    rwa [h0] at h)

end ThickPoints.ST2
