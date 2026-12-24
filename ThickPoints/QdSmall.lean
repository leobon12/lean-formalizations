import ThickPoints.QdDefs
import LQGMetric.Gaussian.FerniqueFinite
import PositiveQMetric.Prelim.E21FiniteMaxMoment

/-!
# Step M6: exponential moment of a small Gaussian family

Chaining (`LQGMetric.SupTail.integral_iSup_finVec_le`) bounds the mean of the maximum by `C_D a`, concentration (`PositiveQMetric.gaussian_max_exp_moment`) the exponential moments of the maximum by those of a Gaussian with this mean and variance `a²`.
This for `X`, `-X` and `2β`; then `e^{β M} ≤ ½(2 + ½ e^{2βM})`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ThickPoints.Qd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- One side: `E e^{u max Y} ≤ exp(u C a + u² a²/2)`, `C = 20√5 √((D+1)2)`. -/
theorem one_side {n D : ℕ} {Y : Ω → Fin (n + 1) → ℝ} (hY : HasGaussianLaw Y P) (h0 : ∀ i, ∫ ω, Y ω i ∂P = 0) (x : Fin (n + 1) → Fin D → ℝ)
    (hx : ∀ i k, |x i k| ≤ 1) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : ∀ i, ∫ ω, Y ω i ^ 2 ∂P ≤ a ^ 2)
    (hi : ∀ i j, ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P ≤ a ^ 2 * ‖x i - x j‖) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ⨆ i, Y ω i)) ∂P ≤ ENNReal.ofReal (Real.exp (u * (20 * √5 * a * √((D + 1) * 2)) + u ^ 2 * a ^ 2 / 2)) := by
  have hYi : ∀ i, AEMeasurable (fun ω => Y ω i) P := fun i => (measurable_pi_apply i).comp_aemeasurable hY.aemeasurable
  refine (PositiveQMetric.gaussian_max_exp_moment hY h0 ha (fun i => ?_) u).trans ?_
  · rw [variance_of_integral_eq_zero (hYi i) (h0 i)]; exact hv i
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hd : ∀ i j, ‖x i - x j‖ ≤ 2 := fun i j => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have h1 := abs_le.1 (hx i k); have h2 := abs_le.1 (hx j k)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have := LQGMetric.SupTail.integral_iSup_finVec_le (Nat.succ_pos n) hY h0 x ha hd hi
    have := mul_le_mul_of_nonneg_left this hu
    linarith

/-- **M6 with the maximum norm of `ℝ^D`, in every universe and for all small `a`.** -/
theorem small_family_sup (D : ℕ) (β : ℝ) (hβ : 0 ≤ β) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 ≤ a → a ≤ a₀ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {I : Type*} [Finite I] (X : I → Ω → ℝ) (x : I → Fin D → ℝ),
      HasGaussianLaw (fun ω i => X i ω) P → (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i k, |x i k| ≤ 1) →
      (∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ a ^ 2) → (∀ i j, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ a ^ 2 * ‖x i - x j‖) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |X i ω|)) ∂P ≤ 2 := by
  obtain ⟨a₀, h0, hsmall⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 ≤ a → a ≤ a₀ → Real.exp (2 * β * (20 * √5 * a * √((D + 1) * 2)) + (2 * β) ^ 2 * a ^ 2 / 2) ≤ 2 := by
    have hc : ContinuousAt (fun a : ℝ => Real.exp (2 * β * (20 * √5 * a * √((D + 1) * 2)) + (2 * β) ^ 2 * a ^ 2 / 2)) 0 := by fun_prop
    have : ∀ᶠ a : ℝ in nhds 0, Real.exp (2 * β * (20 * √5 * a * √((D + 1) * 2)) + (2 * β) ^ 2 * a ^ 2 / 2) < 2 := hc.eventually_lt_const (by norm_num)
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨e / 2, by positivity, fun a ha hae => (h ?_).le⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg ha]; linarith
  refine ⟨a₀, h0, fun a ha haa Ω _ P I _ X x hX hX0 hx hv hi => ?_⟩
  have hP := hX.isProbabilityMeasure
  cases nonempty_fintype I
  obtain hI | hI := isEmpty_or_nonempty I
  · simp
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact (e hI.some).elim0)
  let g := e.symm
  have side : ∀ q : ℝ, q ^ 2 = 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * β * ⨆ i, q * X (g i) ω)) ∂P ≤ 2 := by
    intro q hq
    let L : (I → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearMap.pi fun i => q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (g i)
    have hY : HasGaussianLaw (fun ω (i : Fin (m + 1)) => q * X (g i) ω) P := by
      have h := HasGaussianLaw.map hX L
      exact h
    refine (one_side hY (fun i => by rw [integral_const_mul, hX0, mul_zero]) (fun i => x (g i)) (fun i => hx _) ha (u := 2 * β) (by positivity) (fun i => ?_) fun i j => ?_).trans ?_
    · simpa only [mul_pow, hq, one_mul] using hv (g i)
    · simpa only [← mul_sub, mul_pow, hq, one_mul] using hi (g i) (g j)
    · exact (ENNReal.ofReal_le_ofReal (hsmall a ha haa)).trans (by simp)
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |X i ω|)) ≤
      1 + (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp (2 * β * ⨆ i, 1 * X (g i) ω)) + ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp (2 * β * ⨆ i, -1 * X (g i) ω))) := by
    intro ω
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set M := ⨆ i, |X i ω|
    set M₁ := ⨆ i, 1 * X (g i) ω
    set M₂ := ⨆ i, -1 * X (g i) ω
    have hM : M ≤ max M₁ M₂ := by
      refine ciSup_le fun i => ?_
      have b1 : 1 * X (g (e i)) ω ≤ M₁ := le_ciSup (f := fun i => 1 * X (g i) ω) (Set.finite_range _).bddAbove (e i)
      have b2 : -1 * X (g (e i)) ω ≤ M₂ := le_ciSup (f := fun i => -1 * X (g i) ω) (Set.finite_range _).bddAbove (e i)
      simp only [g, Equiv.symm_apply_apply] at b1 b2
      rcases abs_choice (X i ω) with h | h <;> rw [h]
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    have h2 : Real.exp (2 * β * M) ≤ Real.exp (2 * β * M₁) + Real.exp (2 * β * M₂) := by
      have h3 := Real.exp_pos (2 * β * M₁)
      have h4 := Real.exp_pos (2 * β * M₂)
      rcases le_max_iff.1 hM with h | h
      · have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * β)); linarith
      · have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * β)); linarith
    have h5 : Real.exp (2 * β * M) = Real.exp (β * M) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    nlinarith [sq_nonneg (Real.exp (β * M) - 2)]
  have hms : ∀ q : ℝ, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (2 * β * ⨆ i, q * X (g i) ω))) P := by
    intro q
    have : ∀ i, AEMeasurable (fun ω => X i ω) P := fun i => (measurable_pi_apply i).comp_aemeasurable hX.aemeasurable
    have h2 : AEMeasurable (fun ω => ⨆ i, q * X (g i) ω) P := AEMeasurable.iSup fun i => (this _).const_mul q
    exact ((h2.const_mul _).exp).ennreal_ofReal
  calc _ ≤ _ := lintegral_mono hpt
    _ ≤ 1 + (ENNReal.ofReal (1 / 4) * 2 + ENNReal.ofReal (1 / 4) * 2) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_add_left' ((hms 1).const_mul _),
          lintegral_const_mul'' _ (hms 1), lintegral_const_mul'' _ (hms (-1))]
        gcongr
        · exact side 1 (by norm_num)
        · exact side (-1) (by norm_num)
    _ = 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- **M6 with the Euclidean norm, in every universe and for all small `a`.** -/
theorem small_family (D : ℕ) (β : ℝ) (hβ : 0 ≤ β) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 ≤ a → a ≤ a₀ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {I : Type*} [Finite I] (X : I → Ω → ℝ) (x : I → EuclideanSpace ℝ (Fin D)),
      HasGaussianLaw (fun ω i => X i ω) P → (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i k, |x i k| ≤ 1) →
      (∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ a ^ 2) → (∀ i j, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ a ^ 2 * ‖x i - x j‖) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |X i ω|)) ∂P ≤ 2 := by
  obtain ⟨b, hb, h⟩ := small_family_sup D β hβ
  set R : ℝ := √(D + 1) with hR
  have hR1 : 1 ≤ R := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
  refine ⟨b / R, by positivity, fun a ha hab Ω _ P I _ X x hX hX0 hx hv hi => ?_⟩
  have haR : a * R ≤ b := (le_div_iff₀ (by positivity)).1 hab
  refine h (a * R) (by positivity) haR P X (fun i => WithLp.ofLp (x i)) hX hX0 hx (fun i => (hv i).trans ?_) fun i j => (hi i j).trans ?_
  · rw [mul_pow]; nlinarith [sq_nonneg a, one_le_pow₀ (n := 2) hR1]
  · have hn : ‖x i - x j‖ ≤ R * ‖WithLp.ofLp (x i) - WithLp.ofLp (x j)‖ := by
      set y := x i - x j with hy
      have hy' : WithLp.ofLp (x i) - WithLp.ofLp (x j) = WithLp.ofLp y := rfl
      rw [hy', EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc ∑ k, ‖y k‖ ^ 2 ≤ ∑ _k : Fin D, ‖WithLp.ofLp y‖ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp y) k) 2
        _ = D * ‖WithLp.ofLp y‖ ^ 2 := by simp
        _ ≤ (R * ‖WithLp.ofLp y‖) ^ 2 := by
          rw [mul_pow, hR, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ‖WithLp.ofLp y‖]
    set z := ‖WithLp.ofLp (x i) - WithLp.ofLp (x j)‖
    have hz : 0 ≤ z := norm_nonneg _
    calc a ^ 2 * ‖x i - x j‖ ≤ a ^ 2 * (R * z) := by gcongr
      _ ≤ a ^ 2 * (R ^ 2 * z) := by gcongr; nlinarith
      _ = (a * R) ^ 2 * z := by ring

/-- **M6.** -/
theorem main_M6 : StM6 := by
  intro D β hβ
  obtain ⟨a, ha, h⟩ := small_family_sup D β hβ
  refine ⟨a, ha, fun {Ω} _ P _ J X x hX h0 hx hv hi => ?_⟩
  have hL : HasGaussianLaw (fun ω i => X i ω) P := LQGMetric.SupTail.hasGaussianLaw_finVec hX id
  refine h a ha.le le_rfl P X x hL h0 hx (fun i => ?_) hi
  have hm : AEMeasurable (X i) P := (measurable_pi_apply i).comp_aemeasurable hL.aemeasurable
  rw [← variance_of_integral_eq_zero hm (h0 i)]
  exact hv i

end ThickPoints.Qd
