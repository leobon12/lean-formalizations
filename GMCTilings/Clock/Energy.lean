import GMCTilings.Clock.Local

/-!
# The Riesz energy along a path (block E)

`rzE κ v = ‖v‖^{-κ}` in `ℝ≥0∞` (`⊤` at `v = 0`, for `κ > 0`).

* `exists_lintegral_moll_rzE_le`: `∬ ρ_ε(a - x) ρ_ε(b - y) |x - y|^{-κ} dx dy ≤ C₀ |a - b|^{-κ}`, uniformly in `ε`, for `0 ≤ κ < d`;
* `lintegral_pathKernel_rzE_le`: for `f = pathKernel ε z q`, `∬ f(x) f(y) |x - y|^{-κ} dx dy ≤ C₀ ∬_{[0,q]²} |z_s - z_u|^{-κ} ds du`;
* `ae_pathEnergy_lt_top`: for `κ < 1`, the energy of a Brownian path is finite almost surely. For `κ < 1` one coordinate of the increment suffices (T4 (5.f)); under (1.1), `α² < 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- `‖v‖^{-κ}` in `ℝ≥0∞`. -/
noncomputable def rzE (κ : ℝ) (v : Euc d) : ℝ≥0∞ := ‖v‖ₑ ^ (-κ)

theorem measurable_rzE (κ : ℝ) : Measurable (rzE κ : Euc d → ℝ≥0∞) := by
  unfold rzE
  exact measurable_enorm.pow_const _

theorem rzE_of_ne {κ : ℝ} {v : Euc d} (hv : v ≠ 0) : rzE κ v = ENNReal.ofReal (‖v‖ ^ (-κ)) := by
  unfold rzE
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hv)]

theorem ofReal_rpow_neg_le_rzE {κ : ℝ} (hκ : 0 ≤ κ) {v : Euc d} {r : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ r) :
    ENNReal.ofReal (r ^ (-κ)) ≤ rzE κ v := by
  unfold rzE
  rw [← ENNReal.ofReal_rpow_of_pos hr, ← ofReal_norm, ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hv) hκ)

/-- The bump bound. -/
theorem exists_mollTest_le_inv (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε : ℝ), 0 < ε → ∀ x y : Euc d, mollTest ε x y ≤ M * (ε ^ d)⁻¹ := by
  obtain ⟨M, hM⟩ := (continuous_rhoM (d := d)).bounded_above_of_compact_support (rhoM d).hasCompactSupport
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun ε hε x y => ?_⟩
  rw [mollTest_apply_eq hε, mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM _)) (by positivity)

theorem lintegral_ofReal_mollTest {ε : ℝ} (hε : 0 < ε) (a : Euc d) : ∫⁻ x, ENNReal.ofReal (mollTest ε a x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mollTest ε a) (ae_of_all _ fun v => mollTest_nonneg hε a v),
    integral_mollTest hε a, ENNReal.ofReal_one]

theorem measurable_ofReal_mollTest {ε : ℝ} (hε : 0 < ε) : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (mollTest ε p.1 p.2) :=
  (continuous_mollTest_uncurry hε).measurable.ennreal_ofReal

theorem measurable_ofReal_mollTest_right {ε : ℝ} (a : Euc d) : Measurable fun x : Euc d => ENNReal.ofReal (mollTest ε a x) :=
  (mollTest ε a).continuous.measurable.ennreal_ofReal

/-- One integral of the kernel against the bump, for a point within `5ε` of the centre. -/
theorem lintegral_moll_rzE_le_near (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (ε : ℝ), 0 < ε → ∀ x y : Euc d, mollTest ε x y ≤ M * (ε ^ d)⁻¹) {ε : ℝ} (hε : 0 < ε) {a y : Euc d} (hy : ‖y - a‖ ≤ 5 * ε) :
    ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y) ≤ ENNReal.ofReal (M * 10 ^ ((d : ℝ) - κ) * cBall d κ * ε ^ (-κ)) := by
  have hdim : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set B := closedBall a (5 * ε) with hB
  obtain ⟨hint, hbd⟩ := integral_ball_rz_sub_le hd hκ (ϱ := 5 * ε) (by positivity) (z := a) (y := y) hy
  have hne : ∀ᵐ x : Euc d, x - y ≠ 0 := by
    have : ∀ᵐ x : Euc d, x ≠ y := by
      rw [ae_iff]
      simpa using ae_ne_of_singleton hd y
    filter_upwards [this] with x hx
    exact sub_ne_zero.2 hx
  have h1 : ∫⁻ x in B, rzE κ (x - y) = ENNReal.ofReal (∫ x in B, rz κ (x - y)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => rz_nonneg κ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hne] with x hx
    rw [rzE_of_ne hx]
    rfl
  have hcb := cBall_nonneg d κ
  calc ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y)
      ≤ ∫⁻ x, B.indicator (fun x => ENNReal.ofReal (M * (ε ^ d)⁻¹) * rzE κ (x - y)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx]
          gcongr
          exact hM ε hε a x
        · rw [indicator_of_notMem hx, mollTest_eq_zero hε, ENNReal.ofReal_zero, zero_mul]
          rw [hB, mem_closedBall, dist_eq_norm, not_le] at hx
          have : ε ≤ 5 * ε := by linarith
          exact this.trans hx.le
    _ = ENNReal.ofReal (M * (ε ^ d)⁻¹) * ∫⁻ x in B, rzE κ (x - y) := by
        rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul]
        exact (measurable_rzE κ).comp (measurable_id.sub_const y)
    _ ≤ ENNReal.ofReal (M * (ε ^ d)⁻¹) * ENNReal.ofReal ((2 * (5 * ε)) ^ ((d : ℝ) - κ) * cBall d κ) := by
        rw [h1]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : (2 * (5 * ε)) ^ ((d : ℝ) - κ) = 10 ^ ((d : ℝ) - κ) * ε ^ ((d : ℝ) - κ) := by
          rw [← mul_assoc, Real.mul_rpow (by norm_num) hε.le]
          norm_num
        have e2 : ε ^ ((d : ℝ) - κ) = ε ^ d * ε ^ (-κ) := by
          rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_natCast]
        rw [e1, e2]
        have : ε ^ d ≠ 0 := by positivity
        field_simp

/-- **The double integral of the Riesz kernel against two bumps.** -/
theorem exists_lintegral_moll_rzE_le (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ a b : Euc d,
      ∫⁻ y, ENNReal.ofReal (mollTest ε b y) * ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y) ≤ ENNReal.ofReal C₀ * rzE κ (a - b) := by
  obtain ⟨M, hM0, hM⟩ := exists_mollTest_le_inv d
  have hcb := cBall_nonneg d κ
  set C₁ : ℝ := M * 10 ^ ((d : ℝ) - κ) * cBall d κ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 ^ κ + C₁ * 4 ^ κ, by positivity, fun ε hε a b => ?_⟩
  by_cases hab : 4 * ε ≤ ‖a - b‖
  · -- far: the kernel is comparable to its value at `a - b`
    have hab0 : a - b ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hab)
    have hinner : ∀ y, ENNReal.ofReal (mollTest ε b y) * ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y) ≤
        ENNReal.ofReal (mollTest ε b y) * (ENNReal.ofReal (2 ^ κ) * rzE κ (a - b)) := by
      intro y
      by_cases hy : ε ≤ ‖y - b‖
      · rw [mollTest_eq_zero hε hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
      rw [not_le] at hy
      gcongr
      calc ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y)
          ≤ ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * (ENNReal.ofReal (2 ^ κ) * rzE κ (a - b)) := by
            refine lintegral_mono fun x => ?_
            by_cases hx : ε ≤ ‖x - a‖
            · rw [mollTest_eq_zero hε hx, ENNReal.ofReal_zero, zero_mul, zero_mul]
            rw [not_le] at hx
            gcongr
            have hnorm : ‖a - b‖ / 2 ≤ ‖x - y‖ := by
              have h1 : a - b = (a - x) + (x - y) + (y - b) := by abel
              have h2 : ‖a - b‖ ≤ ‖a - x‖ + ‖x - y‖ + ‖y - b‖ := by
                rw [h1]
                exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
              rw [norm_sub_rev a x] at h2
              linarith
            have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 hab0
            have hxy : x - y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hnorm)
            rw [rzE_of_ne hxy, rzE_of_ne hab0, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 : ‖x - y‖ ^ (-κ) ≤ (‖a - b‖ / 2) ^ (-κ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hnorm (by linarith)
            refine h3.trans (le_of_eq ?_)
            rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
        _ = _ := by
            rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_), lintegral_ofReal_mollTest hε, one_mul]
            rw [rzE_of_ne hab0]
            exact ENNReal.ofReal_ne_top
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε b y) * (ENNReal.ofReal (2 ^ κ) * rzE κ (a - b)) := lintegral_mono hinner
      _ = ENNReal.ofReal (2 ^ κ) * rzE κ (a - b) := by
          rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right b), lintegral_ofReal_mollTest hε, one_mul]
      _ ≤ _ := by
          gcongr
          simp only [le_add_iff_nonneg_right]
          positivity
  · -- near
    rw [not_le] at hab
    have hlow : ENNReal.ofReal ((4 * ε) ^ (-κ)) ≤ rzE κ (a - b) := ofReal_rpow_neg_le_rzE hκ0 (by positivity) hab.le
    have hinner : ∀ y, ENNReal.ofReal (mollTest ε b y) * ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y) ≤
        ENNReal.ofReal (mollTest ε b y) * ENNReal.ofReal (C₁ * ε ^ (-κ)) := by
      intro y
      by_cases hy : ε ≤ ‖y - b‖
      · rw [mollTest_eq_zero hε hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
      rw [not_le] at hy
      gcongr
      refine lintegral_moll_rzE_le_near hd hκ hM0 hM hε ?_
      have h1 : y - a = (y - b) + (b - a) := by abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev b a]
      linarith
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε b y) * ENNReal.ofReal (C₁ * ε ^ (-κ)) := lintegral_mono hinner
      _ = ENNReal.ofReal (C₁ * ε ^ (-κ)) := by
          rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right b), lintegral_ofReal_mollTest hε, one_mul]
      _ = ENNReal.ofReal (C₁ * 4 ^ κ) * ENNReal.ofReal ((4 * ε) ^ (-κ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hε.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
          field_simp
      _ ≤ ENNReal.ofReal (2 ^ κ + C₁ * 4 ^ κ) * rzE κ (a - b) := by
          gcongr
          simp only [le_add_iff_nonneg_left]
          positivity

/-! ### The energy of a path -/

/-- `∬_{[0,q]²} |z_s - z_u|^{-κ} ds du`. -/
noncomputable def pathEnergy (κ : ℝ) (z : BrownianPath d) (q : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioc (0 : ℝ) q, ∫⁻ s in Set.Ioc (0 : ℝ) q, rzE κ (z s.toNNReal - z u.toNNReal)

theorem continuous_path_toNNReal (z : BrownianPath d) : Continuous fun s : ℝ => z s.toNNReal :=
  z.continuous.comp continuous_real_toNNReal

theorem ofReal_pathKernel {ε : ℝ} (hε : 0 < ε) (z : BrownianPath d) (q : ℝ≥0) (y : Euc d) :
    ENNReal.ofReal (pathKernel ε z q y) = ∫⁻ s in Set.Ioc (0 : ℝ) q, ENNReal.ofReal (mollTest ε (z s.toNNReal) y) := by
  unfold pathKernel
  rw [intervalIntegral.integral_of_le q.coe_nonneg]
  have hc : Continuous fun s : ℝ => (mollTest ε (z s.toNNReal) y : ℝ) :=
    (continuous_mollTest_path hε z).comp (continuous_id.prodMk continuous_const)
  exact ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc) (ae_of_all _ fun s => mollTest_nonneg hε _ _)

/-- The Tonelli computation, for an abstract kernel. -/
theorem lintegral_mixture_le {A : ℝ → Euc d → ℝ≥0∞} (hA : Measurable fun p : ℝ × Euc d => A p.1 p.2) {m : Measure ℝ} [SFinite m]
    {K : Euc d → ℝ≥0∞} (hK : Measurable K) {B : ℝ → ℝ → ℝ≥0∞} (hB : ∀ u s, ∫⁻ y, A u y * ∫⁻ x, A s x * K (x - y) ≤ B u s) :
    ∫⁻ y, (∫⁻ u, A u y ∂m) * ∫⁻ x, (∫⁻ s, A s x ∂m) * K (x - y) ≤ ∫⁻ u, ∫⁻ s, B u s ∂m ∂m := by
  set H : ℝ → Euc d → ℝ≥0∞ := fun s y => ∫⁻ x, A s x * K (x - y) with hH
  have hAy : ∀ y, Measurable fun u => A u y := fun y => hA.comp (measurable_id.prodMk measurable_const)
  have hHm : Measurable fun p : ℝ × Euc d => H p.1 p.2 := by
    have h1 : Measurable fun r : (ℝ × Euc d) × Euc d => A r.1.1 r.2 * K (r.2 - r.1.2) :=
      (hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hK.comp (measurable_snd.sub (measurable_snd.comp measurable_fst)))
    exact h1.lintegral_prod_right'
  have hinner : ∀ y, ∫⁻ x, (∫⁻ s, A s x ∂m) * K (x - y) = ∫⁻ s, H s y ∂m := by
    intro y
    have hsw : ∀ x, (∫⁻ s, A s x ∂m) * K (x - y) = ∫⁻ s, A s x * K (x - y) ∂m := fun x =>
      (lintegral_mul_const _ (hAy x)).symm
    simp_rw [hsw]
    refine lintegral_lintegral_swap ?_
    have h1 : Measurable fun r : Euc d × ℝ => A r.2 r.1 * K (r.1 - y) :=
      (hA.comp measurable_swap).mul (hK.comp (measurable_fst.sub_const y))
    exact h1.aemeasurable
  simp_rw [hinner]
  have hHy : ∀ y, Measurable fun s => H s y := fun y => hHm.comp (measurable_id.prodMk measurable_const)
  calc ∫⁻ y, (∫⁻ u, A u y ∂m) * ∫⁻ s, H s y ∂m
      = ∫⁻ y, ∫⁻ u, A u y * ∫⁻ s, H s y ∂m ∂m := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ (hAy y)]
    _ = ∫⁻ u, (∫⁻ y, A u y * ∫⁻ s, H s y ∂m) ∂m := by
        refine lintegral_lintegral_swap ?_
        have h2 : Measurable fun y => ∫⁻ s, H s y ∂m := (hHm.comp measurable_swap).lintegral_prod_right'
        have h1 : Measurable fun r : Euc d × ℝ => A r.2 r.1 * ∫⁻ s, H s r.1 ∂m :=
          (hA.comp measurable_swap).mul (h2.comp measurable_fst)
        exact h1.aemeasurable
    _ = ∫⁻ u, (∫⁻ y, ∫⁻ s, A u y * H s y ∂m) ∂m := by
        refine lintegral_congr fun u => lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ (hHy y)]
    _ = ∫⁻ u, (∫⁻ s, ∫⁻ y, A u y * H s y ∂volume ∂m) ∂m := by
        refine lintegral_congr fun u => ?_
        refine lintegral_lintegral_swap ?_
        have h1 : Measurable fun r : Euc d × ℝ => A u r.1 * H r.2 r.1 :=
          (hA.comp (measurable_const.prodMk measurable_fst)).mul (hHm.comp measurable_swap)
        exact h1.aemeasurable
    _ ≤ ∫⁻ u, ∫⁻ s, B u s ∂m ∂m := lintegral_mono fun u => lintegral_mono fun s => hB u s

theorem measurable_rzE_path (κ : ℝ) (z : BrownianPath d) : Measurable fun p : ℝ × ℝ => rzE κ (z p.2.toNNReal - z p.1.toNNReal) := by
  have hc : Continuous fun p : ℝ × ℝ => z p.2.toNNReal - z p.1.toNNReal :=
    ((continuous_path_toNNReal z).comp continuous_snd).sub ((continuous_path_toNNReal z).comp continuous_fst)
  exact (measurable_rzE κ).comp hc.measurable

theorem measurable_rzE_path_right (κ : ℝ) (z : BrownianPath d) (u : ℝ) : Measurable fun s : ℝ => rzE κ (z s.toNNReal - z u.toNNReal) :=
  (measurable_rzE κ).comp ((continuous_path_toNNReal z).sub continuous_const).measurable

theorem measurable_rzE_path_integral (κ : ℝ) (z : BrownianPath d) (q : ℝ≥0) :
    Measurable fun u : ℝ => ∫⁻ s in Set.Ioc (0 : ℝ) q, rzE κ (z s.toNNReal - z u.toNNReal) :=
  (measurable_rzE_path κ z).lintegral_prod_right'

/-- The kernel of the path, in `ℝ≥0∞`. -/
noncomputable def mollKer (ε : ℝ) (z : BrownianPath d) (s : ℝ) (y : Euc d) : ℝ≥0∞ := ENNReal.ofReal (mollTest ε (z s.toNNReal) y)

/-- **The energy of the kernel is bounded by the energy of the path.** -/
theorem lintegral_pathKernel_rzE_le {κ C₀ : ℝ}
    (hC₀ : ∀ ε : ℝ, 0 < ε → ∀ a b : Euc d,
      ∫⁻ y, ENNReal.ofReal (mollTest ε b y) * ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - y) ≤ ENNReal.ofReal C₀ * rzE κ (a - b))
    {ε : ℝ} (hε : 0 < ε) (z : BrownianPath d) (q : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (pathKernel ε z q y) * ∫⁻ x, ENNReal.ofReal (pathKernel ε z q x) * rzE κ (x - y) ≤
      ENNReal.ofReal C₀ * pathEnergy κ z q := by
  have hA : Measurable fun p : ℝ × Euc d => mollKer ε z p.1 p.2 := by
    unfold mollKer
    exact (continuous_mollTest_path hε z).measurable.ennreal_ofReal
  have hB : ∀ u s, ∫⁻ y, mollKer ε z u y * ∫⁻ x, mollKer ε z s x * rzE κ (x - y) ≤ ENNReal.ofReal C₀ * rzE κ (z s.toNNReal - z u.toNNReal) := by
    intro u s
    unfold mollKer
    exact hC₀ ε hε _ _
  have hmix := lintegral_mixture_le (A := mollKer ε z) hA (m := volume.restrict (Set.Ioc (0 : ℝ) q)) (K := rzE κ) (measurable_rzE κ) hB
  have e : ∀ y, ENNReal.ofReal (pathKernel ε z q y) = ∫⁻ u in Set.Ioc (0 : ℝ) q, mollKer ε z u y := by
    intro y
    unfold mollKer
    exact ofReal_pathKernel hε z q y
  simp_rw [e]
  refine hmix.trans (le_of_eq ?_)
  calc ∫⁻ u in Set.Ioc (0 : ℝ) q, ∫⁻ s in Set.Ioc (0 : ℝ) q, ENNReal.ofReal C₀ * rzE κ (z s.toNNReal - z u.toNNReal)
      = ∫⁻ u in Set.Ioc (0 : ℝ) q, ENNReal.ofReal C₀ * ∫⁻ s in Set.Ioc (0 : ℝ) q, rzE κ (z s.toNNReal - z u.toNNReal) :=
        lintegral_congr fun u => lintegral_const_mul _ (measurable_rzE_path_right κ z u)
    _ = ENNReal.ofReal C₀ * pathEnergy κ z q := lintegral_const_mul _ (measurable_rzE_path_integral κ z q)

/-! ### The expected energy of a Brownian path -/

theorem lintegral_enorm_rpow_neg_lt_top {b : ℝ} (hb : b < 1) (a : ℝ) :
    ∫⁻ v in Set.Ioc (-a) a, ‖v‖ₑ ^ (-b) < ⊤ := by
  have hm : Measurable fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-b) := measurable_enorm.pow_const _
  have hpos : ∀ c : ℝ, ∫⁻ v in Set.Ioc (0 : ℝ) c, ‖v‖ₑ ^ (-b) < ⊤ := by
    intro c
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (-b)) volume 0 c := intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntegrableOn (fun x : ℝ => x ^ (-b)) (Set.Ioc 0 c) := by
      by_cases hc : 0 ≤ c
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1 hint
      · rw [Set.Ioc_eq_empty (by linarith)]
        exact integrableOn_empty
    have h2 : ∫⁻ v in Set.Ioc (0 : ℝ) c, ‖v‖ₑ ^ (-b) = ∫⁻ v in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (v ^ (-b)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg hv.1.le, ENNReal.ofReal_rpow_of_pos hv.1]
    rw [h2]
    exact h1.setLIntegral_lt_top
  have hneg : ∫⁻ v in Set.Ioc (-a) 0, ‖v‖ₑ ^ (-b) = ∫⁻ v in Set.Ico (0 : ℝ) a, ‖v‖ₑ ^ (-b) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_neg_eq_self (fun v : ℝ => (Set.Ico (0 : ℝ) a).indicator (fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-b)) v)]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Set.Ioc (-a) 0
    · have hv' : -v ∈ Set.Ico (0 : ℝ) a := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [indicator_of_mem hv, indicator_of_mem hv', enorm_neg]
    · have hv' : -v ∉ Set.Ico (0 : ℝ) a := fun h => hv ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hv, indicator_of_notMem hv']
  have hIco : ∫⁻ v in Set.Ico (0 : ℝ) a, ‖v‖ₑ ^ (-b) = ∫⁻ v in Set.Ioc (0 : ℝ) a, ‖v‖ₑ ^ (-b) :=
    setLIntegral_congr Ico_ae_eq_Ioc
  have hsub : Set.Ioc (-a) a ⊆ Set.Ioc (-a) 0 ∪ Set.Ioc 0 a := by
    intro v hv
    by_cases hv0 : v ≤ 0
    · exact Or.inl ⟨hv.1, hv0⟩
    · exact Or.inr ⟨not_le.1 hv0, hv.2⟩
  calc ∫⁻ v in Set.Ioc (-a) a, ‖v‖ₑ ^ (-b) ≤ ∫⁻ v in Set.Ioc (-a) 0 ∪ Set.Ioc 0 a, ‖v‖ₑ ^ (-b) := lintegral_mono_set hsub
    _ ≤ (∫⁻ v in Set.Ioc (-a) 0, ‖v‖ₑ ^ (-b)) + ∫⁻ v in Set.Ioc 0 a, ‖v‖ₑ ^ (-b) := lintegral_union_le _ _ _
    _ < ⊤ := by
        rw [hneg, hIco]
        exact ENNReal.add_lt_top.2 ⟨hpos a, hpos a⟩

/-- The negative moment of the standard Gaussian. -/
noncomputable def negMoment (κ : ℝ) : ℝ≥0∞ := ∫⁻ r, ‖r‖ₑ ^ (-κ) ∂(gaussianReal 0 1)

theorem negMoment_lt_top {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) : negMoment κ < ⊤ := by
  have hm : Measurable fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ) := measurable_enorm.pow_const _
  unfold negMoment
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm]
  set J := Set.Ioc (-1 : ℝ) 1 with hJ
  have hpdf : ∀ r, gaussianPDF 0 1 r ≤ 1 := fun r => by
    rw [gaussianPDF, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(r - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sq_nonneg (r - 0)
      push_cast
      have h3 : -(r - 0) ^ 2 / (2 * 1) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg <;> linarith
      exact h3)
    have h2 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      refine Real.one_le_sqrt.2 ?_
      push_cast
      nlinarith [Real.pi_gt_three]
    calc _ ≤ 1 * 1 := mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
      _ = 1 := by norm_num
  have hbound : ∀ r, ((gaussianPDF 0 1) * fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ)) r ≤
      J.indicator (fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ)) r + gaussianPDF 0 1 r := by
    intro r
    simp only [Pi.mul_apply]
    by_cases hr : r ∈ J
    · rw [indicator_of_mem hr]
      refine le_trans ?_ le_self_add
      calc _ ≤ 1 * (‖r‖ₑ : ℝ≥0∞) ^ (-κ) := by gcongr; exact hpdf r
        _ = _ := one_mul _
    · rw [indicator_of_notMem hr, zero_add]
      have h1 : 1 ≤ |r| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hr ⟨hlt.1, hlt.2.le⟩
      have hr0 : 0 < ‖r‖ := by
        rw [Real.norm_eq_abs]
        linarith
      have h2 : (‖r‖ₑ : ℝ≥0∞) ^ (-κ) ≤ 1 := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr0, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith))
        rwa [Real.norm_eq_abs]
      calc gaussianPDF 0 1 r * (‖r‖ₑ : ℝ≥0∞) ^ (-κ) ≤ gaussianPDF 0 1 r * 1 := by gcongr
        _ = _ := mul_one _
  have hJm : Measurable (J.indicator fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ)) := hm.indicator measurableSet_Ioc
  calc ∫⁻ r, ((gaussianPDF 0 1) * fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ)) r
      ≤ ∫⁻ r, (J.indicator (fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ)) r + gaussianPDF 0 1 r) := lintegral_mono hbound
    _ = (∫⁻ r in J, (‖r‖ₑ : ℝ≥0∞) ^ (-κ)) + 1 := by
        rw [lintegral_add_left hJm, lintegral_indicator measurableSet_Ioc, lintegral_gaussianPDF_eq_one 0 (by norm_num)]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨lintegral_enorm_rpow_neg_lt_top hκ 1, ENNReal.one_lt_top⟩

/-- The Gaussian negative moment at variance `t`. -/
theorem lintegral_gaussianReal_rpow_neg {κ : ℝ} (hκ0 : 0 ≤ κ) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ r, ‖r‖ₑ ^ (-κ) ∂(gaussianReal 0 t) = ENNReal.ofReal ((t : ℝ) ^ (-(κ / 2))) * negMoment κ := by
  have hm : Measurable fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ) := measurable_enorm.pow_const _
  have htp : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  set c : ℝ := Real.sqrt t with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 htp
  have hmap : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simp [hc, Real.sq_sqrt htp.le]
  rw [← hmap, lintegral_map hm (measurable_const_mul c)]
  unfold negMoment
  rw [← lintegral_const_mul _ hm]
  haveI : NullSingletonClass (gaussianReal 0 ((1 : ℝ≥0))) := nullSingletonClass_gaussianReal (by norm_num)
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne (gaussianReal 0 ((1 : ℝ≥0))) 0] with r hr
  have h1 : 0 < ‖c * r‖ := norm_pos_iff.2 (mul_ne_zero hc0.ne' hr)
  have h2 : 0 < ‖r‖ := norm_pos_iff.2 hr
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos h1, ENNReal.ofReal_rpow_of_pos h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [norm_mul, Real.norm_of_nonneg hc0.le, Real.mul_rpow hc0.le h2.le]
  congr 1
  rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_mul htp.le]
  congr 1
  ring

theorem measurable_eval_toNNReal : Measurable fun p : ℝ × BrownianPath d => p.2 p.1.toNNReal :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (ω : BrownianPath d) => ω s.toNNReal)
    (fun ω => continuous_path_toNNReal ω) (fun s => (continuous_eval_const s.toNNReal).measurable)

/-- The expected kernel of a Brownian increment, through one coordinate. -/
theorem lintegral_rzE_increment_le (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) {s u : ℝ≥0} (hne : s ≠ u) :
    ∫⁻ ω, rzE κ (ω s - ω u) ∂euclideanWienerLaw d ≤ ENNReal.ofReal (|(s : ℝ) - u| ^ (-(κ / 2))) * negMoment κ := by
  have hB := (isBrownianReal_euclideanWienerLaw (d := d) ⟨0, hd⟩).toIsPreBrownianReal
  have hlaw := hB.hasLaw_sub s u
  have hm : Measurable fun ω : BrownianPath d => ω s ⟨0, hd⟩ - ω u ⟨0, hd⟩ :=
    (by fun_prop : Continuous fun ω : BrownianPath d => ω s ⟨0, hd⟩ - ω u ⟨0, hd⟩).measurable
  have hf : Measurable fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-κ) := measurable_enorm.pow_const _
  have hbound : ∀ ω : BrownianPath d, rzE κ (ω s - ω u) ≤ (‖ω s ⟨0, hd⟩ - ω u ⟨0, hd⟩‖ₑ : ℝ≥0∞) ^ (-κ) := by
    intro ω
    unfold rzE
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    refine ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow ?_ hκ0)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact PiLp.norm_apply_le (ω s - ω u) ⟨0, hd⟩
  have ht : nndist (s : ℝ) (u : ℝ) ≠ 0 := by
    rw [ne_eq, nndist_eq_zero]
    exact_mod_cast hne
  calc ∫⁻ ω, rzE κ (ω s - ω u) ∂euclideanWienerLaw d
      ≤ ∫⁻ ω, (‖ω s ⟨0, hd⟩ - ω u ⟨0, hd⟩‖ₑ : ℝ≥0∞) ^ (-κ) ∂euclideanWienerLaw d := lintegral_mono hbound
    _ = ∫⁻ r, ‖r‖ₑ ^ (-κ) ∂(gaussianReal 0 (nndist (s : ℝ) (u : ℝ))) := by
        have hmap : (euclideanWienerLaw d).map (fun ω : BrownianPath d => ω s ⟨0, hd⟩ - ω u ⟨0, hd⟩) =
            gaussianReal 0 (nndist (s : ℝ) (u : ℝ)) := hlaw.map_eq
        rw [← hmap, lintegral_map hf hm]
    _ = _ := by
        rw [lintegral_gaussianReal_rpow_neg hκ0 ht]
        simp [Real.dist_eq, coe_nndist]

/-- `∫_0^q |s - u|^{-b} ds` is bounded uniformly in `u ∈ [0,q]`. -/
theorem lintegral_abs_sub_rpow_le {b : ℝ} (q : ℝ≥0) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) q) :
    ∫⁻ s in Set.Ioc (0 : ℝ) q, ENNReal.ofReal (|s - u| ^ (-b)) ≤ ∫⁻ v in Set.Ioc (-(q : ℝ)) q, ‖v‖ₑ ^ (-b) := by
  have hm : Measurable fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-b) := measurable_enorm.pow_const _
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_sub_right_eq_self (fun v : ℝ => (Set.Ioc (-(q : ℝ)) q).indicator (fun v : ℝ => (‖v‖ₑ : ℝ≥0∞) ^ (-b)) v) u]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume u] with s hs
  by_cases hmem : s ∈ Set.Ioc (0 : ℝ) q
  · have hmem' : s - u ∈ Set.Ioc (-(q : ℝ)) q := ⟨by linarith [hmem.1, hu.2], by linarith [hmem.2, hu.1]⟩
    rw [indicator_of_mem hmem, indicator_of_mem hmem']
    have hpos : 0 < ‖s - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, Real.norm_eq_abs]
  · rw [indicator_of_notMem hmem]
    exact zero_le

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {m : Measure ℝ} [SFinite m] {E : Ω → ℝ → ℝ → ℝ≥0∞}

theorem measurable_lintegral_lintegral (hE : Measurable fun p : Ω × (ℝ × ℝ) => E p.1 p.2.1 p.2.2) :
    Measurable fun ω => ∫⁻ u, ∫⁻ s, E ω u s ∂m ∂m := by
  have h2 : Measurable fun r : (Ω × ℝ) × ℝ => E r.1.1 r.1.2 r.2 :=
    hE.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 : Measurable fun p : Ω × ℝ => ∫⁻ s, E p.1 p.2 s ∂m := h2.lintegral_prod_right'
  exact h1.lintegral_prod_right'

theorem lintegral_lintegral_lintegral_swap (hE : Measurable fun p : Ω × (ℝ × ℝ) => E p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ u, ∫⁻ s, E ω u s ∂m ∂m ∂P = ∫⁻ u, ∫⁻ s, ∫⁻ ω, E ω u s ∂P ∂m ∂m := by
  have h2 : Measurable fun r : (Ω × ℝ) × ℝ => E r.1.1 r.1.2 r.2 :=
    hE.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 : Measurable fun p : Ω × ℝ => ∫⁻ s, E p.1 p.2 s ∂m := h2.lintegral_prod_right'
  rw [lintegral_lintegral_swap h1.aemeasurable]
  refine lintegral_congr fun u => ?_
  refine lintegral_lintegral_swap ?_
  have h3 : Measurable fun r : Ω × ℝ => E r.1 u r.2 := hE.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact h3.aemeasurable

end Abstract

/-- The joint measurability of the integrand of the energy. -/
theorem measurable_rzE_eval (κ : ℝ) :
    Measurable fun p : BrownianPath d × (ℝ × ℝ) => rzE κ (p.1 p.2.2.toNNReal - p.1 p.2.1.toNNReal) := by
  have h1 : Measurable fun p : BrownianPath d × (ℝ × ℝ) => p.1 p.2.2.toNNReal :=
    measurable_eval_toNNReal.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have h2 : Measurable fun p : BrownianPath d × (ℝ × ℝ) => p.1 p.2.1.toNNReal :=
    measurable_eval_toNNReal.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  exact (measurable_rzE κ).comp (h1.sub h2)

/-- **The energy of a Brownian path is finite** (T4 (5.f)), for `κ < 1`. -/
theorem ae_pathEnergy_lt_top (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) (x : Euc d) (q : ℝ≥0) :
    ∀ᵐ ω ∂euclideanWienerLaw d, pathEnergy κ (pathFrom x ω) q < ⊤ := by
  set I := Set.Ioc (0 : ℝ) q with hI
  set m : Measure ℝ := volume.restrict I with hm
  have hmeas := measurable_rzE_eval (d := d) κ
  have hen : ∀ ω : BrownianPath d, pathEnergy κ (pathFrom x ω) q = ∫⁻ u, ∫⁻ s, rzE κ (ω s.toNNReal - ω u.toNNReal) ∂m ∂m := by
    intro ω
    unfold pathEnergy
    simp only [pathFrom_apply, add_sub_add_left_eq_sub]
    rfl
  have hEm := measurable_lintegral_lintegral (m := m) (E := fun (ω : BrownianPath d) (u s : ℝ) => rzE κ (ω s.toNNReal - ω u.toNNReal)) hmeas
  set c := negMoment κ with hc
  have hcfin : c < ⊤ := negMoment_lt_top hκ0 hκ
  set c₂ := ∫⁻ v in Set.Ioc (-(q : ℝ)) q, (‖v‖ₑ : ℝ≥0∞) ^ (-(κ / 2)) with hc₂
  have hc₂fin : c₂ < ⊤ := lintegral_enorm_rpow_neg_lt_top (by linarith) _
  have hinner : ∀ u ∈ I, ∫⁻ s, ∫⁻ ω, rzE κ (ω s.toNNReal - ω u.toNNReal) ∂euclideanWienerLaw d ∂m ≤ c₂ * c := by
    intro u hu
    calc ∫⁻ s, ∫⁻ ω, rzE κ (ω s.toNNReal - ω u.toNNReal) ∂euclideanWienerLaw d ∂m
        ≤ ∫⁻ s, ENNReal.ofReal (|s - u| ^ (-(κ / 2))) * c ∂m := by
          refine lintegral_mono_ae ?_
          have hne : ∀ᵐ s ∂volume, s ≠ u := Measure.ae_ne volume u
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsu
          have hsu' : s.toNNReal ≠ u.toNNReal := fun h => hsu ((Real.toNNReal_eq_toNNReal_iff hs.1.le hu.1.le).1 h)
          have := lintegral_rzE_increment_le hd hκ0 hsu'
          rwa [Real.coe_toNNReal _ hs.1.le, Real.coe_toNNReal _ hu.1.le] at this
      _ = (∫⁻ s, ENNReal.ofReal (|s - u| ^ (-(κ / 2))) ∂m) * c := by
          rw [lintegral_mul_const]
          exact ((measurable_id.sub_const u).abs.pow_const _).ennreal_ofReal
      _ ≤ c₂ * c := by
          gcongr
          exact lintegral_abs_sub_rpow_le q hu
  have hfinite : ∫⁻ ω, ∫⁻ u, ∫⁻ s, rzE κ (ω s.toNNReal - ω u.toNNReal) ∂m ∂m ∂euclideanWienerLaw d ≠ ⊤ := by
    rw [lintegral_lintegral_lintegral_swap (E := fun (ω : BrownianPath d) (u s : ℝ) => rzE κ (ω s.toNNReal - ω u.toNNReal)) hmeas]
    have hle : ∫⁻ u, ∫⁻ s, ∫⁻ ω, rzE κ (ω s.toNNReal - ω u.toNNReal) ∂euclideanWienerLaw d ∂m ∂m ≤ ∫⁻ _, c₂ * c ∂m := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hinner u hu
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const, hm, Measure.restrict_apply_univ]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₂fin.ne hcfin.ne) ?_
    rw [hI, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have := ae_lt_top hEm hfinite
  filter_upwards [this] with ω hω
  rw [hen]
  exact hω

end GMCTilings
