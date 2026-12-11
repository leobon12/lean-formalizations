import GMCTilings.Clock.Heat
import GMCTilings.Clock.Energy

/-!
# The time integral of the heat kernel

`heatInt t v = ∫_0^t heatK s v ds`, the kernel on the right of the anchor `ae_lintegral_clock`. The bound `heatInt_le` (by `|v|^{-(d-1)}`), its continuity off `0` (`tendsto_heatInt`), the limit under the mollifier (`tendsto_moll_of_tendsto`), the single-mollifier Riesz bound `exists_lintegral_moll_rzE_le_single`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

theorem exp_neg_le_rpow {x b : ℝ} (hx : 0 < x) (hb : 0 < b) : Real.exp (-x) ≤ (x / b) ^ (-b) := by
  have hy : 0 < x / b := by positivity
  have h1 : x / b ≤ Real.exp (x / b) := by
    have := Real.add_one_le_exp (x / b)
    linarith
  have h2 : (x / b) ^ b ≤ Real.exp x := by
    calc (x / b) ^ b ≤ (Real.exp (x / b)) ^ b := Real.rpow_le_rpow hy.le h1 hb.le
      _ = Real.exp x := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
  rw [Real.exp_neg, Real.rpow_neg hy.le]
  exact inv_anti₀ (by positivity) h2

/-- The constant of the heat kernel bound. -/
noncomputable def heatC (d : ℕ) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((d : ℝ) - 1) ^ (((d : ℝ) - 1) / 2)

theorem heatC_pos (hd : 2 ≤ d) : 0 < heatC d := by
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < (d : ℝ) - 1 := by linarith
  unfold heatC
  positivity

theorem heatK_le (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) {v : Euc d} (hv : v ≠ 0) :
    heatK s v ≤ heatC d * s ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-((d : ℝ) - 1)) := by
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) - 1 := by linarith
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  set r := ‖v‖ with hrdef
  set b : ℝ := ((d : ℝ) - 1) / 2 with hb
  have hb0 : 0 < b := by positivity
  have hx : 0 < r ^ 2 / (2 * s) := by positivity
  have h1 := exp_neg_le_rpow hx hb0
  have e1 : (r ^ 2 / (2 * s) / b) = r ^ 2 / (((d : ℝ) - 1) * s) := by
    rw [hb]
    field_simp
  have e2 : (r ^ 2 / (((d : ℝ) - 1) * s)) ^ (-b) = r ^ (-((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ b * s ^ b) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((d : ℝ) - 1) * s), div_inv_eq_mul,
      Real.mul_rpow hD.le hs.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 2
    rw [hb]
    push_cast
    ring
  rw [e1, e2] at h1
  have e3 : heatK s v = (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 / (2 * s))) := by
    unfold heatK
    rw [Real.mul_rpow (by positivity) hs.le, neg_div (2 * s)]
  have e4 : s ^ (-(d : ℝ) / 2) * s ^ b = s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hs]
    congr 1
    rw [hb]
    ring
  rw [e3]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 / (2 * s)))
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * (r ^ (-((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ b * s ^ b)) := by
        gcongr
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((d : ℝ) - 1) ^ b * (s ^ (-(d : ℝ) / 2) * s ^ b) * r ^ (-((d : ℝ) - 1)) := by ring
    _ = _ := by rw [e4]; rfl

theorem rzE_zero {κ : ℝ} (hκ : 0 < κ) : rzE κ (0 : Euc d) = ⊤ := by
  unfold rzE
  rw [enorm_zero, ENNReal.zero_rpow_of_neg (by linarith)]

theorem ofReal_heatK_le (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (v : Euc d) :
    ENNReal.ofReal (heatK s v) ≤ ENNReal.ofReal (heatC d) * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * rzE ((d : ℝ) - 1) v := by
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hv : v = 0
  · subst hv
    rw [rzE_zero (by linarith), ENNReal.mul_top]
    · exact le_top
    · refine mul_ne_zero ?_ ?_
      · exact (ENNReal.ofReal_pos.2 (heatC_pos hd)).ne'
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [rzE_of_ne hv, ← ENNReal.ofReal_mul (heatC_pos hd).le, ← ENNReal.ofReal_mul (mul_nonneg (heatC_pos hd).le (by positivity))]
    exact ENNReal.ofReal_le_ofReal (heatK_le hd hs hv)

/-- The integral of `s^{-1/2}`. -/
noncomputable def halfInt (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)))

theorem halfInt_ne_top (t : ℝ≥0) : halfInt t ≠ ⊤ := by
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 hi
  exact (hi'.lintegral_lt_top).ne

theorem halfInt_mono {s t : ℝ≥0} (h : s ≤ t) : halfInt s ≤ halfInt t := by
  unfold halfInt
  exact lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast h))

/-- The time integral of the heat kernel. -/
noncomputable def heatInt (t : ℝ≥0) (v : Euc d) : ℝ≥0∞ := ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (heatK s v)

theorem measurable_heatK_uncurry : Measurable fun p : ℝ × Euc d => heatK p.1 p.2 := by
  unfold heatK
  fun_prop

theorem measurable_heatInt (t : ℝ≥0) : Measurable (heatInt t : Euc d → ℝ≥0∞) := by
  unfold heatInt
  exact (measurable_heatK_uncurry.comp measurable_swap).ennreal_ofReal.lintegral_prod_right'

theorem heatInt_le (hd : 2 ≤ d) (t : ℝ≥0) (v : Euc d) :
    heatInt t v ≤ ENNReal.ofReal (heatC d) * halfInt t * rzE ((d : ℝ) - 1) v := by
  have hm' : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) := by fun_prop
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (heatC d) * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) :=
    measurable_const.mul hm'
  unfold heatInt halfInt
  calc ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (heatK s v)
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (heatC d) * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * rzE ((d : ℝ) - 1) v :=
        setLIntegral_mono' measurableSet_Ioc fun s hs => ofReal_heatK_le hd hs.1 v
    _ = _ := by
        rw [lintegral_mul_const _ hm, lintegral_const_mul _ hm']

theorem continuous_heatK (s : ℝ) : Continuous (heatK s : Euc d → ℝ) := by
  unfold heatK
  fun_prop

/-- The time integral of the heat kernel is continuous off `0`. -/
theorem tendsto_heatInt (hd : 2 ≤ d) (t : ℝ≥0) {v₀ : Euc d} (hv : v₀ ≠ 0) : Tendsto (heatInt t) (𝓝 v₀) (𝓝 (heatInt t v₀)) := by
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < ‖v₀‖ / 2 := by have := norm_pos_iff.2 hv; positivity
  set B := ENNReal.ofReal (heatC d) * ENNReal.ofReal ((‖v₀‖ / 2) ^ (-((d : ℝ) - 1))) with hB
  have hBT : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold heatInt
  refine tendsto_lintegral_filter_of_dominated_convergence (fun s => B * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun v => ?_
    exact (measurable_heatK_uncurry.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  · have hev : ∀ᶠ v in 𝓝 v₀, ‖v₀‖ / 2 < ‖v‖ :=
      (continuous_norm.tendsto v₀).eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hv)))
    filter_upwards [hev] with v hvn
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hv0 : v ≠ 0 := norm_pos_iff.1 (hr.trans hvn)
    have h1 := heatK_le hd hs.1 hv0
    have h2 : ‖v‖ ^ (-((d : ℝ) - 1)) ≤ (‖v₀‖ / 2) ^ (-((d : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_nonpos hr hvn.le (by linarith)
    have hs0 : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs.1 _
    have hc := (heatC_pos hd).le
    rw [hB, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    calc heatC d * s ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-((d : ℝ) - 1))
        ≤ heatC d * s ^ (-(1 / 2 : ℝ)) * (‖v₀‖ / 2) ^ (-((d : ℝ) - 1)) := by gcongr
      _ = _ := by ring
  · have hm' : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) := by fun_prop
    rw [lintegral_const_mul _ hm']
    exact ENNReal.mul_ne_top hBT (halfInt_ne_top t)
  · exact ae_of_all _ fun s => ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((continuous_heatK s).tendsto v₀)

/-- Mollification at a point of continuity. -/
theorem tendsto_moll_of_tendsto {H : Euc d → ℝ≥0∞} {u : Euc d} (hc : Tendsto H (𝓝 u) (𝓝 (H u))) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (mollTest (ε k) u y) * H y) atTop (𝓝 (H u)) := by
  have hball : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ε k < η := fun η hη => hlim.eventually (gt_mem_nhds hη)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', h1, h2⟩ := exists_between ha
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 (hc.eventually (lt_mem_nhds h2))
    filter_upwards [hball η hη] with k hk
    refine h1.trans_le ?_
    calc a' = ∫⁻ y, ENNReal.ofReal (mollTest (ε k) u y) * a' := by
          rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right u), lintegral_ofReal_mollTest (hε k), one_mul]
      _ ≤ _ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : ε k ≤ ‖y - u‖
          · rw [mollTest_eq_zero (hε k) hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · rw [not_le] at hy
            gcongr
            exact (hsub (by rw [mem_ball, dist_eq_norm]; linarith : y ∈ ball u η)).le
  · obtain ⟨b', h1, h2⟩ := exists_between hb
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 (hc.eventually (gt_mem_nhds h1))
    filter_upwards [hball η hη] with k hk
    refine lt_of_le_of_lt ?_ h2
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (mollTest (ε k) u y) * b' := by
          refine lintegral_mono fun y => ?_
          by_cases hy : ε k ≤ ‖y - u‖
          · rw [mollTest_eq_zero (hε k) hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · rw [not_le] at hy
            gcongr
            exact (hsub (by rw [mem_ball, dist_eq_norm]; linarith : y ∈ ball u η)).le
      _ = b' := by
          rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right u), lintegral_ofReal_mollTest (hε k), one_mul]

/-- The single-mollifier Riesz bound. -/
theorem exists_lintegral_moll_rzE_le_single (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ a z : Euc d,
      ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - z) ≤ ENNReal.ofReal C₀ * rzE κ (a - z) := by
  obtain ⟨M, hM0, hM⟩ := exists_mollTest_le_inv d
  have hcb := cBall_nonneg d κ
  set C₁ : ℝ := M * 10 ^ ((d : ℝ) - κ) * cBall d κ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 ^ κ + C₁ * 4 ^ κ, by positivity, fun ε hε a z => ?_⟩
  by_cases hab : 4 * ε ≤ ‖a - z‖
  · have hab0 : a - z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hab)
    calc ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - z)
        ≤ ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * (ENNReal.ofReal (2 ^ κ) * rzE κ (a - z)) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : ε ≤ ‖x - a‖
          · rw [mollTest_eq_zero hε hx, ENNReal.ofReal_zero, zero_mul, zero_mul]
          rw [not_le] at hx
          gcongr
          have hnorm : ‖a - z‖ / 2 ≤ ‖x - z‖ := by
            have h1 : a - z = (a - x) + (x - z) := by abel
            have h2 : ‖a - z‖ ≤ ‖a - x‖ + ‖x - z‖ := by
              rw [h1]
              exact norm_add_le _ _
            rw [norm_sub_rev a x] at h2
            linarith
          have hpos : 0 < ‖a - z‖ := norm_pos_iff.2 hab0
          have hxy : x - z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hnorm)
          rw [rzE_of_ne hxy, rzE_of_ne hab0, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : ‖x - z‖ ^ (-κ) ≤ (‖a - z‖ / 2) ^ (-κ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnorm (by linarith)
          refine h3.trans (le_of_eq ?_)
          rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
      _ = ENNReal.ofReal (2 ^ κ) * rzE κ (a - z) := by
          rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right a), lintegral_ofReal_mollTest hε, one_mul]
      _ ≤ _ := by
          gcongr
          simp only [le_add_iff_nonneg_right]
          positivity
  · rw [not_le] at hab
    have hlow : ENNReal.ofReal ((4 * ε) ^ (-κ)) ≤ rzE κ (a - z) := ofReal_rpow_neg_le_rzE hκ0 (by positivity) hab.le
    have h1 : ∫⁻ x, ENNReal.ofReal (mollTest ε a x) * rzE κ (x - z) ≤ ENNReal.ofReal (C₁ * ε ^ (-κ)) :=
      lintegral_moll_rzE_le_near hd hκ hM0 hM hε (by rw [norm_sub_rev]; linarith)
    refine h1.trans ?_
    have e : C₁ * ε ^ (-κ) = (C₁ * 4 ^ κ) * (4 * ε) ^ (-κ) := by
      rw [Real.mul_rpow (by norm_num) hε.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      field_simp
    rw [e, ENNReal.ofReal_mul (by positivity)]
    gcongr
    simp only [le_add_iff_nonneg_left]
    positivity

end GMCTilings
