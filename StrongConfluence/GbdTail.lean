import StrongConfluence.GbdVar
import NonposCharge.Proofs.S02PinTail
import HigherDimLQGMetric.ConvField.Regularize

/-!
# The Gaussian bounds, part 3: Gaussian tails on one cube, with constants which do not depend on the setup

* `sup_g_tail`: for `sup |g|` on a cube
* `sup_diff_tail`: for `sup_y |h_1(y) - H_1(y)|` on the unit cube. In the coordinates `z + r·` this is `sup |h_r - H_r|` on a cube of size `r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Gbd

variable {d : ℕ}

theorem tst_one_apply (y x : Space d) : tst 1 y x = (rho0 d).toFun (x - y) := by rw [tst_apply one_pos, one_pow, inv_one, one_mul, one_smul]

theorem exists_tst_lipschitz (d : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y y' x : Space d, |tst 1 y x - tst 1 y' x| ≤ L * ‖y - y'‖ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (rho0 d).toFun.hasCompactSupport (rho0 d).toFun.contDiff (by simp)
  refine ⟨L, L.2, fun y y' x => ?_⟩
  have h := hL.dist_le_mul (x - y) (x - y')
  rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] at h
  rwa [tst_one_apply, tst_one_apply]

/-- `y ↦ (g, ρ₀(· - y))` is continuous, for every distribution `g`. -/
theorem continuous_pair_tst (g : Distribution d) : Continuous fun y : Space d => g (tst 1 y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  let φ₀ : Test d := testAffinePull 1 y₀ (rho0 d).toFun
  obtain ⟨R, -, hR⟩ := exists_supp φ₀
  have h1 : Continuous fun y : Space d => g (testAffinePull 1 (l2b_unitProj (y - y₀)) φ₀) :=
    g.continuous.comp ((l2b_continuous_projected_translate φ₀ R hR).comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Metric.closedBall_mem_nhds y₀ one_pos] with y hy
  have h2 : ‖y - y₀‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [l2b_unitProj_eq_self h2]
  congr 1
  ext x
  rw [tst_one_apply, testAffinePull_one_apply]
  change testAffinePull 1 y₀ (rho0 d).toFun (x - (y - y₀)) = _
  rw [testAffinePull_one_apply]
  congr 1; abel

theorem mem_cbox_of_norm_le {R : ℝ} {x : Space d} (h : ‖x‖ ≤ R) : x ∈ cbox (0 : Space d) R := mem_cbox_zero.2 fun i => (HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans h

variable [NeZero d] (K : NoiseKernel d)

/-- the form of the tails on one cube -/
theorem sup_g_tail {R : ℝ} (hR : 0 ≤ R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
    P {ω | ∃ x ∈ cbox (0 : Space d) R, v < |S.g ω x|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨L, hL, h⟩ := exists_coarse_lipschitz K
  obtain ⟨c, C, hc, hC, h1⟩ := NonposCharge.Proofs.exists_sup_tail d hL hR
  refine ⟨c, C, hc, hC, fun {Ω _ P} S v hv => h1 S.whiteNoise (coarseVector K ⟨1, zero_lt_one⟩) (fun x ω => S.g ω x) S.coarse.continuous S.coarse.ae_eq (fun x _ y _ => h x y) ?_ v hv⟩
  rw [coarseVector_zero, norm_zero]; exact hL.le

theorem sup_fine_tail {R : ℝ} (hR : 0 ≤ R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
    P {ω | ∃ y ∈ cbox (0 : Space d) R, v < |S.Hfine ω (tst 1 y)|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨L, hL, h⟩ := exists_tst_lipschitz d
  obtain ⟨D, hD0, hD⟩ := exists_supp (rho0 d).toFun
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fine_bound K ⟨1, zero_lt_one⟩ (1 * D + √(d : ℝ) * R)
  set A : ℝ := C₁ * L + ‖fineVector K ⟨1, zero_lt_one⟩ (tst (d := d) 1 0)‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨c, C, hc, hC, h2⟩ := NonposCharge.Proofs.exists_sup_tail d hA0 hR
  refine ⟨c, C, hc, hC, fun {Ω _ P} S v hv => h2 S.whiteNoise (fun y => fineVector K ⟨1, zero_lt_one⟩ (tst 1 y)) (fun y ω => S.Hfine ω (tst 1 y))
    (fun ω => continuous_pair_tst _) (fun y => S.fine.ae_pairing _) (fun y hy y' hy' => ?_) ?_ v hv⟩
  · rw [← fineVector_sub_test]
    refine (h₁ _ (L * ‖y - y'‖) (by positivity) (h y y') fun x hx => ?_).trans ?_
    · change tst 1 y x - tst 1 y' x = 0
      rw [tst_supp hD one_pos (lt_of_le_of_lt (by linarith [norm_le_of_mem_cbox hR hy]) hx), tst_supp hD one_pos (lt_of_le_of_lt (by linarith [norm_le_of_mem_cbox hR hy']) hx), sub_zero]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hA]; linarith [norm_nonneg (fineVector K ⟨1, zero_lt_one⟩ (tst (d := d) 1 0))]) (norm_nonneg _)
  · rw [hA]; linarith [mul_nonneg hC₁ hL]

/-- Gaussian tail of `sup_y |h_1(y) - H_1(y)|` over the unit cube, for the unpinned field -/
theorem sup_diff_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
    P {ω | ∃ y ∈ cbox (0 : Space d) 1, v < |avg (field S ω) 1 y - S.g ω y|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨D, hD0, hD⟩ := exists_supp (rho0 d).toFun
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := sup_fine_tail K (zero_le_one (α := ℝ))
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := sup_g_tail K (show 0 ≤ 1 * D + √(d : ℝ) * 1 by positivity)
  refine ⟨min c₁ c₂ / 9, C₁ + C₂, by positivity, by positivity, fun {Ω _ P} S v hv => ?_⟩
  have hv3 : 0 ≤ v / 3 := by positivity
  have hsub : {ω | ∃ y ∈ cbox (0 : Space d) 1, v < |avg (field S ω) 1 y - S.g ω y|} ⊆
      {ω | ∃ y ∈ cbox (0 : Space d) 1, v / 3 < |S.Hfine ω (tst 1 y)|} ∪ {ω | ∃ x ∈ cbox (0 : Space d) (1 * D + √(d : ℝ) * 1), v / 3 < |S.g ω x|} := by
    rintro ω ⟨y, hy, hlt⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
    obtain ⟨a1, a2⟩ := hn
    have hyn := norm_le_of_mem_cbox zero_le_one hy
    have a3 := a2 y (mem_cbox_of_norm_le (by linarith))
    have a4 : |ofCont (S.g ω) (tst 1 y)| ≤ v / 3 := by
      rw [ofCont_apply]
      have hi : Integrable fun x : Space d => tst 1 y x * (v / 3) :=
        ((tst 1 y).continuous.integrable_of_hasCompactSupport (tst 1 y).hasCompactSupport).mul_const _
      calc |∫ x, tst 1 y x * S.g ω x| ≤ ∫ x, tst 1 y x * (v / 3) := by
            refine norm_integral_le_of_norm_le (f := fun x : Space d => tst 1 y x * S.g ω x) hi (ae_of_all _ fun x => ?_)
            rw [norm_mul, Real.norm_of_nonneg (tst_nonneg one_pos y x)]
            by_cases hx : 1 * D + ‖y‖ < ‖x‖
            · rw [tst_supp hD one_pos hx, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (a2 x (mem_cbox_of_norm_le (by linarith [not_lt.1 hx]))) (tst_nonneg one_pos y x)
        _ = v / 3 := by rw [integral_mul_const, integral_tst one_pos, one_mul]
    have e : avg (field S ω) 1 y = S.Hfine ω (tst 1 y) + ofCont (S.g ω) (tst 1 y) := by rw [avg_eq]; rfl
    rw [e] at hlt
    have a5 := abs_le.1 (a1 y hy)
    have a6 := abs_le.1 a4
    have a7 := abs_le.1 a3
    exact hlt.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  have hexp : ∀ c, min c₁ c₂ ≤ c → Real.exp (-c * (v / 3) ^ 2) ≤ Real.exp (-(min c₁ c₂ / 9) * v ^ 2) := fun c h => by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (v / 3))
    have e : -(min c₁ c₂ / 9) * v ^ 2 = -(min c₁ c₂ * (v / 3) ^ 2) := by ring
    rw [e]; linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (h₁ S _ hv3) (h₂ S _ hv3)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (hexp _ (min_le_left _ _)) hC₁.le) (mul_le_mul_of_nonneg_left (hexp _ (min_le_right _ _)) hC₂.le))

end StrongConfluence.Gbd
