import ParameterizedWalk.Capacity.FKEnergy

/-!
# Minimality of the Feynman–Kac potentials and the torsion function (packet PW2-C1, bridge B2 toolkit)

For `v = G_B σ`, `σ ≥ 0` carried by `B̄_r(q)`, `r < R`, `B = B_R(q)`, with `v ≤ 1` on the support of `σ`:

* **`energy_le_of_ge_one`**: `∫_B |∇v|² ≤ ∫_B |∇φ|²` and `σ(ℝ^d) ≤ ∫_B |∇φ|²` for every `φ ∈ C¹_c(B)` with `φ ≥ 1`
  `σ`-a.e. (the Dirichlet principle for the penalised problem: `∫_B ⟨∇v, ∇(φ - v)⟩ = ∫ (φ - v) dσ ≥ 0`);
* the torsion function `ψ(x) = (R² - |x - q|²)/(2d)` (`-Δψ = 1`, `ψ = 0` on `∂B`) and
  **`integral_measureBallGreenPotential_le`**: `∫_B v ≤ R²/(2d) · σ(ℝ^d)` (an `L¹` bound replacing Poincaré's
  inequality);
* `integral_inner_gradient_eq_of_ball_of_tendsto`: the energy identity on balls of `BallEnergy`, with the support
  condition on `σ` replaced by the convergence of the cut-off right-hand sides.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Energy

variable {q : Euc d} {R : ℝ}

theorem integral_inner_gradient_eq_of_ball_of_tendsto (hR : 0 < R) {σ : Measure (Euc d)} {v w : Euc d → ℝ} (hv1 : ContDiffOn ℝ 1 v (ball q R))
    (hw1 : ContDiffOn ℝ 1 w (ball q R)) {Mv Mw K : ℝ} (hMv0 : 0 ≤ Mv) (hK0 : 0 ≤ K)
    (hMv : ∀ x ∈ ball q R, ‖gradient v x‖ ≤ Mv) (hMw : ∀ x ∈ ball q R, ‖gradient w x‖ ≤ Mw)
    (hK : ∀ x ∈ ball q R, |w x| ≤ K * (R - ‖x - q‖))
    (hweak : ∀ ψ : Euc d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball q R →
      ∫ x in ball q R, ⟪gradient v x, gradient ψ x⟫_ℝ = ∫ x, ψ x ∂σ)
    (hrhs : Tendsto (fun n : ℕ => ∫ x, shellCutoff q R n x * w x ∂σ) atTop (𝓝 (∫ x, w x ∂σ))) :
    ∫ x in ball q R, ⟪gradient v x, gradient w x⟫_ℝ = ∫ x, w x ∂σ := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_shellProfile_le
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  -- gradients are continuous on `B`
  have hcgv : ContinuousOn (gradient v) (ball q R) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      (hv1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hcgw : ContinuousOn (gradient w) (ball q R) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      (hw1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hcw : ContinuousOn w (ball q R) := hw1.continuousOn
  have hBfin : volume (ball q R) ≠ ⊤ := measure_ball_lt_top.ne
  have hint : ∀ {f : Euc d → ℝ} {M : ℝ}, ContinuousOn f (ball q R) → (∀ x ∈ ball q R, |f x| ≤ M) →
      IntegrableOn f (ball q R) := by
    intro f M hf hM
    refine Integrable.of_bound (C := M) (hf.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hM x hx
  have hgradχ : ∀ n : ℕ, Continuous (gradient (shellCutoff q R n)) := fun n =>
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      ((contDiff_shellCutoff (q := q) (R := R) (n := n) (k := 1)).continuous_fderiv (by simp))
  have hχc : ∀ n : ℕ, Continuous (shellCutoff q R n) := fun n =>
    (contDiff_shellCutoff (q := q) (R := R) (n := n) (k := 0)).continuous
  have hMw0 : ∀ x ∈ ball q R, 0 ≤ Mw := fun x hx => (norm_nonneg _).trans (hMw x hx)
  -- the two families of integrands
  have hF1c : ∀ n : ℕ, ContinuousOn (fun x => shellCutoff q R n x * ⟪gradient v x, gradient w x⟫_ℝ) (ball q R) :=
    fun n => (hχc n).continuousOn.mul (hcgv.inner hcgw)
  have hF1b : ∀ n : ℕ, ∀ x ∈ ball q R, |shellCutoff q R n x * ⟪gradient v x, gradient w x⟫_ℝ| ≤ Mv * Mw := by
    intro n x hx
    rw [abs_mul, abs_of_nonneg (shellCutoff_nonneg x)]
    calc shellCutoff q R n x * |⟪gradient v x, gradient w x⟫_ℝ| ≤ 1 * (Mv * Mw) := by
          refine mul_le_mul (shellCutoff_le_one x) ?_ (abs_nonneg _) zero_le_one
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv x hx) (hMw x hx) (norm_nonneg _) hMv0)
      _ = Mv * Mw := one_mul _
  have hF2c : ∀ n : ℕ, ContinuousOn (fun x => w x * ⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ) (ball q R) :=
    fun n => hcw.mul (hcgv.inner (hgradχ n).continuousOn)
  -- the key bound on the boundary term
  have hF2b : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ ball q R,
      |w x * ⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ| ≤ 4 * K * Mv * L := by
    intro n hn x hx
    have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
    by_cases hgt : 2 < (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2)
    · rw [gradient_shellCutoff_eq_zero hgt, inner_zero_right, mul_zero, abs_zero]
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK0) hMv0) hL0
      linarith
    · push Not at hgt
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hRx : 0 < R + ‖x - q‖ := by positivity
      have hshell : R - ‖x - q‖ ≤ 2 / (n * R) := by
        have h1 : (R - ‖x - q‖) * (R + ‖x - q‖) = R ^ 2 - ‖x - q‖ ^ 2 := by ring
        have h2 : (n : ℝ) * ((R - ‖x - q‖) * R) ≤ 2 := by
          have : (R - ‖x - q‖) * R ≤ (R - ‖x - q‖) * (R + ‖x - q‖) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - q)]) (by linarith)
          nlinarith
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hw := hK x hx
      have hgχ := norm_gradient_shellCutoff_le (q := q) (R := R) (n := n) hL x
      rw [abs_mul]
      calc |w x| * |⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ|
          ≤ (K * (2 / (n * R))) * (Mv * (2 * n * R * L)) := by
            refine mul_le_mul (hw.trans (mul_le_mul_of_nonneg_left hshell hK0)) ?_ (abs_nonneg _) (by positivity)
            refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv x hx) (hgχ.trans ?_) (norm_nonneg _) hMv0)
            have : 2 * (n : ℝ) * ‖x - q‖ ≤ 2 * n * R := by
              have := hxq.le
              have : (0 : ℝ) ≤ 2 * n := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_right this hL0
        _ = 4 * K * Mv * L := by field_simp; ring
  have hF2b' : ∀ n : ℕ, ∀ x ∈ ball q R,
      |w x * ⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ| ≤ (K * R) * (Mv * (2 * n * R * L)) := by
    intro n x hx
    have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · refine (hK x hx).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - q)]) hK0)
    · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv x hx) ?_ (norm_nonneg _) hMv0)
      refine (norm_gradient_shellCutoff_le hL x).trans (mul_le_mul_of_nonneg_right ?_ hL0)
      have : (0 : ℝ) ≤ 2 * n := by positivity
      nlinarith
  -- the cutoff identity
  have hident : ∀ n : ℕ, (∫ x in ball q R, shellCutoff q R n x * ⟪gradient v x, gradient w x⟫_ℝ) +
      (∫ x in ball q R, w x * ⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ) =
        ∫ x, shellCutoff q R n x * w x ∂σ := by
    intro n
    have hχ1 : ContDiff ℝ 1 (shellCutoff q R n) := contDiff_shellCutoff
    have hχB : tsupport (shellCutoff q R n) ⊆ ball q R := tsupport_shellCutoff_subset_ball hR
    have hψ1 := contDiff_mul_of_tsupport_subset isOpen_ball hχ1 hχB hw1
    have hψc : HasCompactSupport fun x => shellCutoff q R n x * w x := hasCompactSupport_shellCutoff.mul_right
    have hψB : tsupport (fun x => shellCutoff q R n x * w x) ⊆ ball q R := tsupport_mul_subset_left.trans hχB
    have h := hweak _ hψ1 hψc hψB
    rw [← h, ← integral_add (hint (hF1c n) (hF1b n)) (hint (hF2c n) (hF2b' n))]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
    rw [gradient_mul_of_mem isOpen_ball hχ1 hw1 hx, inner_add_right, inner_smul_right, inner_smul_right]
  -- the limits
  have hT1 : Tendsto (fun n : ℕ => ∫ x in ball q R, shellCutoff q R n x * ⟪gradient v x, gradient w x⟫_ℝ) atTop
      (𝓝 (∫ x in ball q R, ⟪gradient v x, gradient w x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Mv * Mw)
      (fun n => (hF1c n).aestronglyMeasurable isOpen_ball.measurableSet) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs]; exact hF1b n x hx
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
      have hpos : 0 < R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / (R ^ 2 - ‖x - q‖ ^ 2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with n hn
      have : 2 ≤ (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) := by
        have h2 : 2 / (R ^ 2 - ‖x - q‖ ^ 2) < n := lt_of_lt_of_le hM (by exact_mod_cast hn)
        rw [div_lt_iff₀ hpos] at h2
        linarith
      rw [shellCutoff_eq_one this, one_mul]
  have hT2 : Tendsto (fun n : ℕ => ∫ x in ball q R, w x * ⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ) atTop
      (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (ball q R)) (l := atTop)
      (F := fun n : ℕ => fun x => w x * ⟪gradient v x, gradient (shellCutoff q R n) x⟫_ℝ) (f := fun _ => 0)
      (fun _ => 4 * K * Mv * L)
      (Eventually.of_forall fun n => (hF2c n).aestronglyMeasurable isOpen_ball.measurableSet) ?_
      (integrable_const _) ?_
    · simpa using this
    · filter_upwards [eventually_ge_atTop 1] with n hn
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs]; exact hF2b n hn x hx
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
      have hpos : 0 < R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / (R ^ 2 - ‖x - q‖ ^ 2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (M + 1)] with n hn
      have : 2 < (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) := by
        have h2 : 2 / (R ^ 2 - ‖x - q‖ ^ 2) < n := by
          refine lt_of_lt_of_le hM ?_
          have : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn
          linarith
        rw [div_lt_iff₀ hpos] at h2
        linarith
      rw [gradient_shellCutoff_eq_zero this, inner_zero_right, mul_zero]
  have hlim := hT1.add hT2
  rw [add_zero] at hlim
  refine tendsto_nhds_unique hlim ?_
  exact hrhs.congr fun n => (hident n).symm

end Energy

/-! ### The torsion function -/

/-- The torsion function of `B_R(q)`: `ψ(x) = (R² - |x - q|²)/(2d)`, `-Δψ = 1`, `ψ = 0` on `∂B`. -/
noncomputable def torsion (d : ℕ) (q : Euc d) (R : ℝ) (x : Euc d) : ℝ := (R ^ 2 - ‖x - q‖ ^ 2) / (2 * d)

section Torsion

variable {q : Euc d} {R : ℝ}

theorem contDiff_torsion {n : ℕ∞} : ContDiff ℝ n (torsion d q R) := by
  unfold torsion
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _

theorem hasFDerivAt_torsion (x : Euc d) :
    HasFDerivAt (torsion d q R) ((2 * d : ℝ)⁻¹ • (-(2 : ℝ) • innerSL ℝ (x - q))) x := by
  have h := (hasFDerivAt_sq_norm_sub_comp (-1) (R ^ 2) q x).const_mul (2 * d : ℝ)⁻¹
  have hfun : torsion d q R = fun y => (2 * d : ℝ)⁻¹ * (-1 * ‖y - q‖ ^ 2 + R ^ 2) := by
    funext y; unfold torsion; ring
  rw [hfun]
  refine h.congr_fderiv ?_
  rw [show (2 * (-1 : ℝ)) = -(2 : ℝ) by ring]

theorem norm_gradient_torsion (hd : 1 ≤ d) (x : Euc d) : ‖gradient (torsion d q R) x‖ = ‖x - q‖ / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show ‖gradient (torsion d q R) x‖ = ‖fderiv ℝ (torsion d q R) x‖ by simp [gradient],
    (hasFDerivAt_torsion x).fderiv, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_two, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
  field_simp

/-- `∇ψ = -(2d)⁻¹ ∇|· - q|²`. -/
theorem gradient_torsion_eq (x : Euc d) :
    gradient (torsion d q R) x = (-(2 * d : ℝ)⁻¹) • gradient (fun y : Euc d => ‖y - q‖ ^ 2) x := by
  have hg : HasFDerivAt (fun y : Euc d => ‖y - q‖ ^ 2) ((2 * (1 : ℝ)) • innerSL ℝ (x - q)) x := by
    have := hasFDerivAt_sq_norm_sub_comp (1 : ℝ) 0 q x
    simpa using this
  rw [gradient, gradient, (hasFDerivAt_torsion x).fderiv, hg.fderiv, map_smul, map_smul, map_smul]
  simp only [smul_smul]
  congr 1
  ring

/-- **The weak equation of the torsion function**: `∫_B ⟨∇ψ, ∇φ⟩ = ∫_B φ` for `φ ∈ C¹_c(B)`. -/
theorem integral_inner_gradient_torsion (hd : 1 ≤ d) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x in ball q R, ⟪gradient (torsion d q R) x, gradient φ x⟫_ℝ = ∫ x, φ x ∂(volume.restrict (ball q R)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hg2 : ContDiff ℝ 2 (fun y : Euc d => ‖y - q‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hparts := integral_mul_laplacian_eq_neg_integral_inner_of_compactSupport hφ hφc hg2
  simp only [laplacian_norm_sub_sq] at hparts
  have hoff : ∀ x ∉ ball q R, ⟪gradient (torsion d q R) x, gradient φ x⟫_ℝ = 0 := fun x hx => by
    rw [gradient_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), inner_zero_right]
  have hoffφ : ∀ x ∉ ball q R, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφB h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff, setIntegral_eq_integral_of_forall_compl_eq_zero hoffφ]
  simp only [gradient_torsion_eq, inner_smul_left, RCLike.conj_to_real]
  rw [integral_const_mul]
  have hcomm : ∫ x, ⟪gradient (fun y : Euc d => ‖y - q‖ ^ 2) x, gradient φ x⟫_ℝ =
      ∫ x, ⟪gradient φ x, gradient (fun y : Euc d => ‖y - q‖ ^ 2) x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  have hint : ∫ x, φ x * (2 * (d : ℝ)) = (2 * d) * ∫ x, φ x := by rw [integral_mul_const, mul_comm]
  rw [hint] at hparts
  rw [hcomm, show ∫ x, ⟪gradient φ x, gradient (fun y : Euc d => ‖y - q‖ ^ 2) x⟫_ℝ = -((2 * d) * ∫ x, φ x) by
    linarith]
  field_simp

theorem abs_torsion_le (hR : 0 < R) {x : Euc d} (hd : 1 ≤ d) (hx : x ∈ ball q R) :
    |torsion d q R x| ≤ (R / d) * (R - ‖x - q‖) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
  unfold torsion
  have hnn : 0 ≤ (R ^ 2 - ‖x - q‖ ^ 2) / (2 * d) := div_nonneg (by nlinarith [norm_nonneg (x - q)]) (by positivity)
  rw [abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
  have : R ^ 2 - ‖x - q‖ ^ 2 = (R - ‖x - q‖) * (R + ‖x - q‖) := by ring
  rw [this]
  have h1 : R + ‖x - q‖ ≤ 2 * R := by linarith
  have h2 : 0 ≤ R - ‖x - q‖ := by linarith
  calc (R - ‖x - q‖) * (R + ‖x - q‖) ≤ (R - ‖x - q‖) * (2 * R) := mul_le_mul_of_nonneg_left h1 h2
    _ = R / d * (R - ‖x - q‖) * (2 * d) := by field_simp

theorem torsion_le {x : Euc d} (hd : 1 ≤ d) : torsion d q R x ≤ R ^ 2 / (2 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold torsion
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (x - q)]) (by positivity)

end Torsion

/-! ### Bounds for Green potentials of measures carried by a smaller ball -/

section Potential

variable {q : Euc d} {R r δ A : ℝ} {σ : Measure (Euc d)}
variable (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) [IsFiniteMeasure σ]
  (hσ : HasDecayBound (σ.restrict (ball q R)) δ A) (hrR : r < R) (hσr : σ (closedBall q r)ᶜ = 0)
include hd hR hδ0 hδ1 hA hσ hrR hσr

omit hδ0 [IsFiniteMeasure σ] hσ hrR hσr in
theorem measureBallGreenConst_nonneg' : 0 ≤ measureBallGreenConst d δ A R := by
  unfold measureBallGreenConst
  have : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg
    (Real.rpow_nonneg (by norm_num) _) hA) (by linarith)) (Real.rpow_nonneg (by positivity) _))
    (unitSphereArea_pos (by omega)).le)

/-- **`L¹` bound** `∫_B G_Bσ ≤ R²/(2d) σ(ℝ^d)` (via the torsion function). -/
theorem integral_measureBallGreenPotential_le :
    ∫ x in ball q R, measureBallGreenPotential d q R σ x ≤ R ^ 2 / (2 * d) * σ.real univ := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set v := measureBallGreenPotential d q R σ
  have hv1 := (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
  obtain ⟨Mv, hMv0, hMv⟩ := exists_norm_gradient_measureBallGreenPotential_le hd hR hδ0 hδ1 hA hσ hrR hσr
  have hK0 := measureBallGreenConst_nonneg' hd hR hδ1 hA
  have hvK : ∀ x ∈ ball q R, |v x| ≤ measureBallGreenConst d δ A R * (R - ‖x - q‖) := fun x hx =>
    abs_measureBallGreenPotential_le hd hR hδ1 hA hσ (ball_subset_closedBall hx)
  have hψ1 : ContDiffOn ℝ 1 (torsion d q R) (ball q R) := contDiff_torsion.contDiffOn
  have hψg : ∀ x ∈ ball q R, ‖gradient (torsion d q R) x‖ ≤ R / d := fun x hx => by
    rw [norm_gradient_torsion hd1]
    have : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
    exact div_le_div_of_nonneg_right this.le hd0.le
  -- (a) `∫_B ⟨∇ψ, ∇v⟩ = ∫_B v`
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ha := integral_inner_gradient_eq_of_ball_of_tendsto (v := torsion d q R) (w := v)
    (σ := volume.restrict (ball q R)) hR hψ1 hv1 (by positivity) hK0 hψg hMv hvK
    (fun φ hφ hφc hφB => integral_inner_gradient_torsion hd1 hφ hφc hφB) ?_
  · -- (b) `∫_B ⟨∇v, ∇ψ⟩ = ∫ ψ dσ`
    have hb := integral_inner_gradient_eq_of_ball hR hrR hσr hv1 hψ1 hMv0 (by positivity : (0 : ℝ) ≤ R / d)
      hMv hψg (fun x hx => abs_torsion_le hR hd1 hx) (fun φ hφ hφc hφB => by
        have h := (isWeakSolution_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).of_contDiff_one isOpen_ball hv1
          (fun K _ _ => by simp) (fun K _ _ => measure_lt_top σ K) (fun K _ _ => by simp) hφ hφc hφB
        simpa using h)
    have hsymm : ∫ x in ball q R, ⟪gradient (torsion d q R) x, gradient v x⟫_ℝ =
        ∫ x in ball q R, ⟪gradient v x, gradient (torsion d q R) x⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
    rw [hsymm, hb] at ha
    rw [← ha]
    have hae : ∀ᵐ x ∂σ, x ∈ closedBall q r := by rw [ae_iff]; exact hσr
    calc ∫ x, torsion d q R x ∂σ ≤ ∫ _x, R ^ 2 / (2 * d) ∂σ :=
          integral_mono (Integrable.of_bound (C := R ^ 2 / (2 * d))
            (contDiff_torsion (n := 0)).continuous.aestronglyMeasurable (by
              filter_upwards [hae] with x hx
              have hxB : x ∈ ball q R := closedBall_subset_ball hrR hx
              rw [Real.norm_eq_abs, abs_of_nonneg (by
                have := abs_torsion_le hR hd1 hxB
                unfold torsion
                have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hxB
                exact div_nonneg (by nlinarith [norm_nonneg (x - q)]) (by positivity))]
              exact torsion_le hd1)) (integrable_const _) fun x => torsion_le hd1
      _ = R ^ 2 / (2 * d) * σ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  · -- the right-hand side converges
    refine tendsto_integral_of_dominated_convergence (fun _ => measureBallGreenConst d δ A R * R)
      (fun n => (((contDiff_shellCutoff (q := q) (R := R) (n := n) (k := 0)).continuous.continuousOn.mul
        hv1.continuousOn).aestronglyMeasurable isOpen_ball.measurableSet)) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shellCutoff_nonneg x)]
      have h1 := hvK x hx
      have h2 : measureBallGreenConst d δ A R * (R - ‖x - q‖) ≤ measureBallGreenConst d δ A R * R :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - q)]) hK0
      calc shellCutoff q R n x * |v x| ≤ 1 * |v x| :=
            mul_le_mul_of_nonneg_right (shellCutoff_le_one x) (abs_nonneg _)
        _ ≤ measureBallGreenConst d δ A R * R := by rw [one_mul]; exact h1.trans h2
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
      have hpos : 0 < R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / (R ^ 2 - ‖x - q‖ ^ 2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with n hn
      have : 2 ≤ (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) := by
        have h2 : 2 / (R ^ 2 - ‖x - q‖ ^ 2) < n := lt_of_lt_of_le hM (by exact_mod_cast hn)
        rw [div_lt_iff₀ hpos] at h2
        linarith
      rw [shellCutoff_eq_one this, one_mul]

/-- **Minimality** (the penalised Dirichlet principle): if `G_Bσ ≤ 1` `σ`-a.e. and `φ ∈ C¹_c(B)` is `≥ 1` `σ`-a.e., then
`∫_B |∇G_Bσ|² ≤ ∫_B |∇φ|²` and `σ(ℝ^d) ≤ ∫_B |∇φ|²`. -/
theorem energy_le_of_ge_one (hv1 : ∀ᵐ x ∂σ, measureBallGreenPotential d q R σ x ≤ 1) {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) (hφ1 : ∀ᵐ x ∂σ, 1 ≤ φ x) :
    (∫ x in ball q R, ‖gradient (measureBallGreenPotential d q R σ) x‖ ^ 2) ≤
        ∫ x in ball q R, ‖gradient φ x‖ ^ 2 ∧
      σ.real univ ≤ ∫ x in ball q R, ‖gradient φ x‖ ^ 2 := by
  set v := measureBallGreenPotential d q R σ
  have hvC1 := (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
  obtain ⟨Mv, hMv0, hMv⟩ := exists_norm_gradient_measureBallGreenPotential_le hd hR hδ0 hδ1 hA hσ hrR hσr
  have hcgv : ContinuousOn (gradient v) (ball q R) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      (hvC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hcgφ : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨Mφ, hMφ⟩ := hcgφ.norm.bounded_above_of_compact_support (hφc.mono' fun x hx => by
    by_contra hmem
    exact hx (by simp [gradient_eq_zero_of_notMem_tsupport hmem]))
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hintB : ∀ {F : Euc d → ℝ} {M : ℝ}, ContinuousOn F (ball q R) → (∀ x ∈ ball q R, |F x| ≤ M) →
      IntegrableOn F (ball q R) := by
    intro F M hF hM
    refine Integrable.of_bound (C := M) (hF.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs]; exact hM x hx
  have hMφ' : ∀ x, ‖gradient φ x‖ ≤ Mφ := fun x => by simpa using hMφ x
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ' 0)
  have hi1 : IntegrableOn (fun x => ‖gradient φ x‖ ^ 2) (ball q R) :=
    hintB (hcgφ.norm.pow 2).continuousOn fun x _ => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hMφ' x) 2
  have hi2 : IntegrableOn (fun x => 2 * ⟪gradient φ x, gradient v x⟫_ℝ) (ball q R) :=
    hintB (continuousOn_const.mul (hcgφ.continuousOn.inner hcgv)) fun x hx => by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hMφ' x) (hMv x hx) (norm_nonneg _) hMφ0)) (by norm_num)
  have hi3 : IntegrableOn (fun x => ‖gradient v x‖ ^ 2) (ball q R) :=
    hintB (hcgv.norm.pow 2) fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hMv x hx) 2
  -- the three quantities
  have ha : ∫ x in ball q R, ‖gradient v x‖ ^ 2 = ∫ x, v x ∂σ := by
    have := integral_inner_gradient_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ hσ hrR hσr hσr
    simpa only [real_inner_self_eq_norm_sq] using this
  have hb : ∫ x in ball q R, ⟪gradient φ x, gradient v x⟫_ℝ = ∫ x, φ x ∂σ := by
    have h := (isWeakSolution_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).of_contDiff_one isOpen_ball hvC1
      (fun K _ _ => by simp) (fun K _ _ => measure_lt_top σ K) (fun K _ _ => by simp) hφ hφc hφB
    simp only [integral_zero_measure, add_zero, sub_zero] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  have hexp : 0 ≤ (∫ x in ball q R, ‖gradient φ x‖ ^ 2) - 2 * (∫ x in ball q R, ⟪gradient φ x, gradient v x⟫_ℝ) +
      ∫ x in ball q R, ‖gradient v x‖ ^ 2 := by
    have h0 : 0 ≤ ∫ x in ball q R, ‖gradient φ x - gradient v x‖ ^ 2 := integral_nonneg fun x => by positivity
    have hpt : ∀ x, ‖gradient φ x - gradient v x‖ ^ 2 =
        ‖gradient φ x‖ ^ 2 - 2 * ⟪gradient φ x, gradient v x⟫_ℝ + ‖gradient v x‖ ^ 2 := fun x => norm_sub_sq_real _ _
    simp only [hpt] at h0
    have hi12 : IntegrableOn (fun x => ‖gradient φ x‖ ^ 2 - 2 * ⟪gradient φ x, gradient v x⟫_ℝ) (ball q R) :=
      hi1.sub hi2
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul] at h0
    linarith
  -- comparison of the integrals against `σ`
  have hae : ∀ᵐ x ∂σ, x ∈ closedBall q r := by rw [ae_iff]; exact hσr
  have hφint : Integrable φ σ := by
    obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    exact Integrable.of_bound (C := M) hφ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have hvint : Integrable v σ := by
    have hcont := continuousOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ
    have hon : IntegrableOn v (closedBall q r) σ :=
      (hcont.mono (closedBall_subset_closedBall hrR.le)).integrableOn_compact (isCompact_closedBall q r)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon
  have hvφ : ∫ x, v x ∂σ ≤ ∫ x, φ x ∂σ := by
    refine integral_mono_ae hvint hφint ?_
    filter_upwards [hv1, hφ1] with x h1 h2
    linarith
  have hσφ : σ.real univ ≤ ∫ x, φ x ∂σ := by
    have := integral_mono_ae (integrable_const (1 : ℝ)) hφint (by filter_upwards [hφ1] with x hx; exact hx)
    simpa using this
  rw [hb, ha] at hexp
  rw [ha]
  constructor
  · linarith
  · have hav : 0 ≤ ∫ x, v x ∂σ := by
      rw [← ha]; exact integral_nonneg fun x => by positivity
    linarith

end Potential

end ParameterizedWalk
