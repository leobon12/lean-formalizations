import ParameterizedWalk.Capacity.Caccioppoli
import ParameterizedWalk.Analysis.MeasureBallPotential

/-!
# The energy identity on a ball (packet PW2-C1, module C8 of the plan)

For `v` with `-Δv = σ` weakly in `B = B_R(q)`, `σ` carried by `B̄_r(q)`, `r < R`, `∇v` bounded on `B`, and `w ∈ C¹(B)`
with `∇w` bounded and `|w(x)| ≤ K (R - |x - q|)`:

`∫_B ⟨∇v, ∇w⟩ = ∫ w dσ`  (`integral_inner_gradient_eq_of_ball`).

Mathlib has no divergence theorem on balls, so the boundary is handled by the radial cutoffs
`χ_n(x) = ψ(n(R² - |x - q|²))` (`shellCutoff`): `|∇χ_n| ≤ 2nR sup|ψ'|` on the shell `n(R² - |x - q|²) ≤ 2`, where
`|w| ≤ 2K/(nR)`, so the boundary term `∫ w ⟨∇v, ∇χ_n⟩` is bounded and tends to `0` pointwise; dominated convergence.

For Green potentials of measures carried by `B̄_r(q)` (`measureBallGreenPotential`) the hypotheses hold
(`norm_fderiv_measureBallGreenPotential_le`: `∇v = ∇(Γ * σ) - ∇p` with the global bound for the Newtonian part and the
Lipschitz bound of the corrector part `p`).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The radial cutoffs -/

/-- `ψ(t) = smoothTransition(t - 1)`: `0` for `t ≤ 1`, `1` for `t ≥ 2`. -/
noncomputable def shellProfile (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

/-- The radial cutoff `χ_n(x) = ψ(n(R² - |x - q|²))`. -/
noncomputable def shellCutoff (q : Euc d) (R : ℝ) (n : ℕ) (x : Euc d) : ℝ :=
  shellProfile ((n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2))

theorem contDiff_shellProfile {k : ℕ∞} : ContDiff ℝ k shellProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem shellProfile_eq_one {t : ℝ} (ht : 2 ≤ t) : shellProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem shellProfile_eq_zero {t : ℝ} (ht : t ≤ 1) : shellProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem shellProfile_nonneg (t : ℝ) : 0 ≤ shellProfile t := Real.smoothTransition.nonneg _

theorem shellProfile_le_one (t : ℝ) : shellProfile t ≤ 1 := Real.smoothTransition.le_one _

/-- The derivative of `ψ` is bounded. -/
theorem exists_abs_deriv_shellProfile_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv shellProfile t| ≤ L := by
  have hc : Continuous (deriv shellProfile) :=
    (contDiff_shellProfile (k := 1)).continuous_deriv le_rfl
  have hcs : HasCompactSupport (deriv shellProfile) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 2)) fun t ht => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have : shellProfile =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using shellProfile_eq_zero hs.le
      rw [this.deriv_eq]; simp
    · have : shellProfile =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using shellProfile_eq_one hs.le
      rw [this.deriv_eq]; simp
  obtain ⟨L, hL⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨max L 0, le_max_right _ _, fun t => (by simpa using hL t : |deriv shellProfile t| ≤ L).trans (le_max_left _ _)⟩

section Cutoff

variable {q : Euc d} {R : ℝ} {n : ℕ}

theorem contDiff_shellCutoff {k : ℕ∞} : ContDiff ℝ k (shellCutoff q R n) := by
  unfold shellCutoff
  refine contDiff_shellProfile.comp (contDiff_const.mul (contDiff_const.sub ?_))
  exact (contDiff_id.sub contDiff_const).norm_sq ℝ

theorem shellCutoff_eq_one {x : Euc d} (hx : 2 ≤ (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2)) : shellCutoff q R n x = 1 :=
  shellProfile_eq_one hx

theorem shellCutoff_nonneg (x : Euc d) : 0 ≤ shellCutoff q R n x := shellProfile_nonneg _

theorem shellCutoff_le_one (x : Euc d) : shellCutoff q R n x ≤ 1 := shellProfile_le_one _

theorem tsupport_shellCutoff_subset : tsupport (shellCutoff q R n) ⊆ {x | 1 ≤ (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2)} := by
  refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (by fun_prop))
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  exact hx (shellProfile_eq_zero hlt.le)

theorem tsupport_shellCutoff_subset_ball (hR : 0 < R) : tsupport (shellCutoff q R n) ⊆ ball q R := by
  intro x hx
  have h := tsupport_shellCutoff_subset hx
  simp only [Set.mem_ofPred_eq] at h
  rw [mem_ball, dist_eq_norm]
  by_contra hge
  push Not at hge
  have : R ^ 2 - ‖x - q‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - q)]
  have : (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) this
  linarith

theorem hasCompactSupport_shellCutoff : HasCompactSupport (shellCutoff q R n) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall q |R|) (isClosed_tsupport _) fun x hx => ?_
  have h := tsupport_shellCutoff_subset hx
  simp only [Set.mem_ofPred_eq] at h
  rw [mem_closedBall, dist_eq_norm]
  by_contra hgt
  push Not at hgt
  have h1 : R ^ 2 < ‖x - q‖ ^ 2 := by
    rw [← sq_abs R]
    exact pow_lt_pow_left₀ hgt (abs_nonneg R) two_ne_zero
  have : (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
  linarith

/-- The gradient of the cutoff vanishes where `n(R² - |x - q|²) > 2`. -/
theorem gradient_shellCutoff_eq_zero {x : Euc d} (hx : 2 < (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2)) :
    gradient (shellCutoff q R n) x = 0 := by
  have h : shellCutoff q R n =ᶠ[𝓝 x] fun _ => 1 := by
    have hc : Continuous fun y : Euc d => (n : ℝ) * (R ^ 2 - ‖y - q‖ ^ 2) := by fun_prop
    filter_upwards [hc.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hx] with y hy
    exact shellCutoff_eq_one (le_of_lt hy)
  rw [gradient, h.fderiv_eq]
  simp

/-- `|∇χ_n(x)| ≤ 2 n |x - q| L`. -/
theorem norm_gradient_shellCutoff_le {L : ℝ} (hL : ∀ t, |deriv shellProfile t| ≤ L) (x : Euc d) :
    ‖gradient (shellCutoff q R n) x‖ ≤ 2 * n * ‖x - q‖ * L := by
  have hin : HasFDerivAt (fun y : Euc d => -(n : ℝ) * ‖y - q‖ ^ 2 + (n : ℝ) * R ^ 2)
      ((2 * -(n : ℝ)) • innerSL ℝ (x - q)) x :=
    hasFDerivAt_sq_norm_sub_comp (-(n : ℝ)) ((n : ℝ) * R ^ 2) q x
  have hfun : shellCutoff q R n = fun y => shellProfile (-(n : ℝ) * ‖y - q‖ ^ 2 + (n : ℝ) * R ^ 2) := by
    funext y; unfold shellCutoff; congr 1; ring
  set t₀ := -(n : ℝ) * ‖x - q‖ ^ 2 + (n : ℝ) * R ^ 2
  have hψ : HasDerivAt shellProfile (deriv shellProfile t₀) t₀ :=
    ((contDiff_shellProfile (k := 1)).differentiable (by simp) _).hasDerivAt
  have hcomp := hψ.comp_hasFDerivAt x hin
  have hfun' : (fun y : Euc d => shellProfile (-(n : ℝ) * ‖y - q‖ ^ 2 + (n : ℝ) * R ^ 2)) =
      shellProfile ∘ fun y : Euc d => -(n : ℝ) * ‖y - q‖ ^ 2 + (n : ℝ) * R ^ 2 := rfl
  rw [show ‖gradient (shellCutoff q R n) x‖ = ‖fderiv ℝ (shellCutoff q R n) x‖ by simp [gradient], hfun, hfun',
    hcomp.fderiv, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_two, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have h1 := hL t₀
  have h0 : 0 ≤ 2 * (n : ℝ) * ‖x - q‖ := by positivity
  calc |deriv shellProfile t₀| * (2 * (n : ℝ) * ‖x - q‖) ≤ L * (2 * (n : ℝ) * ‖x - q‖) :=
        mul_le_mul_of_nonneg_right h1 h0
    _ = 2 * n * ‖x - q‖ * L := by ring

end Cutoff

/-! ### The energy identity -/

section Energy

variable {q : Euc d} {R r : ℝ}

/-- **The energy identity on a ball**: if `-Δv = σ` weakly in `B = B_R(q)` (tested on `C¹_c(B)`), `σ` finite and carried by
`B̄_r(q)` (`r < R`), `∇v`, `∇w` bounded on `B`, `w ∈ C¹(B)` with `|w(x)| ≤ K (R - |x - q|)`, then
`∫_B ⟨∇v, ∇w⟩ = ∫ w dσ`. -/
theorem integral_inner_gradient_eq_of_ball (hR : 0 < R) (hr : r < R) {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (hσ : σ (closedBall q r)ᶜ = 0) {v w : Euc d → ℝ} (hv1 : ContDiffOn ℝ 1 v (ball q R))
    (hw1 : ContDiffOn ℝ 1 w (ball q R)) {Mv Mw K : ℝ} (hMv0 : 0 ≤ Mv) (hK0 : 0 ≤ K)
    (hMv : ∀ x ∈ ball q R, ‖gradient v x‖ ≤ Mv) (hMw : ∀ x ∈ ball q R, ‖gradient w x‖ ≤ Mw)
    (hK : ∀ x ∈ ball q R, |w x| ≤ K * (R - ‖x - q‖))
    (hweak : ∀ ψ : Euc d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball q R →
      ∫ x in ball q R, ⟪gradient v x, gradient ψ x⟫_ℝ = ∫ x, ψ x ∂σ) :
    ∫ x in ball q R, ⟪gradient v x, gradient w x⟫_ℝ = ∫ x, w x ∂σ := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_shellProfile_le
  obtain ⟨r', hr'0, hr'R, hσ'⟩ : ∃ r', 0 ≤ r' ∧ r' < R ∧ σ (closedBall q r')ᶜ = 0 :=
    ⟨max r 0, le_max_right _ _, max_lt hr hR,
      measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _))) hσ⟩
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
  -- eventually the right side is `∫ w dσ`
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (R ^ 2 - r' ^ 2))
  have hRr : 0 < R ^ 2 - r' ^ 2 := by nlinarith
  have hrhs : ∀ n ≥ N, ∫ x, shellCutoff q R n x * w x ∂σ = ∫ x, w x ∂σ := by
    intro n hn
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂σ, x ∈ closedBall q r' := by
      rw [ae_iff]; exact hσ'
    filter_upwards [hae] with x hx
    have hxq : ‖x - q‖ ≤ r' := by rwa [mem_closedBall, dist_eq_norm] at hx
    have : 2 ≤ (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) := by
      have h1 : R ^ 2 - r' ^ 2 ≤ R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
      have h2 : 2 / (R ^ 2 - r' ^ 2) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
      rw [div_lt_iff₀ hRr] at h2
      nlinarith
    rw [shellCutoff_eq_one this, one_mul]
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
  refine (tendsto_const_nhds (x := ∫ x, w x ∂σ)).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [hident n, hrhs n hn]

end Energy

/-! ### Green potentials of measures carried by a smaller ball -/

section Potential

variable {q : Euc d} {R r : ℝ}

/-- The corrector gradient is bounded when the second variable stays in `B̄_r(q)`, `r < R`. -/
theorem norm_ballCorrectorGrad_le_of_right (hd : 1 ≤ d) (hR : 0 < R) (hrR : r < R) {x y : Euc d}
    (hx : x ∈ closedBall q R) (hy : y ∈ closedBall q r) :
    ‖ballCorrectorGrad d q R x y‖ ≤ 2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) := by
  have hyR : y ∈ closedBall q R := closedBall_subset_closedBall hrR.le hy
  have hκ : 0 < (R - r) ^ 2 := by have : 0 < R - r := by linarith
                                  positivity
  have hb : (R - r) ^ 2 ≤ ballReflectionSq q R x y := by
    rw [ballReflectionSq_symm]; exact sq_sub_le_ballReflectionSq hR hrR.le hy hx
  have hF := abs_newtonProfileDeriv_anti hd hκ hb
  have hv := norm_ballCorrectorVec_le hR hx hyR
  calc ‖ballCorrectorGrad d q R x y‖
      = 2 * |newtonProfileDeriv d (ballReflectionSq q R x y)| *
        ‖(x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q)‖ := by
        rw [ballCorrectorGrad, norm_smul, Real.norm_eq_abs, abs_mul]; norm_num
    _ ≤ 2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) := by gcongr

/-- For `y ∈ B̄_r(q)`, `x ↦ H_B(x,y)` is Lipschitz on `B` with a constant independent of `y`. -/
theorem abs_ballGreenCorrector_sub_le (hd : 2 ≤ d) (hR : 0 < R) (hrR : r < R) {x x' y : Euc d}
    (hx : x ∈ ball q R) (hx' : x' ∈ ball q R) (hy : y ∈ closedBall q r) :
    |ballGreenCorrector d q R x y - ballGreenCorrector d q R x' y| ≤
      2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) * ‖x - x'‖ := by
  have hyB : y ∈ ball q R := by
    have := mem_closedBall.1 hy
    exact mem_ball.2 (lt_of_le_of_lt this hrR)
  have hder : ∀ z ∈ ball q R, HasFDerivWithinAt (fun z => ballGreenCorrector d q R z y)
      (innerSL ℝ (ballCorrectorGrad d q R z y)) (ball q R) z := fun z hz =>
    (hasFDerivAt_ballGreenCorrector hd q R (ballReflectionSq_pos hR hz hyB)).hasFDerivWithinAt
  have hbd : ∀ z ∈ ball q R, ‖innerSL ℝ (ballCorrectorGrad d q R z y)‖ ≤
      2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) := fun z hz => by
    rw [innerSL_apply_norm]
    exact norm_ballCorrectorGrad_le_of_right (by omega) hR hrR (ball_subset_closedBall hz) hy
  have := (convex_ball q R).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hx' hx
  rwa [Real.norm_eq_abs] at this

variable {σ : Measure (Euc d)} {δ A : ℝ}

/-- **Bounded gradient** of the Green potential of a measure carried by `B̄_r(q)`, on all of `B = B_R(q)`. -/
theorem exists_norm_gradient_measureBallGreenPotential_le (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hσ : HasDecayBound (σ.restrict (ball q R)) δ A) (hrR : r < R) (hσr : σ (closedBall q r)ᶜ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball q R, ‖gradient (measureBallGreenPotential d q R σ) x‖ ≤ M := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have := hB.isFiniteMeasure
  set CH := 2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) with hCH
  have hCH0 : 0 ≤ CH := by positivity
  set m := (σ.restrict (ball q R)).real univ
  -- the corrector potential is Lipschitz on `B`
  have hLip : ∀ x ∈ ball q R, ∀ x' ∈ ball q R,
      |measureBallCorrectorPotential d q R σ x - measureBallCorrectorPotential d q R σ x'| ≤ CH * m * ‖x - x'‖ := by
    intro x hx x' hx'
    have hae : ∀ᵐ y ∂(σ.restrict (ball q R)), y ∈ closedBall q r := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_ball]
      exact measure_mono_null inter_subset_left hσr
    have hbnd : ∀ z ∈ ball q R, ∀ y ∈ closedBall q r, |ballGreenCorrector d q R z y| ≤
        |newtonProfile d ((R - r) ^ 2)| + |newtonProfile d (5 * R ^ 2)| := by
      intro z hz y hy
      have hsym : ballGreenCorrector d q R z y = ballGreenCorrector d q R y z := by
        simp [ballGreenCorrector, ballReflectionSq_symm]
      rw [hsym]
      exact abs_ballGreenCorrector_le hd hR hrR hy (ball_subset_closedBall hz)
    have hint : ∀ z ∈ ball q R, Integrable (fun y => ballGreenCorrector d q R z y) (σ.restrict (ball q R)) :=
      fun z hz => Integrable.mono' (integrable_const (|newtonProfile d ((R - r) ^ 2)| +
        |newtonProfile d (5 * R ^ 2)|)) (measurable_ballGreenCorrector_right q R z).aestronglyMeasurable
          (by filter_upwards [hae] with y hy; rw [Real.norm_eq_abs]; exact hbnd z hz y hy)
    unfold measureBallCorrectorPotential
    rw [← integral_sub (hint x hx) (hint x' hx'), ← Real.norm_eq_abs]
    calc ‖∫ y in ball q R, (ballGreenCorrector d q R x y - ballGreenCorrector d q R x' y) ∂σ‖
        ≤ ∫ y in ball q R, CH * ‖x - x'‖ ∂σ := by
          refine norm_integral_le_of_norm_le (integrable_const _) ?_
          filter_upwards [hae] with y hy
          rw [Real.norm_eq_abs]
          exact abs_ballGreenCorrector_sub_le hd hR hrR hx hx' hy
      _ = CH * m * ‖x - x'‖ := by
          rw [integral_const, smul_eq_mul]
          simp only [m, Measure.real]
          ring
  -- the Newtonian part has a global gradient bound
  set CN := (2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) + ((σ.restrict (ball q R)) univ).toReal) / unitSphereArea d
  have hCN : ∀ x, ‖gradient (measureNewtonPotential d (σ.restrict (ball q R))) x‖ ≤ CN := fun x => by
    rw [gradient_measureNewtonPotential hB hd hδ0 hδ1]
    exact norm_measureNewtonGradient_le hB hd hδ1 x
  have hCN0 : 0 ≤ CN := (norm_nonneg _).trans (hCN 0)
  refine ⟨CN + CH * m, by positivity, fun x hx => ?_⟩
  -- `v = w - p` near `x`
  have hev : measureBallGreenPotential d q R σ =ᶠ[𝓝 x]
      fun z => measureNewtonPotential d (σ.restrict (ball q R)) z - measureBallCorrectorPotential d q R σ z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact measureBallGreenPotential_eq hd hR hδ1 hA hσ hz
  have hv1 := (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
  have hvd : DifferentiableAt ℝ (measureBallGreenPotential d q R σ) x :=
    (hv1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hwd : DifferentiableAt ℝ (measureNewtonPotential d (σ.restrict (ball q R))) x :=
    ((contDiff_measureNewtonPotential hB hd hδ0 hδ1).differentiable one_ne_zero) x
  have hpd : DifferentiableAt ℝ (measureBallCorrectorPotential d q R σ) x := by
    have hev' : measureBallCorrectorPotential d q R σ =ᶠ[𝓝 x]
        fun z => measureNewtonPotential d (σ.restrict (ball q R)) z - measureBallGreenPotential d q R σ z := by
      filter_upwards [hev] with z hz
      rw [hz]; ring
    exact (hwd.sub hvd).congr_of_eventuallyEq hev'
  have hfd : fderiv ℝ (measureBallGreenPotential d q R σ) x =
      fderiv ℝ (measureNewtonPotential d (σ.restrict (ball q R))) x - fderiv ℝ (measureBallCorrectorPotential d q R σ) x := by
    rw [hev.fderiv_eq]
    exact fderiv_sub hwd hpd
  have hpL : ‖fderiv ℝ (measureBallCorrectorPotential d q R σ) x‖ ≤ CH * m := by
    have hLipOn : LipschitzOnWith (Real.toNNReal (CH * m)) (measureBallCorrectorPotential d q R σ) (ball q R) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
      exact hLip a ha b hb
    have := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hLipOn
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have hnorm : ∀ f : Euc d → ℝ, ‖gradient f x‖ = ‖fderiv ℝ f x‖ := fun f => by simp [gradient]
  rw [hnorm, hfd]
  calc ‖fderiv ℝ (measureNewtonPotential d (σ.restrict (ball q R))) x - fderiv ℝ (measureBallCorrectorPotential d q R σ) x‖
      ≤ ‖fderiv ℝ (measureNewtonPotential d (σ.restrict (ball q R))) x‖ +
          ‖fderiv ℝ (measureBallCorrectorPotential d q R σ) x‖ := norm_sub_le _ _
    _ ≤ CN + CH * m := by
        rw [← hnorm]
        exact add_le_add (hCN x) hpL

/-- **Mutual energy of Green potentials** on a ball: for measures `σ, σ'` with the decay bound, carried by `B̄_r(q)`,
`r < R`, `∫_B ⟨∇G_Bσ, ∇G_Bσ'⟩ = ∫ G_Bσ' dσ`. -/
theorem integral_inner_gradient_measureBallGreenPotential (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) {σ' : Measure (Euc d)} [IsFiniteMeasure σ] (hσ : HasDecayBound (σ.restrict (ball q R)) δ A)
    (hσ' : HasDecayBound (σ'.restrict (ball q R)) δ A) (hrR : r < R) (hσr : σ (closedBall q r)ᶜ = 0)
    (hσ'r : σ' (closedBall q r)ᶜ = 0) :
    ∫ x in ball q R, ⟪gradient (measureBallGreenPotential d q R σ) x,
      gradient (measureBallGreenPotential d q R σ') x⟫_ℝ = ∫ x, measureBallGreenPotential d q R σ' x ∂σ := by
  obtain ⟨Mv, hMv0, hMv⟩ := exists_norm_gradient_measureBallGreenPotential_le hd hR hδ0 hδ1 hA hσ hrR hσr
  obtain ⟨Mw, -, hMw⟩ := exists_norm_gradient_measureBallGreenPotential_le hd hR hδ0 hδ1 hA hσ' hrR hσ'r
  have hK0 : 0 ≤ measureBallGreenConst d δ A R := by
    unfold measureBallGreenConst
    have : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) hA) (by linarith)) (Real.rpow_nonneg (by positivity) _))
      (unitSphereArea_pos (by omega)).le)
  have hweak := isWeakSolution_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ
  refine integral_inner_gradient_eq_of_ball hR hrR hσr
    (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
    (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ').1 hMv0 hK0 hMv hMw
    (fun x hx => abs_measureBallGreenPotential_le hd hR hδ1 hA hσ' (ball_subset_closedBall hx)) ?_
  intro ψ hψ hψc hψB
  have h := hweak.of_contDiff_one isOpen_ball (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
    (fun K _ _ => by simp) (fun K _ _ => measure_lt_top σ K) (fun K _ _ => by simp) hψ hψc hψB
  simpa using h

end Potential

end ParameterizedWalk
