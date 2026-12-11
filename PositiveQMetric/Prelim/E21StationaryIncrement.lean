import PositiveQMetric.Prelim.E21StationaryVariance

/-! Kernel estimate P2 for the stationary convolution field (Lemmas 2.5–2.6):
`‖cv_ε z - cv_ε w‖² ≤ L |z-w|² / ε²` for the white-noise integrand
`cv_ε z = convolutionVector K 1 ρ ε z` of `X(z) = H_{0,∞} * ρ_ε(z)`, uniformly in
`0 < ε ≤ 1`.

Proof for `|z-w| ≤ ε`: write the integrand at scale `s` and site `y` as
`D(s,y) = ∫ k_s(u-y) (ρ_ε(z-u) - ρ_ε(w-u)) du`. It vanishes unless
`|y-z| ≤ r_K s + r_ρ ε + |z-w|`. Below `ε`, the Lipschitz bound of `ρ_ε` gives
`|D| ≤ C s^{(d-1)/2} ε^{-d-1}|z-w|`. Above `ε`, translating the second term and
using the Lipschitz bound of `K` gives `|D| ≤ C s^{-(d+3)/2}|z-w|`. Integrating
the squares gives `C|z-w|²/ε²`. Chaining along the segment extends the
bound to all pairs. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open HigherDimLFPP (scaleKernel)

namespace PositiveQMetric

/-- A locally Lipschitz bound with a uniform constant extends to all pairs. -/
private theorem norm_sub_le_of_local {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {f : E → F} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hloc : ∀ z w, ‖z - w‖ ≤ δ → ‖f z - f w‖ ≤ M * ‖z - w‖) (z w : E) :
    ‖f z - f w‖ ≤ M * ‖z - w‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z - w‖ / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hδ.le) hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  let x : ℕ → E := fun k => z + ((k : ℝ) / N) • (w - z)
  have hx0 : x 0 = z := by simp [x]
  have hxN : x N = w := by
    simp only [x, div_self hN0, one_smul]
    abel
  have hstep : ∀ k, ‖x k - x (k + 1)‖ = ‖z - w‖ / N := by
    intro k
    have hid : x k - x (k + 1) = (-(1 / (N : ℝ))) • (w - z) := by
      simp only [x]
      rw [show (((k + 1 : ℕ) : ℝ) / N) = (k : ℝ) / N + 1 / N by push_cast; ring, add_smul]
      rw [neg_smul]
      abel
    rw [hid, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_sub_rev]
    field_simp
  have hsmall : ‖z - w‖ / N ≤ δ := by
    rw [div_le_iff₀ hNpos]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  calc ‖f z - f w‖ = ‖∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1)))‖ := by
        rw [Finset.sum_range_sub' (fun k => f (x k)), hx0, hxN]
    _ ≤ ∑ k ∈ Finset.range N, ‖f (x k) - f (x (k + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, M * (‖z - w‖ / N) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← hstep k]
        exact hloc _ _ ((hstep k).le.trans hsmall)
    _ = M * ‖z - w‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- `(s^{-(d+1)/2})² = (s^{d+1})⁻¹`. -/
private theorem rpow_scale_sq {d : ℕ} {s : ℝ} (hs : 0 < s) :
    (s ^ (-((d : ℝ) + 1) / 2)) ^ 2 = (s ^ (d + 1))⁻¹ := by
  rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_natCast s (d + 1), ← Real.rpow_neg hs.le]
  congr 1
  push_cast
  ring

/-- P2: squared increments of the stationary convolution integrand at
mollifier scale `ε ≤ 1` are at most `L |z-w|² / ε²`. -/
theorem convolutionVector_sub_norm_sq_le {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε : Scale, ε.1 ≤ 1 → ∀ z w : Space d,
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z -
          convolutionVector K ⟨1, zero_lt_one⟩ ρ ε w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / ε.1 ^ 2 := by
  -- constants of the kernel and of the mollifier
  obtain ⟨rK, hrK0, hrK⟩ := K.2.exists_radius
  obtain ⟨MK, hMK⟩ := K.2.exists_bound
  have hMK0 : 0 ≤ MK := (abs_nonneg _).trans (hMK 0)
  obtain ⟨ΛK, hΛK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport K.2.hasCompactSupport
    K.2.contDiff (by simp)
  obtain ⟨rρ, hrρ0, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ ∀ v : Space d, r ≤ ‖v‖ → ρ.1 v = 0 := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
      ρ.1.hasCompactSupport.isCompact.isBounded
    refine ⟨max r 0 + 1, by positivity, fun v hv => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hr hmem
    rw [mem_closedBall, dist_zero_right] at h1
    linarith [le_max_left r 0]
  obtain ⟨Λρ, hΛρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.1.hasCompactSupport
    ρ.1.contDiff (by simp)
  let ω := (volume : Measure (Space d)).real (ball 0 1)
  have hω : 0 ≤ ω := measureReal_nonneg
  have hd1 : 1 ≤ d := NeZero.one_le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  let R₀ := rK + rρ + 1
  have hR₀ : 0 < R₀ := by positivity
  let A₁ := MK ^ 2 * (Λρ : ℝ) ^ 2 * rK ^ (2 * d) * ω ^ 3 * R₀ ^ d
  let A₂ := (ΛK : ℝ) ^ 2 * R₀ ^ d * ω
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  let L := A₁ / d + A₂ / 2 + 1
  have hL : 0 < L := by positivity
  refine ⟨L, hL, fun ε hε1 => ?_⟩
  have hε0 : 0 < ε.1 := ε.2
  let φ : Space d → Test d := fun x => mollifierTest ρ ε x
  have hφ0 : ∀ x u, 0 ≤ φ x u := fun x u => mollifierTest_nonneg ρ ε x u
  have hφint : ∀ x, Integrable (fun u => φ x u) := fun x =>
    (φ x).continuous.integrable_of_hasCompactSupport (φ x).hasCompactSupport
  have hφsupp : ∀ x u, φ x u ≠ 0 → ‖u - x‖ < ε.1 * rρ := by
    intro x u hu
    by_contra hge
    apply hu
    change mollifierTest ρ ε x u = 0
    rw [mollifierTest_apply, hrρ, mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le), norm_sub_rev, inv_mul_eq_div,
      le_div_iff₀ hε0]
    linarith
  have hφlip : ∀ z w u, |φ z u - φ w u| ≤ (ε.1 ^ d)⁻¹ * Λρ * (ε.1⁻¹ * ‖z - w‖) := by
    intro z w u
    change |mollifierTest ρ ε z u - mollifierTest ρ ε w u| ≤ _
    rw [mollifierTest_apply, mollifierTest_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (pow_nonneg hε0.le _)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (pow_nonneg hε0.le _))
    have h := hΛρ.dist_le_mul (ε.1⁻¹ • (z - u)) (ε.1⁻¹ • (w - u))
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hε0.le)] at h
    exact h
  have hφshift : ∀ z w u, φ w (u + (w - z)) = φ z u := by
    intro z w u
    change mollifierTest ρ ε w (u + (w - z)) = mollifierTest ρ ε z u
    rw [mollifierTest_apply, mollifierTest_apply]
    congr 3
    abel
  have hφmass : ∀ x, ∫ u, φ x u = 1 := fun x => integral_mollifierTest ρ ε x
  -- the integrand difference at a fixed scale `s > 0` and site `y`
  let D : Space d → Space d → ℝ → Space d → ℝ := fun z w s y =>
    KernelBand.wnsConv K s y (φ z) - KernelBand.wnsConv K s y (φ w)
  have hk_int : ∀ (s : ℝ) (y x : Space d),
      Integrable fun u => scaleKernel K.1 s (u - y) * φ x u := fun s y x =>
    KernelBand.integrable_scaleKernel_mul_wns K s y (hφint x)
  -- support
  have hDsupp : ∀ z w (s : ℝ), 0 < s → ∀ y,
      rK * s + ε.1 * rρ + ‖z - w‖ < ‖y - z‖ → D z w s y = 0 := by
    intro z w s hs y hy
    have h1 : KernelBand.wnsConv K s y (φ z) = 0 :=
      KernelBand.wnsConv_eq_zero K hrK hs (hφsupp z) (by nlinarith [norm_nonneg (z - w)])
    have h2 : KernelBand.wnsConv K s y (φ w) = 0 := by
      refine KernelBand.wnsConv_eq_zero K hrK hs (hφsupp w) ?_
      have h3 := norm_sub_norm_le (y - z) (w - z)
      rw [sub_sub_sub_cancel_right, norm_sub_rev w z] at h3
      linarith
    simp only [D, h1, h2, sub_zero]
  -- bound below the mollifier scale (Lipschitz `ρ`)
  have hD1 : ∀ z w (s : ℝ), 0 < s → ∀ y,
      |D z w s y| ≤ s ^ (-((d : ℝ) + 1) / 2) * MK *
        ((ε.1 ^ d)⁻¹ * Λρ * (ε.1⁻¹ * ‖z - w‖)) * ((rK * s) ^ d * ω) := by
    intro z w s hs y
    have hsp : 0 < s ^ (-((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hs _
    let c := s ^ (-((d : ℝ) + 1) / 2) * MK * ((ε.1 ^ d)⁻¹ * Λρ * (ε.1⁻¹ * ‖z - w‖))
    have hc : 0 ≤ c := by positivity
    have hDeq : D z w s y = ∫ u, scaleKernel K.1 s (u - y) * (φ z u - φ w u) := by
      simp only [D]
      rw [← KernelBand.wnsConv_sub K s y (hφint z) (hφint w)]
      rfl
    have hbound : ∀ u, ‖scaleKernel K.1 s (u - y) * (φ z u - φ w u)‖ ≤
        (closedBall y (rK * s)).indicator (fun _ => c) u := by
      intro u
      by_cases hu : u ∈ closedBall y (rK * s)
      · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_mul]
        have hk : |scaleKernel K.1 s (u - y)| ≤ s ^ (-((d : ℝ) + 1) / 2) * MK := by
          simp only [scaleKernel]
          rw [abs_mul, abs_of_pos hsp]
          exact mul_le_mul_of_nonneg_left (hMK _) hsp.le
        exact mul_le_mul hk (hφlip z w u) (abs_nonneg _) (by positivity)
      · rw [indicator_of_notMem hu]
        rw [mem_closedBall, dist_eq_norm, not_le] at hu
        have h2 : rK ≤ ‖s⁻¹ • (u - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div,
            le_div_iff₀ hs]
          linarith
        simp only [scaleKernel, hrK _ h2, mul_zero, zero_mul, norm_zero, le_refl]
    have hgi : Integrable ((closedBall y (rK * s)).indicator fun _ => c) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top.ne))
    rw [hDeq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall hbound)).trans ?_
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
      Measure.addHaar_real_closedBall volume y (by positivity), finrank_euclideanSpace_fin]
    rw [mul_comm]
  -- bound above the mollifier scale (Lipschitz `K`)
  have hD2 : ∀ z w (s : ℝ), 0 < s → ∀ y,
      |D z w s y| ≤ s ^ (-((d : ℝ) + 1) / 2) * ΛK * (s⁻¹ * ‖z - w‖) := by
    intro z w s hs y
    have hsp : 0 < s ^ (-((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hs _
    let c := s ^ (-((d : ℝ) + 1) / 2) * ΛK * (s⁻¹ * ‖z - w‖)
    have hc : 0 ≤ c := by positivity
    have hshift : KernelBand.wnsConv K s y (φ w) =
        ∫ u, scaleKernel K.1 s (u + (w - z) - y) * φ z u := by
      simp only [KernelBand.wnsConv]
      rw [← integral_add_right_eq_self (fun u => scaleKernel K.1 s (u - y) * φ w u) (w - z)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [hφshift z w u]
    have hk2 : Integrable fun u => scaleKernel K.1 s (u + (w - z) - y) * φ z u := by
      have h := hk_int s (y - (w - z)) z
      refine h.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only
      congr 2
      abel
    have hDeq : D z w s y = ∫ u, (scaleKernel K.1 s (u - y) -
        scaleKernel K.1 s (u + (w - z) - y)) * φ z u := by
      simp only [D]
      rw [hshift]
      simp only [KernelBand.wnsConv]
      rw [← integral_sub (hk_int s y z) hk2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      ring
    have hbound : ∀ u, ‖(scaleKernel K.1 s (u - y) -
        scaleKernel K.1 s (u + (w - z) - y)) * φ z u‖ ≤ c * φ z u := by
      intro u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 z u)]
      apply mul_le_mul_of_nonneg_right _ (hφ0 z u)
      simp only [scaleKernel]
      rw [← mul_sub, abs_mul, abs_of_pos hsp]
      refine le_trans ?_ (le_of_eq (show s ^ (-((d : ℝ) + 1) / 2) * (ΛK * (s⁻¹ * ‖z - w‖)) = c
        by simp only [c]; ring))
      apply mul_le_mul_of_nonneg_left _ hsp.le
      have h := hΛK.dist_le_mul (s⁻¹ • (u - y)) (s⁻¹ • (u + (w - z) - y))
      rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at h
      have hnorm : ‖u - y - (u + (w - z) - y)‖ = ‖z - w‖ := by
        rw [show u - y - (u + (w - z) - y) = z - w by abel]
      rw [hnorm] at h
      exact h
    rw [hDeq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hφint z).const_mul c)
      (Filter.Eventually.of_forall hbound)).trans ?_
    rw [integral_const_mul, hφmass, mul_one]
  -- local bound
  have hlocal : ∀ z w, ‖z - w‖ ≤ ε.1 →
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z -
          convolutionVector K ⟨1, zero_lt_one⟩ ρ ε w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / ε.1 ^ 2 := by
    intro z w hzw
    set h := ‖z - w‖ with hh
    have hh0 : 0 ≤ h := norm_nonneg _
    set v := convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z -
      convolutionVector K ⟨1, zero_lt_one⟩ ρ ε w with hv
    let F : ℝ × Space d → ℝ := fun p =>
      KernelBand.wnsFn K (Ioo 0 1) (φ z) p - KernelBand.wnsFn K (Ioo 0 1) (φ w) p
    have hvF : (v : ℝ × Space d → ℝ) =ᵐ[volume] F := by
      have hz := KernelBand.coeFn_wnsFine K zero_lt_one (φ z)
      have hw := KernelBand.coeFn_wnsFine K zero_lt_one (φ w)
      rw [← convolutionVector_eq_wnsFine K ⟨1, zero_lt_one⟩ ρ ε z] at hz
      rw [← convolutionVector_eq_wnsFine K ⟨1, zero_lt_one⟩ ρ ε w] at hw
      filter_upwards [Lp.coeFn_sub (convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z)
        (convolutionVector K ⟨1, zero_lt_one⟩ ρ ε w), hz, hw] with p h1 h2 h3
      rw [hv, h1, Pi.sub_apply, h2, h3]
    have hF2 : Integrable (fun p => F p ^ 2) := by
      have h := (Lp.memLp v).integrable_sq
      exact h.congr (hvF.mono fun p hp => by simp only [hp])
    have hnorm : ‖v‖ ^ 2 = ∫ p, F p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hvF.mono fun p hp => ?_)
      simp only [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    -- the scale density
    let J : ℝ → ℝ := fun s =>
      (Ioc 0 ε.1).indicator (fun s => A₁ * h ^ 2 / ε.1 ^ (d + 2) * s ^ (d - 1)) s +
        (Ioo ε.1 1).indicator (fun s => A₂ * h ^ 2 * s ^ (-3 : ℤ)) s
    have hJ0 : ∀ s, 0 ≤ J s := by
      intro s
      apply add_nonneg
      · by_cases hs : s ∈ Ioc 0 ε.1
        · rw [indicator_of_mem hs]; have := hs.1; positivity
        · rw [indicator_of_notMem hs]
      · by_cases hs : s ∈ Ioo ε.1 1
        · rw [indicator_of_mem hs]; have := hε0.trans hs.1; positivity
        · rw [indicator_of_notMem hs]
    have hJ1 : IntegrableOn (fun s : ℝ => A₁ * h ^ 2 / ε.1 ^ (d + 2) * s ^ (d - 1))
        (Ioc 0 ε.1) :=
      ((continuous_const.mul (continuous_pow _)).integrableOn_Icc (a := 0) (b := ε.1)).mono_set
        Ioc_subset_Icc_self
    have hJ2 : IntegrableOn (fun s : ℝ => A₂ * h ^ 2 * s ^ (-3 : ℤ)) (Ioo ε.1 1) := by
      refine (ContinuousOn.integrableOn_Icc (a := ε.1) (b := 1) ?_).mono_set
        Ioo_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_id.zpow₀ _ fun s hs =>
        Or.inl (lt_of_lt_of_le hε0 hs.1).ne')
    have hJint : Integrable J :=
      (hJ1.integrable_indicator measurableSet_Ioc).add
        (hJ2.integrable_indicator measurableSet_Ioo)
    -- inner bound at each scale
    have hinner : ∀ s, ∫ y, F (s, y) ^ 2 ≤ J s := by
      intro s
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · have hFs : ∀ y, F (s, y) = D z w s y := by
          intro y
          simp only [F, KernelBand.wnsFn, indicator_of_mem hs, D]
        have hs0 : 0 < s := hs.1
        -- a common bound `B` with the support radius `Rs`
        have key : ∀ (B Rs : ℝ), 0 ≤ B → rK * s + ε.1 * rρ + h ≤ Rs →
            (∀ y, |D z w s y| ≤ B) → ∫ y, F (s, y) ^ 2 ≤ B ^ 2 * (Rs ^ d * ω) := by
          intro B Rs hB hRs hDB
          have hRs0 : 0 ≤ Rs := le_trans (by positivity) hRs
          have hgi : Integrable ((closedBall z Rs).indicator fun _ => B ^ 2) :=
            (integrable_indicator_iff measurableSet_closedBall).2
              (integrableOn_const (measure_closedBall_lt_top.ne))
          calc ∫ y, F (s, y) ^ 2 ≤ ∫ y, (closedBall z Rs).indicator (fun _ => B ^ 2) y := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
                  hgi (Filter.Eventually.of_forall fun y => ?_)
                show F (s, y) ^ 2 ≤ _
                rw [hFs y]
                by_cases hy : y ∈ closedBall z Rs
                · rw [indicator_of_mem hy, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hDB y) 2
                · rw [indicator_of_notMem hy]
                  rw [mem_closedBall, dist_eq_norm, not_le] at hy
                  rw [hDsupp z w s hs0 y (lt_of_le_of_lt hRs hy)]
                  simp
            _ = B ^ 2 * (Rs ^ d * ω) := by
                rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
                  Measure.addHaar_real_closedBall volume z hRs0, finrank_euclideanSpace_fin,
                  mul_comm]
        have hsq := rpow_scale_sq (d := d) hs0
        by_cases hse : s ≤ ε.1
        · -- below the mollifier scale
          have hJs : J s = A₁ * h ^ 2 / ε.1 ^ (d + 2) * s ^ (d - 1) := by
            have h1 : s ∈ Ioc 0 ε.1 := ⟨hs0, hse⟩
            have h2 : s ∉ Ioo ε.1 1 := fun h' => absurd h'.1 (not_lt.2 hse)
            simp only [J, indicator_of_mem h1, indicator_of_notMem h2, add_zero]
          rw [hJs]
          refine (key _ (ε.1 * R₀) (by positivity) ?_ (hD1 z w s hs0)).trans ?_
          · dsimp [R₀]; nlinarith
          · -- algebra
            rw [← hh]
            apply le_of_eq
            have hsd : s ^ d = s * s ^ (d - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hd1]
            have hsd1 : s ^ (d + 1) = s * (s * s ^ (d - 1)) := by rw [pow_succ', hsd]
            have hεd2 : ε.1 ^ (d + 2) = ε.1 ^ d * ε.1 ^ 2 := pow_add _ _ _
            have hrK2 : rK ^ (2 * d) = (rK ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
            have hεne : ε.1 ≠ 0 := hε0.ne'
            have hsne : s ≠ 0 := hs0.ne'
            simp only [mul_pow]
            rw [hsq, hsd1, hsd, hεd2]
            dsimp [A₁]
            rw [hrK2]
            field_simp
        · -- above the mollifier scale
          have hlt : ε.1 < s := lt_of_not_ge hse
          have hJs : J s = A₂ * h ^ 2 * s ^ (-3 : ℤ) := by
            have h1 : s ∉ Ioc 0 ε.1 := fun h' => hse h'.2
            have h2 : s ∈ Ioo ε.1 1 := ⟨hlt, hs.2⟩
            simp only [J, indicator_of_mem h2, indicator_of_notMem h1, zero_add]
          rw [hJs]
          refine (key _ (s * R₀) (by positivity) ?_ (hD2 z w s hs0)).trans ?_
          · dsimp [R₀]; nlinarith
          · rw [← hh]
            apply le_of_eq
            have hsne : s ≠ 0 := hs0.ne'
            simp only [mul_pow]
            rw [hsq, pow_succ]
            dsimp [A₂]
            rw [zpow_neg, zpow_ofNat]
            field_simp
      · have hF0 : ∀ y, F (s, y) = 0 := by
          intro y
          simp only [F, KernelBand.wnsFn, indicator_of_notMem hs, sub_self]
        simp only [hF0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
        exact hJ0 s
    -- integrate over the scales
    have hprod : ∫ p, F p ^ 2 = ∫ s, ∫ y, F (s, y) ^ 2 := by
      rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl]
      exact integral_prod _ hF2
    have hJval : ∫ s, J s ≤ L * h ^ 2 / ε.1 ^ 2 := by
      simp only [J]
      rw [integral_add (hJ1.integrable_indicator measurableSet_Ioc)
        (hJ2.integrable_indicator measurableSet_Ioo),
        integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo]
      have hI1 : ∫ s in Ioc 0 ε.1, A₁ * h ^ 2 / ε.1 ^ (d + 2) * s ^ (d - 1) =
          A₁ * h ^ 2 / ε.1 ^ (d + 2) * (ε.1 ^ d / d) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hε0.le, integral_pow]
        have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by
          rw [Nat.cast_sub hd1]; push_cast; ring
        rw [hcast, Nat.sub_add_cancel hd1, zero_pow (NeZero.ne d), sub_zero]
      have hI2 : ∫ s in Ioo ε.1 1, A₂ * h ^ 2 * s ^ (-3 : ℤ) ≤ A₂ * h ^ 2 * (ε.1 ^ 2)⁻¹ / 2 := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hε1]
        rw [integral_zpow (Or.inr ⟨by norm_num, by
          rw [Set.uIcc_of_le hε1]; exact fun h0 => absurd h0.1 (not_le.2 hε0)⟩)]
        have hval : ((1 : ℝ) ^ ((-3 : ℤ) + 1) - ε.1 ^ ((-3 : ℤ) + 1)) / (((-3 : ℤ) : ℝ) + 1) =
            ((ε.1 ^ 2)⁻¹ - 1) / 2 := by
          rw [show ((-3 : ℤ) + 1) = -2 by norm_num, one_zpow, zpow_neg, zpow_ofNat]
          push_cast
          ring
        rw [hval]
        have hpos : 0 ≤ A₂ * h ^ 2 := by positivity
        have : ((ε.1 ^ 2)⁻¹ - 1) / 2 ≤ (ε.1 ^ 2)⁻¹ / 2 := by linarith
        calc A₂ * h ^ 2 * (((ε.1 ^ 2)⁻¹ - 1) / 2) ≤ A₂ * h ^ 2 * ((ε.1 ^ 2)⁻¹ / 2) :=
              mul_le_mul_of_nonneg_left this hpos
          _ = _ := by ring
      rw [hI1]
      have hfirst : A₁ * h ^ 2 / ε.1 ^ (d + 2) * (ε.1 ^ d / d) = A₁ / d * h ^ 2 / ε.1 ^ 2 := by
        have hεne : ε.1 ≠ 0 := hε0.ne'
        rw [pow_add]
        field_simp
      rw [hfirst]
      have hsecond : A₂ * h ^ 2 * (ε.1 ^ 2)⁻¹ / 2 = A₂ / 2 * h ^ 2 / ε.1 ^ 2 := by ring
      have hthird : 0 ≤ h ^ 2 / ε.1 ^ 2 := by positivity
      calc A₁ / d * h ^ 2 / ε.1 ^ 2 + ∫ s in Ioo ε.1 1, A₂ * h ^ 2 * s ^ (-3 : ℤ)
          ≤ A₁ / d * h ^ 2 / ε.1 ^ 2 + A₂ / 2 * h ^ 2 / ε.1 ^ 2 := by
            rw [← hsecond]; linarith
        _ ≤ L * h ^ 2 / ε.1 ^ 2 := by
            have : A₁ / d * h ^ 2 / ε.1 ^ 2 + A₂ / 2 * h ^ 2 / ε.1 ^ 2 + 1 * (h ^ 2 / ε.1 ^ 2) =
                L * h ^ 2 / ε.1 ^ 2 := by dsimp [L]; ring
            linarith
    rw [hnorm, hprod]
    refine le_trans ?_ hJval
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => integral_nonneg
      fun y => sq_nonneg _) hJint (Filter.Eventually.of_forall hinner)
  -- chaining to all pairs
  intro z w
  have hsqL : 0 ≤ Real.sqrt L / ε.1 := by positivity
  have hloc' : ∀ z w, ‖z - w‖ ≤ ε.1 →
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z -
          convolutionVector K ⟨1, zero_lt_one⟩ ρ ε w‖ ≤ Real.sqrt L / ε.1 * ‖z - w‖ := by
    intro z w hzw
    have h := hlocal z w hzw
    have heq : L * ‖z - w‖ ^ 2 / ε.1 ^ 2 = (Real.sqrt L / ε.1 * ‖z - w‖) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hL.le]
      ring
    rw [heq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  have hglob := norm_sub_le_of_local
    (f := convolutionVector K ⟨1, zero_lt_one⟩ ρ ε) hε0 hsqL hloc' z w
  have heq : L * ‖z - w‖ ^ 2 / ε.1 ^ 2 = (Real.sqrt L / ε.1 * ‖z - w‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hL.le]
    ring
  rw [heq]
  exact pow_le_pow_left₀ (norm_nonneg _) hglob 2

end PositiveQMetric

#print axioms PositiveQMetric.convolutionVector_sub_norm_sq_le
