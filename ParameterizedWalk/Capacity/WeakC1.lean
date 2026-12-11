import ParameterizedWalk.LInfty.Mollifier
import ParameterizedWalk.Frozen.IsWeakSolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Weak equations tested against `C¹_c` functions (packet PW2-C1)

The frozen `IsWeakSolution W µ ν₁ ν₂ u` tests against `C_c^∞(W)`. For `u ∈ C¹(W)` and measures finite on compact subsets
of `W` the identity extends to test functions `ψ ∈ C¹_c(W)` (`IsWeakSolution.of_contDiff_one`), by mollification:
`ψ_n = ρ_n ⋆ ψ` (`capMoll`, normed bumps of radius `1/(n+1)`) converges to `ψ` uniformly with its first derivatives
(`∂_e(ρ ⋆ ψ) = ρ ⋆ ∂_e ψ`, `fderiv_moll_apply`), and all terms converge (`tendsto_integral_of_tendstoUniformly`).
This is needed to test the Feynman–Kac equation with `χ² u`, `χ² (1 - u)`, `φ - v` (Caccioppoli, energy identities).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace Convolution

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The mollifiers -/

/-- The bump of outer radius `1/(n+1)` (inner radius `1/(2(n+1))`). -/
noncomputable def capBump (n : ℕ) : ContDiffBump (0 : Euc d) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith⟩

theorem capBump_rOut (n : ℕ) : (capBump n : ContDiffBump (0 : Euc d)).rOut = 1 / ((n : ℝ) + 1) := rfl

/-- The mollification `ρ_n ⋆ g` with the normed bump `capBump n`. -/
noncomputable def capMoll (n : ℕ) (g : Euc d → ℝ) : Euc d → ℝ :=
  moll ((capBump n : ContDiffBump (0 : Euc d)).normed volume) g

theorem contDiff_capMoll (n : ℕ) {g : Euc d → ℝ} (hg : Continuous g) : ContDiff ℝ ∞ (capMoll n g) :=
  contDiff_moll (capBump n).hasCompactSupport_normed (capBump n).contDiff_normed hg

theorem hasCompactSupport_capMoll (n : ℕ) {g : Euc d → ℝ} (hgc : HasCompactSupport g) :
    HasCompactSupport (capMoll n g) :=
  (capBump n).hasCompactSupport_normed.convolution _ hgc

theorem tsupport_capMoll_subset (n : ℕ) (g : Euc d → ℝ) :
    tsupport (capMoll n g) ⊆ cthickening (1 / ((n : ℝ) + 1)) (tsupport g) := by
  refine closure_minimal ?_ isClosed_cthickening
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [(capBump n).support_normed_eq, capBump_rOut, mem_ball, dist_zero_right] at ha
  refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport g hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ha.le

/-- Mollification converges uniformly for continuous compactly supported functions. -/
theorem tendstoUniformly_capMoll {g : Euc d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    TendstoUniformly (fun n => capMoll n g) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨r, hr, hrg⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) (ε / 2)
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  filter_upwards [eventually_ge_atTop N] with n hn x
  have hrn : (capBump n : ContDiffBump (0 : Euc d)).rOut < r := by
    rw [capBump_rOut]
    refine lt_of_le_of_lt ?_ hN
    gcongr
  have h := (capBump n).dist_normed_convolution_le (μ := volume) (x₀ := x) hg.aestronglyMeasurable
    (fun y hy => (hrg (lt_trans (mem_ball.1 hy) hrn)).le)
  rw [dist_comm]
  exact lt_of_le_of_lt h (by linarith)

/-- `∂_e (ρ_n ⋆ ψ) = ρ_n ⋆ ∂_e ψ`. -/
theorem fderiv_capMoll_apply (n : ℕ) {ψ : Euc d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (x e : Euc d) : fderiv ℝ (capMoll n ψ) x e = capMoll n (fun y => fderiv ℝ ψ y e) x :=
  fderiv_moll_apply ((capBump n).contDiff_normed (μ := volume) (n := 1)).continuous hψc hψ x e

/-! ### Convergence of integrals -/

/-- Uniform convergence on a set of finite measure carrying all the functions gives convergence of the integrals. -/
theorem tendsto_integral_of_tendstoUniformly {ρ : Measure (Euc d)} {K : Set (Euc d)} (hK : IsCompact K)
    (hρK : ρ K ≠ ⊤) {F : ℕ → Euc d → ℝ} {G : Euc d → ℝ} (hF : TendstoUniformly F G atTop)
    (hFm : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) ρ) (hFK : ∀ᶠ n in atTop, ∀ x ∉ K, F n x = 0)
    {M : ℝ} (hG : ∀ x, |G x| ≤ M) :
    Tendsto (fun n => ∫ x, F n x ∂ρ) atTop (𝓝 (∫ x, G x ∂ρ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => M + 1)
    hFm ?_ ?_ (Eventually.of_forall fun x => hF.tendsto_at x)
  · have h1 := Metric.tendstoUniformly_iff.1 hF 1 one_pos
    filter_upwards [h1, hFK] with n hn hnK
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      have := hn x
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (F n x) (G x)
      have := hG x
      rw [abs_sub_comm] at *
      linarith [abs_sub_comm (G x) (F n x)]
    · rw [indicator_of_notMem hx, hnK x hx, norm_zero]
  · exact (integrableOn_const hρK).integrable_indicator hK.measurableSet

/-- A function continuous on a compact set and vanishing off it is a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_continuousOn_of_support {ρ : Measure (Euc d)} {K : Set (Euc d)} (hK : IsCompact K)
    {F : Euc d → ℝ} (hF : ContinuousOn F K) (hFK : ∀ x ∉ K, F x = 0) : AEStronglyMeasurable F ρ := by
  have hind : K.indicator F = F := by
    rw [indicator_eq_self]
    intro x hx
    by_contra hxK
    exact hx (hFK x hxK)
  rw [← hind, aestronglyMeasurable_indicator_iff hK.measurableSet]
  exact hF.aestronglyMeasurable hK.measurableSet

/-! ### Extension of weak equations -/

/-- **Weak equations extend to `C¹_c` test functions** (for `u ∈ C¹(W)` and measures finite on compact subsets of `W`). -/
theorem IsWeakSolution.of_contDiff_one {W : Set (Euc d)} (hW : IsOpen W) {μ ν₁ ν₂ : Measure (Euc d)}
    {u : Euc d → ℝ} (hu : IsWeakSolution W μ ν₁ ν₂ u) (hu1 : ContDiffOn ℝ 1 u W)
    (hμ : ∀ K ⊆ W, IsCompact K → μ K < ⊤) (hν₁ : ∀ K ⊆ W, IsCompact K → ν₁ K < ⊤)
    (hν₂ : ∀ K ⊆ W, IsCompact K → ν₂ K < ⊤)
    {ψ : Euc d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψW : tsupport ψ ⊆ W) :
    (∫ x in W, ⟪gradient u x, gradient ψ x⟫_ℝ) + ∫ x, u x * ψ x ∂μ = (∫ x, ψ x ∂ν₁) - ∫ x, ψ x ∂ν₂ := by
  -- a compact neighbourhood `K` of the support inside `W`
  obtain ⟨r, hr, hrW⟩ := hψc.isCompact.exists_cthickening_subset_open hW hψW
  set K := cthickening r (tsupport ψ) with hKdef
  have hK : IsCompact K := hψc.isCompact.cthickening
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  have hsuppn : ∀ n ≥ N, tsupport (capMoll n ψ) ⊆ K := by
    intro n hn
    refine (tsupport_capMoll_subset n ψ).trans (cthickening_mono ?_ _)
    refine le_trans ?_ hN.le
    gcongr
  have hoff : ∀ n ≥ N, ∀ x ∉ K, capMoll n ψ x = 0 := fun n hn x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsuppn n hn h)
  have hoffψ : ∀ x ∉ K, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (self_subset_cthickening _ h)
  have hgradoff : ∀ n ≥ N, ∀ x ∉ K, gradient (capMoll n ψ) x = 0 := fun n hn x hx =>
    gradient_eq_zero_of_notMem_tsupport fun h => hx (hsuppn n hn h)
  have hgradoffψ : ∀ x ∉ K, gradient ψ x = 0 := fun x hx =>
    gradient_eq_zero_of_notMem_tsupport fun h => hx (self_subset_cthickening _ h)
  -- bounds on `K`
  have hKW : K ⊆ W := hrW
  have hcu : ContinuousOn u K := hu1.continuousOn.mono hKW
  have hcdu : ContinuousOn (fderiv ℝ u) K := (hu1.continuousOn_fderiv_of_isOpen hW le_rfl).mono hKW
  obtain ⟨Mu₀, hMu₀⟩ := hK.exists_bound_of_continuousOn hcu
  obtain ⟨Md₀, hMd₀⟩ := hK.exists_bound_of_continuousOn hcdu
  set Mu := max Mu₀ 0
  set Md := max Md₀ 0
  have hMu : ∀ x ∈ K, |u x| ≤ Mu := fun x hx => by
    rw [← Real.norm_eq_abs]; exact (hMu₀ x hx).trans (le_max_left _ _)
  have hMd : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ Md := fun x hx => (hMd₀ x hx).trans (le_max_left _ _)
  have hMu0 : 0 ≤ Mu := le_max_right _ _
  have hMd0 : 0 ≤ Md := le_max_right _ _
  obtain ⟨Mψ₀, hMψ₀⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  set Mψ := max Mψ₀ 0
  have hMψ : ∀ x, |ψ x| ≤ Mψ := fun x => by
    rw [← Real.norm_eq_abs]; exact (hMψ₀ x).trans (le_max_left _ _)
  have hψu : TendstoUniformly (fun n => capMoll n ψ) ψ atTop := tendstoUniformly_capMoll hψ.continuous hψc
  have hmeasψn : ∀ n, Measurable (capMoll n ψ) := fun n => (contDiff_capMoll n hψ.continuous).continuous.measurable
  -- the weak equation for the mollified test functions
  have heq : ∀ n ≥ N, (∫ x in W, ⟪gradient u x, gradient (capMoll n ψ) x⟫_ℝ) + ∫ x, u x * capMoll n ψ x ∂μ =
      (∫ x, capMoll n ψ x ∂ν₁) - ∫ x, capMoll n ψ x ∂ν₂ := fun n hn =>
    hu _ (contDiff_capMoll n hψ.continuous) (hasCompactSupport_capMoll n hψc) ((hsuppn n hn).trans hKW)
  -- products with a function bounded on `K` converge uniformly
  have hprod : ∀ {w : Euc d → ℝ} {M : ℝ}, (∀ x ∈ K, |w x| ≤ M) → 0 ≤ M →
      TendstoUniformly (fun n x => w x * capMoll n ψ x) (fun x => w x * ψ x) atTop := by
    intro w M hw hM
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hψu (ε / (M + 1)) (by positivity), eventually_ge_atTop N]
      with n hn hnN x
    rw [Real.dist_eq, ← mul_sub]
    by_cases hx : x ∈ K
    · rw [abs_mul]
      have h1 := hn x
      rw [Real.dist_eq] at h1
      calc |w x| * |ψ x - capMoll n ψ x| ≤ M * (ε / (M + 1)) :=
            mul_le_mul (hw x hx) h1.le (abs_nonneg _) hM
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
            nlinarith
    · rw [hoff n hnN x hx, hoffψ x hx, sub_self, mul_zero, abs_zero]
      exact hε
  -- convergence of the four terms
  have hρK : ∀ {ρ : Measure (Euc d)}, (∀ K ⊆ W, IsCompact K → ρ K < ⊤) → ρ K ≠ ⊤ :=
    fun hρ => (hρ K hKW hK).ne
  have hT2 : Tendsto (fun n => ∫ x, u x * capMoll n ψ x ∂μ) atTop (𝓝 (∫ x, u x * ψ x ∂μ)) := by
    refine tendsto_integral_of_tendstoUniformly hK (hρK hμ) (hprod hMu hMu0) ?_ ?_ (M := Mu * Mψ) ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      refine aestronglyMeasurable_of_continuousOn_of_support hK
        (hcu.mul (contDiff_capMoll n hψ.continuous).continuous.continuousOn) fun x hx => ?_
      rw [hoff n hn x hx, mul_zero]
    · filter_upwards [eventually_ge_atTop N] with n hn x hx
      rw [hoff n hn x hx, mul_zero]
    · intro x
      by_cases hx : x ∈ K
      · rw [abs_mul]; exact mul_le_mul (hMu x hx) (hMψ x) (abs_nonneg _) hMu0
      · rw [hoffψ x hx, mul_zero, abs_zero]; positivity
  have hTν : ∀ {ν : Measure (Euc d)}, (∀ K ⊆ W, IsCompact K → ν K < ⊤) →
      Tendsto (fun n => ∫ x, capMoll n ψ x ∂ν) atTop (𝓝 (∫ x, ψ x ∂ν)) := by
    intro ν hν
    refine tendsto_integral_of_tendstoUniformly hK (hρK hν) hψu ?_ ?_ (M := Mψ) hMψ
    · exact Eventually.of_forall fun n => (hmeasψn n).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop N] with n hn x hx
      exact hoff n hn x hx
  -- the gradient term
  have hcgu : ContinuousOn (gradient u) K :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn hcdu
  obtain ⟨Mg₀, hMg₀⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hψc.fderiv ℝ)
  set Mg := max Mg₀ 0
  have hnormgrad : ∀ (f : Euc d → ℝ) (x : Euc d), ‖gradient f x‖ = ‖fderiv ℝ f x‖ := fun f x => by
    simp [gradient]
  have hT1 : Tendsto (fun n => ∫ x in W, ⟪gradient u x, gradient (capMoll n ψ) x⟫_ℝ) atTop
      (𝓝 (∫ x in W, ⟪gradient u x, gradient ψ x⟫_ℝ)) := by
    set b := EuclideanSpace.basisFun (Fin d) ℝ
    have hpart : ∀ i : Fin d, TendstoUniformly (fun n => capMoll n (fun y => fderiv ℝ ψ y (b i)))
        (fun y => fderiv ℝ ψ y (b i)) atTop := fun i =>
      tendstoUniformly_capMoll ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ((hψc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (b i)) (by simp))
    have hunif : TendstoUniformly (fun n x => ⟪gradient u x, gradient (capMoll n ψ) x⟫_ℝ)
        (fun x => ⟪gradient u x, gradient ψ x⟫_ℝ) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      set δ := ε / ((d : ℝ) * Md + 1) with hδ
      have hδ0 : 0 < δ := by positivity
      have hall : ∀ᶠ n in atTop, ∀ i : Fin d, ∀ x,
          dist (fderiv ℝ ψ x (b i)) (capMoll n (fun y => fderiv ℝ ψ y (b i)) x) < δ :=
        Filter.eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hpart i) δ hδ0
      filter_upwards [hall, eventually_ge_atTop N] with n hn hnN x
      by_cases hx : x ∈ K
      · rw [Real.dist_eq, inner_gradient_eq_sum, inner_gradient_eq_sum, ← Finset.sum_sub_distrib]
        calc |∑ i, (fderiv ℝ u x (b i) * fderiv ℝ ψ x (b i) - fderiv ℝ u x (b i) * fderiv ℝ (capMoll n ψ) x (b i))|
            ≤ ∑ i : Fin d, |fderiv ℝ u x (b i) * fderiv ℝ ψ x (b i) -
                fderiv ℝ u x (b i) * fderiv ℝ (capMoll n ψ) x (b i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, Md * δ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← mul_sub, abs_mul, fderiv_capMoll_apply n hψ hψc]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) hMd0
              · rw [← Real.norm_eq_abs]
                refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
                simp only [b, EuclideanSpace.basisFun_apply, PiLp.norm_single, norm_one, mul_one]
                exact hMd x hx
              · have := hn i x
                rw [Real.dist_eq] at this
                exact this.le
          _ = (d : ℝ) * Md * δ := by simp [Finset.sum_const, Finset.card_univ]; ring
          _ < ε := by
              rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hMd0]
      · rw [hgradoff n hnN x hx, hgradoffψ x hx, inner_zero_right, dist_self]
        exact hε
    refine tendsto_integral_of_tendstoUniformly hK ?_ hunif ?_ ?_ (M := Md * Mg) ?_
    · exact ((Measure.restrict_apply_le _ _).trans_lt (hK.measure_lt_top (μ := volume))).ne
    · filter_upwards [eventually_ge_atTop N] with n hn
      refine aestronglyMeasurable_of_continuousOn_of_support hK
        (hcgu.inner ((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
          ((contDiff_capMoll n hψ.continuous).continuous_fderiv (by simp))).continuousOn) fun x hx => ?_
      rw [hgradoff n hn x hx, inner_zero_right]
    · filter_upwards [eventually_ge_atTop N] with n hn x hx
      rw [hgradoff n hn x hx, inner_zero_right]
    · intro x
      by_cases hx : x ∈ K
      · refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hnormgrad, hnormgrad]
        exact mul_le_mul (hMd x hx) ((hMg₀ x).trans (le_max_left _ _)) (norm_nonneg _) hMd0
      · rw [hgradoffψ x hx, inner_zero_right, abs_zero]
        exact mul_nonneg hMd0 (le_max_right _ _)
  -- pass to the limit
  have hlimL := hT1.add hT2
  have hlimR := (hTν hν₁).sub (hTν hν₂)
  refine tendsto_nhds_unique (hlimL.congr' ?_) hlimR
  filter_upwards [eventually_ge_atTop N] with n hn
  exact heq n hn

end ParameterizedWalk
