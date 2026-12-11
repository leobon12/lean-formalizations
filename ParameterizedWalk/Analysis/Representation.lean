import ParameterizedWalk.Analysis.GreenIdentity
import ParameterizedWalk.Analysis.RadialIntegral

/-!
# The representation formula `φ = Γ * (-Δφ)` (missing item M1 of the W5 notes)

Paper Convention 9.0(b) (blueprint): for `φ ∈ C²_c(ℝ^d)`, `d ≥ 2`, and every `x`,
`φ(x) = ∫ Γ(y - x) (-Δφ)(y) dy`.

Route (W5 notes (d), M1): the smooth radial approximants `Γ^ε(z) = F(‖z‖² + ε²)` have the explicit
Laplacian `-ΔΓ^ε = ψ_ε` (`laplacian_regularizedFundamental_sub`), a positive mollifier of mass one
(`integral_regularizedLaplacian`) with the scaling `ψ_ε(ε u) = ε^{-d} ψ_1(u)`.  Green's second identity on
`ℝ^d` (`integral_mul_laplacian_eq_integral_laplacian_mul`) gives `∫ Γ^ε(y - x)(-Δφ)(y) dy =
∫ ψ_ε(y - x) φ(y) dy`; as `ε → 0⁺` the right side tends to `φ(x)` (approximate identity) and the left
side to `∫ Γ(y - x)(-Δφ)(y) dy` (dominated convergence, `Γ` locally integrable, `|Γ^ε| ≤ |Γ| + |F(T)|`
on bounded sets by monotonicity of `F`).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

theorem measurable_regularizedLaplacian (ε : ℝ) : Measurable (regularizedLaplacian d ε) := by
  unfold regularizedLaplacian
  fun_prop

theorem integrable_regularizedLaplacian (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (regularizedLaplacian d ε) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_regularizedLaplacian hd hε]
  exact one_ne_zero

/-- Approximate identity: `∫ ψ_ε(y - x) φ(y) dy → φ(x)` as `ε → 0⁺`, for bounded continuous `φ`. -/
theorem tendsto_integral_regularizedLaplacian_mul (hd : 1 ≤ d) {φ : Euc d → ℝ}
    (hφ : Continuous φ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (x : Euc d) :
    Tendsto (fun ε => ∫ y, regularizedLaplacian d ε (y - x) * φ y) (𝓝[>] 0) (𝓝 (φ x)) := by
  have hlim : Tendsto (fun ε : ℝ => ∫ u, regularizedLaplacian d 1 u * φ (ε • u + x)) (𝓝[>] 0)
      (𝓝 (∫ u, regularizedLaplacian d 1 u * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => M * regularizedLaplacian d 1 u) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε => ((measurable_regularizedLaplacian 1).mul
        (hφ.measurable.comp ((measurable_const_smul ε).add_const x))).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun u => ?_
      have hpos := regularizedLaplacian_pos hd one_ne_zero u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) hpos.le
    · exact (integrable_regularizedLaplacian hd one_ne_zero).const_mul M
    · refine Eventually.of_forall fun u => (Tendsto.const_mul _ ?_)
      have h0 : Tendsto (fun ε : ℝ => ε • u + x) (𝓝 0) (𝓝 x) := by
        have := ((continuous_id.smul continuous_const).add continuous_const).tendsto
          (f := fun ε : ℝ => ε • u + x) 0
        simpa using this
      exact (hφ.tendsto x).comp (h0.mono_left nhdsWithin_le_nhds)
  rw [integral_mul_const, integral_regularizedLaplacian hd one_ne_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hεd : 0 < ε ^ d := pow_pos hε d
  have h := Measure.integral_comp_smul volume (fun z => regularizedLaplacian d ε z * φ (z + x)) ε
  rw [finrank_euc, abs_of_pos (inv_pos.2 hεd), smul_eq_mul] at h
  symm
  calc ∫ y, regularizedLaplacian d ε (y - x) * φ y
      = ∫ z, regularizedLaplacian d ε z * φ (z + x) := by
        rw [← integral_sub_right_eq_self (fun z => regularizedLaplacian d ε z * φ (z + x)) x]
        simp
    _ = ε ^ d * ∫ u, regularizedLaplacian d ε (ε • u) * φ (ε • u + x) := by
        rw [h]
        field_simp
    _ = ε ^ d * ∫ u, (ε ^ d)⁻¹ * (regularizedLaplacian d 1 u * φ (ε • u + x)) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [regularizedLaplacian_smul hd hε]
        ring
    _ = ∫ u, regularizedLaplacian d 1 u * φ (ε • u + x) := by
        rw [integral_const_mul]
        field_simp

/-- Monotonicity bound for the regularised profile: if `0 < s ≤ s + ε² ≤ T` then
`|F(s + ε²)| ≤ |F(s)| + |F(T)|`. -/
theorem abs_newtonProfile_add_le (hd : 2 ≤ d) {s t T : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t ≤ T) :
    |newtonProfile d t| ≤ |newtonProfile d s| + |newtonProfile d T| := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hT : 0 < T := lt_of_lt_of_le ht htT
  have h1 : newtonProfile d t ≤ newtonProfile d s :=
    (strictAntiOn_newtonProfile hd).antitoneOn hs ht hst
  have h2 : newtonProfile d T ≤ newtonProfile d t :=
    (strictAntiOn_newtonProfile hd).antitoneOn ht hT htT
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (newtonProfile d T), abs_nonneg (newtonProfile d s)]
  · linarith [le_abs_self (newtonProfile d s), abs_nonneg (newtonProfile d T)]

/-- `∫ Γ^ε(y - x) g(y) dy → ∫ Γ(y - x) g(y) dy` as `ε → 0⁺`, for `g` bounded measurable with support in
a ball. -/
theorem tendsto_integral_regularizedFundamental_mul (hd : 2 ≤ d) {g : Euc d → ℝ}
    (hg : AEStronglyMeasurable g) {M R : ℝ} (hM : ∀ y, |g y| ≤ M)
    (hR : ∀ y, g y ≠ 0 → y ∈ ball (0 : Euc d) R) (x : Euc d) :
    Tendsto (fun ε => ∫ y, regularizedFundamental d ε (y - x) * g y) (𝓝[>] 0)
      (𝓝 (∫ y, fundamentalSolution d (y - x) * g y)) := by
  have := nontrivial_euc (d := d) (by omega)
  set R₁ := ‖x‖ + R with hR₁
  set T := R₁ ^ 2 + 1 with hT
  set c := |newtonProfile d T|
  set B : Set (Euc d) := ball x (R₁ + 1)
  -- the dominating function
  have hint : IntegrableOn (fun y => fundamentalSolution d (y - x)) B :=
    integrableOn_ball_comp_sub (integrableOn_ball_fundamentalSolution hd (R₁ + 1)) x
  have hbound_int : Integrable (fun y => B.indicator (fun y => |fundamentalSolution d (y - x)| + c) y *
      |g y|) := by
    refine Integrable.mul_bdd (c := M) ?_ (continuous_abs.comp_aestronglyMeasurable hg)
      (Eventually.of_forall fun y => ?_)
    · rw [integrable_indicator_iff measurableSet_ball]
      exact hint.abs.add (integrableOn_const (measure_ball_lt_top).ne)
    · rw [Real.norm_eq_abs, abs_abs]; exact hM y
  have hsupp : ∀ y, g y ≠ 0 → y ∈ B ∧ ‖y - x‖ < R₁ := by
    intro y hy
    have hy' := hR y hy
    rw [mem_ball, dist_zero_right] at hy'
    have : ‖y - x‖ < R₁ := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ < R + ‖x‖ := by linarith
        _ = R₁ := by rw [hR₁]; ring
    exact ⟨by rw [mem_ball, dist_eq_norm]; linarith, this⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => B.indicator (fun y => |fundamentalSolution d (y - x)| + c) y * |g y|) ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun ε =>
      ((measurable_regularizedFundamental ε).comp (measurable_id.sub_const x)).aestronglyMeasurable.mul hg
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    filter_upwards [Measure.ae_ne volume x] with y hyx
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hgy : g y = 0
    · simp [hgy]
    obtain ⟨hyB, hyR⟩ := hsupp y hgy
    rw [indicator_of_mem hyB]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hs : 0 < ‖y - x‖ ^ 2 := by
      have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      positivity
    have hε2 : ε ^ 2 ≤ 1 := by
      have := hε.2
      have : 0 < ε := hε.1
      nlinarith
    exact abs_newtonProfile_add_le hd hs (le_add_of_nonneg_right (sq_nonneg ε))
      (by nlinarith [norm_nonneg (y - x)])
  · filter_upwards [Measure.ae_ne volume x] with y hyx
    refine Tendsto.mul_const _ ?_
    have hs : 0 < ‖y - x‖ ^ 2 := by
      have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      positivity
    have h1 : Tendsto (fun ε : ℝ => ‖y - x‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖y - x‖ ^ 2)) := by
      have : Tendsto (fun ε : ℝ => ‖y - x‖ ^ 2 + ε ^ 2) (𝓝 0) (𝓝 (‖y - x‖ ^ 2 + 0 ^ 2)) :=
        (continuous_const.add (continuous_pow 2)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact (continuousAt_newtonProfile hd hs).tendsto.comp h1

/-- **Representation formula** (Paper Convention 9.0(b); missing item M1 of the W5 notes):
for `φ ∈ C²_c(ℝ^d)`, `d ≥ 2`, `φ(x) = ∫ Γ(y - x) (-Δφ)(y) dy`. -/
theorem integral_fundamentalSolution_mul_neg_laplacian (hd : 2 ≤ d) {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (x : Euc d) :
    ∫ y, fundamentalSolution d (y - x) * -Δ φ y = φ x := by
  -- bounds on `φ` and `Δφ`
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  obtain ⟨M', hM'⟩ := hΔc.bounded_above_of_compact_support (hasCompactSupport_laplacian hφc)
  obtain ⟨R, hR⟩ : ∃ R, tsupport φ ⊆ ball (0 : Euc d) R :=
    hφc.isCompact.isBounded.subset_ball 0
  -- step 1: Green's identity for `Γ^ε`
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∫ y, regularizedFundamental d ε (y - x) * -Δ φ y =
        ∫ y, regularizedLaplacian d ε (y - x) * φ y := by
    intro ε hε
    have hG := integral_mul_laplacian_eq_integral_laplacian_mul isOpen_univ
      ((contDiff_regularizedFundamental_sub hd hε.ne' x).contDiffOn (n := 2)) hφ hφc
      (subset_univ _)
    simp_rw [mul_neg, integral_neg, hG, laplacian_regularizedFundamental_sub hd hε.ne' x,
      neg_mul, integral_neg, neg_neg]
  -- step 2: the two limits
  have hL := tendsto_integral_regularizedLaplacian_mul (d := d) (by omega) hφ.continuous
    (M := M) (fun y => by simpa [Real.norm_eq_abs] using hM y) x
  have hR' := tendsto_integral_regularizedFundamental_mul hd (g := fun y => -Δ φ y)
    hΔc.neg.aestronglyMeasurable (M := M') (R := R)
    (fun y => by simpa [Real.norm_eq_abs, abs_neg] using hM' y)
    (fun y hy => hR (tsupport_laplacian_subset φ (subset_tsupport _ (by simpa using hy)))) x
  have hR'' : Tendsto (fun ε => ∫ y, regularizedLaplacian d ε (y - x) * φ y) (𝓝[>] 0)
      (𝓝 (∫ y, fundamentalSolution d (y - x) * -Δ φ y)) :=
    hR'.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using hstep ε hε)
  exact tendsto_nhds_unique hR'' hL

/-- The representation formula with the kernel `Γ(x - y)`. -/
theorem integral_fundamentalSolution_sub_mul_neg_laplacian (hd : 2 ≤ d) {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (x : Euc d) :
    ∫ y, fundamentalSolution d (x - y) * -Δ φ y = φ x := by
  simp_rw [fundamentalSolution_sub_comm x]
  exact integral_fundamentalSolution_mul_neg_laplacian hd hφ hφc x

end ParameterizedWalk
