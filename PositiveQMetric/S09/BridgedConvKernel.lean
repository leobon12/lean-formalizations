import PositiveQMetric.S09.BridgedCellFx
import PositiveQMetric.Prelim.E21StationaryIncrement
import PositiveQMetric.Prelim.E21StationaryVariance
import PositiveQMetric.Prelim.E21StationaryComparison
import PositiveQMetric.S07.BridgedInputs

/-!
# The convolution terminal field: its kernel, versions and coarse projection (bridged, §9 for
the convolution objective)

For the convolution objective the terminal field is `Xₙ = H_{0,1} * ρ_{2^{-n}}` (`srcX ρ Fd n`), the
white-noise integral of `qₙ(x) = convolutionVector K 1 ρ 2^{-n} x`. This file provides:
* `convKernelMap Kn ρ n : C(Space d, WN d)` (continuity from E-21's increment bound);
* `convKernel_version`: `Xₙ(x) = W(qₙ(x))` a.s., for every white noise and fine version;
* `convKernelMap_variance`: `‖qₙ(x)‖² ≤ V (n+1)`;
* `coarseConvKernel Kn ρ n K`: the orthogonal projection of `qₙ` onto the coarse subspace at
  `2^{-K}`; it has the same pairing as `qₙ` with every coarse vector (`inner_coarseConvKernel`), and
  `‖·‖² ≤ V (K+1)` (`coarseConvKernel_variance`, from E-21's comparison `‖qₙ − gₙ‖² ≤ V₁` and
  `P gₙ = g_K`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ}

instance coarseSub_completeSpace (c : ℝ) : CompleteSpace (coarseSub d c) :=
  (isClosed_coarseSub c).completeSpace_coe

variable [NeZero d]

/-- The convolution kernel `x ↦ qₙ(x)` of `Xₙ = H_{0,1} * ρ_{2^{-n}}`. -/
def convKernelMap (Kn : NoiseKernel d) (ρ : Mollifier d) (n : ℕ) : C(Space d, WhiteNoiseIndex d) :=
  ⟨fun x => convolutionVector Kn ⟨1, zero_lt_one⟩ ρ (dyadicScale (n : ℝ≥0)) x, by
    obtain ⟨L, hL, hinc⟩ := convolutionVector_sub_norm_sq_le Kn ρ
    set ε := dyadicScale (n : ℝ≥0) with hε
    have hε0 : 0 < ε.1 := ε.2
    have hεle : ε.1 ≤ 1 := dyadicScale_le_one _
    have hK0 : 0 ≤ Real.sqrt L / ε.1 := div_nonneg (Real.sqrt_nonneg _) hε0.le
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt L / ε.1, hK0⟩) fun z w => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have h := hinc ε hεle z w
    have h2 : ‖convolutionVector Kn ⟨1, zero_lt_one⟩ ρ ε z -
        convolutionVector Kn ⟨1, zero_lt_one⟩ ρ ε w‖ ≤
        Real.sqrt (L * ‖z - w‖ ^ 2 / ε.1 ^ 2) := Real.le_sqrt_of_sq_le h
    have h3 : Real.sqrt (L * ‖z - w‖ ^ 2 / ε.1 ^ 2) = Real.sqrt L / ε.1 * ‖z - w‖ := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul hL.le, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq hε0.le]
      ring
    rw [h3] at h2
    exact h2⟩

theorem convKernelMap_apply (Kn : NoiseKernel d) (ρ : Mollifier d) (n : ℕ) (x : Space d) :
    convKernelMap Kn ρ n x =
      convolutionVector Kn ⟨1, zero_lt_one⟩ ρ (dyadicScale (n : ℝ≥0)) x := rfl

/-- **The convolution field is a version of `W ∘ qₙ`.** -/
theorem convKernel_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (Kn : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) (n : ℕ) (x : Space d) :
    (fun ω => srcX ρ Fd n ω x) =ᵐ[P] W (convKernelMap Kn ρ n x) := by
  have hp : ∀ φ : Test d, (fun ω => Fd ω φ) =ᵐ[P]
      W (KernelBand.wnsFine Kn (⟨1, zero_lt_one⟩ : Scale).1 φ) := by
    intro φ
    rw [← fineVector_eq_wnsFine]
    exact hF.ae_pairing φ
  exact stationaryField_ae_eq_integral Kn ρ (n : ℝ≥0) hp x

/-- The point variance of the convolution kernel. -/
theorem convKernelMap_variance (Kn : NoiseKernel d) (ρ : Mollifier d) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ (n : ℕ) (x : Space d), ‖convKernelMap Kn ρ n x‖ ^ 2 ≤ V * ((n : ℝ) + 1) := by
  obtain ⟨C, hC, hvar⟩ := convolutionVector_norm_sq_le Kn ρ
  refine ⟨C + 1, by linarith, fun n x => ?_⟩
  have h := hvar ⟨1, zero_lt_one⟩ (dyadicScale (n : ℝ≥0)) (dyadicScale_le_one _) x
  have hl : Real.log ((⟨1, zero_lt_one⟩ : Scale).1 / (dyadicScale (n : ℝ≥0)).1) =
      (n : ℝ) * Real.log 2 := by
    have := log_inv_dyadicScale (n : ℝ≥0)
    simpa using this
  rw [convKernelMap_apply]
  rw [hl] at h
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- The orthogonal projection of the convolution kernel onto the coarse subspace at `2^{-K}`. -/
def coarseConvKernel (Kn : NoiseKernel d) (ρ : Mollifier d) (n K : ℕ) :
    C(Space d, WhiteNoiseIndex d) :=
  ⟨fun x => (coarseSub d (cutoffScale K)).starProjection (convKernelMap Kn ρ n x),
    (coarseSub d (cutoffScale K)).starProjection.continuous.comp (convKernelMap Kn ρ n).continuous⟩

theorem inner_coarseConvKernel (Kn : NoiseKernel d) (ρ : Mollifier d) (n K : ℕ) (x : Space d)
    {u : WhiteNoiseIndex d} (hu : u ∈ coarseSub d (cutoffScale K)) :
    ⟪convKernelMap Kn ρ n x, u⟫ = ⟪coarseConvKernel Kn ρ n K x, u⟫ := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := coarseSub d (cutoffScale K))
    (convKernelMap Kn ρ n x)
  have h0 := Submodule.inner_left_of_mem_orthogonal hu h
  rw [inner_sub_left, sub_eq_zero] at h0
  exact h0

/-- **The coarse projection has variance of order `K`.** -/
theorem coarseConvKernel_variance (Kn : NoiseKernel d) (ρ : Mollifier d) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ (n K : ℕ) (x : Space d),
      ‖coarseConvKernel Kn ρ n K x‖ ^ 2 ≤ V * ((K : ℝ) + 1) := by
  obtain ⟨V₁, hV₁, hcmp⟩ := convolutionVector_sub_bandVec_norm_sq_le Kn ρ
  obtain ⟨V₂, hV₂, hvar⟩ := convKernelMap_variance Kn ρ
  refine ⟨4 + 2 * V₁ + V₂, by linarith, fun n K x => ?_⟩
  set P := (coarseSub d (cutoffScale K)).starProjection with hP
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  by_cases hKn : K ≤ n
  · -- P qₙ = g_K + P (qₙ − gₙ)
    have hgK : P (sharpKernelMap Kn K x) = sharpKernelMap Kn K x :=
      Submodule.starProjection_eq_self_iff.2 (sharpKernelMap_mem_coarseSub Kn le_rfl x)
    have hgd : P (sharpKernelMap Kn n x - sharpKernelMap Kn K x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).2 (sharpKernelMap_sub_mem_orthogonal Kn hKn x)
    have hsplit : coarseConvKernel Kn ρ n K x = sharpKernelMap Kn K x +
        P (convKernelMap Kn ρ n x - sharpKernelMap Kn n x) := by
      change P (convKernelMap Kn ρ n x) = _
      have e : convKernelMap Kn ρ n x = sharpKernelMap Kn K x +
          (sharpKernelMap Kn n x - sharpKernelMap Kn K x) +
          (convKernelMap Kn ρ n x - sharpKernelMap Kn n x) := by abel
      rw [e, map_add, map_add, hgK, hgd, add_zero]
      congr 1
      congr 1
      abel
    have hdiff : ‖convKernelMap Kn ρ n x - sharpKernelMap Kn n x‖ ^ 2 ≤ V₁ := by
      have h := hcmp (dyadicScale (n : ℝ≥0)) (dyadicScale (n : ℝ≥0)) (dyadicScale_le_one _)
        le_rfl (by have := (dyadicScale (n : ℝ≥0)).2; linarith) x
      rw [convKernelMap_apply, sharpKernelMap_eq_bandVec]
      have e : ((dyadicScale (n : ℝ≥0)).1 : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by simp [dyadicScale]
      rw [e] at h
      exact h
    have hP1 : ‖P (convKernelMap Kn ρ n x - sharpKernelMap Kn n x)‖ ^ 2 ≤ V₁ :=
      (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2).trans
        hdiff
    have hgK2 : ‖sharpKernelMap Kn K x‖ ^ 2 ≤ K := by
      rw [norm_sharpKernelMap_sq]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    rw [hsplit]
    have hn := norm_add_le (sharpKernelMap Kn K x)
      (P (convKernelMap Kn ρ n x - sharpKernelMap Kn n x))
    have ha := norm_nonneg (sharpKernelMap Kn K x)
    have hb := norm_nonneg (P (convKernelMap Kn ρ n x - sharpKernelMap Kn n x))
    have hab := norm_nonneg (sharpKernelMap Kn K x +
      P (convKernelMap Kn ρ n x - sharpKernelMap Kn n x))
    nlinarith [sq_nonneg (‖sharpKernelMap Kn K x‖ -
      ‖P (convKernelMap Kn ρ n x - sharpKernelMap Kn n x)‖)]
  · have hnK : (n : ℝ) ≤ K := by exact_mod_cast (not_le.1 hKn).le
    have h1 : ‖coarseConvKernel Kn ρ n K x‖ ^ 2 ≤ ‖convKernelMap Kn ρ n x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
    have h2 := hvar n x
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.convKernel_version
#print axioms PositiveQMetric.convKernelMap_variance
#print axioms PositiveQMetric.coarseConvKernel_variance
