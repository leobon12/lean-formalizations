import ParameterizedWalk.Brownian.WeakMaximumPrinciple
import ParameterizedWalk.Analysis.Weyl
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Weyl's lemma for locally integrable functions (Paper Lemma 9.8, last sentence; packet PW2-P2)

A locally integrable `h` on an open set `O` with `∫ h Δφ = 0` for all `φ ∈ C_c^∞(O)` agrees almost everywhere on `O`
with a function that is `C^∞` on `O` (`exists_contDiffOn_ae_eq_of_weaklyHarmonic`). This is the "`C¹_loc`
representative" of a distributional solution in Paper Lemma 9.8 (blueprint Cor 9.7.A for `L¹_loc`).

Route (no mean value property): the mollifications `u_k = ρ_k * h` are smooth and harmonic near a ball, so the
representation formula of the continuous Weyl lemma (`eq_integral_cutoffKernel`) gives `u_k(x) = ∫ u_k K(x,·)`;
as `k → ∞`, `u_k(x) → h(x)` for a.e. `x` (Lebesgue differentiation, `ae_convolution_tendsto_right_of_locallyIntegrable`)
and `∫ u_k K(x,·) → ∫ h K(x,·)` (Fubini, the kernel is continuous with compact support); `x ↦ ∫ h K(x,·)` is a sum of
convolutions with `C_c^∞` kernels, hence smooth. Local representatives agree on overlaps (continuous and a.e. equal),
which glues them.
-/

open MeasureTheory Metric Filter Set Function InnerProductSpace
open scoped Convolution Laplacian ContDiff RealInnerProductSpace Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Mollification of locally integrable functions -/

section Moll

variable {ρ g : Euc d → ℝ}

lemma fderiv_moll_left_apply_of_locallyIntegrable (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (hg : LocallyIntegrable g) (x e : Euc d) :
    fderiv ℝ (moll ρ g) x e = ∫ t, fderiv ℝ ρ t e * g (x - t) := by
  have h := hρc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hρ hg x
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply]
  · rfl
  · exact (hρc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv one_ne_zero) hg x

lemma contDiff_moll_of_locallyIntegrable (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    (hg : LocallyIntegrable g) : ContDiff ℝ ∞ (moll ρ g) :=
  hρc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hg

/-- `Δ(ρ ⋆ g)(x) = ∫ Δρ(t) g(x - t) dt`, for `ρ ∈ C_c^∞` and locally integrable `g`. -/
theorem laplacian_moll_left_of_locallyIntegrable (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    (hg : LocallyIntegrable g) (x : Euc d) :
    Δ (moll ρ g) x = ∫ t, Δ ρ t * g (x - t) := by
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by simp)
  have hsmooth : ContDiff ℝ 2 (moll ρ g) := (contDiff_moll_of_locallyIntegrable hρc hρ hg).of_le (by simp)
  set e := EuclideanSpace.basisFun (Fin d) ℝ with he
  have hρi : ∀ i, ContDiff ℝ 1 (fun t => fderiv ℝ ρ t (e i)) := fun i =>
    (hρ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hρic : ∀ i, HasCompactSupport (fun t => fderiv ℝ ρ t (e i)) := fun i =>
    (hρc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (e i)) (by simp)
  have h1 : ∀ i, (fun y => fderiv ℝ (moll ρ g) y (e i)) = moll (fun t => fderiv ℝ ρ t (e i)) g := by
    intro i
    funext y
    rw [fderiv_moll_left_apply_of_locallyIntegrable hρc (hρ.of_le (by simp)) hg y (e i)]
    rfl
  have hint : ∀ i, Integrable fun t => fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) * g (x - t) := by
    intro i
    have hc : Continuous fun t => fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) :=
      ((hρi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport fun t => fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) :=
      ((hρic i).fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (e i)) (by simp)
    exact hcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hc hg x
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hsmooth.contDiffOn (mem_univ x), ← he]
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun i _ => fderiv_moll_left_apply_of_locallyIntegrable (hρic i) (hρi i) hg x (e i),
    ← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ∑ i, fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) * g (x - t) = Δ ρ t * g (x - t)
  rw [← Finset.sum_mul, laplacian_eq_sum_coordinate_second isOpen_univ hρ2.contDiffOn (mem_univ t), ← he]

/-- **Mollifications of a weakly harmonic function are harmonic** where the mollifier sees only `O`: if
`tsupport ρ ⊆ B̄_s(0)`, `B̄_s(x) ⊆ O` and `g = h` on `B̄_s(x)`, then `Δ(ρ ⋆ g)(x) = 0`. -/
theorem laplacian_moll_eq_zero {O : Set (Euc d)} {h : Euc d → ℝ}
    (hw : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O → ∫ y, h y * Δ φ y = 0)
    (hg : LocallyIntegrable g) (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) {s : ℝ}
    (hρs : tsupport ρ ⊆ closedBall 0 s) {x : Euc d} (hxO : closedBall x s ⊆ O)
    (hgx : ∀ y ∈ closedBall x s, g y = h y) :
    Δ (moll ρ g) x = 0 := by
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by simp)
  rw [laplacian_moll_left_of_locallyIntegrable hρc hρ hg x]
  set φ : Euc d → ℝ := fun y => ρ (x - y) with hφ
  have hφs : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφsupp : tsupport φ ⊆ closedBall x s := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have hy' : x - y ∈ tsupport ρ := subset_tsupport ρ hy
    have := hρs hy'
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact this
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x s) (subset_tsupport φ |>.trans hφsupp)
  have hΔφ : ∀ y, Δ φ y = Δ ρ (x - y) := fun y => laplacian_comp_const_sub hρ2 x y
  have h0 := hw φ hφs hφc (hφsupp.trans hxO)
  rw [← integral_sub_left_eq_self (fun t => Δ ρ t * g (x - t)) volume x]
  simp only [sub_sub_cancel]
  rw [← h0]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hΔφ y, mul_comm]
  by_cases hy : y ∈ closedBall x s
  · rw [hgx y hy]
  · have : Δ ρ (x - y) = 0 := by
      rw [← hΔφ y]
      exact laplacian_eq_zero_of_notMem_tsupport fun h' => hy (hφsupp h')
    rw [this, mul_zero, mul_zero]

end Moll

/-! ### Moving the mollifier onto a test function -/

section Transpose

variable {ρ g ψ : Euc d → ℝ}

/-- `∫ (ρ ⋆ g) ψ = ∫ g(z) ∫ ρ(t) ψ(z + t) dt dz`, for `ρ, g` integrable and `ψ` bounded continuous. -/
theorem integral_moll_mul_eq (hρ : Integrable ρ) (hg : Integrable g) (hψ : Continuous ψ) {M : ℝ}
    (hψM : ∀ y, |ψ y| ≤ M) :
    ∫ y, moll ρ g y * ψ y = ∫ z, g z * ∫ t, ρ t * ψ (z + t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψM 0)
  -- the first product integrand
  have hP1 : Integrable (fun p : Euc d × Euc d => ρ p.2 * g (p.1 - p.2) * ψ p.1) (volume.prod volume) := by
    have h0 := hρ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
    refine (h0.mul_bdd (c := M) (hψ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hψM _)).congr ?_
    exact Eventually.of_forall fun p => by simp
  -- the second product integrand
  have hP2 : Integrable (fun p : Euc d × Euc d => ρ p.1 * (g p.2 * ψ (p.2 + p.1))) (volume.prod volume) := by
    have h0 : Integrable (fun p : Euc d × Euc d => ρ p.1 * g p.2) (volume.prod volume) := hρ.mul_prod hg
    refine (h0.mul_bdd (c := M) (hψ.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hψM _)).congr ?_
    exact Eventually.of_forall fun p => by simp only [Function.comp_apply, Pi.add_apply]; ring
  have h1 : ∫ y, moll ρ g y * ψ y = ∫ y, ∫ t, ρ t * g (y - t) * ψ y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [moll_apply]
    rw [← integral_mul_const]
  have h2 : ∫ y, ∫ t, ρ t * g (y - t) * ψ y = ∫ t, ∫ y, ρ t * g (y - t) * ψ y :=
    integral_integral_swap (f := fun y t => ρ t * g (y - t) * ψ y) hP1
  have h3 : ∀ t, ∫ y, ρ t * g (y - t) * ψ y = ∫ z, ρ t * (g z * ψ (z + t)) := by
    intro t
    have := integral_sub_right_eq_self (fun z => ρ t * (g z * ψ (z + t))) t (μ := volume)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sub_add_cancel]
    ring
  have h4 : ∫ t, ∫ z, ρ t * (g z * ψ (z + t)) = ∫ z, ∫ t, ρ t * (g z * ψ (z + t)) :=
    integral_integral_swap (f := fun t z => ρ t * (g z * ψ (z + t))) hP2
  rw [h1, h2]
  simp_rw [h3]
  rw [h4]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  ring

/-- For a normed bump `ρ` and uniformly continuous bounded `ψ`, `z ↦ ∫ ρ(t) ψ(z + t) dt` is `ε`-close to `ψ`
once `ψ` oscillates by at most `ε` on balls of radius `rOut`. -/
theorem abs_integral_bump_shift_sub_le (b : ContDiffBump (0 : Euc d)) {ε : ℝ}
    (hψ : Continuous ψ) {M : ℝ} (hψM : ∀ y, |ψ y| ≤ M)
    (hosc : ∀ z t, ‖t‖ < b.rOut → |ψ (z + t) - ψ z| ≤ ε) (z : Euc d) :
    |(∫ t, b.normed volume t * ψ (z + t)) - ψ z| ≤ ε := by
  have hρi : Integrable (b.normed volume) := b.integrable_normed
  have hint : Integrable fun t => b.normed volume t * ψ (z + t) :=
    hρi.mul_bdd (c := M) (hψ.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hψM _)
  have hone : ∫ t, b.normed volume t = 1 := b.integral_normed
  have hdiff : (∫ t, b.normed volume t * ψ (z + t)) - ψ z = ∫ t, b.normed volume t * (ψ (z + t) - ψ z) := by
    have : ψ z = ∫ t, b.normed volume t * ψ z := by rw [integral_mul_const, hone, one_mul]
    rw [this, ← integral_sub hint (hρi.mul_const _)]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [← this]
      ring
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hρi.mul_const ε) (Eventually.of_forall fun t => ?_)).trans
    (le_of_eq (by rw [integral_mul_const, hone, one_mul]))
  rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed t), Real.norm_eq_abs]
  by_cases ht : ‖t‖ < b.rOut
  · exact mul_le_mul_of_nonneg_left (hosc z t ht) (b.nonneg_normed t)
  · have h0 : b.normed volume t = 0 := by
      by_contra hne
      have hmem : t ∈ Function.support (b.normed volume) := hne
      rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
      exact ht hmem
    rw [h0, zero_mul, zero_mul]

end Transpose

/-! ### The representation kernel away from its singularity -/

section Smooth

/-- **The kernel `K_χ(x,·)` away from its singularity.** With `χ ∈ C^∞` supported in `B_r(x₀)` and equal to `1` on an
open `V ⊇ B̄_{3r/4}(x₀)`, there are `C_c^∞` kernels `K₀`, `K₁` (cut-offs of `Γ`, `∇Γ` away from `0`) with
`K_χ(x,y) = Δχ(y) K₀(x - y) + ⟪-2∇χ(y), K₁(x - y)⟫` for `x ∈ B_{r/2}(x₀)` and all `y`. -/
theorem exists_cutoffKernel_eq (hd : 2 ≤ d) {x₀ : Euc d} {r : ℝ} (hr : 0 < r) {χ : Euc d → ℝ}
    {V : Set (Euc d)} (hχW : tsupport χ ⊆ ball x₀ r) (hV : IsOpen V)
    (hKV : closedBall x₀ (3 * r / 4) ⊆ V) (hχ1 : EqOn χ 1 V) :
    ∃ (K₀ : Euc d → ℝ) (K₁ : Euc d → Euc d), ContDiff ℝ ∞ K₀ ∧ HasCompactSupport K₀ ∧
      ContDiff ℝ ∞ K₁ ∧ HasCompactSupport K₁ ∧
      ∀ x ∈ ball x₀ (r / 2), ∀ y,
        cutoffKernel d χ x y = Δ χ y * K₀ (x - y) + ⟪(-2 : ℝ) • gradient χ y, K₁ (x - y)⟫_ℝ := by
  -- the kernel cutoff `κ`, equal to `1` on the annulus `r/4 ≤ ‖z‖ ≤ 3r/2`
  have hAnnc : IsCompact (closedBall (0 : Euc d) (3 * r / 2) \ ball 0 (r / 4)) :=
    (isCompact_closedBall 0 _).diff isOpen_ball
  have hAnn0 : closedBall (0 : Euc d) (3 * r / 2) \ ball 0 (r / 4) ⊆ {0}ᶜ := by
    intro z hz hz0
    rw [mem_singleton_iff] at hz0
    exact hz.2 (by rw [hz0]; exact mem_ball_self (by positivity))
  obtain ⟨κ, V', hκ, hκc, hκW, hV', hAV', hκ1⟩ :=
    exists_cutoff_eq_one hAnnc isOpen_compl_singleton hAnn0
  have hΓs : ContDiffOn ℝ ∞ (fundamentalSolution d) {0}ᶜ := fun z hz => by
    have := contDiffAt_fundamentalSolution_sub hd (n := ∞) (0 : Euc d) (x := z) hz
    simp only [sub_zero] at this
    exact this.contDiffWithinAt
  refine ⟨fun z => κ z • fundamentalSolution d z, fun z => κ z • fundamentalGradient d z,
    contDiff_smul_of_tsupport_subset isOpen_compl_singleton hκ hκW hΓs, hκc.smul_right,
    contDiff_smul_of_tsupport_subset isOpen_compl_singleton hκ hκW fun z hz =>
      (contDiffAt_fundamentalGradient hz).contDiffWithinAt, hκc.smul_right, ?_⟩
  intro x hx y
  rw [mem_ball] at hx
  by_cases hy : y ∈ tsupport χ ∧ y ∉ V
  · have hy1 : dist y x₀ < r := by
      have := hχW hy.1; rwa [mem_ball] at this
    have hy2 : 3 * r / 4 < dist y x₀ := by
      by_contra h'
      exact hy.2 (hKV (by rw [mem_closedBall]; linarith))
    have hxy : x - y ∈ closedBall (0 : Euc d) (3 * r / 2) \ ball 0 (r / 4) := by
      rw [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt, ← dist_eq_norm]
      constructor
      · linarith [dist_triangle x x₀ y, dist_comm y x₀]
      · linarith [dist_triangle y x x₀, dist_comm x y]
    have hκ1' : κ (x - y) = 1 := hκ1 (hAV' hxy)
    have hΓ : fundamentalSolution d (y - x) = fundamentalSolution d (x - y) :=
      fundamentalSolution_sub_comm y x
    have hG : fundamentalGradient d (y - x) = -fundamentalGradient d (x - y) := by
      rw [← fundamentalGradient_neg, neg_sub]
    simp only [cutoffKernel, hκ1', one_smul, hΓ, hG, inner_neg_right, real_inner_smul_left, smul_eq_mul,
      one_mul]
    ring
  · obtain ⟨h1, h2⟩ : gradient χ y = 0 ∧ Δ χ y = 0 := by
      rcases (not_and_or.1 hy).imp_right not_not.1 with hy' | hy'
      · exact ⟨gradient_eq_zero_of_notMem_tsupport hy', laplacian_eq_zero_of_notMem_tsupport hy'⟩
      · exact ⟨gradient_eq_zero_of_eqOn_one hV hχ1 hy', laplacian_eq_zero_of_eqOn_one hV hχ1 hy'⟩
    simp [cutoffKernel, h1, h2]

/-- `K_χ(x,·)` vanishes off `tsupport χ`. -/
theorem cutoffKernel_eq_zero_of_notMem {χ : Euc d → ℝ} (x : Euc d) {y : Euc d} (hy : y ∉ tsupport χ) :
    cutoffKernel d χ x y = 0 := by
  simp [cutoffKernel, gradient_eq_zero_of_notMem_tsupport hy, laplacian_eq_zero_of_notMem_tsupport hy]

/-- **The representation integral is smooth** (as in `exists_contDiff_eqOn_of_isWeaklyHarmonicOn`, for integrable
`g`): with `χ ∈ C_c^∞(B_r(x₀))` equal to `1` on an open `V ⊇ B̄_{3r/4}(x₀)`, `x ↦ ∫ g K_χ(x,·)` agrees on
`B_{r/2}(x₀)` with a `C^∞` function (a sum of convolutions of integrable functions with `C_c^∞` kernels). -/
theorem exists_contDiff_eqOn_integral_cutoffKernel (hd : 2 ≤ d) {g : Euc d → ℝ} (hg : Integrable g)
    {x₀ : Euc d} {r : ℝ} (hr : 0 < r) {χ : Euc d → ℝ} {V : Set (Euc d)} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ ball x₀ r) (hV : IsOpen V)
    (hKV : closedBall x₀ (3 * r / 4) ⊆ V) (hχ1 : EqOn χ 1 V) :
    ∃ H : Euc d → ℝ, ContDiff ℝ ∞ H ∧
      EqOn (fun x => ∫ y, g y * cutoffKernel d χ x y) H (ball x₀ (r / 2)) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  obtain ⟨K₀, K₁, hK₀s, hK₀c, hK₁s, hK₁c, hK⟩ := exists_cutoffKernel_eq hd hr hχW hV hKV hχ1
  -- the densities
  have hgc : Continuous (gradient χ) := continuous_gradient_of_contDiff hχ (by simp)
  obtain ⟨CL, hCL⟩ := (continuous_laplacian hχ2).bounded_above_of_compact_support (hasCompactSupport_laplacian hχc)
  obtain ⟨CG, hCG⟩ := hgc.bounded_above_of_compact_support (hχc.fderiv ℝ |>.comp_left
    (g := fun L : Euc d →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ (Euc d)).symm L) (by simp))
  have hg₀ : Integrable fun y => g y * Δ χ y :=
    hg.mul_bdd (c := CL) (continuous_laplacian hχ2).aestronglyMeasurable (Eventually.of_forall hCL)
  have hg₁ : Integrable fun y => (-2 * g y) • gradient χ y := by
    refine Integrable.mono' ((hg.norm.const_mul 2).mul_const CG)
      (((hg.aestronglyMeasurable.const_mul (-2)).smul hgc.aestronglyMeasurable))
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two, Real.norm_eq_abs]
    have := hCG y
    nlinarith [abs_nonneg (g y), norm_nonneg (gradient χ y)]
  refine ⟨convolution (fun y => g y * Δ χ y) K₀ (ContinuousLinearMap.lsmul ℝ ℝ) volume +
    convolution (fun y => (-2 * g y) • gradient χ y) K₁ (innerSL ℝ) volume, ?_, ?_⟩
  · exact (hK₀c.contDiff_convolution_right _ hg₀.locallyIntegrable hK₀s).add
      (hK₁c.contDiff_convolution_right _ hg₁.locallyIntegrable hK₁s)
  · intro x hx
    have hin : ∀ v w : Euc d, (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) v w = ⟪v, w⟫_ℝ :=
      fun v w => rfl
    simp only [Pi.add_apply, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hin]
    obtain ⟨B₀, hB₀⟩ := hK₀s.continuous.bounded_above_of_compact_support hK₀c
    obtain ⟨B₁, hB₁⟩ := hK₁s.continuous.bounded_above_of_compact_support hK₁c
    have hI₀ : Integrable fun t => g t * Δ χ t * K₀ (x - t) :=
      hg₀.mul_bdd (c := B₀) (hK₀s.continuous.comp (continuous_sub_left x)).aestronglyMeasurable
        (Eventually.of_forall fun t => hB₀ (x - t))
    have hI₁ : Integrable fun t => ⟪(-2 * g t) • gradient χ t, K₁ (x - t)⟫_ℝ := by
      refine Integrable.mono' (hg₁.norm.mul_const B₁)
        ((hg₁.aestronglyMeasurable.aemeasurable.inner
          (hK₁s.continuous.comp (continuous_sub_left x)).aemeasurable).aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB₁ (x - t)) (norm_nonneg _))
    rw [← integral_add hI₀ hI₁]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hK x hx y, real_inner_smul_left, real_inner_smul_left]
    ring

/-- `K_χ(x,·)` is continuous with compact support for `x ∈ B_{r/2}(x₀)`. -/
theorem continuous_cutoffKernel (hd : 2 ≤ d) {x₀ : Euc d} {r : ℝ} (hr : 0 < r) {χ : Euc d → ℝ}
    {V : Set (Euc d)} (hχ : ContDiff ℝ ∞ χ) (hχW : tsupport χ ⊆ ball x₀ r) (hV : IsOpen V)
    (hKV : closedBall x₀ (3 * r / 4) ⊆ V) (hχ1 : EqOn χ 1 V) {x : Euc d} (hx : x ∈ ball x₀ (r / 2)) :
    Continuous (cutoffKernel d χ x) := by
  obtain ⟨K₀, K₁, hK₀s, -, hK₁s, -, hK⟩ := exists_cutoffKernel_eq hd hr hχW hV hKV hχ1
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hgc : Continuous (gradient χ) := continuous_gradient_of_contDiff hχ (by simp)
  have : cutoffKernel d χ x = fun y => Δ χ y * K₀ (x - y) + ⟪(-2 : ℝ) • gradient χ y, K₁ (x - y)⟫_ℝ :=
    funext (hK x hx)
  rw [this]
  have h1 : Continuous fun y => (-2 : ℝ) • gradient χ y := hgc.const_smul (-2 : ℝ)
  have h2 : Continuous fun y => K₁ (x - y) := hK₁s.continuous.comp (continuous_sub_left x)
  exact ((continuous_laplacian hχ2).mul (hK₀s.continuous.comp (continuous_sub_left x))).add (h1.inner h2)

theorem hasCompactSupport_cutoffKernel {χ : Euc d → ℝ} (hχc : HasCompactSupport χ) (x : Euc d) :
    HasCompactSupport (cutoffKernel d χ x) :=
  HasCompactSupport.intro hχc fun _ hy => cutoffKernel_eq_zero_of_notMem x hy

end Smooth

/-! ### Weyl's lemma for locally integrable functions -/

section Weyl

/-- A `C²` function with `Δu = 0` on an open set is weakly harmonic there. -/
theorem isWeaklyHarmonicOn_of_laplacian_eq_zero {O : Set (Euc d)} (hO : IsOpen O) {u : Euc d → ℝ}
    (hu : ContDiff ℝ 2 u) (hΔ : ∀ x ∈ O, Δ u x = 0) : IsWeaklyHarmonicOn u O := by
  intro φ hφ hφc hφO
  rw [integral_mul_laplacian_eq_integral_laplacian_mul hO hu.contDiffOn (hφ.of_le (by simp)) hφc hφO]
  have : (fun x => Δ u x * φ x) = 0 := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hΔ x (hφO hx), zero_mul, Pi.zero_apply]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, Pi.zero_apply]
  rw [this]
  simp

/-- `∫ g(z) ∫ ρ_k(t) ψ(z + t) dt dz → ∫ g ψ` for integrable `g`, `ψ ∈ C_c` and normed bumps `ρ_k` shrinking to `0`. -/
theorem tendsto_integral_mul_bump_shift {g ψ : Euc d → ℝ} (hg : Integrable g) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {b : ℕ → ContDiffBump (0 : Euc d)}
    (hb : Tendsto (fun k => (b k).rOut) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, g z * ∫ t, (b k).normed volume t * ψ (z + t)) atTop (𝓝 (∫ z, g z * ψ z)) := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have hψM : ∀ y, |ψ y| ≤ M := fun y => by rw [← Real.norm_eq_abs]; exact hM y
  have hψu := hψc.uniformContinuous_of_continuous hψ
  -- the shifted averages are bounded by `M` and continuous
  have hbd : ∀ k z, |∫ t, (b k).normed volume t * ψ (z + t)| ≤ M := by
    intro k z
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((b k).integrable_normed.mul_const M)
      (Eventually.of_forall fun t => ?_)).trans (le_of_eq (by rw [integral_mul_const, (b k).integral_normed, one_mul]))
    rw [norm_mul, Real.norm_of_nonneg ((b k).nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hM _) ((b k).nonneg_normed t)
  have hmeas : ∀ k, AEStronglyMeasurable (fun z => ∫ t, (b k).normed volume t * ψ (z + t)) volume := by
    intro k
    have hc : Continuous (Function.uncurry fun z t => (b k).normed volume t * ψ (z + t)) :=
      (((b k).contDiff_normed (n := 1)).continuous.comp continuous_snd).mul
        (hψ.comp (continuous_fst.add continuous_snd))
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hI1 : ∀ k, Integrable fun z => g z * ∫ t, (b k).normed volume t * ψ (z + t) := fun k =>
    hg.mul_bdd (c := M) (hmeas k) (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hbd k z)
  have hI2 : Integrable fun z => g z * ψ z :=
    hg.mul_bdd (c := M) hψ.aestronglyMeasurable (Eventually.of_forall hM)
  rw [Metric.tendsto_atTop]
  intro η hη
  set G := ∫ z, |g z| with hG
  have hG0 : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  have hη' : 0 < η / (2 * (G + 1)) := by positivity
  obtain ⟨δ, hδ, hδψ⟩ := Metric.uniformContinuous_iff.1 hψu _ hη'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb δ hδ
  refine ⟨N, fun k hk => ?_⟩
  have hrk : (b k).rOut < δ := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (b k).rOut_pos] at this
  have hosc : ∀ z t, ‖t‖ < (b k).rOut → |ψ (z + t) - ψ z| ≤ η / (2 * (G + 1)) := by
    intro z t ht
    have := hδψ (a := z + t) (b := z) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  have hpt := abs_integral_bump_shift_sub_le (b k) hψ hψM hosc
  rw [Real.dist_eq, ← integral_sub (hI1 k) hI2, ← Real.norm_eq_abs]
  calc ‖∫ z, (g z * ∫ t, (b k).normed volume t * ψ (z + t)) - g z * ψ z‖
      ≤ ∫ z, |g z| * (η / (2 * (G + 1))) := by
        refine norm_integral_le_of_norm_le (hg.abs.mul_const _) (Eventually.of_forall fun z => ?_)
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hpt z) (abs_nonneg _)
    _ = G * (η / (2 * (G + 1))) := by rw [integral_mul_const]
    _ < η := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Weyl's lemma for `L¹_loc`, local form.** If `h` is locally integrable on `O` and `∫ h Δφ = 0` for all
`φ ∈ C_c^∞(O)`, then on `B_{r/4}(x₀)` (for `B̄_r(x₀) ⊆ O`) `h` agrees a.e. with a `C^∞` function. -/
theorem exists_contDiff_ae_eq_ball_of_weaklyHarmonic (hd : 2 ≤ d) {O : Set (Euc d)} {h : Euc d → ℝ}
    (hh : LocallyIntegrableOn h O) (hw : IsWeaklyHarmonicOn h O) {x₀ : Euc d} {r : ℝ} (hr : 0 < r)
    (hrO : closedBall x₀ r ⊆ O) :
    ∃ H : Euc d → ℝ, ContDiff ℝ ∞ H ∧ ∀ᵐ x, x ∈ ball x₀ (r / 4) → h x = H x := by
  -- the localized function
  set g : Euc d → ℝ := (closedBall x₀ r).indicator h with hg_def
  have hgi : Integrable g := by
    rw [hg_def, integrable_indicator_iff measurableSet_closedBall]
    exact hh.integrableOn_compact_subset hrO (isCompact_closedBall x₀ r)
  have hgl : LocallyIntegrable g := hgi.locallyIntegrable
  -- the mollifiers, with `rOut_k = r / (4 (k + 2)) ≤ r / 8` and `rIn_k = rOut_k / 2`
  let b : ℕ → ContDiffBump (0 : Euc d) := fun k =>
    ⟨r / (8 * ((k : ℝ) + 2)), r / (4 * ((k : ℝ) + 2)), by positivity, by
      apply div_lt_div_of_pos_left hr (by positivity); linarith⟩
  have hbOut : ∀ k, (b k).rOut = r / (4 * ((k : ℝ) + 2)) := fun k => rfl
  have hbIn : ∀ k, (b k).rIn = r / (8 * ((k : ℝ) + 2)) := fun k => rfl
  have hbsmall : ∀ k, (b k).rOut < r / 4 := by
    intro k
    rw [hbOut]
    apply div_lt_div_of_pos_left hr (by positivity)
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hbto : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) := by
    simp only [hbOut]
    have h1 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    exact h1.const_div_atTop r
  have hbK : ∀ᶠ k in atTop, (b k).rOut ≤ 2 * (b k).rIn := Eventually.of_forall fun k => by
    rw [hbOut, hbIn]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_le_iff₀ (by positivity), mul_comm 2, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  -- the mollifications are smooth and harmonic on `B_{3r/4}(x₀)`
  set u : ℕ → Euc d → ℝ := fun k => moll ((b k).normed volume) g with hu_def
  have hρs : ∀ k, ContDiff ℝ ∞ ((b k).normed volume) := fun k => (b k).contDiff_normed (n := ⊤)
  have hρc : ∀ k, HasCompactSupport ((b k).normed volume) := fun k => (b k).hasCompactSupport_normed
  have hus : ∀ k, ContDiff ℝ ∞ (u k) := fun k => contDiff_moll_of_locallyIntegrable (hρc k) (hρs k) hgl
  have hΔu : ∀ k, ∀ x ∈ ball x₀ (3 * r / 4), Δ (u k) x = 0 := by
    intro k x hx
    rw [mem_ball] at hx
    have hsub : closedBall x (b k).rOut ⊆ closedBall x₀ r := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      linarith [dist_triangle y x x₀, hbsmall k]
    exact laplacian_moll_eq_zero hw hgl (hρc k) (hρs k) (b k).tsupport_normed_eq.le (hsub.trans hrO)
      fun y hy => indicator_of_mem (hsub hy) h
  have huw : ∀ k, IsWeaklyHarmonicOn (u k) (ball x₀ (3 * r / 4)) := fun k =>
    isWeaklyHarmonicOn_of_laplacian_eq_zero isOpen_ball ((hus k).of_le (by simp)) (hΔu k)
  -- the cutoff `χ` on `B_{r/2}(x₀)`
  set R := r / 2 with hR
  have hRpos : 0 < R := by positivity
  obtain ⟨χ, V, hχ, hχc, hχW, hV, hKV, hχ1⟩ := exists_cutoff_eq_one
    (isCompact_closedBall x₀ (3 * R / 4)) isOpen_ball
    (closedBall_subset_ball (by linarith : 3 * R / 4 < R))
  have hχO : tsupport χ ⊆ ball x₀ (3 * r / 4) := hχW.trans (ball_subset_ball (by linarith))
  -- the smooth representative
  obtain ⟨H, hH, hHeq⟩ := exists_contDiff_eqOn_integral_cutoffKernel hd hgi hRpos hχ hχc hχW hV hKV hχ1
  refine ⟨H, hH, ?_⟩
  have hball : ball x₀ (r / 4) = ball x₀ (R / 2) := by rw [hR]; ring_nf
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hbto hbK hgl] with x hx hxB
  rw [hball] at hxB
  -- the representation of the mollifications at `x`
  have hxV : ball x (R / 4) ⊆ V := by
    intro z hz
    rw [mem_ball] at hz hxB
    exact hKV (by rw [mem_closedBall]; linarith [dist_triangle z x x₀])
  have hψc : Continuous (cutoffKernel d χ x) := continuous_cutoffKernel hd hRpos hχ hχW hV hKV hχ1 hxB
  have hψs : HasCompactSupport (cutoffKernel d χ x) := hasCompactSupport_cutoffKernel hχc x
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψs
  have hrep : ∀ k, u k x = ∫ z, g z * ∫ t, (b k).normed volume t * cutoffKernel d χ x (z + t) := by
    intro k
    rw [eq_integral_cutoffKernel hd isOpen_ball (hus k).continuous.continuousOn (huw k) hχ hχc hχO hV hχ1
      (by positivity : 0 < R / 4) hxV]
    exact integral_moll_mul_eq (b k).integrable_normed hgi hψc
      (fun y => by rw [← Real.norm_eq_abs]; exact hM y)
  have hlim : Tendsto (fun k => u k x) atTop (𝓝 (∫ z, g z * cutoffKernel d χ x z)) := by
    simp_rw [hrep]
    exact tendsto_integral_mul_bump_shift hgi hψc hψs hbto
  have hgx : g x = ∫ z, g z * cutoffKernel d χ x z := tendsto_nhds_unique hx hlim
  have hxr : x ∈ closedBall x₀ r := by
    rw [mem_ball] at hxB
    rw [mem_closedBall]
    linarith
  rw [← indicator_of_mem hxr h, ← hg_def, hgx]
  exact hHeq hxB

/-- **Weyl's lemma for `L¹_loc`** (blueprint Cor 9.7.A for locally integrable functions). If `h` is locally integrable
on an open set `O` and `∫ h Δφ = 0` for all `φ ∈ C_c^∞(O)`, then `h` agrees a.e. on `O` with a function that is
`C^∞` on `O`. -/
theorem exists_contDiffOn_ae_eq_of_weaklyHarmonic (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {h : Euc d → ℝ} (hh : LocallyIntegrableOn h O) (hw : IsWeaklyHarmonicOn h O) :
    ∃ H : Euc d → ℝ, ContDiffOn ℝ ∞ H O ∧ h =ᵐ[volume.restrict O] H := by
  -- local representatives
  have hloc : ∀ x ∈ O, ∃ r > 0, ball x r ⊆ O ∧ ∃ H : Euc d → ℝ, ContDiff ℝ ∞ H ∧
      ∀ᵐ y, y ∈ ball x r → h y = H y := by
    intro x hx
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
    obtain ⟨H, hH, hae⟩ := exists_contDiff_ae_eq_ball_of_weaklyHarmonic hd hh hw (r := ε / 2) (by positivity)
      ((closedBall_subset_ball (by linarith)).trans hεO)
    exact ⟨ε / 2 / 4, by positivity, (ball_subset_ball (by linarith)).trans hεO, H, hH, hae⟩
  choose! r hr hrO Hl hHl hae using hloc
  -- the glued function agrees with each local representative on its ball
  set H : Euc d → ℝ := fun y => Hl y y with hHdef
  have hagree : ∀ x ∈ O, ∀ y ∈ ball x (r x), H y = Hl x y := by
    intro x hx y hy
    have hyO : y ∈ O := hrO x hx hy
    have hopen : IsOpen (ball x (r x) ∩ ball y (r y)) := isOpen_ball.inter isOpen_ball
    have hae' : Hl y =ᵐ[volume.restrict (ball x (r x) ∩ ball y (r y))] Hl x := by
      rw [EventuallyEq, ae_restrict_iff' (measurableSet_ball.inter measurableSet_ball)]
      filter_upwards [hae x hx, hae y hyO] with z hzx hzy hz
      rw [← hzx hz.1, ← hzy hz.2]
    exact Measure.eqOn_open_of_ae_eq hae' hopen (hHl y hyO).continuous.continuousOn
      (hHl x hx).continuous.continuousOn ⟨hy, mem_ball_self (hr y hyO)⟩
  refine ⟨H, fun x hx => ?_, ?_⟩
  · have hev : H =ᶠ[𝓝 x] Hl x :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds x (hr x hx)) fun y hy => hagree x hx y hy
    exact ((hHl x hx).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · rw [EventuallyEq, ae_restrict_iff' hO.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxO : x ∈ O := by
      by_contra hxO
      exact hx (fun h' => absurd h' hxO)
    refine ⟨{y | ¬(y ∈ O → h y = H y)} ∩ ball x (r x),
      inter_mem_nhdsWithin _ (ball_mem_nhds x (hr x hxO)), ?_⟩
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 (hae x hxO))
    simp only [mem_inter_iff, mem_ofPred_eq, Classical.not_imp] at hy ⊢
    exact ⟨hy.2, by rw [← hagree x hxO y hy.2]; exact hy.1.2⟩

end Weyl

end ParameterizedWalk
