import ParameterizedWalk.Analysis.Weyl
import ParameterizedWalk.Analysis.HolderLocal
import ParameterizedWalk.Analysis.NewtonianWeak

/-!
# Paper Cor 9.7.A for locally bounded densities

**Paper Cor 9.7.A** (blueprint W5 §9), density case: if `u` is continuous on an open set `O` and
`-Δu = g` in `𝒟'(O)` with `g` measurable and bounded on compact subsets of `O`, then
`u ∈ C^{1,α}_loc(O)` for every `α < 1` (`isC1HolderOn_of_integral_eq`). This is the case used by §5
(Thm 5.5, request Q12/R2-W3#06: `σ = (f - b u_C) dx`).

Proof (blueprint): on a ball `B` with `B̄ ⊆ O`, `w = Γ * (1_B g)` (PW-WP5A, `newtonPotential`) is
`C^{1,α}` and `-Δw = 1_B g`, so `u - w` is continuous and weakly harmonic in `B`, hence smooth by
Weyl's lemma (`contDiffOn_of_isWeaklyHarmonicOn`); `C^{1,α}_loc` is local (`isC1HolderOn_of_locally`).

General reduction step: `isC1HolderOn_of_isWeaklyHarmonicOn_sub` (if `u - w` is continuous and weakly
harmonic and `w ∈ C^{1,α}_loc`, then `u ∈ C^{1,α}_loc`), used again for measures.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- If `∫ u (-Δφ) = ∫ w (-Δφ)` for all `φ ∈ C_c^∞(B)` (`u, w` continuous on the open `B`), then
`u - w` is weakly harmonic in `B`. -/
theorem isWeaklyHarmonicOn_sub_of_integral_eq {B : Set (Euc d)} (hB : IsOpen B) {u w : Euc d → ℝ}
    (hu : ContinuousOn u B) (hw : ContinuousOn w B)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ x, u x * -Δ φ x = ∫ x, w x * -Δ φ x) :
    IsWeaklyHarmonicOn (fun y => u y - w y) B := by
  intro φ hφ hφc hφB
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔB : tsupport (Δ φ) ⊆ B := (tsupport_laplacian_subset φ).trans hφB
  have hIu : Integrable fun x => u x * Δ φ x := integrable_mul_of_continuousOn hB hu
    (continuous_laplacian hφ2) (hasCompactSupport_laplacian hφc) hΔB
  have hIw : Integrable fun x => w x * Δ φ x := integrable_mul_of_continuousOn hB hw
    (continuous_laplacian hφ2) (hasCompactSupport_laplacian hφc) hΔB
  have h1 := h φ hφ hφc hφB
  simp only [mul_neg, integral_neg, neg_inj] at h1
  simp only [sub_mul]
  rw [integral_sub hIu hIw, h1, sub_self]

/-- **Weyl reduction.** If `w ∈ C^{1,α}_loc(B)` and `u - w` is continuous and weakly harmonic in the
open set `B`, then `u ∈ C^{1,α}_loc(B)` (`α ≤ 1`). -/
theorem isC1HolderOn_of_isWeaklyHarmonicOn_sub (hd : 2 ≤ d) {B : Set (Euc d)} (hB : IsOpen B)
    {u w : Euc d → ℝ} (hu : ContinuousOn u B) {α : ℝ≥0} (hα : α ≤ 1) (hw : IsC1HolderOn w B α)
    (hharm : IsWeaklyHarmonicOn (fun y => u y - w y) B) : IsC1HolderOn u B α := by
  have hwc : ContinuousOn w B := hw.1.continuousOn
  have hs : ContDiffOn ℝ ∞ (fun y => u y - w y) B :=
    contDiffOn_of_isWeaklyHarmonicOn hd hB (hu.sub hwc) hharm
  have h1 : IsC1HolderOn (fun y => u y - w y) B α :=
    isC1HolderOn_of_contDiffOn hB (hs.of_le (by simp)) hα
  have h2 := h1.add hB hw
  refine h2.congr hB fun y _ => ?_
  simp

/-- A locally bounded measurable `g` restricted to a ball `B_R(x)` with `closedBall x R ⊆ O` is a
bounded density in the sense of PW-WP5A. -/
theorem isBoundedDensity_indicator_ball {g : Euc d → ℝ} (hg : Measurable g) {x : Euc d} {R M : ℝ}
    (hM : ∀ y ∈ closedBall x R, |g y| ≤ M) (hR : 0 ≤ R) :
    IsBoundedDensity ((ball x R).indicator g) M (‖x‖ + R) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_closedBall_self hR))
  refine ⟨hg.indicator measurableSet_ball, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ ball x R
    · rw [indicator_of_mem hy]; exact hM y (ball_subset_closedBall hy)
    · rw [indicator_of_notMem hy, abs_zero]; exact hM0
  · have hyB : y ∈ ball x R := by
      by_contra h
      exact hy (indicator_of_notMem h g)
    rw [mem_ball, dist_eq_norm] at hyB
    rw [mem_ball, dist_zero_right]
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < ‖x‖ + R := by linarith

/-- **Paper Cor 9.7.A, density case.** Let `O` be open, `u` continuous on `O`, `g` measurable and
bounded on compact subsets of `O`, with `-Δu = g` in `𝒟'(O)` (`∫ u(-Δφ) = ∫ gφ` for `φ ∈ C_c^∞(O)`).
Then `u ∈ C^{1,α}_loc(O)` for every `α < 1`. -/
theorem isC1HolderOn_of_integral_eq (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {u g : Euc d → ℝ} (hu : ContinuousOn u O) (hg : Measurable g)
    (hgb : ∀ K ⊆ O, IsCompact K → ∃ M, ∀ y ∈ K, |g y| ≤ M)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, u x * -Δ φ x = ∫ x, g x * φ x)
    {α : ℝ≥0} (hα : α < 1) : IsC1HolderOn u O α := by
  refine isC1HolderOn_of_locally hO fun x hx => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  set R := ε / 2 with hRdef
  have hR : 0 < R := half_pos hε
  have hcb : closedBall x R ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hBO : ball x R ⊆ O := ball_subset_closedBall.trans hcb
  obtain ⟨M, hM⟩ := hgb (closedBall x R) hcb (isCompact_closedBall x R)
  have hf := isBoundedDensity_indicator_ball hg hM hR.le
  refine ⟨R, hR, hBO, ?_⟩
  refine isC1HolderOn_of_isWeaklyHarmonicOn_sub hd isOpen_ball (hu.mono hBO) hα.le
    (isC1HolderOn_newtonPotential hd hf hα _) ?_
  refine isWeaklyHarmonicOn_sub_of_integral_eq isOpen_ball (hu.mono hBO)
    (contDiff_newtonPotential hd hf).continuous.continuousOn fun φ hφ hφc hφB => ?_
  rw [h φ hφ hφc (hφB.trans hBO),
    integral_newtonPotential_mul_neg_laplacian hd hf (hφ.of_le (by simp)) hφc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x R
  · simp [indicator_of_mem hy]
  · have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (hφB h')
    simp [this]

end ParameterizedWalk
