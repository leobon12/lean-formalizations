import ParameterizedWalk.Brownian.FeynmanKacMollified
import ParameterizedWalk.Analysis.MeasureRegularity

/-!
# Feynman–Kac on balls

Blueprint W5, Lemma 9.10 with `ν = 0` and `g ∈ C²_c` (Remark 9.10.B, the case used by §§6–7: inputs (C1)–(C5) of W4). For a ball `B`
with closure in `D`, `c ≥ 0`, `g ∈ C²_c`, and `A` the PCAF of `μ`:

`u(x) = E_x[g(B_T) e^{-c A_T}]`, `T = τ_B`,

is continuous on `B̄`, equals `g` on `∂B`, solves `-Δu + c u μ = 0` weakly in `B`, is `C^{1,1-δ}_loc(B)`, and satisfies
`u + c G_B[u μ] = h` with `h = E_x[g(B_T)]`.

This file: the mollified problem (`V` bounded and continuous).

* `integral_occupationMeasure_ball_eq`: `∫ ψ dm_B = ballGreenPotential ψ x`;
* `integral_exit_ball_eq`: `E_x[g(B_T)] = g + G_B[Δg]`;
* `fkValue_ball_eq`: `u_V = g + G_B[Δg] - G_B[V u_V]` on `B̄`;
* `continuousOn_fkValue_ball`, `fkValue_eq_of_notMem_ball`;
* `integral_fkValue_mul_neg_laplacian`: the weak equation `∫ u_V (-Δφ) = -∫ V u_V φ`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Ball

variable {q x : Euc d} {R : ℝ}

/-- `∫ ψ dm_B = ∫_B G_B(x,y) ψ(y) dy`, for every `ψ`. -/
theorem integral_occupationMeasure_ball_eq (hd : 2 ≤ d) (hR : 0 < R) (hx : x ∈ ball q R) (ψ : Euc d → ℝ) :
    ∫ y, ψ y ∂occupationMeasure (ball q R) x = ballGreenPotential d q R ψ x := by
  have := nontrivial_euc (d := d) (by omega)
  rw [occupationMeasure_ball hd hR hx, integral_withDensity_eq_integral_toReal_smul
    (measurable_ballGreen_right q R x).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ballGreenPotential]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_restrict x (ball q R), ae_restrict_mem measurableSet_ball] with y hyx hy
  rw [ENNReal.toReal_ofReal (ballGreen_nonneg hd hR (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    (Ne.symm hyx)), smul_eq_mul]

/-- Off `W`, the exit time vanishes. -/
lemma pathExitTime_eq_zero_of_notMem {W : Set (Euc d)} {f : BrownianPath d} (h : f 0 ∉ W) :
    pathExitTime W f = 0 :=
  le_antisymm (by simpa using pathExitTime_le_of_notMem (D := W) (f := f) (t := 0) h) zero_le

/-- `E_x[g(B_T)] = g(x) + G_B[Δg](x)`, on the closed ball. -/
theorem integral_exit_ball_eq (hd : 2 ≤ d) (hR : 0 < R) {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (hx : x ∈ closedBall q R) :
    ∫ ω, g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) ∂euclideanWienerLaw d =
      g x + ballGreenPotential d q R (Δ g) x := by
  have hd1 : 1 ≤ d := by omega
  by_cases hxB : x ∈ ball q R
  · have hmain := dynkin_formula_exit_top hd1 (isOpen_ball (x := q) (ε := R)) isBounded_ball isOpen_univ
      (subset_univ _) hg.contDiffOn hxB
    obtain ⟨C, hC⟩ := (continuous_laplacian hg).bounded_above_of_compact_support (hasCompactSupport_laplacian hgc)
    rw [hmain, ← integral_occupationMeasure_ball_eq hd hR hxB,
      integral_occupationMeasure_continuous hd1 isOpen_ball isBounded_ball (continuous_laplacian hg)
        (fun y => by simpa using hC y)]
  · have hxs : x ∈ sphere q R := by
      rw [mem_sphere]
      rw [mem_ball, not_lt] at hxB
      exact le_antisymm (mem_closedBall.mp hx) hxB
    rw [ballGreenPotential_eq_zero_of_mem_sphere _ hxs, add_zero]
    have hae : (fun ω => g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal))
        =ᵐ[euclideanWienerLaw d] fun _ => g x := by
      filter_upwards [ae_startAt_zero x] with ω h0
      have hτ : pathExitTime (ball q R) (startAt x ω) = 0 :=
        pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hxB)
      simp only [hτ, ENNReal.toNNReal_zero, h0]
    rw [integral_congr_ae hae]
    simp

variable {V g : Euc d → ℝ}

/-- Off the ball, `u_V = g`. -/
theorem fkValue_eq_of_notMem_ball (hx : x ∉ ball q R) :
    fkValue V g (ball q R) x = g x := by
  have hae : (fun ω => fkFunctional V g (ball q R) (startAt x ω)) =ᵐ[euclideanWienerLaw d] fun _ => g x := by
    filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime (ball q R) (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hx)
    simp [fkFunctional, hτ, h0]
  rw [fkValue, integral_congr_ae hae]
  simp

/-- **The integral equation on the closed ball**: `u_V = g + G_B[Δg] - G_B[V u_V]`. -/
theorem fkValue_ball_eq (hd : 2 ≤ d) (hR : 0 < R) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) {C : ℝ}
    (hVC : ∀ y, V y ≤ C) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hx : x ∈ closedBall q R) :
    fkValue V g (ball q R) x = g x + ballGreenPotential d q R (Δ g) x -
      ballGreenPotential d q R (fun y => V y * fkValue V g (ball q R) y) x := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  by_cases hxB : x ∈ ball q R
  · rw [fkValue_eq_sub hd1 hV hV0 hVC hg.continuous.measurable hM isOpen_ball isBounded_ball x,
      integral_exit_ball_eq hd hR hg hgc hx, integral_occupationMeasure_ball_eq hd hR hxB]
  · have hxs : x ∈ sphere q R := by
      rw [mem_sphere]
      rw [mem_ball, not_lt] at hxB
      exact le_antisymm (mem_closedBall.mp hx) hxB
    rw [ballGreenPotential_eq_zero_of_mem_sphere _ hxs, ballGreenPotential_eq_zero_of_mem_sphere _ hxs,
      fkValue_eq_of_notMem_ball hxB]
    ring

/-- `u_V` is continuous on the closed ball. -/
theorem continuousOn_fkValue_ball (hd : 2 ≤ d) (hR : 0 < R) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) {C : ℝ}
    (hVC : ∀ y, V y ≤ C) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ContinuousOn (fkValue V g (ball q R)) (closedBall q R) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  obtain ⟨C', hC'⟩ := (continuous_laplacian hg).bounded_above_of_compact_support (hasCompactSupport_laplacian hgc)
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have h1 := continuousOn_ballGreenPotential hd hR (q := q) (continuous_laplacian hg).measurable
    (M := C') (fun y => by simpa using hC' y)
  have hfm : Measurable fun y => V y * fkValue V g (ball q R) y :=
    hV.measurable.mul (measurable_fkValue hV hg.continuous.measurable isOpen_ball)
  have hfb : ∀ y, |V y * fkValue V g (ball q R) y| ≤ C * M := fun y => by
    rw [abs_mul, abs_of_nonneg (hV0 y)]
    exact mul_le_mul (hVC y) (abs_fkValue_le hV0 hM y) (abs_nonneg _) hC0
  have h2 := continuousOn_ballGreenPotential hd hR (q := q) hfm hfb
  refine ((hg.continuous.continuousOn.add h1).sub h2).congr fun y hy => ?_
  exact fkValue_ball_eq hd hR hV hV0 hVC hg hgc hy

/-- `∫ F ψ` is integrable for `F` continuous on the closed ball and `ψ` continuous with compact support in the ball. -/
lemma integrable_mul_of_continuousOn_closedBall {F ψ : Euc d → ℝ} (hF : ContinuousOn F (closedBall q R))
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψB : tsupport ψ ⊆ ball q R) :
    Integrable fun y => F y * ψ y := by
  have hcont : Continuous fun y => F y * ψ y := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := ball q R) ?_ isOpen_ball ?_
    · exact (hF.mono ball_subset_closedBall).mul hψ.continuousOn
    · exact (tsupport_mul_subset_right (f := F)).trans hψB
  exact hcont.integrable_of_hasCompactSupport hψc.mul_left

/-- **The weak equation for the mollified problem**: `∫ u_V (-Δφ) = -∫ V u_V φ` for `φ ∈ C²_c(B)`. -/
theorem integral_fkValue_mul_neg_laplacian (hd : 2 ≤ d) (hR : 0 < R) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y)
    {C : ℝ} (hVC : ∀ y, V y ≤ C) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ y, fkValue V g (ball q R) y * -Δ φ y = -∫ y, V y * fkValue V g (ball q R) y * φ y := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  obtain ⟨C', hC'⟩ := (continuous_laplacian hg).bounded_above_of_compact_support (hasCompactSupport_laplacian hgc)
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have hΔm : Measurable (Δ g) := (continuous_laplacian hg).measurable
  have hΔb : ∀ y, |Δ g y| ≤ C' := fun y => by simpa using hC' y
  have hfm : Measurable fun y => V y * fkValue V g (ball q R) y :=
    hV.measurable.mul (measurable_fkValue hV hg.continuous.measurable isOpen_ball)
  have hfb : ∀ y, |V y * fkValue V g (ball q R) y| ≤ C * M := fun y => by
    rw [abs_mul, abs_of_nonneg (hV0 y)]
    exact mul_le_mul (hVC y) (abs_fkValue_le hV0 hM y) (abs_nonneg _) hC0
  have hψ : Continuous fun y => -Δ φ y := (continuous_laplacian hφ).neg
  have hψc : HasCompactSupport fun y => -Δ φ y := (hasCompactSupport_laplacian hφc).neg
  have hψB : tsupport (fun y => -Δ φ y) ⊆ ball q R := by
    refine (closure_mono ?_).trans ((tsupport_laplacian_subset φ).trans hφB)
    intro y hy hzero
    exact hy (by simp [show Δ φ y = 0 from hzero])
  have h1 := continuousOn_ballGreenPotential hd hR (q := q) hΔm hΔb
  have h2 := continuousOn_ballGreenPotential hd hR (q := q) hfm hfb
  have i1 := integrable_mul_of_continuousOn_closedBall (F := g) hg.continuous.continuousOn hψ hψc hψB
  have i2 := integrable_mul_of_continuousOn_closedBall h1 hψ hψc hψB
  have i3 := integrable_mul_of_continuousOn_closedBall h2 hψ hψc hψB
  have hpt : ∀ y, fkValue V g (ball q R) y * -Δ φ y = g y * -Δ φ y +
      ballGreenPotential d q R (Δ g) y * -Δ φ y -
      ballGreenPotential d q R (fun y => V y * fkValue V g (ball q R) y) y * -Δ φ y := by
    intro y
    by_cases hy : y ∈ tsupport (fun y => -Δ φ y)
    · rw [fkValue_ball_eq hd hR hV hV0 hVC hg hgc (ball_subset_closedBall (hψB hy))]
      ring
    · have : -Δ φ y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => -Δ φ y) hy
      rw [this]
      ring
  have i12 : Integrable fun y => g y * -Δ φ y + ballGreenPotential d q R (Δ g) y * -Δ φ y := i1.add i2
  simp only [hpt]
  rw [integral_sub i12 i3, integral_add i1 i2,
    integral_ballGreenPotential_mul_neg_laplacian hd hR hΔm hΔb hφ hφc hφB,
    integral_ballGreenPotential_mul_neg_laplacian hd hR hfm hfb hφ hφc hφB]
  have hsw := integral_mul_laplacian_eq_integral_laplacian_mul isOpen_univ hg.contDiffOn hφ hφc (subset_univ _)
  have hneg : ∫ y, g y * -Δ φ y = -∫ y, g y * Δ φ y := by
    simp only [mul_neg, integral_neg]
  rw [hneg, hsw]
  ring

end Ball

end ParameterizedWalk
