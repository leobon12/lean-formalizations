import ParameterizedWalk.Brownian.BallGreenOperator
import ParameterizedWalk.Brownian.WeakMaximumPrinciple
import ParameterizedWalk.Brownian.FeynmanKacCorollaries
import Mathlib.Topology.TietzeExtension

/-!
# Paper Lemma 9.10 on balls, for signed `ν` and continuous boundary data

Blueprint W5, Lemma 9.10 (Steps 1–3; (9.26–27)), Remark 9.10.B. Let `B = B_R(q)`, `μ ≥ 0` and `ν = ν₁ - ν₂` with
`μ|_B, ν₁|_B, ν₂|_B` satisfying (9.1), and `g ∈ C(∂B)`. Then the problem

`-Δu + uμ = ν` in `𝒟'(B)`, `u = g` on `∂B`, `u ∈ C(B̄)`

has exactly one solution (Step 1: comparison, Paper Cor 9.11, `WeakMaximumPrinciple.lean`); it exists by the Fredholm
alternative on `C(B̄)` (Step 2, `BallGreenOperator.lean`), it is `C^{1,1-δ}_loc(B)` (Step 3, Paper Cor 9.7.A), and it
satisfies (9.26–27): `u + G_B[uμ] = h + G_B[ν₁] - G_B[ν₂]`.

The harmonic extension `h` of `g` is the exit mean `h(x) = E_x[g(B_T)]` (Kakutani): for `g ∈ C²_c` it is
`g + G_B[Δg]` (PW-WP6B's `integral_exit_ball_eq`); continuous `g` are uniform limits of smooth ones.

* `exists_contDiff_tendstoUniformly_of_hasCompactSupport`: `C_c^∞` is uniformly dense in `C_c`;
* `ballExitMean`, `continuousOn_ballExitMean`, `ballExitMean_of_mem_sphere`, `integral_ballExitMean_mul_laplacian`:
  the Dirichlet problem for `Δ` on balls with continuous data.
-/

open MeasureTheory Filter Set Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian BoundedContinuousFunction Convolution

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Smooth approximation -/

/-- `C_c^∞` is uniformly dense in the continuous functions with compact support (mollification). -/
theorem exists_contDiff_tendstoUniformly_of_hasCompactSupport {g : Euc d → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ∃ gs : ℕ → Euc d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (gs n)) ∧ (∀ n, HasCompactSupport (gs n)) ∧
      TendstoUniformly gs g atTop := by
  let φ : ℕ → ContDiffBump (0 : Euc d) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith⟩
  refine ⟨fun n => moll ((φ n).normed volume) g, fun n => ?_, fun n => ?_, ?_⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left _ ((φ n).contDiff_normed (n := ⊤))
      hg.locallyIntegrable
  · exact (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hgc
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨r, hr, hrg⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) (ε / 2)
      (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hrn : (φ n).rOut < r := by
      change 1 / ((n : ℝ) + 1) < r
      refine lt_of_le_of_lt ?_ hN
      gcongr
    have h := (φ n).dist_normed_convolution_le (μ := volume) (x₀ := x) hg.aestronglyMeasurable
      (fun y hy => (hrg (lt_trans (mem_ball.1 hy) hrn)).le)
    rw [dist_comm]
    exact lt_of_le_of_lt h (by linarith)

/-! ### The exit mean: the Dirichlet problem for `Δ` on a ball -/

/-- The exit mean `h_g(x) = E_x[g(B_T)]`, `T` the exit time of `B_R(q)`: for `g ∈ C(∂B)` the harmonic extension of `g`
(Kakutani). -/
noncomputable def ballExitMean (q : Euc d) (R : ℝ) (g : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∫ ω, g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) ∂euclideanWienerLaw d

section ExitMean

variable {q x : Euc d} {R : ℝ}

/-- From `x ∈ B̄`, the exit position is a.s. on the sphere. -/
lemma ae_exit_mem_sphere (hd : 1 ≤ d) (hR : 0 < R) (hx : x ∈ closedBall q R) :
    ∀ᵐ ω ∂euclideanWienerLaw d, startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal ∈ sphere q R := by
  have := nontrivial_euc hd
  by_cases hxB : x ∈ ball q R
  · filter_upwards [ae_startAt_exit_mem_frontier hd isOpen_ball isBounded_ball hxB] with ω hω
    rwa [frontier_ball q hR.ne'] at hω
  · filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime (ball q R) (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hxB)
    simp only [hτ, ENNReal.toNNReal_zero, h0]
    exact mem_sphere.2 (le_antisymm (mem_closedBall.1 hx) (not_lt.1 fun h => hxB (mem_ball.2 h)))

/-- The exit mean only depends on `g` on the sphere. -/
lemma ballExitMean_congr (hd : 1 ≤ d) (hR : 0 < R) {g g' : Euc d → ℝ} (hgg : ∀ y ∈ sphere q R, g y = g' y)
    (hx : x ∈ closedBall q R) : ballExitMean q R g x = ballExitMean q R g' x :=
  integral_congr_ae (by filter_upwards [ae_exit_mem_sphere hd hR hx] with ω hω using hgg _ hω)

/-- On the sphere, the exit mean is `g`. -/
lemma ballExitMean_of_mem_sphere {g : Euc d → ℝ} (hx : x ∈ sphere q R) : ballExitMean q R g x = g x := by
  have hxB : x ∉ ball q R := fun h => by
    rw [mem_ball] at h
    rw [mem_sphere] at hx
    linarith
  have hae : (fun ω => g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal))
      =ᵐ[euclideanWienerLaw d] fun _ => g x := by
    filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime (ball q R) (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hxB)
    simp [hτ, h0]
  rw [ballExitMean, integral_congr_ae hae]
  simp

/-- `|h_g - h_{g'}| ≤ M` on `B̄` if `|g - g'| ≤ M` on the sphere. -/
lemma abs_ballExitMean_sub_le (hd : 1 ≤ d) (hR : 0 < R) {g g' : Euc d → ℝ} (hg : Continuous g)
    (hg' : Continuous g') {M : ℝ} (hM : ∀ y ∈ sphere q R, |g y - g' y| ≤ M) (hx : x ∈ closedBall q R) :
    |ballExitMean q R g x - ballExitMean q R g' x| ≤ M := by
  have hsph : IsCompact (sphere q R) := isCompact_sphere q R
  have hpos := measurable_exit_position (d := d) (isOpen_ball (x := q) (ε := R)) x
  have hint : ∀ {f : Euc d → ℝ}, Continuous f →
      Integrable (fun ω => f (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal))
        (euclideanWienerLaw d) := by
    intro f hf
    obtain ⟨C, hC⟩ := hsph.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound (C := C) (hf.measurable.comp hpos).aestronglyMeasurable ?_
    filter_upwards [ae_exit_mem_sphere hd hR hx] with ω hω using hC _ hω
  rw [ballExitMean, ballExitMean, ← integral_sub (hint hg) (hint hg'), ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := euclideanWienerLaw d) (C := M)
    (f := fun ω => g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) -
      g' (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal))
    (by filter_upwards [ae_exit_mem_sphere hd hR hx] with ω hω using by rw [Real.norm_eq_abs]; exact hM _ hω)
  simpa [probReal_univ] using this

/-- For `g ∈ C²_c`, `h_g = g + G_B[Δg]` on `B̄` (PW-WP6B, `integral_exit_ball_eq`). -/
lemma ballExitMean_eq_of_contDiff (hd : 2 ≤ d) (hR : 0 < R) {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (hx : x ∈ closedBall q R) :
    ballExitMean q R g x = g x + ballGreenPotential d q R (Δ g) x :=
  integral_exit_ball_eq hd hR hg hgc hx

lemma exists_abs_laplacian_le {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∃ M, ∀ y, |Δ g y| ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_laplacian hg).bounded_above_of_compact_support (hasCompactSupport_laplacian hgc)
  exact ⟨M, fun y => by simpa using hM y⟩

/-- For `g ∈ C²_c`, `h_g ∈ C(B̄)`. -/
lemma continuousOn_ballExitMean_of_contDiff (hd : 2 ≤ d) (hR : 0 < R) {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) : ContinuousOn (ballExitMean q R g) (closedBall q R) := by
  obtain ⟨M, hM⟩ := exists_abs_laplacian_le hg hgc
  refine (hg.continuous.continuousOn.add
    (continuousOn_ballGreenPotential hd hR (continuous_laplacian hg).measurable hM)).congr fun x hx => ?_
  exact ballExitMean_eq_of_contDiff hd hR hg hgc hx

/-- For `g ∈ C²_c`, `Δh_g = 0` in `𝒟'(B)`. -/
lemma integral_ballExitMean_mul_laplacian_of_contDiff (hd : 2 ≤ d) (hR : 0 < R) {g : Euc d → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, ballExitMean q R g x * Δ φ x = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_laplacian_le hg hgc
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔB : tsupport (fun x => -Δ φ x) ⊆ ball q R :=
    (tsupport_neg (Δ φ)).subset.trans ((tsupport_laplacian_subset φ).trans hφB)
  have hint1 : Integrable fun x => g x * Δ φ x :=
    (hg.continuous.mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
  have hint2 : Integrable fun x => ballGreenPotential d q R (Δ g) x * -Δ φ x :=
    integrable_mul_of_continuousOn isOpen_ball
      ((continuousOn_ballGreenPotential hd hR (continuous_laplacian hg).measurable hM).mono ball_subset_closedBall)
      hΔc.neg hΔcs.neg hΔB
  have h1 : ∫ x, ballExitMean q R g x * Δ φ x =
      (∫ x, g x * Δ φ x) - ∫ x, ballGreenPotential d q R (Δ g) x * -Δ φ x := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ball q R
    · simp only
      rw [ballExitMean_eq_of_contDiff hd hR hg hgc (ball_subset_closedBall hx)]
      ring
    · simp only
      rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h))]
      ring
  rw [h1, integral_mul_laplacian_eq_integral_laplacian_mul isOpen_univ hg.contDiffOn hφ hφc (subset_univ _),
    integral_ballGreenPotential_mul_neg_laplacian hd hR (continuous_laplacian hg).measurable hM hφ hφc hφB]
  ring

/-- A real number bounded by every positive multiple of a constant vanishes. -/
lemma eq_zero_of_forall_abs_le_mul {I C : ℝ} (h : ∀ ε : ℝ, 0 < ε → |I| ≤ ε * C) : I = 0 := by
  by_contra hI
  have hIpos : 0 < |I| := abs_pos.2 hI
  set ε := |I| / (2 * (|C| + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have h1 := h ε hεpos
  have h2 : ε * C ≤ ε * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hεpos.le
  have h3 : ε * |C| < |I| := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

/-- A continuous function with compact support equal to `g` on the sphere (Tietze, and a cutoff). -/
lemma exists_continuous_hasCompactSupport_eqOn_sphere {g : Euc d → ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere q R)) :
    ∃ G : Euc d → ℝ, Continuous G ∧ HasCompactSupport G ∧ ∀ y ∈ sphere q R, G y = g y := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := q) (ε := R))
    (⟨(sphere q R).domRestrict g, hg.domRestrict⟩ : C(sphere q R, ℝ))
  let χ : ContDiffBump q := ⟨R + 1, R + 2, by linarith, by linarith⟩
  refine ⟨fun y => χ y * G y, χ.continuous.mul G.continuous, χ.hasCompactSupport.mul_right, fun y hy => ?_⟩
  have h1 : χ y = 1 := χ.one_of_mem_closedBall (mem_closedBall.2 (by
    rw [mem_sphere] at hy
    change dist y q ≤ R + 1
    linarith))
  have h2 : G y = g y := by
    exact congrArg (fun F : C(sphere q R, ℝ) => F ⟨y, hy⟩) hG
  simp only [h1, one_mul, h2]

/-- **The Dirichlet problem for `Δ` on a ball** (Kakutani; the harmonic extension `h` of Paper Lemma 9.10): for
`g ∈ C(∂B)`, the exit mean `h_g(x) = E_x[g(B_T)]` is continuous on `B̄` and `Δh_g = 0` in `𝒟'(B)`; on `∂B` it is `g`
(`ballExitMean_of_mem_sphere`). -/
theorem continuousOn_ballExitMean (hd : 2 ≤ d) (hR : 0 < R) {g : Euc d → ℝ} (hg : ContinuousOn g (sphere q R)) :
    ContinuousOn (ballExitMean q R g) (closedBall q R) ∧
      ∀ φ : Euc d → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
        ∫ x, ballExitMean q R g x * Δ φ x = 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨G, hGc, hGcs, hGg⟩ := exists_continuous_hasCompactSupport_eqOn_sphere hR hg
  have hcongr : EqOn (ballExitMean q R G) (ballExitMean q R g) (closedBall q R) := fun x hx =>
    ballExitMean_congr hd1 hR hGg hx
  obtain ⟨gs, hgs, hgsc, hgsu⟩ := exists_contDiff_tendstoUniformly_of_hasCompactSupport hGc hGcs
  have hgs2 : ∀ n, ContDiff ℝ 2 (gs n) := fun n => (hgs n).of_le (by simp)
  -- uniform convergence of the exit means on `B̄`
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ closedBall q R,
      |ballExitMean q R (gs n) x - ballExitMean q R G x| ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hgsu ε hε] with n hn x hx
    exact abs_ballExitMean_sub_le hd1 hR (hgs n).continuous hGc
      (fun y _ => by rw [abs_sub_comm, ← Real.dist_eq]; exact (hn y).le) hx
  have hTU : TendstoUniformlyOn (fun n => ballExitMean q R (gs n)) (ballExitMean q R G) atTop (closedBall q R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hunif (ε / 2) (by positivity)] with n hn x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hn x hx) (by linarith)
  have hcont : ContinuousOn (ballExitMean q R G) (closedBall q R) :=
    hTU.continuousOn (Frequently.of_forall fun n => continuousOn_ballExitMean_of_contDiff hd hR (hgs2 n) (hgsc n))
  refine ⟨hcont.congr fun x hx => (hcongr hx).symm, fun φ hφ hφc hφB => ?_⟩
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔB : tsupport (Δ φ) ⊆ ball q R := (tsupport_laplacian_subset φ).trans hφB
  have heq : ∫ x, ballExitMean q R g x * Δ φ x = ∫ x, ballExitMean q R G x * Δ φ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ball q R
    · simp only
      rw [hcongr (ball_subset_closedBall hx)]
    · simp only
      rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), mul_zero, mul_zero]
  rw [heq]
  refine eq_zero_of_forall_abs_le_mul (C := ∫ x, |Δ φ x|) fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hunif ε hε).exists
  have hint : Integrable fun x => ballExitMean q R G x * Δ φ x :=
    integrable_mul_of_continuousOn isOpen_ball (hcont.mono ball_subset_closedBall) hΔc hΔcs hΔB
  have hintn : Integrable fun x => ballExitMean q R (gs n) x * Δ φ x :=
    integrable_mul_of_continuousOn isOpen_ball
      ((continuousOn_ballExitMean_of_contDiff hd hR (hgs2 n) (hgsc n)).mono ball_subset_closedBall) hΔc hΔcs hΔB
  have hzero := integral_ballExitMean_mul_laplacian_of_contDiff hd hR (hgs2 n) (hgsc n) hφ hφc hφB
  have hsplit : ∫ x, ballExitMean q R G x * Δ φ x =
      ∫ x, (ballExitMean q R G x - ballExitMean q R (gs n) x) * Δ φ x := by
    rw [← sub_zero (∫ x, ballExitMean q R G x * Δ φ x), ← hzero, ← integral_sub hint hintn]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [hsplit, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hΔc.abs.integrable_of_hasCompactSupport hΔcs.abs).const_mul ε)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ ball q R
  · have := hn x (ball_subset_closedBall hx)
    rw [abs_sub_comm] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), abs_zero, mul_zero, mul_zero]

end ExitMean

/-! ### Existence by the Fredholm alternative -/

section Dirichlet

variable {q : Euc d} {R δ A : ℝ} {μ : Measure (Euc d)}
variable (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
  (hμ : HasDecayBound (μ.restrict (ball q R)) δ A)
include hd hR hδ0 hδ1 hA hμ

/-- **`I + 𝒦` is injective** (Paper Lemma 9.10, Step 2): `f = -G_B[fμ]` is continuous on `B̄`, vanishes on `∂B` and
solves `-Δf + fμ = 0` in `𝒟'(B)`, so `f = 0` by Paper Cor 9.11. -/
theorem eq_zero_of_add_ballGreenOperator_eq_zero (f : closedBall q R →ᵇ ℝ)
    (hf : f + ballGreenOperator hd hR hδ0 hδ1 hA hμ f = 0) : f = 0 := by
  set v := extendBall q R ⇑f with hvdef
  have hv : ∀ x ∈ closedBall q R, v x = -ballGreenMul d q R μ v x := by
    intro x hx
    have h1 := congrArg (fun F : closedBall q R →ᵇ ℝ => F ⟨x, hx⟩) hf
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply] at h1
    rw [ballGreenOperator_apply] at h1
    rw [hvdef, extendBall_of_mem hx]
    change f ⟨x, hx⟩ + ballGreenMul d q R μ v x = 0 at h1
    linarith
  have hvc : ContinuousOn v (closure (ball q R)) := by
    rw [closure_ball q hR.ne']
    exact continuousOn_extendBall f.continuous
  have hweak : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      ∫ x, v x * Δ φ x = ∫ x, v x * φ x ∂(μ.restrict (ball q R)) := by
    intro φ hφ hφc hφB
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have h1 : ∫ x, v x * Δ φ x = ∫ x, ballGreenMul d q R μ v x * -Δ φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball q R
      · simp only
        rw [hv x (ball_subset_closedBall hx)]
        ring
      · simp only
        rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h))]
        ring
    rw [h1, integral_ballGreenMul_mul_neg_laplacian hd hR hδ0 hδ1 hA hμ (measurable_extendBall f.continuous)
      (abs_extendBall_le f) hφ2 hφc hφB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hbd : ∀ x ∈ frontier (ball q R), |v x| ≤ 0 := by
    intro x hx
    rw [frontier_ball q hR.ne'] at hx
    rw [hv x (sphere_subset_closedBall hx), ballGreenMul_eq_zero_of_mem_sphere hx, neg_zero, abs_zero]
  have hzero := abs_le_of_integral_mul_laplacian_eq (by omega) isOpen_ball isBounded_ball
    (μ := μ.restrict (ball q R)) hvc hweak hbd
  refine BoundedContinuousFunction.ext fun x => ?_
  have h2 := hzero x (by rw [closure_ball q hR.ne']; exact x.2)
  rw [hvdef, extendBall_coe] at h2
  simpa using abs_nonpos_iff.1 h2

end Dirichlet

section Main

variable {q : Euc d} {R δ A : ℝ} {μ ν₁ ν₂ : Measure (Euc d)} {g : Euc d → ℝ}

/-- For `φ` supported in `B`, `∫ uφ dσ` only sees `σ|_B`. -/
lemma integral_mul_eq_setIntegral_ball {u φ : Euc d → ℝ} {σ : Measure (Euc d)} (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, u x * φ x ∂σ = ∫ x in ball q R, u x * φ x ∂σ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφB h), mul_zero]).symm

/-- **Paper Lemma 9.10 on balls: existence**, with the integral equation (9.26–27). Let `B = B_R(q)`, `μ ≥ 0`,
`ν = ν₁ - ν₂`, with `μ|_B, ν₁|_B, ν₂|_B` satisfying (9.1) with exponent `0 < δ < 1`, and `g ∈ C(∂B)`. Then there is
`u ∈ C(B̄)` with `u = g` on `∂B`, `-Δu + uμ = ν` in `𝒟'(B)`, and `u + G_B[uμ] = h + G_B[ν₁] - G_B[ν₂]` on `B̄`, where
`h(x) = E_x[g(B_T)]` is the harmonic extension of `g`. -/
theorem exists_measureDirichlet (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hν₁ : HasDecayBound (ν₁.restrict (ball q R)) δ A)
    (hν₂ : HasDecayBound (ν₂.restrict (ball q R)) δ A) (hg : ContinuousOn g (sphere q R)) :
    ∃ u : Euc d → ℝ, ContinuousOn u (closedBall q R) ∧ (∀ x ∈ sphere q R, u x = g x) ∧
      (∀ x ∈ closedBall q R, u x + ballGreenMul d q R μ u x =
        ballExitMean q R g x + measureBallGreenPotential d q R ν₁ x - measureBallGreenPotential d q R ν₂ x) ∧
      ∀ φ : Euc d → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
        (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂ := by
  have hH := continuousOn_ballExitMean hd hR hg
  set p₁ := measureBallGreenPotential d q R ν₁ with hp₁def
  set p₂ := measureBallGreenPotential d q R ν₂ with hp₂def
  set H : Euc d → ℝ := fun x => ballExitMean q R g x + p₁ x - p₂ x with hHdef
  have hp₁ : ContinuousOn p₁ (closedBall q R) := continuousOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hν₁
  have hp₂ : ContinuousOn p₂ (closedBall q R) := continuousOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hν₂
  have hHc : ContinuousOn H (closedBall q R) := (hH.1.add hp₁).sub hp₂
  have : CompactSpace (closedBall q R) := isCompact_iff_compactSpace.1 (isCompact_closedBall q R)
  let F : closedBall q R →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨(closedBall q R).domRestrict H, hHc.domRestrict⟩
  obtain ⟨f, hf⟩ := exists_add_ballGreenOperator_eq hd hR hδ0 hδ1 hA hμ
    (eq_zero_of_add_ballGreenOperator_eq_zero hd hR hδ0 hδ1 hA hμ) F
  set u := extendBall q R ⇑f with hudef
  have huc : ContinuousOn u (closedBall q R) := continuousOn_extendBall f.continuous
  have hGc : ContinuousOn (ballGreenMul d q R μ u) (closedBall q R) :=
    continuousOn_ballGreenMul hd hR hδ0 hδ1 hA hμ (measurable_extendBall f.continuous).aestronglyMeasurable
      (abs_extendBall_le f)
  have hident : ∀ x ∈ closedBall q R, u x + ballGreenMul d q R μ u x = H x := by
    intro x hx
    have h1 := congrArg (fun G : closedBall q R →ᵇ ℝ => G ⟨x, hx⟩) hf
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply] at h1
    rw [ballGreenOperator_apply] at h1
    rw [hudef, extendBall_of_mem hx]
    exact h1
  refine ⟨u, huc, fun x hx => ?_, hident, fun φ hφ hφc hφB => ?_⟩
  · have h1 := hident x (sphere_subset_closedBall hx)
    rw [ballGreenMul_eq_zero_of_mem_sphere hx, add_zero] at h1
    rw [h1]
    simp only [hHdef, hp₁def, hp₂def, measureBallGreenPotential_eq_zero_of_mem_sphere hx,
      ballExitMean_of_mem_sphere hx]
    ring
  · have hΔc : Continuous fun x => -Δ φ x := (continuous_laplacian hφ).neg
    have hΔcs : HasCompactSupport fun x => -Δ φ x := (hasCompactSupport_laplacian hφc).neg
    have hΔB : tsupport (fun x => -Δ φ x) ⊆ ball q R :=
      (tsupport_neg (Δ φ)).subset.trans ((tsupport_laplacian_subset φ).trans hφB)
    have ih : Integrable fun x => ballExitMean q R g x * -Δ φ x :=
      integrable_mul_of_continuousOn isOpen_ball (hH.1.mono ball_subset_closedBall) hΔc hΔcs hΔB
    have ip₁ : Integrable fun x => p₁ x * -Δ φ x :=
      integrable_mul_of_continuousOn isOpen_ball (hp₁.mono ball_subset_closedBall) hΔc hΔcs hΔB
    have ip₂ : Integrable fun x => p₂ x * -Δ φ x :=
      integrable_mul_of_continuousOn isOpen_ball (hp₂.mono ball_subset_closedBall) hΔc hΔcs hΔB
    have iG : Integrable fun x => ballGreenMul d q R μ u x * -Δ φ x :=
      integrable_mul_of_continuousOn isOpen_ball (hGc.mono ball_subset_closedBall) hΔc hΔcs hΔB
    have iA : Integrable fun x => ballExitMean q R g x * -Δ φ x + p₁ x * -Δ φ x := ih.add ip₁
    have iB : Integrable fun x => p₂ x * -Δ φ x + ballGreenMul d q R μ u x * -Δ φ x := ip₂.add iG
    have e1 : ∫ x, u x * -Δ φ x = ∫ x, (ballExitMean q R g x * -Δ φ x + p₁ x * -Δ φ x) -
        (p₂ x * -Δ φ x + ballGreenMul d q R μ u x * -Δ φ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball q R
      · have h1 := hident x (ball_subset_closedBall hx)
        simp only [hHdef] at h1
        have h2 : u x = ballExitMean q R g x + p₁ x - p₂ x - ballGreenMul d q R μ u x := by linarith
        simp only
        rw [h2]
        ring
      · simp only
        rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hφB h))]
        ring
    have hhΔ : ∫ x, ballExitMean q R g x * -Δ φ x = 0 := by
      simp only [mul_neg, integral_neg, hH.2 φ hφ hφc hφB, neg_zero]
    rw [e1, integral_sub iA iB, integral_add ih ip₁, integral_add ip₂ iG, hhΔ,
      integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ0 hδ1 hA hν₁ hφ hφc hφB,
      integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ0 hδ1 hA hν₂ hφ hφc hφB,
      integral_ballGreenMul_mul_neg_laplacian hd hR hδ0 hδ1 hA hμ (measurable_extendBall f.continuous)
        (abs_extendBall_le f) hφ hφc hφB, integral_mul_eq_setIntegral_ball hφB]
    have hcomm : ∫ y in ball q R, φ y * u y ∂μ = ∫ x in ball q R, u x * φ x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    rw [hcomm]
    ring

/-- **Paper Lemma 9.10 on balls: uniqueness** (Step 1, by Paper Cor 9.11): two solutions in `C(B̄)` of
`-Δu + uμ = ν` in `𝒟'(B)` with the same boundary values agree on `B̄`. -/
theorem eqOn_of_measureDirichlet (hd : 2 ≤ d) (hR : 0 < R) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) {u v : Euc d → ℝ} (hu : ContinuousOn u (closedBall q R))
    (hv : ContinuousOn v (closedBall q R)) (hbd : ∀ x ∈ sphere q R, u x = v x)
    (hequ : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂)
    (heqv : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      (∫ x, v x * -Δ φ x) + ∫ x, v x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) :
    EqOn u v (closedBall q R) := by
  have := (isDecayMeasure_restrict_ball hμ hA).isFiniteMeasure
  have hcl : closure (ball q R) = closedBall q R := closure_ball q hR.ne'
  have key : ∀ {w : Euc d → ℝ}, (∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ ball q R → (∫ x, w x * -Δ φ x) + ∫ x, w x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) →
      ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
        (∫ x, w x * Δ φ x) - ∫ x, w x * φ x ∂(μ.restrict (ball q R)) = -((∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) := by
    intro w hw φ hφ hφc hφB
    have h := hw φ hφ hφc hφB
    rw [integral_mul_eq_setIntegral_ball hφB] at h
    simp only [mul_neg, integral_neg] at h
    linarith
  have h := eqOn_of_integral_mul_laplacian_eq (by omega) isOpen_ball isBounded_ball (μ := μ.restrict (ball q R))
    (by rwa [hcl]) (by rwa [hcl]) (fun φ hφ hφc hφB => (key hequ φ hφ hφc hφB).trans (key heqv φ hφ hφc hφB).symm)
    (fun x hx => by rw [frontier_ball q hR.ne'] at hx; exact hbd x hx)
  rwa [hcl] at h

/-- Local decay on the ball from (9.1) for the restriction. -/
lemma hasLocalDecayBound_of_restrict_ball {σ : Measure (Euc d)} (h : HasDecayBound (σ.restrict (ball q R)) δ A) :
    HasLocalDecayBound σ (ball q R) δ := fun _ hK _ => ⟨A, h.mono (Measure.restrict_mono hK le_rfl)⟩

/-- **Paper Lemma 9.10, Step 3** (regularity, Paper Cor 9.7.A): a continuous solution is `C^{1,1-δ}_loc(B)`. -/
theorem isC1HolderOn_of_measureDirichlet (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hν₁ : HasDecayBound (ν₁.restrict (ball q R)) δ A)
    (hν₂ : HasDecayBound (ν₂.restrict (ball q R)) δ A) {u : Euc d → ℝ} (hu : ContinuousOn u (ball q R))
    (hequ : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) :
    IsC1HolderOn u (ball q R) (1 - δ).toNNReal :=
  isC1HolderOn_of_integral_eq_potential hd isOpen_ball hu hδ0 hδ1 (hasLocalDecayBound_of_restrict_ball hμ)
    (hasLocalDecayBound_of_restrict_ball hν₁) (hasLocalDecayBound_of_restrict_ball hν₂) hequ

/-- The distributional form of `-Δu + uμ = ν₁ - ν₂` gives the frozen `IsWeakSolution` for `u ∈ C¹(B)`. -/
theorem isWeakSolution_ball_of_integral_eq {u : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u (ball q R))
    (hequ : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) :
    IsWeakSolution (ball q R) μ ν₁ ν₂ u := by
  intro φ hφ hφc hφB
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have h := hequ φ hφ hφc hφB
  have hparts := integral_mul_laplacian_eq_neg_integral_inner isOpen_ball hu hφ2 hφc hφB
  have hset : ∫ x in ball q R, inner ℝ (gradient u x) (gradient φ x) =
      ∫ x, inner ℝ (gradient u x) (gradient φ x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [gradient_eq_zero_of_notMem_tsupport fun hmem => hy (hφB hmem), inner_zero_right]
  have hneg : ∫ x, u x * -Δ φ x = -∫ x, u x * Δ φ x := by
    simp only [mul_neg, integral_neg]
  rw [hneg, hparts, neg_neg] at h
  rw [hset]
  exact h

/-- **Paper Lemma 9.10 on balls** (blueprint W5; signed `ν = ν₁ - ν₂`, `g ∈ C(∂B)`). Let `B = B_R(q)`, `μ ≥ 0`, with
`μ|_B, ν₁|_B, ν₂|_B` satisfying (9.1) with exponent `0 < δ < 1`. Then there is a unique `u ∈ C(B̄)` with `u = g` on `∂B`
and `-Δu + uμ = ν` in `𝒟'(B)`; it is `C^{1,1-δ}_loc(B)`, solves the frozen `IsWeakSolution`, and satisfies (9.26–27),
`u + G_B[uμ] = h + G_B[ν₁] - G_B[ν₂]` on `B̄` with `h = E_·[g(B_T)]`. -/
theorem measureDirichlet_ball (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
    (hμ : HasDecayBound (μ.restrict (ball q R)) δ A) (hν₁ : HasDecayBound (ν₁.restrict (ball q R)) δ A)
    (hν₂ : HasDecayBound (ν₂.restrict (ball q R)) δ A) (hg : ContinuousOn g (sphere q R)) :
    ∃ u : Euc d → ℝ, ContinuousOn u (closedBall q R) ∧ (∀ x ∈ sphere q R, u x = g x) ∧
      (∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
        (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) ∧
      IsC1HolderOn u (ball q R) (1 - δ).toNNReal ∧ IsWeakSolution (ball q R) μ ν₁ ν₂ u ∧
      (∀ x ∈ closedBall q R, u x + ballGreenMul d q R μ u x =
        ballExitMean q R g x + measureBallGreenPotential d q R ν₁ x - measureBallGreenPotential d q R ν₂ x) ∧
      ∀ v : Euc d → ℝ, ContinuousOn v (closedBall q R) → (∀ x ∈ sphere q R, v x = g x) →
        (∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
          (∫ x, v x * -Δ φ x) + ∫ x, v x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂) →
        EqOn v u (closedBall q R) := by
  obtain ⟨u, huc, hbd, hident, hweak⟩ := exists_measureDirichlet hd hR hδ0 hδ1 hA hμ hν₁ hν₂ hg
  have hweak' : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball q R →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂ := fun φ hφ hφc hφB =>
    hweak φ (hφ.of_le (by simp)) hφc hφB
  have hreg := isC1HolderOn_of_measureDirichlet hd hδ0 hδ1 hμ hν₁ hν₂ (huc.mono ball_subset_closedBall) hweak'
  refine ⟨u, huc, hbd, hweak', hreg, isWeakSolution_ball_of_integral_eq hreg.1 hweak', hident,
    fun v hvc hvbd hvweak => ?_⟩
  exact eqOn_of_measureDirichlet hd hR hA hμ hvc huc (fun x hx => by rw [hvbd x hx, hbd x hx]) hvweak hweak'

end Main

end ParameterizedWalk
