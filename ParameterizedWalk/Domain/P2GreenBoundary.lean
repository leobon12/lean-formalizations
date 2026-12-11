import ParameterizedWalk.Domain.GreenPotential
import ParameterizedWalk.Domain.GreenBound
import ParameterizedWalk.Brownian.FeynmanKacBall

/-!
# Green potentials on bounded open sets: boundary behaviour and the weak equation (packet PW2-P2)

Paper §9.1 (revised version of 7 Dec 2026), Lemma 9.9 and the Green-potential steps of Lemma 9.10, for a bounded
open set `U` and `G_U = domainGreen U`, `G_U[σ](x) = ∫_U G_U(x,y) dσ(y)` (`domainGreenPotential U σ`).

* `domainGreen_of_notMem`: off `U` the exit time vanishes, so `G_U(x, ·) = 0` and `G_U[σ](x) = 0`.
* `domainGreenPotential_le_of_hasExteriorBalls` (Lemma 9.9's estimate (9.23)): under the uniform exterior ball
  condition, `0 ≤ G_U[σ](x) ≤ C₀ A d(x, ∂U)` for every `σ` with `σ|_U` satisfying (9.1) with constant `A`; `C₀`
  depends only on `d, δ, U`. Proof: Lemma 9.2 under (EB) (`domainGreen_le_of_hasExteriorBalls`) and (9.10) with
  `α = d - 1` on a ball containing `U`.
* `continuousOn_closure_domainGreenPotential` (Lemma 9.9): `G_U[σ]` is continuous on `Ū` (and vanishes on `∂U`).
* `isHarmonicOn_exitExpectation`: exit expectations are harmonic (`C²`, `Δ = 0`) in all of `U`, by Weyl's lemma on
  balls; hence `∫ E_·[f(B_T)] Δφ = 0` for `φ ∈ C²_c(U)` (`integral_exitExpectation_mul_laplacian`).
* `integral_domainGreenPotential_mul_neg_laplacian`: the weak equation `-Δ G_U[σ] = σ` in `U`.
* `hasDecayBound_volume_restrict`: Lebesgue measure on a bounded set satisfies (9.1) for every `0 ≤ δ ≤ d`.
-/

open MeasureTheory Metric Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Off `U` -/

section OffDomain

variable {U : Set (Euc d)} {x : Euc d}

/-- Off `U`, `H_U(x,y) = Γ(x - y)`: the path exits at time `0`. -/
theorem exitPotential_of_notMem (hx : x ∉ U) (y : Euc d) :
    exitPotential U x y = fundamentalSolution d (x - y) := by
  have hae : (fun ω => fundamentalSolution d (startAt x ω (pathExitTime U (startAt x ω)).toNNReal - y))
      =ᵐ[euclideanWienerLaw d] fun _ => fundamentalSolution d (x - y) := by
    filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime U (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hx)
    simp [hτ, h0]
  rw [exitPotential, integral_congr_ae hae]
  simp

/-- Off `U`, `G_U(x, ·) = 0`. -/
theorem domainGreen_of_notMem (hx : x ∉ U) (y : Euc d) : domainGreen U x y = 0 := by
  rw [domainGreen, exitPotential_of_notMem hx, sub_self]

/-- Off `U`, `G_U[σ](x) = 0`. -/
theorem domainGreenPotential_of_notMem (hx : x ∉ U) (σ : Measure (Euc d)) :
    domainGreenPotential U σ x = 0 := by
  simp [domainGreenPotential, domainGreen_of_notMem hx]

end OffDomain

/-! ### Lebesgue measure satisfies (9.1) on bounded sets -/

/-- Lebesgue measure restricted to a bounded set `U` satisfies (9.1) for every `0 ≤ δ ≤ d`, with constant
`max(|B_1|, |U|)`. -/
theorem hasDecayBound_volume_restrict (hd : 1 ≤ d) {U : Set (Euc d)} (hb : Bornology.IsBounded U) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδd : δ ≤ d) :
    HasDecayBound ((volume : Measure (Euc d)).restrict U) δ
      (max (volume.real (ball (0 : Euc d) 1)) (volume.real U)) := by
  have := nontrivial_euc hd
  intro z r hr
  have hU : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hB : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.restrict_apply measurableSet_ball]
  have hs : 0 ≤ (d : ℝ) - δ := by linarith
  rcases le_or_gt r 1 with hr1 | hr1
  · -- small radii: `|B_r| = r^d |B_1| ≤ r^{d-δ} |B_1|`
    have hball : volume (ball z r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Euc d) 1) := by
      rw [InnerProductSpace.volume_ball, InnerProductSpace.volume_ball, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hr.le, ENNReal.ofReal_one, one_pow, one_mul]
    calc volume (ball z r ∩ U) ≤ volume (ball z r) := measure_mono inter_subset_left
      _ = ENNReal.ofReal (r ^ d * volume.real (ball (0 : Euc d) 1)) := by
          rw [hball, ENNReal.ofReal_mul (by positivity), ofReal_measureReal hB]
      _ ≤ ENNReal.ofReal (max (volume.real (ball (0 : Euc d) 1)) (volume.real U) * r ^ ((d : ℝ) - δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : r ^ d ≤ r ^ ((d : ℝ) - δ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
          rw [mul_comm (max _ _)]
          exact mul_le_mul h1 (le_max_left _ _) measureReal_nonneg (Real.rpow_nonneg hr.le _)
  · -- large radii: `|B_r ∩ U| ≤ |U| ≤ |U| r^{d-δ}`
    calc volume (ball z r ∩ U) ≤ volume U := measure_mono inter_subset_right
      _ = ENNReal.ofReal (volume.real U) := (ofReal_measureReal hU).symm
      _ ≤ ENNReal.ofReal (max (volume.real (ball (0 : Euc d) 1)) (volume.real U) * r ^ ((d : ℝ) - δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ r ^ ((d : ℝ) - δ) := Real.one_le_rpow hr1.le hs
          calc volume.real U ≤ max (volume.real (ball (0 : Euc d) 1)) (volume.real U) := le_max_right _ _
            _ = max (volume.real (ball (0 : Euc d) 1)) (volume.real U) * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_trans measureReal_nonneg (le_max_right _ _))

/-! ### The boundary estimate (Lemma 9.9, (9.23)) -/

section Boundary

variable {U : Set (Euc d)}

/-- **Lemma 9.9, (9.23)**: under the uniform exterior ball condition, `0 ≤ G_U[σ](x) ≤ C₀ A d(x, ∂U)` on `U`,
uniformly over all measures `σ` whose restriction to `U` satisfies (9.1) with exponent `δ` and constant `A`. -/
theorem exists_domainGreenPotential_le (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ}
    (hEB : HasExteriorBalls U r) {δ : ℝ} (hδ1 : δ < 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (σ : Measure (Euc d)) (A : ℝ), 0 ≤ A → HasDecayBound (σ.restrict U) δ A →
      ∀ x ∈ U, 0 ≤ domainGreenPotential U σ x ∧
        domainGreenPotential U σ x ≤ C₀ * A * infDist x (frontier U) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CG, hCG0, hCG⟩ := domainGreen_le_of_hasExteriorBalls hd hU hb hEB
  obtain ⟨R₀, hR₀⟩ := hb.exists_norm_le
  set R : ℝ := 2 * |R₀| + 1 with hRdef
  have hR0 : 0 < R := by positivity
  have hsub : ∀ x ∈ U, U ⊆ ball x R := fun x hx y hy => by
    rw [mem_ball, dist_eq_norm]
    have h1 := hR₀ x hx
    have h2 := hR₀ y hy
    have h3 := norm_sub_le y x
    have := le_abs_self R₀
    linarith
  set α : ℝ := (d : ℝ) - 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hαd : α < (d : ℝ) - δ := by rw [hα]; linarith
  set K : ℝ := 2 ^ α / (1 - 2 ^ (-((d : ℝ) - δ - α))) * R ^ ((d : ℝ) - δ - α) with hK
  have hq : (2 : ℝ) ^ (-((d : ℝ) - δ - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) (Real.rpow_nonneg hR0.le _)
  refine ⟨CG * K, mul_nonneg hCG0.le hK0, fun σ A hA hσ x hx => ?_⟩
  obtain ⟨R', -, -, hσ'⟩ := isDecayMeasure_restrict_of_isBounded hσ hA hb
  have hint := (domainGreen_integrable_and_eq hd hU hb hσ' hδ1 hx).1
  have hatom : σ.restrict U {x} = 0 := hσ.measure_singleton (by linarith) x
  have hne : ∀ᵐ y ∂σ.restrict U, y ≠ x := by
    rw [ae_iff]
    simpa using hatom
  have hmem : ∀ᵐ y ∂σ.restrict U, y ∈ U := ae_restrict_mem hU.measurableSet
  have hnn : 0 ≤ᵐ[σ.restrict U] domainGreen U x := by
    filter_upwards [hne, hmem] with y hy hyU
    exact domainGreen_nonneg hd hU hb hx hyU hy
  have hu0 : 0 ≤ domainGreenPotential U σ x := integral_nonneg_of_ae hnn
  refine ⟨hu0, ?_⟩
  set s : ℝ := infDist x (frontier U) with hs
  have hs0 : 0 ≤ s := infDist_nonneg
  have hball : (σ.restrict U).restrict (ball x R) = σ.restrict U := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hmem] with y hy using hsub x hx hy
  have hlin : ENNReal.ofReal (domainGreenPotential U σ x) ≤
      ENNReal.ofReal (CG * s) * ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) *
        R ^ ((d : ℝ) - δ - α)) := by
    calc ENNReal.ofReal (domainGreenPotential U σ x)
        = ∫⁻ y, ENNReal.ofReal (domainGreen U x y) ∂σ.restrict U :=
          ofReal_integral_eq_lintegral_ofReal hint hnn
      _ ≤ ∫⁻ y, ENNReal.ofReal (CG * s) * ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ.restrict U := by
          refine lintegral_mono_ae ?_
          filter_upwards [hne, hmem] with y hy hyU
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((hCG x hx y hyU (Ne.symm hy)).trans (le_of_eq ?_))
          rw [hα, show (1 : ℝ) - d = -((d : ℝ) - 1) by ring]
          ring
      _ = ENNReal.ofReal (CG * s) * ∫⁻ y in ball x R, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ.restrict U := by
          rw [lintegral_const_mul _ (measurable_norm_sub_rpow x α).ennreal_ofReal, hball]
      _ ≤ _ := by
          gcongr
          exact hσ.lintegral_ball_rpow_le hA hα0 hαd x hR0
  have hfin : (0 : ℝ) ≤ CG * s * (2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * R ^ ((d : ℝ) - δ - α)) := by
    have : 0 ≤ 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * R ^ ((d : ℝ) - δ - α) :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hA) (by linarith))
        (Real.rpow_nonneg hR0.le _)
    exact mul_nonneg (mul_nonneg hCG0.le hs0) this
  rw [← ENNReal.ofReal_mul (mul_nonneg hCG0.le hs0), ENNReal.ofReal_le_ofReal_iff hfin] at hlin
  calc domainGreenPotential U σ x
      ≤ CG * s * (2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * R ^ ((d : ℝ) - δ - α)) := hlin
    _ = CG * K * A * s := by rw [hK]; ring

/-- **Lemma 9.9**: under (EB), the Green potential `G_U[σ]` (defined on `ℝ^d`, `0` off `U`) is continuous on `Ū`. -/
theorem continuousOn_closure_domainGreenPotential (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {r : ℝ} (hEB : HasExteriorBalls U r) {σ : Measure (Euc d)} {δ A : ℝ} (hσ : HasDecayBound (σ.restrict U) δ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) :
    ContinuousOn (domainGreenPotential U σ) (closure U) := by
  intro p hp
  by_cases hpU : p ∈ U
  · exact ((isC1HolderOn_domainGreenPotential hd hU hb hσ hδ0 hδ1 hA).1.continuousOn.continuousAt
      (hU.mem_nhds hpU)).continuousWithinAt
  have hpfr : p ∈ frontier U := ⟨hp, by rwa [hU.interior_eq]⟩
  obtain ⟨C₀, hC₀, hbound⟩ := exists_domainGreenPotential_le hd hU hb hEB hδ1
  have key : ∀ x ∈ closure U, |domainGreenPotential U σ x| ≤ C₀ * A * dist x p := by
    intro x hx
    by_cases hxU : x ∈ U
    · obtain ⟨h0, h1⟩ := hbound σ A hA hσ x hxU
      rw [abs_of_nonneg h0]
      exact h1.trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hpfr) (mul_nonneg hC₀ hA))
    · rw [domainGreenPotential_of_notMem hxU, abs_zero]
      exact mul_nonneg (mul_nonneg hC₀ hA) dist_nonneg
  rw [ContinuousWithinAt, domainGreenPotential_of_notMem hpU, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (C₀ * A + 1), by positivity, fun x hx hxp => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hCA : 0 ≤ C₀ * A := mul_nonneg hC₀ hA
  calc |domainGreenPotential U σ x| ≤ C₀ * A * dist x p := key x hx
    _ ≤ (C₀ * A + 1) * dist x p := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (C₀ * A + 1) * (ε / (C₀ * A + 1)) := mul_lt_mul_of_pos_left hxp (by linarith)
    _ = ε := by field_simp

end Boundary

/-! ### Harmonicity of exit expectations in `U` and the weak equation -/

section Weak

variable {U : Set (Euc d)} {f : Euc d → ℝ} {M : ℝ}

/-- Exit expectations of bounded measurable data with bounded support are harmonic in `U` (Weyl's lemma on
every ball `B̄ ⊆ U`). -/
theorem isHarmonicOn_exitExpectation (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) (hfs : Bornology.IsBounded (Function.support f)) :
    IsHarmonicOn (exitExpectation U f) U := by
  have hd1 : 1 ≤ d := by omega
  have hcont := continuousOn_exitExpectation hd1 hU hb hf hfb hfs
  have hloc : ∀ x ∈ U, ∃ ε > 0, ball x ε ⊆ U ∧ IsHarmonicOn (exitExpectation U f) (ball x ε) := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    have hcl : closedBall x (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
    refine ⟨ε / 2, half_pos hε, ball_subset_closedBall.trans hcl, ?_⟩
    exact isHarmonicOn_of_isWeaklyHarmonicOn hd isOpen_ball (hcont.mono (ball_subset_closedBall.trans hcl))
      (isWeaklyHarmonicOn_exitExpectation hd hU hb hf hfb hfs (half_pos hε) hcl)
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ε, hε, -, hh⟩ := hloc x hx
    exact ⟨ball x ε, isOpen_ball, mem_ball_self hε, hh.1.mono inter_subset_right⟩
  · obtain ⟨ε, hε, -, hh⟩ := hloc x hx
    exact hh.2 x (mem_ball_self hε)

/-- `∫ E_·[f(B_T)] Δφ = 0` for `φ ∈ C²_c(U)`. -/
theorem integral_exitExpectation_mul_laplacian (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ M) (hfs : Bornology.IsBounded (Function.support f))
    {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, exitExpectation U f x * Δ φ x = 0 := by
  have hh := isHarmonicOn_exitExpectation hd hU hb hf hfb hfs
  rw [integral_mul_laplacian_eq_integral_laplacian_mul hU hh.1 hφ hφc hφU]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp [hh.2 x (hφU hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The weak equation** `-Δ G_U[σ] = σ` in `U`: `∫ G_U[σ] (-Δφ) = ∫_U φ dσ` for `φ ∈ C²_c(U)`. -/
theorem integral_domainGreenPotential_mul_neg_laplacian (hd : 2 ≤ d) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {σ : Measure (Euc d)} {δ A : ℝ} (hσ : HasDecayBound (σ.restrict U) δ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, domainGreenPotential U σ x * -Δ φ x = ∫ x in U, φ x ∂σ := by
  obtain ⟨R, hR0, hUR, hσ'⟩ := isDecayMeasure_restrict_of_isBounded hσ hA hb
  set w := measureNewtonPotential d (σ.restrict U) with hw
  set F := boundaryNewtonDatum U (σ.restrict U) with hF
  set p := exitExpectation U F with hp
  have hwc : Continuous w := (contDiff_measureNewtonPotential hσ' hd hδ0 hδ1).continuous
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨Cw, hCw⟩ := hK.exists_bound_of_continuousOn hwc.continuousOn
  have hFb : ∀ y, |F y| ≤ max Cw 0 := by
    intro y
    by_cases hy : y ∈ frontier U
    · rw [hF, boundaryNewtonDatum, indicator_of_mem hy, ← Real.norm_eq_abs]
      exact (hCw y hy).trans (le_max_left _ _)
    · rw [hF, boundaryNewtonDatum, indicator_of_notMem hy, abs_zero]; exact le_max_right _ _
  have hFm : Measurable F := hwc.measurable.indicator isClosed_frontier.measurableSet
  have hFs : Bornology.IsBounded (Function.support F) :=
    hK.isBounded.subset Set.support_indicator_subset
  have hueq : ∀ x ∈ U, domainGreenPotential U σ x = w x - p x := fun x hx =>
    (domainGreen_integrable_and_eq hd hU hb hσ' hδ1 hx).2
  have hΔc := continuous_laplacian hφ
  have hΔs := hasCompactSupport_laplacian hφc
  have hpt : ∀ x, domainGreenPotential U σ x * -Δ φ x = w x * -Δ φ x - p x * -Δ φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [hueq x (hφU hx)]; ring
    · rw [laplacian_eq_zero_of_notMem_tsupport hx]; ring
  have hi₁ : Integrable fun x => w x * -Δ φ x :=
    (hwc.mul hΔc.neg).integrable_of_hasCompactSupport hΔs.neg.mul_left
  have hi₂ : Integrable fun x => p x * -Δ φ x := by
    refine (hΔc.neg.integrable_of_hasCompactSupport hΔs.neg).bdd_mul (c := max Cw 0)
      (measurable_exitExpectation hU hFm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_exitExpectation_le hFb x
  simp_rw [hpt]
  rw [integral_sub hi₁ hi₂, integral_measureNewtonPotential_mul_neg_laplacian hσ' hd hφ hφc]
  have h0 : ∫ x, p x * -Δ φ x = 0 := by
    have h := integral_exitExpectation_mul_laplacian hd hU hb hFm hFb hFs hφ hφc hφU
    rw [← hp] at h
    simp_rw [mul_neg, integral_neg, h, neg_zero]
  rw [h0, sub_zero]

end Weak

end ParameterizedWalk
