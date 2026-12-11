import ParameterizedWalk.Analysis.MeasureRegularity
import ParameterizedWalk.Analysis.BallGreenBound

/-!
# Green potentials of measures on balls (Paper Prop 9.7(b), Lemmas 9.9, 9.5)

For a ball `B = B_R(q)` and a measure `σ` whose restriction to `B` satisfies (9.1)
(`HasDecayBound (σ.restrict (ball q R)) δ A`, `0 < δ < 1`), the Green potential
`u(x) = ∫_B G_B(x,y) dσ(y)` (`measureBallGreenPotential`) satisfies:

* `u = w - p` on `B`, `w = Γ * (σ|_B)`, `p(x) = ∫_B H_B(x,y) dσ(y)` (`measureBallGreenPotential_eq`);
  `p` is continuous and weakly harmonic in `B` (`continuousOn_measureBallCorrectorPotential`,
  `integral_measureBallCorrectorPotential_mul_laplacian`), hence smooth (Weyl);
* **Prop 9.7(b)**: `u ∈ C^{1,1-δ}_loc(B)` (`isC1HolderOn_measureBallGreenPotential`) and `-Δu = σ` weakly in
  `B` (`integral_measureBallGreenPotential_mul_neg_laplacian`);
* **Lemma 9.9**: `u = 0` on `∂B`, `0 ≤ u`, `|u(x)| ≤ 4 K (R - |x - q|)` on `B̄` with
  `K = 2^{d-1} A (2R)^{1-δ}/((1 - 2^{-(1-δ)}) σ_d)` (`abs_measureBallGreenPotential_le`), and
  `u ∈ C(B̄)` (`continuousOn_measureBallGreenPotential`);
* **Lemma 9.5** (and Remark 9.14.A): on the shell `R - η ≤ |x - q| ≤ R`, `|u(x)| ≤ 4 K η`
  (`abs_measureBallGreenPotential_le_of_shell`);
* the lower-integral form `∫⁻_B ofReal(G_B(x,y)) dσ(y) = ofReal(u(x))` (`lintegral_ofReal_ballGreen`),
  for the Revuz identity of the PCAF packet.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal ENNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The harmonic part `p(x) = ∫_{B_R(q)} H_B(x,y) dσ(y)`. -/
noncomputable def measureBallCorrectorPotential (d : ℕ) (q : Euc d) (R : ℝ) (σ : Measure (Euc d))
    (x : Euc d) : ℝ :=
  ∫ y in ball q R, ballGreenCorrector d q R x y ∂σ

/-- The Green potential `u(x) = ∫_{B_R(q)} G_B(x,y) dσ(y)` of a measure (Paper Prop 9.7(b)). -/
noncomputable def measureBallGreenPotential (d : ℕ) (q : Euc d) (R : ℝ) (σ : Measure (Euc d))
    (x : Euc d) : ℝ :=
  ∫ y in ball q R, ballGreen d q R x y ∂σ

/-- The restriction of a measure to `B_R(q)` lives in `B_{‖q‖+R}(0)`. -/
theorem restrict_ball_compl_ball_eq_zero (σ : Measure (Euc d)) (q : Euc d) (R : ℝ) :
    σ.restrict (ball q R) (ball (0 : Euc d) (‖q‖ + R))ᶜ = 0 := by
  rw [Measure.restrict_apply measurableSet_ball.compl]
  refine measure_mono_null (fun y hy => ?_) measure_empty
  exfalso
  obtain ⟨hy1, hy2⟩ := hy
  apply hy1
  rw [mem_ball, dist_zero_right]
  rw [mem_ball, dist_eq_norm] at hy2
  calc ‖y‖ = ‖(y - q) + q‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - q‖ + ‖q‖ := norm_add_le _ _
    _ < ‖q‖ + R := by linarith

theorem isDecayMeasure_restrict_ball {σ : Measure (Euc d)} {q : Euc d} {R δ A : ℝ}
    (hσ : HasDecayBound (σ.restrict (ball q R)) δ A) (hA : 0 ≤ A) :
    IsDecayMeasure (σ.restrict (ball q R)) δ A (‖q‖ + R) :=
  ⟨hσ, hA, restrict_ball_compl_ball_eq_zero σ q R⟩

/-- The restriction of a measure with the decay condition (1.14) on `D` to a ball `B_R(q) ⊆ D` is a decay
measure (Lemma 9.1), with `A = 2^{d-δ} max(C, μ(B))`. -/
theorem isDecayMeasure_restrict_ball_of_decayCondition {D : Set (Euc d)} {μ : Measure (Euc d)}
    {δ C : ℝ} (h : DecayCondition D μ δ C) (hd : 1 ≤ d) {q : Euc d} {R : ℝ} (hB : ball q R ⊆ D) :
    IsDecayMeasure (μ.restrict (ball q R)) δ (2 ^ ((d : ℝ) - δ) * max C (μ (ball q R)).toReal)
      (‖q‖ + R) :=
  isDecayMeasure_restrict_ball (HasDecayBound.of_decayCondition h hd hB isBounded_ball)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ((h.2.2.1.le).trans (le_max_left _ _)))

section Ball

variable {σ : Measure (Euc d)} {q : Euc d} {R δ A : ℝ}

/-- The corrector `y ↦ H_B(x,y)` is `σ|_B`-integrable for `x ∈ B̄_r(q)`, `r < R`. -/
theorem integrableOn_ballGreenCorrector (hd : 2 ≤ d) (hR : 0 < R) [IsFiniteMeasure (σ.restrict (ball q R))]
    {r : ℝ} (hrR : r < R) {x : Euc d} (hx : x ∈ closedBall q r) :
    IntegrableOn (fun y => ballGreenCorrector d q R x y) (ball q R) σ := by
  refine Integrable.mono' (integrable_const (|newtonProfile d ((R - r) ^ 2)| +
    |newtonProfile d (5 * R ^ 2)|)) (measurable_ballGreenCorrector_right q R x).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_ball]
  exact Eventually.of_forall fun y hy => by
    rw [Real.norm_eq_abs]
    exact abs_ballGreenCorrector_le hd hR hrR hx (ball_subset_closedBall hy)

/-- `p` is continuous on `B`. -/
theorem continuousOn_measureBallCorrectorPotential (hd : 2 ≤ d) (hR : 0 < R)
    [IsFiniteMeasure (σ.restrict (ball q R))] :
    ContinuousOn (measureBallCorrectorPotential d q R σ) (ball q R) := by
  intro x hx
  obtain ⟨r, hxr, hrR⟩ := exists_between (show ‖x - q‖ < R by rwa [mem_ball, dist_eq_norm] at hx)
  have hloc : ContinuousOn (measureBallCorrectorPotential d q R σ) (ball q r) := by
    refine continuousOn_of_dominated (bound := fun _ => |newtonProfile d ((R - r) ^ 2)| +
      |newtonProfile d (5 * R ^ 2)|) (fun z _ =>
        (measurable_ballGreenCorrector_right q R z).aestronglyMeasurable) (fun z hz => ?_)
      (integrable_const _) ?_
    · rw [ae_restrict_iff' measurableSet_ball]
      exact Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]
        exact abs_ballGreenCorrector_le hd hR hrR (ball_subset_closedBall hz)
          (ball_subset_closedBall hy)
    · rw [ae_restrict_iff' measurableSet_ball]
      exact Eventually.of_forall fun y hy =>
        ((isHarmonicOn_ballGreenCorrector hd hR hy).1.continuousOn).mono
          (ball_subset_ball hrR.le)
  have hxr' : x ∈ ball q r := by rw [mem_ball, dist_eq_norm]; exact hxr
  exact (hloc.continuousAt (isOpen_ball.mem_nhds hxr')).continuousWithinAt

/-- **`p` is weakly harmonic in `B`**: `∫ p Δφ = 0` for `φ ∈ C²_c(B)` (Fubini + Green's identity for the
harmonic `x ↦ H_B(x,y)`). -/
theorem integral_measureBallCorrectorPotential_mul_laplacian (hd : 2 ≤ d) (hR : 0 < R)
    [IsFiniteMeasure (σ.restrict (ball q R))] {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, measureBallCorrectorPotential d q R σ x * Δ φ x = 0 := by
  obtain ⟨r, hrR, hφr⟩ := exists_lt_subset_ball (isClosed_tsupport φ) hφB
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  set C := |newtonProfile d ((R - r) ^ 2)| + |newtonProfile d (5 * R ^ 2)| with hC
  set F : Euc d × Euc d → ℝ := fun p => ballGreenCorrector d q R p.1 p.2 * Δ φ p.1 with hF
  have hFm : Measurable F :=
    (measurable_ballGreenCorrector q R).mul (hΔc.measurable.comp measurable_fst)
  have hbd : Integrable (fun p : Euc d × Euc d => (C * ‖Δ φ p.1‖) * (1 : ℝ))
      (volume.prod (σ.restrict (ball q R))) :=
    Integrable.mul_prod ((hΔc.norm.integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian hφc).norm).const_mul C) (integrable_const _)
  have hsnd : ∀ᵐ p ∂((volume : Measure (Euc d)).prod (σ.restrict (ball q R))), p.2 ∈ ball q R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)
  have hFint : Integrable F (volume.prod (σ.restrict (ball q R))) := by
    refine Integrable.mono' hbd hFm.aestronglyMeasurable ?_
    filter_upwards [hsnd] with p hp
    simp only [hF, norm_mul, mul_one]
    by_cases hx : p.1 ∈ tsupport (Δ φ)
    · have hxr : p.1 ∈ closedBall q r :=
        ball_subset_closedBall (hφr (tsupport_laplacian_subset φ hx))
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (abs_ballGreenCorrector_le hd hR hrR hxr (ball_subset_closedBall hp)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]
  have hinner : ∀ y ∈ ball q R, ∫ x, ballGreenCorrector d q R x y * Δ φ x = 0 := by
    intro y hy
    have hH := isHarmonicOn_ballGreenCorrector hd hR hy
    rw [integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hH.1 hφ hφc hφB]
    have : ∀ x, Δ (fun x => ballGreenCorrector d q R x y) x * φ x = 0 := by
      intro x
      by_cases hx : x ∈ ball q R
      · rw [hH.2 x hx, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), mul_zero]
    simp [this]
  calc ∫ x, measureBallCorrectorPotential d q R σ x * Δ φ x
      = ∫ x, ∫ y, ballGreenCorrector d q R x y * Δ φ x ∂(σ.restrict (ball q R)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [measureBallCorrectorPotential]
        rw [integral_mul_const]
    _ = ∫ y, ∫ x, ballGreenCorrector d q R x y * Δ φ x ∂volume ∂(σ.restrict (ball q R)) :=
        integral_integral_swap (f := fun x y => ballGreenCorrector d q R x y * Δ φ x) hFint
    _ = ∫ _ : Euc d, (0 : ℝ) ∂(σ.restrict (ball q R)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        exact hinner y hy
    _ = 0 := integral_zero _ _

/-- The constant of Lemma 9.9: `4 · 2^{d-1} A (2R)^{1-δ}/((1 - 2^{-(1-δ)}) σ_d)`. -/
noncomputable def measureBallGreenConst (d : ℕ) (δ A R : ℝ) : ℝ :=
  4 * (2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) * (2 * R) ^ (1 - δ) / unitSphereArea d)

variable (hd : 2 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
  (hσ : HasDecayBound (σ.restrict (ball q R)) δ A)
include hd hR hδ0 hδ1 hA hσ

omit hδ0 in
/-- On `B`, `u = Γ * (σ|_B) - p`. -/
theorem measureBallGreenPotential_eq {x : Euc d} (hx : x ∈ ball q R) :
    measureBallGreenPotential d q R σ x =
      measureNewtonPotential d (σ.restrict (ball q R)) x - measureBallCorrectorPotential d q R σ x := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have := hB.isFiniteMeasure
  have hxr : x ∈ closedBall q ‖x - q‖ := by rw [mem_closedBall, dist_eq_norm]
  have hxR : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
  rw [measureBallGreenPotential, measureNewtonPotential, measureBallCorrectorPotential,
    ← integral_sub (hB.integrable_fundamentalSolution_sub hd hδ1 x)
      (integrableOn_ballGreenCorrector hd hR hxR hxr)]
  rfl

theorem continuousOn_measureBallGreenPotential_ball :
    ContinuousOn (measureBallGreenPotential d q R σ) (ball q R) := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have := hB.isFiniteMeasure
  refine (((contDiff_measureNewtonPotential hB hd hδ0 hδ1).continuous.continuousOn).sub
    (continuousOn_measureBallCorrectorPotential (σ := σ) (q := q) hd hR)).congr fun x hx => ?_
  exact measureBallGreenPotential_eq hd hR hδ1 hA hσ hx

omit hδ0 in
/-- `u - w` is weakly harmonic in `B` (`w = Γ * (σ|_B)`). -/
theorem isWeaklyHarmonicOn_measureBallGreenPotential_sub :
    IsWeaklyHarmonicOn (fun y => measureBallGreenPotential d q R σ y -
      measureNewtonPotential d (σ.restrict (ball q R)) y) (ball q R) := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have := hB.isFiniteMeasure
  intro φ hφ hφc hφB
  have h0 := integral_measureBallCorrectorPotential_mul_laplacian (σ := σ) hd hR (hφ.of_le (by simp))
    hφc hφB
  have : (fun x => (measureBallGreenPotential d q R σ x -
      measureNewtonPotential d (σ.restrict (ball q R)) x) * Δ φ x) =
      fun x => -(measureBallCorrectorPotential d q R σ x * Δ φ x) := by
    funext x
    by_cases hx : x ∈ ball q R
    · rw [measureBallGreenPotential_eq hd hR hδ1 hA hσ hx]; ring
    · rw [laplacian_eq_zero_of_notMem_tsupport (g := φ) (fun h => hx (hφB h))]
      ring
  rw [this, integral_neg, h0, neg_zero]

/-- **Paper Prop 9.7(b) for measures**: `u ∈ C^{1,1-δ}_loc(B)`. -/
theorem isC1HolderOn_measureBallGreenPotential :
    IsC1HolderOn (measureBallGreenPotential d q R σ) (ball q R) (1 - δ).toNNReal := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  exact isC1HolderOn_of_isWeaklyHarmonicOn_sub hd isOpen_ball
    (continuousOn_measureBallGreenPotential_ball hd hR hδ0 hδ1 hA hσ)
    (toNNReal_one_sub_le_one δ hδ0.le) (isC1HolderOn_measureNewtonPotential hB hd hδ0 hδ1 _)
    (isWeaklyHarmonicOn_measureBallGreenPotential_sub hd hR hδ1 hA hσ)

/-- **Paper Prop 9.7(b) for measures, the equation**: `-Δu = σ` in `𝒟'(B)`. -/
theorem integral_measureBallGreenPotential_mul_neg_laplacian {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) :
    ∫ x, measureBallGreenPotential d q R σ x * -Δ φ x = ∫ y, φ y ∂σ := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have := hB.isFiniteMeasure
  have hΔB : tsupport (fun x => -Δ φ x) ⊆ ball q R :=
    (tsupport_neg (Δ φ)).subset.trans ((tsupport_laplacian_subset φ).trans hφB)
  have hΔc : Continuous fun x => -Δ φ x := (continuous_laplacian hφ).neg
  have hΔcs : HasCompactSupport fun x => -Δ φ x := (hasCompactSupport_laplacian hφc).neg
  have hpI : Integrable fun x => measureBallCorrectorPotential d q R σ x * -Δ φ x :=
    integrable_mul_of_continuousOn isOpen_ball
      (continuousOn_measureBallCorrectorPotential (σ := σ) (q := q) hd hR)
      hΔc hΔcs hΔB
  have hwI : Integrable fun x => measureNewtonPotential d (σ.restrict (ball q R)) x * -Δ φ x :=
    ((contDiff_measureNewtonPotential hB hd hδ0 hδ1).continuous.mul hΔc).integrable_of_hasCompactSupport
      hΔcs.mul_left
  have h0 := integral_measureBallCorrectorPotential_mul_laplacian (σ := σ) hd hR hφ hφc hφB
  have hcongr : (fun x => measureBallGreenPotential d q R σ x * -Δ φ x) =
      fun x => measureNewtonPotential d (σ.restrict (ball q R)) x * -Δ φ x -
        measureBallCorrectorPotential d q R σ x * -Δ φ x := by
    funext x
    by_cases hx : x ∈ ball q R
    · rw [measureBallGreenPotential_eq hd hR hδ1 hA hσ hx]; ring
    · rw [laplacian_eq_zero_of_notMem_tsupport (g := φ) (fun h => hx (hφB h))]
      ring
  rw [hcongr, integral_sub hwI hpI, integral_measureNewtonPotential_mul_neg_laplacian hB hd hφ hφc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hφB h)]
  have : ∫ x, measureBallCorrectorPotential d q R σ x * -Δ φ x = 0 := by
    simp only [mul_neg, integral_neg, h0, neg_zero]
  rw [this, sub_zero]

/-- The frozen-anchor form of Prop 9.7(b): `IsWeakSolution (ball q R) 0 σ 0 u`. -/
theorem isWeakSolution_measureBallGreenPotential :
    IsWeakSolution (ball q R) 0 σ 0 (measureBallGreenPotential d q R σ) := by
  intro φ hφ hφc hφB
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hu1 := (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
  have hgreen := integral_mul_laplacian_eq_neg_integral_inner isOpen_ball hu1 hφ2 hφc hφB
  have hset : ∫ x in ball q R, ⟪gradient (measureBallGreenPotential d q R σ) x, gradient φ x⟫_ℝ =
      ∫ x, ⟪gradient (measureBallGreenPotential d q R σ) x, gradient φ x⟫_ℝ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : x ∉ tsupport φ := fun h' => hx (hφB h')
    simp only [gradient_eq_zero_of_notMem_tsupport this, inner_zero_right]
  have hw := integral_measureBallGreenPotential_mul_neg_laplacian hd hR hδ0 hδ1 hA hσ hφ2 hφc hφB
  rw [hset, integral_zero_measure, add_zero, integral_zero_measure, sub_zero, ← hw,
    show (fun x => measureBallGreenPotential d q R σ x * -Δ φ x) =
      fun x => -(measureBallGreenPotential d q R σ x * Δ φ x) by funext x; ring, integral_neg,
    hgreen, neg_neg]

omit hd hR hδ0 hδ1 hA hσ in
/-- Boundary values: `u = 0` on `∂B`. -/
theorem measureBallGreenPotential_eq_zero_of_mem_sphere {x : Euc d} (hx : x ∈ sphere q R) :
    measureBallGreenPotential d q R σ x = 0 := by
  simp [measureBallGreenPotential, ballGreen_eq_zero_of_mem_sphere hx]

omit hδ0 hA in
/-- The kernel bound behind Lemma 9.9: for `x ∈ B̄`, `σ|_B`-a.e. `0 ≤ G_B(x,y) ≤ 4|∇Γ(x-y)|(R - |x-q|)`. -/
theorem ae_ballGreen_bound {x : Euc d} (hx : x ∈ closedBall q R) :
    ∀ᵐ y ∂(σ.restrict (ball q R)), 0 ≤ ballGreen d q R x y ∧
      ballGreen d q R x y ≤ 4 * ‖fundamentalGradient d (x - y)‖ * (R - ‖x - q‖) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hatom : σ.restrict (ball q R) {x} = 0 := hσ.measure_singleton (by linarith) x
  have hne : ∀ᵐ y ∂(σ.restrict (ball q R)), y ≠ x := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact hatom
  filter_upwards [ae_restrict_mem measurableSet_ball, hne] with y hy hyx
  have hyc : y ∈ closedBall q R := ball_subset_closedBall hy
  have hxy : x ≠ y := fun h => hyx h.symm
  exact ⟨ballGreen_nonneg hd hR hx hyc hxy, ballGreen_le hd hR hx hyc hxy⟩

omit hδ0 in
theorem integrableOn_ballGreen {x : Euc d} (hx : x ∈ closedBall q R) :
    IntegrableOn (fun y => ballGreen d q R x y) (ball q R) σ := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have hxR : ‖x - q‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
  refine Integrable.mono' ((hB.integrable_fundamentalGradient_sub hd hδ1 x).norm.const_mul 4
    |>.mul_const (R - ‖x - q‖)) ?_ ?_
  · exact ((measurable_fundamentalSolution.comp (measurable_const.sub measurable_id)).sub
      (measurable_ballGreenCorrector_right q R x)).aestronglyMeasurable
  · filter_upwards [ae_ballGreen_bound hd hR hδ1 hσ hx] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2

omit hδ0 hA in
/-- `u ≥ 0` on `B̄`. -/
theorem measureBallGreenPotential_nonneg {x : Euc d} (hx : x ∈ closedBall q R) :
    0 ≤ measureBallGreenPotential d q R σ x :=
  integral_nonneg_of_ae ((ae_ballGreen_bound hd hR hδ1 hσ hx).mono fun _ h => h.1)

omit hδ0 in
/-- **Paper Lemma 9.9 for measures** (quantitative): `|u(x)| ≤ K (R - |x - q|)` on `B̄`, with
`K = measureBallGreenConst d δ A R`. -/
theorem abs_measureBallGreenPotential_le {x : Euc d} (hx : x ∈ closedBall q R) :
    |measureBallGreenPotential d q R σ x| ≤ measureBallGreenConst d δ A R * (R - ‖x - q‖) := by
  have hB := isDecayMeasure_restrict_ball hσ hA
  have hfin := hB.isFiniteMeasure
  have hxR : ‖x - q‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
  have h1 : 0 ≤ R - ‖x - q‖ := by linarith
  have hI := (hB.integrable_fundamentalGradient_sub hd hδ1 x).norm
  rw [← Real.norm_eq_abs, measureBallGreenPotential]
  refine (norm_integral_le_of_norm_le ((hI.const_mul 4).mul_const (R - ‖x - q‖)) ?_).trans ?_
  · filter_upwards [ae_ballGreen_bound hd hR hδ1 hσ hx] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  · rw [integral_mul_const, integral_const_mul]
    have hsub : ∫ y, ‖fundamentalGradient d (x - y)‖ ∂(σ.restrict (ball q R)) ≤
        ∫ y in ball x (2 * R), ‖fundamentalGradient d (x - y)‖ ∂(σ.restrict (ball q R)) := by
      rw [← setIntegral_univ]
      refine setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy _
      show y ∈ ball x (2 * R)
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y - x‖ = ‖(y - q) - (x - q)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖y - q‖ + ‖x - q‖ := norm_sub_le _ _
        _ < 2 * R := by linarith
    have hK := hB.setIntegral_norm_fundamentalGradient_le hd hδ1 x (show 0 < 2 * R by positivity)
    unfold measureBallGreenConst
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsub.trans hK) (by norm_num)) h1

omit hδ0 in
/-- **Paper Lemma 9.5** (and Remark 9.14.A, general balls): on the shell `R - η ≤ |x - q| ≤ R`,
`|u(x)| ≤ K η`. -/
theorem abs_measureBallGreenPotential_le_of_shell {x : Euc d} (hx : x ∈ closedBall q R) {η : ℝ}
    (hη : R - η ≤ ‖x - q‖) :
    |measureBallGreenPotential d q R σ x| ≤ measureBallGreenConst d δ A R * η := by
  have hK : 0 ≤ measureBallGreenConst d δ A R := by
    unfold measureBallGreenConst
    have : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) hA) (by linarith)) (Real.rpow_nonneg (by positivity) _))
      (unitSphereArea_pos (by omega)).le)
  exact (abs_measureBallGreenPotential_le hd hR hδ1 hA hσ hx).trans
    (mul_le_mul_of_nonneg_left (by linarith) hK)

/-- **Paper Lemma 9.9 for measures, continuity**: `u ∈ C(B̄)`. -/
theorem continuousOn_measureBallGreenPotential :
    ContinuousOn (measureBallGreenPotential d q R σ) (closedBall q R) := by
  intro x hx
  by_cases hxB : x ∈ ball q R
  · exact ((continuousOn_measureBallGreenPotential_ball hd hR hδ0 hδ1 hA hσ).continuousAt
      (isOpen_ball.mem_nhds hxB)).continuousWithinAt
  · have hxs : x ∈ sphere q R := by
      rw [mem_sphere, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm, not_lt] at hxB
      linarith
    have hx0 := measureBallGreenPotential_eq_zero_of_mem_sphere (σ := σ) hxs
    have hxq : ‖x - q‖ = R := by rwa [mem_sphere, dist_eq_norm] at hxs
    rw [ContinuousWithinAt, hx0, tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    set K := measureBallGreenConst d δ A R with hKdef
    have hK : 0 ≤ K := by
      rw [hKdef]; unfold measureBallGreenConst
      have : (2 : ℝ) ^ (-(1 - δ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg
        (Real.rpow_nonneg (by norm_num) _) hA) (by linarith)) (Real.rpow_nonneg (by positivity) _))
        (unitSphereArea_pos (by omega)).le)
    have hbound : ∀ᶠ z in 𝓝[closedBall q R] x,
        |measureBallGreenPotential d q R σ z| ≤ K * ‖z - x‖ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine (abs_measureBallGreenPotential_le hd hR hδ1 hA hσ hz).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK
      have := norm_sub_norm_le (x - q) (z - q)
      rw [sub_sub_sub_cancel_right, norm_sub_rev x z] at this
      linarith
    have hlim : Tendsto (fun z => K * ‖z - x‖) (𝓝[closedBall q R] x) (𝓝 0) := by
      have : Tendsto (fun z => ‖z - x‖) (𝓝 x) (𝓝 0) := by
        have := ((continuous_id.sub continuous_const).norm.tendsto x (f := fun z : Euc d => ‖z - x‖))
        simpa using this
      simpa using (this.const_mul K).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim

omit hδ0 in
/-- The lower-integral form (for the Revuz identity): for `x ∈ B̄`,
`∫⁻_B ofReal(G_B(x,y)) dσ(y) = ofReal(u(x))`. -/
theorem lintegral_ofReal_ballGreen {x : Euc d} (hx : x ∈ closedBall q R) :
    ∫⁻ y in ball q R, ENNReal.ofReal (ballGreen d q R x y) ∂σ =
      ENNReal.ofReal (measureBallGreenPotential d q R σ x) := by
  rw [measureBallGreenPotential, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_ballGreen hd hR hδ1 hA hσ hx)
    ((ae_ballGreen_bound hd hR hδ1 hσ hx).mono fun _ h => h.1)]

end Ball

end ParameterizedWalk
