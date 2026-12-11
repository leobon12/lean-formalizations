import ParameterizedWalk.Analysis.NewtonianPotential

/-!
# The weak equation `-Δ(Γ * f) = f` (Paper Prop 9.7(a), "Equation")

For a bounded density `f` with bounded support and `φ ∈ C²_c(ℝ^d)`:
`∫ w (-Δφ) = ∫ f φ` (`integral_newtonPotential_mul_neg_laplacian`), by Fubini and the representation formula
`φ = Γ * (-Δφ)` (M1); equivalently `∫ ⟨∇w, ∇φ⟩ = ∫ f φ` (`integral_inner_gradient_newtonPotential`), and in the form of
the frozen anchor `IsWeakSolution` with `μ = 0`, `ν₁ - ν₂ = f dx` (`isWeakSolution_newtonPotential`).

`isWeakSolution_of_integral_eq` converts any distributional identity `∫ u (-Δφ) = ∫ g φ` with `u ∈ C¹(W)`, `g`
bounded, into `IsWeakSolution W 0 (g⁺ dx) (g⁻ dx) u` (`posPartDensity`, `negPartDensity`).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Translation of an integral over a ball: `∫ 1_{B_s(a)}(y) g(a - y) dy = ∫_{B_s(0)} g`. -/
theorem integral_indicator_ball_comp_sub_left (g : Euc d → ℝ) (a : Euc d) (s : ℝ) :
    ∫ y, (ball a s).indicator (fun y => g (a - y)) y = ∫ z in ball (0 : Euc d) s, g z := by
  have h : (fun y => (ball a s).indicator (fun y => g (a - y)) y) =
      fun y => (ball (0 : Euc d) s).indicator g (a - y) := by
    funext y
    by_cases hy : y ∈ ball a s
    · have h' : a - y ∈ ball (0 : Euc d) s := by
        rw [mem_ball, dist_zero_right, norm_sub_rev]; rwa [mem_ball, dist_eq_norm] at hy
      rw [indicator_of_mem hy, indicator_of_mem h']
    · have h' : a - y ∉ ball (0 : Euc d) s := by
        rw [mem_ball, dist_zero_right, norm_sub_rev]; rwa [mem_ball, dist_eq_norm] at hy
      rw [indicator_of_notMem hy, indicator_of_notMem h']
  rw [h, integral_sub_left_eq_self _ volume a, integral_indicator measurableSet_ball]

/-- `∫ |Γ(x - y) f(y)| dy ≤ M ∫_{B_ρ(0)} |Γ|` for `ρ ≥ ‖x‖ + R`. -/
theorem integral_norm_fundamentalSolution_mul_le (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) (x : Euc d) {ρ : ℝ} (hρ : ‖x‖ + R ≤ ρ) :
    ∫ y, ‖fundamentalSolution d (x - y) * f y‖ ≤
      M * ∫ z in ball (0 : Euc d) ρ, |fundamentalSolution d z| := by
  have hB : Integrable fun y => M * (ball x ρ).indicator (fun y => |fundamentalSolution d (x - y)|) y :=
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_ball_fundamentalSolution_sub_left hd x ρ).abs).const_mul M
  refine (integral_mono (integrable_fundamentalSolution_mul hd hf x).norm hB fun y => ?_).trans
    (le_of_eq ?_)
  · simp only [norm_mul, Real.norm_eq_abs]
    by_cases hy : f y = 0
    · simp only [hy, abs_zero, mul_zero]
      by_cases hyB : y ∈ ball x ρ
      · rw [indicator_of_mem hyB]; exact mul_nonneg hf.bound_nonneg (abs_nonneg _)
      · rw [indicator_of_notMem hyB, mul_zero]
    · have hyB : y ∈ ball x ρ := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact lt_of_lt_of_le (hf.norm_sub_lt hy) hρ
      rw [indicator_of_mem hyB, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf.bound y) (abs_nonneg _)
  · rw [integral_const_mul, integral_indicator_ball_comp_sub_left (fun z => |fundamentalSolution d z|)]

/-- **The weak equation** `-Δw = f` for the Newtonian potential (Paper Prop 9.7(a)):
`∫ w (-Δφ) = ∫ f φ` for every `φ ∈ C²_c(ℝ^d)`. -/
theorem integral_newtonPotential_mul_neg_laplacian (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, newtonPotential d f x * -Δ φ x = ∫ x, f x * φ x := by
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  obtain ⟨ρ₀, hρ₀⟩ := (hasCompactSupport_laplacian hφc).isCompact.isBounded.subset_closedBall 0
  set ρ := |ρ₀| + |R|
  set C := M * ∫ z in ball (0 : Euc d) ρ, |fundamentalSolution d z|
  set F : Euc d × Euc d → ℝ := fun p => fundamentalSolution d (p.1 - p.2) * f p.2 * -Δ φ p.1
  have hFm : Measurable F :=
    ((measurable_fundamentalSolution.comp (measurable_fst.sub measurable_snd)).mul
      (hf.measurable.comp measurable_snd)).mul (hΔc.measurable.comp measurable_fst).neg
  have hFint : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun x => ?_
      show Integrable (fun y => fundamentalSolution d (x - y) * f y * -Δ φ x)
      exact (integrable_fundamentalSolution_mul hd hf x).mul_const _
    · have hbd : Integrable fun x => C * ‖Δ φ x‖ :=
        (hΔc.norm.integrable_of_hasCompactSupport (hasCompactSupport_laplacian hφc).norm).const_mul C
      refine Integrable.mono' hbd (hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [F, norm_mul, norm_neg]
      rw [integral_mul_const]
      by_cases hx : x ∈ tsupport (Δ φ)
      · have hxρ := hρ₀ hx
        rw [mem_closedBall, dist_zero_right] at hxρ
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have := integral_norm_fundamentalSolution_mul_le hd hf x (ρ := ρ)
          (by linarith [le_abs_self ρ₀, le_abs_self R])
        simpa only [norm_mul] using this
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]
  calc ∫ x, newtonPotential d f x * -Δ φ x
      = ∫ x, ∫ y, fundamentalSolution d (x - y) * f y * -Δ φ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [newtonPotential]
        rw [integral_mul_const]
    _ = ∫ y, ∫ x, fundamentalSolution d (x - y) * f y * -Δ φ x :=
        integral_integral_swap (f := fun x y => fundamentalSolution d (x - y) * f y * -Δ φ x) hFint
    _ = ∫ y, f y * ∫ x, fundamentalSolution d (x - y) * -Δ φ x := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        congr 1; funext x; ring
    _ = ∫ y, f y * φ y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [integral_fundamentalSolution_mul_neg_laplacian hd hφ hφc y]

/-- The gradient form of the weak equation: `∫ ⟨∇w, ∇φ⟩ = ∫ f φ`. -/
theorem integral_inner_gradient_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪gradient (newtonPotential d f) x, gradient φ x⟫_ℝ = ∫ x, f x * φ x := by
  have h := integral_mul_laplacian_eq_neg_integral_inner isOpen_univ
    ((contDiff_newtonPotential hd hf).contDiffOn) hφ hφc (subset_univ _)
  rw [← integral_newtonPotential_mul_neg_laplacian hd hf hφ hφc]
  simp_rw [mul_neg, integral_neg, h, neg_neg]

/-! ### Conversion to the frozen anchor `IsWeakSolution` -/

/-- The measure `g⁺ dx`. -/
noncomputable def posPartDensity (g : Euc d → ℝ) : Measure (Euc d) :=
  volume.withDensity fun x => ENNReal.ofReal (g x)

/-- The measure `g⁻ dx`. -/
noncomputable def negPartDensity (g : Euc d → ℝ) : Measure (Euc d) :=
  volume.withDensity fun x => ENNReal.ofReal (-g x)

theorem integral_posPartDensity_sub_negPartDensity {g : Euc d → ℝ} (hg : Measurable g)
    {φ : Euc d → ℝ} (h1 : Integrable fun x => max (g x) 0 * φ x)
    (h2 : Integrable fun x => max (-g x) 0 * φ x) :
    (∫ x, φ x ∂posPartDensity g) - ∫ x, φ x ∂negPartDensity g = ∫ x, g x * φ x := by
  unfold posPartDensity negPartDensity
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal (f := fun x => -g x) hg.neg)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rcases le_total 0 (g x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- A `C¹` distributional solution of `-Δu = g` (`g` bounded measurable) on an open set `W` is a weak
solution in the sense of the frozen anchor `IsWeakSolution` with `μ = 0`, `ν₁ = g⁺ dx`, `ν₂ = g⁻ dx`. -/
theorem isWeakSolution_of_integral_eq {W : Set (Euc d)} (hW : IsOpen W) {u g : Euc d → ℝ}
    (hu : ContDiffOn ℝ 1 u W) (hg : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C)
    (h : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ x, u x * -Δ φ x = ∫ x, g x * φ x) :
    IsWeakSolution W 0 (posPartDensity g) (negPartDensity g) u := by
  intro φ hφ hφc hφW
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hgreen := integral_mul_laplacian_eq_neg_integral_inner hW hu hφ2 hφc hφW
  have hset : ∫ x in W, ⟪gradient u x, gradient φ x⟫_ℝ = ∫ x, ⟪gradient u x, gradient φ x⟫_ℝ := by
    rw [← integral_indicator hW.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have : x ∉ tsupport φ := fun h' => hx (hφW h')
      simp only [gradient_eq_zero_of_notMem_tsupport this, inner_zero_right]
  have hφb : ∃ B, ∀ x, ‖φ x‖ ≤ B := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨B, hB⟩ := hφb
  have hint : ∀ k : Euc d → ℝ, Measurable k → (∀ x, |k x| ≤ C) → Integrable fun x => k x * φ x := by
    intro k hk hkC
    refine Integrable.bdd_mul (c := C) (hφ.continuous.integrable_of_hasCompactSupport hφc)
      hk.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact hkC x
  rw [hset, integral_posPartDensity_sub_negPartDensity hg
      (hint _ (hg.max measurable_const) fun x => by
        rw [abs_le]; constructor <;> [linarith [abs_le.1 (hgC x), le_max_right (g x) 0];
          exact max_le (abs_le.1 (hgC x)).2 ((abs_nonneg _).trans (hgC x))])
      (hint _ (hg.neg.max measurable_const) fun x => by
        rw [abs_le]; constructor <;> [linarith [abs_le.1 (hgC x), le_max_right (-g x) 0];
          exact max_le (by linarith [(abs_le.1 (hgC x)).1]) ((abs_nonneg _).trans (hgC x))]),
    ← h φ hφ hφc hφW]
  simp only [integral_zero_measure, add_zero]
  rw [show (fun x => u x * -Δ φ x) = fun x => -(u x * Δ φ x) by funext x; ring, integral_neg,
    hgreen, neg_neg]

/-- **Paper Prop 9.7(a) for bounded densities, in the anchor form**: the Newtonian potential `w = Γ * f` is a
weak solution of `-Δw = f` on `ℝ^d`. -/
theorem isWeakSolution_newtonPotential (hd : 2 ≤ d) {f : Euc d → ℝ} {M R : ℝ}
    (hf : IsBoundedDensity f M R) :
    IsWeakSolution univ 0 (posPartDensity f) (negPartDensity f) (newtonPotential d f) :=
  isWeakSolution_of_integral_eq isOpen_univ (contDiff_newtonPotential hd hf).contDiffOn hf.measurable
    hf.bound fun φ hφ hφc _ =>
      integral_newtonPotential_mul_neg_laplacian hd hf (hφ.of_le (by simp)) hφc

end ParameterizedWalk
