import ThickPoints.StatementCheckField

/-!
# Checks of `StatementDefs.lean`: joint continuity of the smoothing, minima along curves

* `continuous_smoothed`: for EVERY distribution `h`, `(h ∗ ρ_ε)(x)` is continuous in `(ε, x) ∈ (0,∞) × ℝ^d`. So no version of the smoothed field has to be chosen.
* `exists_curve_min`: the infimum in `curveSlope` is a minimum; `curveSlope_le_slope`: a curve is not better than any of its points.
* `exists_height_eq`, `height_le`: the height of a path is a minimum.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.ST

variable {d : ℕ}

/-- `(s, x) ↦ ρ_{e^s}(x - ·)` is continuous into the test functions. (The proof of the library for radial mollifiers.) -/
theorem continuous_scaled_exp (ϱ : SmoothDensity d) : Continuous fun p : ℝ × Space d => ϱ.scaled ⟨Real.exp p.1, Real.exp_pos _⟩ p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1 ϱ.toTest.hasCompactSupport.isCompact.isBounded
  let S : Set (ℝ × Space d) := Iio (s₀ + 1) ×ˢ Metric.ball x₀ 1
  have hS : IsOpen S := isOpen_Iio.prod Metric.isOpen_ball
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  let K : Compacts (Space d) := ⟨Metric.closedBall 0 (‖x₀‖ + 1 + Real.exp (s₀ + 1) * max R 0), isCompact_closedBall _ _⟩
  let Ψ : ℝ × Space d → Space d → ℝ := fun p y => (Real.exp p.1 ^ d)⁻¹ * ϱ.toTest ((Real.exp p.1)⁻¹ • (p.2 - y))
  have hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Ψ) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ℝ × Space d) × Space d => Real.exp q.1.1 := Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)
    refine ((h1.pow d).inv fun q => (pow_pos (Real.exp_pos _) d).ne').mul (ϱ.toTest.contDiff.comp ?_)
    exact (h1.inv fun q => (Real.exp_pos _).ne').smul ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)
  have hs : ∀ p : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ p.1) := fun p => hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ p : S, ∀ y ∉ (K : Set (Space d)), Ψ p.1 y = 0 := by
    rintro ⟨⟨s, x⟩, hsS, hxS⟩ y hy
    refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hmem => hy ?_)
    have h1 : ‖(Real.exp s)⁻¹ • (x - y)‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have he := Real.exp_pos s
    rw [norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_le_iff₀ he] at h1
    have h2 : Real.exp s * R ≤ Real.exp (s₀ + 1) * max R 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left R 0) he.le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_of_lt hsS)) (le_max_right R 0))
    have h3 : ‖x - x₀‖ < 1 := by rw [← dist_eq_norm]; exact hxS
    have h4 : ‖y‖ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x₀ + (x - x₀) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x₀ + (x - x₀)‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    change y ∈ Metric.closedBall (0 : Space d) _
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hD : ∀ i : ℕ, Continuous fun p : S × Space d => iteratedFDeriv ℝ i (Ψ p.1.1) p.2 := fun i =>
    (AlmostSureLFPP.ST.continuous_iteratedFDeriv_snd hΨ i).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := HigherDimLQGMetric.continuous_testFamK K (fun p : S => Ψ p.1) hs hK hD
  have hl : Continuous fun p : S => ϱ.scaled ⟨Real.exp p.1.1, Real.exp_pos _⟩ p.1.2 := by
    have he : (fun p : S => ϱ.scaled ⟨Real.exp p.1.1, Real.exp_pos _⟩ p.1.2) = HigherDimLQGMetric.ofSuppRd K ∘ HigherDimLQGMetric.testFamK K _ hs hK :=
      funext fun p => TestFunction.ext fun y => rfl
    rw [he]
    exact (HigherDimLQGMetric.ofSuppRd K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.mpr hl).continuousAt (hS.mem_nhds ⟨lt_add_one s₀, Metric.mem_ball_self one_pos⟩)

/-- **For every distribution `h`, `(ε, x) ↦ (h ∗ ρ_ε)(x)` is continuous on `(0,∞) × ℝ^d`.** So "which version is continuous in `(x, ε)`" has the answer: the convolution itself, for every `ω`. -/
theorem continuous_smoothed (ϱ : SmoothDensity d) (h : Distribution d) : Continuous fun p : Scale × Space d => smoothed ϱ p.1 h p.2 := by
  have h1 : Continuous fun p : Scale × Space d => (Real.log p.1.1, p.2) :=
    (continuous_iff_continuousAt.2 fun p => (Real.continuousAt_log p.1.2.ne').comp (continuous_subtype_val.comp continuous_fst).continuousAt).prodMk continuous_snd
  have h2 := h.continuous.comp ((continuous_scaled_exp ϱ).comp h1)
  convert h2 using 2 with p
  have : (⟨Real.exp (Real.log p.1.1), Real.exp_pos _⟩ : Scale) = p.1 := Subtype.ext (Real.exp_log p.1.2)
  simp only [Function.comp_apply, this]; rfl

/-- `ω ↦ (h ∗ ρ_ε)(x)` is a random variable. -/
theorem measurable_smoothed (ϱ : SmoothDensity d) (ε : Scale) (x : Space d) : Measurable fun h : Distribution d => smoothed ϱ ε h x :=
  HigherDimLQGMetric.measurable_distOn_apply _

/-- **The infimum over the curve in (1.2) is a minimum**, for every `ε`. -/
theorem exists_curve_min (ϱ : SmoothDensity d) (ε : Scale) (h : Distribution d) (P : Curve d) :
    ∃ t₀ : I, (⨅ t : I, ((smoothed ϱ ε h (P t) / Real.log (1 / ε.1) : ℝ) : EReal)) = ((smoothed ϱ ε h (P t₀) / Real.log (1 / ε.1) : ℝ) : EReal) := by
  have hc : Continuous fun t : I => smoothed ϱ ε h (P t) / Real.log (1 / ε.1) :=
    ((continuous_smoothed ϱ h).comp (continuous_const.prodMk P.continuous)).div_const _
  obtain ⟨t₀, -, h0⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨t₀, le_antisymm (iInf_le _ t₀) (le_iInf fun t => EReal.coe_le_coe_iff.2 (h0 (mem_univ t)))⟩

/-- The endpoints give the upper bounds `ℓ(x)`, `ℓ(y)` in (1.2). -/
theorem curveSlope_le_slope (ϱ : SmoothDensity d) (h : Distribution d) (P : Curve d) (t : I) : curveSlope ϱ h P ≤ slope ϱ h (P t) :=
  liminf_le_liminf (Eventually.of_forall fun _ => iInf_le _ t)

/-- A curve of uniform slope at least `α` lies in `T_α`. (The converse fails in general: the lower limit in `T_α` is taken at each point separately.) -/
theorem mem_thick_of_le_curveSlope (ϱ : SmoothDensity d) (h : Distribution d) (P : Curve d) {α : ℝ} (hα : (α : EReal) ≤ curveSlope ϱ h P) (t : I) : P t ∈ thick ϱ h α :=
  hα.trans (curveSlope_le_slope ϱ h P t)

/-! ### Heights -/

theorem bddBelow_path {f : Space d → ℝ} (hf : Continuous f) (P : Curve d) : BddBelow (range fun t : I => f (P t)) :=
  (isCompact_range (hf.comp P.continuous)).bddBelow

/-- **The height of a path is a minimum.** -/
theorem exists_height_eq {f : Space d → ℝ} (hf : Continuous f) (P : Curve d) : ∃ t : I, height f P = f (P t) := by
  obtain ⟨t₀, -, h0⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hf.comp P.continuous).continuousOn
  exact ⟨t₀, le_antisymm (ciInf_le (bddBelow_path hf P) t₀) (le_ciInf fun t => h0 (mem_univ t))⟩

theorem height_le {f : Space d → ℝ} (hf : Continuous f) (P : Curve d) (t : I) : height f P ≤ f (P t) := ciInf_le (bddBelow_path hf P) t

theorem le_height_iff {f : Space d → ℝ} (hf : Continuous f) (P : Curve d) {a : ℝ} : a ≤ height f P ↔ ∀ t, a ≤ f (P t) :=
  ⟨fun h t => h.trans (height_le hf P t), fun h => le_ciInf h⟩

end ThickPoints.ST
