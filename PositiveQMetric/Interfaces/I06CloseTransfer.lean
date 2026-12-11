import PositiveQMetric.Interfaces.I06QuantitativeOutput
import PositiveQMetric.Interfaces.I06MomentTransfer
import PositiveQMetric.Interfaces.I05BoundedComparison
import PositiveQMetric.Prelim.E21TailMoment

/-!
# I06 close, part 1: the stationary-to-pinned adapter (XR-F01)

Audit finding **XR-F01** (`planning/audits/XR-1.md`): §10 states Theorem 11.1 in
units of the stationary point quantile `b_t` of the stationary convolution field
`X_t = H_{0,∞} * ρ_{2^{-t}}`, while assembly (and §12) use the median `a_ε` of the
sphere-pinned field `h`. This file proves the adapter.

* SV-02.9 with moments (`i06_correction`): on F-0's joint construction,
  `h * ρ_ε − X_t = g * ρ_ε − (H_{0,∞}+g)(σ)`, so on every compact `V` one measurable
  variable `Z_V ≥ 0`, independent of the cutoff, bounds the difference for every
  outcome, and `exp(u Z_V)` is integrable for every `u > 0` (F-0's joint Gaussian
  tail and `exp_moment_of_gaussian_upper_tail`). This refines IF-05's
  `i05_correction_bound` by measurability and moments of `Z_V`.
* Comparability (`i06_normalizer_comparable`): from the reference inverse crossing
  moment and one reference point moment in `b_t` units, with probability splitting,
  `k b_t ≤ a_(2^-t) ≤ K b_t` for every real `t ≥ 0`.
* Transfers: ratio bounds pass through these deterministic constants; inverse
  crossing moments pass at every order, and point moments at half the order, by
  one Cauchy–Schwarz step against `exp(c Z_V)` (no independence of the correction).

The stationary statements consumed here are `I06StationaryOutput` below: the
conclusions of SV-10.8, SV-10.10, SV-10.11 and SV-10.12 for the actual stationary
field of every white noise, in `b_t` units, for one positive normalizer `b`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric HigherDimLQGMetric.DGZ

/-! ## SV-02.9 with a measurable correction variable and all exponential moments -/

/-- F-0's shifted Gaussian tail gives every exponential moment. -/
theorem i06_exp_integrable_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 < v)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P {ω | A + 2 * t < Z ω} ≤ ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * v))))
    {u : ℝ} (hu : 0 < u) :
    Integrable (fun ω => Real.exp (u * Z ω)) P := by
  set m₀ : ℝ := Real.sqrt (2 * v) with hm₀
  have hm₀0 : 0 ≤ m₀ := Real.sqrt_nonneg _
  have hm₀sq : m₀ ^ 2 = 2 * v := Real.sq_sqrt (by positivity)
  refine (exp_moment_of_gaussian_upper_tail hZ0 hZm.aemeasurable
    (M := A + 2 * m₀ + 1) (V := 4 * v) (by positivity) (by positivity) hu ?_).1
  intro t ht
  have hsub : {ω | A + 2 * m₀ + 1 + t ≤ Z ω} ⊆ {ω | A + 2 * (m₀ + t / 2) < Z ω} := by
    intro ω hω
    change A + 2 * m₀ + 1 + t ≤ Z ω at hω
    change A + 2 * (m₀ + t / 2) < Z ω
    linarith
  have hP := (measure_mono hsub).trans (htail (m₀ + t / 2) (by positivity))
  have hreal : P.real {ω | A + 2 * m₀ + 1 + t ≤ Z ω} ≤
      4 * Real.exp (-(m₀ + t / 2) ^ 2 / (2 * v)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  refine hreal.trans ?_
  have hexp : Real.exp (-(m₀ + t / 2) ^ 2 / (2 * v)) ≤
      Real.exp (-1) * Real.exp (-t ^ 2 / (2 * (4 * v))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : (m₀ + t / 2) ^ 2 ≥ m₀ ^ 2 + t ^ 2 / 4 := by nlinarith
    have h2 : -(m₀ + t / 2) ^ 2 / (2 * v) ≤ -(m₀ ^ 2 + t ^ 2 / 4) / (2 * v) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have h3 : -(m₀ ^ 2 + t ^ 2 / 4) / (2 * v) = -1 + -t ^ 2 / (2 * (4 * v)) := by
      rw [hm₀sq]; field_simp; ring
    linarith
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  calc 4 * Real.exp (-(m₀ + t / 2) ^ 2 / (2 * v))
      ≤ 4 * (Real.exp (-1) * Real.exp (-t ^ 2 / (2 * (4 * v)))) := by gcongr
    _ ≤ 4 * (1 / 2 * Real.exp (-t ^ 2 / (2 * (4 * v)))) := by
        gcongr
    _ = 2 * Real.exp (-t ^ 2 / (2 * (4 * v))) := by ring

/-- **SV-02.9 with moments, for every white noise and kernel.** On F-0's joint
construction, for every compact `V` there is one *measurable* variable `Z_V ≥ 0`,
with every exponential moment finite, bounding `|h * ρ_ε − X_t|` on `V` for every
outcome and every real cutoff `t ≥ 0`. Here `X_t = mollify ρ (2^{-t}) H_{0,∞}` is the
stationary convolution field (`stationaryField ρ t (F ω)` is the same function).
The construction is the one of IF-05's `i05_correction_bound`. -/
theorem i06_correction (d : Dimension) (ρ : Mollifier d.1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d.1 → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d.1) :
    ∃ (F : Ω → Distribution d.1) (g : Ω → C(Space d.1, ℝ)),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F ∧
      IsNormalizedLGF (spherePinnedField F g) P ∧
      ∀ V : Set (Space d.1), IsCompact V →
        ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧
          (∀ u : ℝ, 0 < u → Integrable (fun ω => Real.exp (u * Z ω)) P) ∧
          ∀ ω (t : ℝ≥0), ∀ x ∈ V,
            |mollify ρ (dyadicScale t) (spherePinnedField F g ω) x -
              mollify ρ (dyadicScale t) (F ω) x| ≤ Z ω := by
  have := hW.isProbabilityMeasure
  obtain ⟨F, g, hF, -, hg, -, hp, hn, -⟩ := exists_smooth_source_field d hW K
  refine ⟨F, g, hF, hn, fun V hV => ?_⟩
  obtain ⟨Rρ, hRρ⟩ := (isBounded_iff_subset_closedBall (0 : Space d.1)).1
    ρ.1.hasCompactSupport.isCompact.isBounded
  obtain ⟨RV, hRV⟩ := (isBounded_iff_subset_closedBall (0 : Space d.1)).1 hV.isBounded
  let V' : Set (Space d.1) := closedBall 0 (RV + Rρ)
  have hV' : IsCompact V' := isCompact_closedBall _ _
  obtain ⟨A, v, hA, hv, htail⟩ :=
    hp.joint_coarse_sphere_tail hW (by have := d.2; omega) hg hV'
  let Z : Ω → ℝ := fun ω => compactCoarseSup (fun x ω => g ω x) hg.continuous V' hV' ω +
    |sphereAvg (fineCoarseSum F g ω) 1 0|
  have hZm : Measurable Z :=
    (measurable_compactCoarseSup _ hg.continuous hg.measurable V' hV').add
      ((measurable_sphereAvg_left 1 0).comp hp.measurable).abs
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω =>
    add_nonneg (by unfold compactCoarseSup; exact norm_nonneg _) (abs_nonneg _)
  refine ⟨Z, hZm, hZ0, fun u hu => i06_exp_integrable_of_tail hZm hZ0 hA hv htail hu, ?_⟩
  intro ω t x hx
  have hsup : ∀ u ∈ closedBall x Rρ,
      |g ω u| ≤ compactCoarseSup (fun x ω => g ω x) hg.continuous V' hV' ω := by
    intro u hu
    have huV : u ∈ V' := by
      rw [mem_closedBall]
      exact (dist_triangle u x 0).trans
        (by linarith [mem_closedBall.mp hu, mem_closedBall.mp (hRV hx)])
    have : CompactSpace V' := isCompact_iff_compactSpace.mp hV'
    unfold compactCoarseSup
    have hle := ContinuousMap.norm_coe_le_norm
      (⟨fun y : V' => g ω y.1, (hg.continuous ω).comp continuous_subtype_val⟩ : C(V', ℝ))
      ⟨u, huV⟩
    simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using hle
  have hdiff := i05_mollify_pinned_sub ρ (dyadicScale t) (F ω) (g ω)
    (-sphereAvg (fineCoarseSum F g ω) 1 0) x
  change |mollify ρ (dyadicScale t) (addConst (F ω + ofCont (g ω))
    (-sphereAvg (fineCoarseSum F g ω) 1 0)) x - mollify ρ (dyadicScale t) (F ω) x| ≤ Z ω
  rw [hdiff]
  calc
    _ ≤ |∫ u, mollifierTest ρ (dyadicScale t) x u * g ω u| +
        |-sphereAvg (fineCoarseSum F g ω) 1 0| := abs_add_le _ _
    _ ≤ Z ω := by
      rw [abs_neg]
      exact add_le_add (i05_abs_integral_mollifierTest_mul_le ρ
        (dyadicScale_le_one t) hRρ (g ω) x hsup) le_rfl

/-! ## Probability helpers -/

/-- Markov: a finite moment bound makes a large value unlikely. -/
theorem i06_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ≥0∞}
    (hY : AEMeasurable Y P) {M : ℝ≥0∞} (hM : M < ∞) (hbound : ∫⁻ ω, Y ω ∂P ≤ M) :
    P {ω | ENNReal.ofReal (8 * (M.toReal + 1)) ≤ Y ω} ≤ ENNReal.ofReal (1 / 8) := by
  have hT : 0 < 8 * (M.toReal + 1) := by positivity
  refine (meas_ge_le_lintegral_div hY (ENNReal.ofReal_pos.mpr hT).ne'
    ENNReal.ofReal_ne_top).trans ?_
  calc (∫⁻ ω, Y ω ∂P) / ENNReal.ofReal (8 * (M.toReal + 1))
      ≤ M / ENNReal.ofReal (8 * (M.toReal + 1)) := ENNReal.div_le_div_right hbound _
    _ = ENNReal.ofReal (M.toReal / (8 * (M.toReal + 1))) := by
        rw [ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_toReal hM.ne]
    _ ≤ ENNReal.ofReal (1 / 8) := ENNReal.ofReal_le_ofReal (by
        rw [div_le_iff₀ hT]
        nlinarith [ENNReal.toReal_nonneg (a := M)])

/-- An integrable exponential has a level above which the variable is unlikely. -/
theorem i06_exists_tail_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZexp : Integrable (fun ω => Real.exp (Z ω)) P) :
    ∃ L : ℝ, P {ω | L < Z ω} ≤ ENNReal.ofReal (1 / 8) := by
  set E := ∫ ω, Real.exp (Z ω) ∂P with hEdef
  have hE : 0 ≤ E := integral_nonneg fun ω => (Real.exp_pos _).le
  have hc : 0 < 8 * (E + 1) := by positivity
  refine ⟨Real.log (8 * (E + 1)), ?_⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (Real.exp_pos (Z ω)).le) hZexp (8 * (E + 1))
  have hsub : {ω | Real.log (8 * (E + 1)) < Z ω} ⊆
      {ω | 8 * (E + 1) ≤ Real.exp (Z ω)} := by
    intro ω hω
    have h1 := Real.exp_lt_exp.mpr (show Real.log (8 * (E + 1)) < Z ω from hω)
    rw [Real.exp_log hc] at h1
    exact h1.le
  have hreal : P.real {ω | 8 * (E + 1) ≤ Real.exp (Z ω)} ≤ 1 / 8 := by
    have h0 := measureReal_nonneg (μ := P) (s := {ω | 8 * (E + 1) ≤ Real.exp (Z ω)})
    nlinarith
  calc P {ω | Real.log (8 * (E + 1)) < Z ω}
      ≤ P {ω | 8 * (E + 1) ≤ Real.exp (Z ω)} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | 8 * (E + 1) ≤ Real.exp (Z ω)}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- If the complement of a measurable event has probability at most `1/4`, the
event has probability at least one half. -/
theorem i06_half_le_of_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s)
    (h : P sᶜ ≤ ENNReal.ofReal (1 / 4)) : (2 : ℝ≥0∞)⁻¹ ≤ P s := by
  have hsum := prob_add_prob_compl (μ := P) hs
  have hr : (P s).toReal + (P sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum,
      ENNReal.toReal_one]
  have hc : (P sᶜ).toReal ≤ 1 / 4 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div]
  rw [h2, ← ENNReal.ofReal_toReal (measure_ne_top P s)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Two events of probability at most `1/8` each. -/
theorem i06_union_le_quarter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t : Set Ω} (hs : P s ≤ ENNReal.ofReal (1 / 8)) (ht : P t ≤ ENNReal.ofReal (1 / 8)) :
    P (s ∪ t) ≤ ENNReal.ofReal (1 / 4) := by
  calc P (s ∪ t) ≤ P s + P t := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add hs ht
    _ = ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-! ## Deterministic comparisons -/

/-- The frontier of an open cube lies on its `ℓ^∞` sphere (any center). -/
theorem i06_frontier_box_subset_lsph {d : ℕ} (c : Space d) (R : ℝ) :
    frontier (box R c) ⊆ lsph c R := by
  intro z hz
  change z ∈ frontier (HigherDimLFPP.DGZ.obox c R) at hz
  rw [(HigherDimLFPP.DGZ.isOpen_obox c R).frontier_eq] at hz
  exact ⟨(closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox c R)
    (HigherDimLFPP.DGZ.isClosed_cbox c R)) hz.1, hz.2⟩

/-- The assembly crossing of an annulus dominates the `ℓ^∞` across distance of the
same field: every pair of boundary points lies on the two spheres. -/
theorem i06_across_le_crossing (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (h : Distribution p.d) :
    ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ ε h) A.center A.outer.1 A.inner.1) ≤
      crossing p ε A h := by
  unfold crossing
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  change _ ≤ weightedDistanceIn p.ξ.1 (mollify p.ρ ε h) univ x y
  rw [weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ ε h) (pcwJoined_univ x y)]
  exact ENNReal.ofReal_le_ofReal (acrossDist_le_lfppMetric
    (i06_frontier_box_subset_lsph _ _ hx) (i06_frontier_box_subset_lsph _ _ hy))

theorem i06_e₁_not_mem_obox (d : ℕ) (hd : 0 < d) :
    HigherDimLFPP.e₁ d ∉ HigherDimLFPP.DGZ.obox (0 : Space d) (1 / 2) := by
  intro h
  have h0 := h ⟨0, hd⟩
  simp only [HigherDimLFPP.e₁, PiLp.zero_apply, sub_zero] at h0
  norm_num at h0

/-! ## Comparability of the pinned median with the stationary normalizer -/

/-- **XR-F01, normalizer comparison.** For one realization carrying the pinned
field `h` and the fine field `F` with a uniform correction `Z` on `cbox 0 2`, a
positive `b` with a uniform reference inverse crossing moment (SV-10.11) and a
uniform reference point moment (SV-10.12) in `b_t` units is comparable with the
pinned median: `k b_t ≤ a_(2^-t) ≤ K b_t` for every real `t ≥ 0`. -/
theorem i06_normalizer_comparable (p : Parameters)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h F : Ω → Distribution p.d) (hh : IsNormalizedLGF h P) (hFm : Measurable F)
    (Z : Ω → ℝ) (hZexp : Integrable (fun ω => Real.exp (Z ω)) P)
    (hcorr : ∀ ω (t : ℝ≥0), ∀ x ∈ HigherDimLFPP.DGZ.cbox (0 : Space p.d) 2,
      |mollify p.ρ (dyadicScale t) (h ω) x - mollify p.ρ (dyadicScale t) (F ω) x| ≤ Z ω)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t)
    {Minv : ℝ≥0∞} (hMinv : Minv < ∞)
    (hinv : ∀ t, ∫⁻ ω, ENNReal.ofReal (b t) / ENNReal.ofReal (acrossDist p.ξ.1
      (mollify p.ρ (dyadicScale t) (F ω)) 0 (1 / 2) (1 / 4)) ∂P ≤ Minv)
    {r : ℝ} (hr : 0 < r) {Mpt : ℝ≥0∞} (hMpt : Mpt < ∞)
    (hpt : ∀ t, ∫⁻ ω, (ENNReal.ofReal (b t)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t)
      (F ω) (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d)) ^ r ∂P ≤ Mpt) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ t : ℝ≥0,
      k * b t ≤ a p (dyadicScale t) ∧ a p (dyadicScale t) ≤ K * b t := by
  have hd0 : 0 < p.d := by have := p.dimension; omega
  obtain ⟨L, hL⟩ := i06_exists_tail_small hZexp
  set A : ℝ := Real.exp (p.ξ.1 * L) with hAdef
  have hA : 0 < A := Real.exp_pos _
  set T₂ : ℝ := 8 * (Minv.toReal + 1) with hT₂
  have hT₂pos : 0 < T₂ := by positivity
  set T₁ : ℝ := (8 * (Mpt.toReal + 1)) ^ (1 / r) with hT₁
  have hT₁pos : 0 < T₁ := by positivity
  have hT₁r : T₁ ^ r = 8 * (Mpt.toReal + 1) := by
    rw [hT₁, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨1 / (A * T₂), A * T₁, by positivity, by positivity, fun t => ?_⟩
  set ε := dyadicScale t with hε
  let D : Ω → ℝ := fun ω => internalPointDistance p.ξ.1 p.ρ ε (h ω)
  let DX : Ω → ℝ := fun ω => internalPointDistance p.ξ.1 p.ρ ε (F ω)
  let S : Ω → ℝ := fun ω => acrossDist p.ξ.1 (mollify p.ρ ε (F ω)) 0 (1 / 2) (1 / 4)
  have hDm : Measurable D := (measurable_internalPointDistance _ _ _).comp hh.1.measurable
  have hDXm : Measurable DX := (measurable_internalPointDistance _ _ _).comp hFm
  have hSm : Measurable S :=
    (measurable_acrossDist (fun g : Distribution p.d => continuous_mollify p.ρ ε g)
      (fun x => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest p.ρ ε x))
      _ _ _ _).comp hFm
  have hSpos : ∀ ω, 0 < S ω := fun ω =>
    acrossDist_pos hd0 (continuous_mollify _ _ _) (by norm_num) (by norm_num)
  have hDXnn : ∀ ω, 0 ≤ DX ω := fun ω =>
    (internalPointDistance_pos p.dimension _ _ _ _).le
  have hlaw : P.map h = wholeSpaceLaw ⟨p.d, p.dimension⟩ :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have heq : a p ε = LQGMetric.lowerQuantile (P.map D) (2 : ℝ≥0∞)⁻¹ := by
    rw [a, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map _ _
      (measurable_internalPointDistance _ _ _).aemeasurable, ← hlaw,
      Measure.map_map (measurable_internalPointDistance _ _ _) hh.1.measurable]
    rfl
  have hgood : ∀ ω, Z ω ≤ L → ∀ x ∈ HigherDimLFPP.DGZ.cbox (0 : Space p.d) 2,
      |mollify p.ρ ε (h ω) x - mollify p.ρ ε (F ω) x| ≤ L :=
    fun ω hω x hx => (hcorr ω t x hx).trans hω
  have hup : ∀ ω, Z ω ≤ L → D ω ≤ A * DX ω := by
    intro ω hω
    simp only [D, DX, internalPointDistance, HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    have hc := HigherDimLFPP.lfppDistOn_le_exp_mul
      (ζ := p.ξ.1) (V := HigherDimLFPP.cube p.d) (x := 0) (y := HigherDimLFPP.e₁ p.d)
      (continuous_mollify p.ρ ε (h ω)) (continuous_mollify p.ρ ε (F ω))
      (fun x hx => hgood ω hω x (fun i => by
        simpa only [PiLp.zero_apply, sub_zero] using (hx i).le))
    simpa only [abs_of_pos p.ξ.2] using hc
  have hlo : ∀ ω, Z ω ≤ L → S ω ≤ A * D ω := by
    intro ω hω
    have h1 : S ω ≤ A * acrossDist p.ξ.1 (mollify p.ρ ε (h ω)) 0 (1 / 2) (1 / 4) := by
      have hc := acrossDist_le_exp_mul (ξ := p.ξ.1) (c := (0 : Space p.d))
        (continuous_mollify p.ρ ε (F ω)) (continuous_mollify p.ρ ε (h ω))
        (by norm_num : (1 / 4 : ℝ) < 1 / 2) (M := L) (fun x hx => by
          rw [abs_sub_comm]
          exact hgood ω hω x (fun i => (hx.1 i).trans (by norm_num)))
      simpa only [abs_of_pos p.ξ.2] using hc
    have h2 : acrossDist p.ξ.1 (mollify p.ρ ε (h ω)) 0 (1 / 2) (1 / 4) ≤ D ω := by
      simp only [D, internalPointDistance, HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      exact acrossDist_le_lfppDistOn (continuous_mollify _ _ _) (by norm_num)
        (fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; norm_num)
        (i06_e₁_not_mem_obox p.d hd0) (HigherDimLFPP.pcwJoined_cube p.d)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hA.le)
  -- the upper comparison
  let Y : Ω → ℝ≥0∞ := fun ω => (ENNReal.ofReal (b t)⁻¹ * ENNReal.ofReal (DX ω)) ^ r
  have hYeq : ∀ ω, Y ω = (ENNReal.ofReal (b t)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε
      (F ω) (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d)) ^ r := by
    intro ω
    simp only [Y, DX]
    rw [lfppDistanceIn_cube_eq]
  have hYm : Measurable Y := (measurable_const.mul hDXm.ennreal_ofReal).pow_const r
  have hYbound : ∫⁻ ω, Y ω ∂P ≤ Mpt := by
    rw [show (fun ω => Y ω) = fun ω => (ENNReal.ofReal (b t)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε
      (F ω) (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d)) ^ r from funext hYeq]
    exact hpt t
  have hbig := i06_markov hYm.aemeasurable hMpt hYbound
  have hsub1 : {ω | T₁ * b t ≤ DX ω} ⊆
      {ω | ENNReal.ofReal (8 * (Mpt.toReal + 1)) ≤ Y ω} := by
    intro ω hω
    change T₁ * b t ≤ DX ω at hω
    change ENNReal.ofReal (8 * (Mpt.toReal + 1)) ≤ Y ω
    have hYω : Y ω = ENNReal.ofReal ((DX ω / b t) ^ r) := by
      simp only [Y]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hb t).le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr (hb t).le) (hDXnn ω)) hr.le,
        div_eq_inv_mul]
    rw [hYω, ← hT₁r]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow hT₁pos.le _ hr.le
    rw [le_div_iff₀ (hb t)]
    exact hω
  have hupper : a p ε ≤ A * T₁ * b t := by
    rw [heq]
    apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (by norm_num) (by norm_num)).1
    rw [Measure.map_apply hDm measurableSet_Iic]
    apply i06_half_le_of_compl (hDm measurableSet_Iic)
    have hcompl : (D ⁻¹' Iic (A * T₁ * b t))ᶜ ⊆ {ω | L < Z ω} ∪ {ω | T₁ * b t ≤ DX ω} := by
      intro ω hω
      simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le] at hω
      by_contra hc
      simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hc
      have h1 := hup ω hc.1
      have h2 := mul_lt_mul_of_pos_left hc.2 hA
      nlinarith
    exact (measure_mono hcompl).trans (i06_union_le_quarter hL ((measure_mono hsub1).trans hbig))
  -- the lower comparison
  have hlower : 1 / (A * T₂) * b t ≤ a p ε := by
    rw [heq]
    by_contra hcon
    push Not at hcon
    set qa := LQGMetric.lowerQuantile (P.map D) (2 : ℝ≥0∞)⁻¹ with hqa
    have hmem : (2 : ℝ≥0∞)⁻¹ ≤ (P.map D) (Iic qa) :=
      (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (by norm_num) (by norm_num)).2 le_rfl
    rw [Measure.map_apply hDm measurableSet_Iic] at hmem
    have hsub : D ⁻¹' Iic qa ⊆ {ω | L < Z ω} ∪
        {ω | ENNReal.ofReal T₂ ≤ ENNReal.ofReal (b t) / ENNReal.ofReal (S ω)} := by
      intro ω hω
      simp only [mem_preimage, mem_Iic] at hω
      by_cases hz : L < Z ω
      · exact Or.inl hz
      · right
        have h1 := hlo ω (not_lt.mp hz)
        have h2 : D ω < 1 / (A * T₂) * b t := lt_of_le_of_lt hω hcon
        have h3 : D ω * (A * T₂) < b t := by
          rw [one_div, inv_mul_eq_div] at h2
          exact (lt_div_iff₀ (by positivity)).mp h2
        have hS : S ω * T₂ ≤ b t := by nlinarith
        change ENNReal.ofReal T₂ ≤ ENNReal.ofReal (b t) / ENNReal.ofReal (S ω)
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (hSpos ω)).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hT₂pos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hinvm : Measurable fun ω => ENNReal.ofReal (b t) / ENNReal.ofReal (S ω) :=
      measurable_const.div hSm.ennreal_ofReal
    have hsmall := i06_markov hinvm.aemeasurable hMinv (hinv t)
    have hq : P (D ⁻¹' Iic qa) ≤ ENNReal.ofReal (1 / 4) :=
      (measure_mono hsub).trans (i06_union_le_quarter hL hsmall)
    have hcontra := hmem.trans hq
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]
    rw [h2] at hcontra
    have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hcontra
    norm_num at this
  exact ⟨hlower, by simpa only [mul_assoc] using hupper⟩

/-! ## Transfers of the four §10 outputs -/

/-- Integer ratio bounds (SV-10.8) pass through the normalizer comparison. -/
theorem i06_integer_ratios_transfer (p : Parameters) (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t)
    {k K : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hcmp : ∀ t : ℝ≥0, k * b t ≤ a p (dyadicScale t) ∧ a p (dyadicScale t) ≤ K * b t)
    (hratio : ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s t : ℕ, s ≤ t →
      c * (2 : ℝ) ^ ((χ p - η) * ((t : ℝ) - s)) ≤ b s / b t ∧
      b s / b t ≤ C * (2 : ℝ) ^ ((χ p + η) * ((t : ℝ) - s))) :
    I06IntegerNormalizerRatiosInput p := by
  intro η hη
  obtain ⟨c, C, hc, hC, hr⟩ := hratio η hη
  refine ⟨c * (k / K), C * (K / k), by positivity, by positivity, fun s t hst => ?_⟩
  have ha : ∀ u : ℝ≥0, 0 < a p (dyadicScale u) := fun u =>
    lt_of_lt_of_le (mul_pos hk (hb u)) (hcmp u).1
  obtain ⟨h1, h2⟩ := hr s t hst
  constructor
  · calc c * (k / K) * (2 : ℝ) ^ ((χ p - η) * ((t : ℝ) - s))
        = (k / K) * (c * (2 : ℝ) ^ ((χ p - η) * ((t : ℝ) - s))) := by ring
      _ ≤ (k / K) * (b s / b t) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (k * b s) / (K * b t) := by field_simp
      _ ≤ a p (dyadicScale s) / a p (dyadicScale t) :=
          div_le_div₀ (ha s).le (hcmp s).1 (ha t) (hcmp t).2
  · calc a p (dyadicScale s) / a p (dyadicScale t) ≤ (K * b s) / (k * b t) :=
          div_le_div₀ (by have := hb s; positivity) (hcmp s).2 (by have := hb t; positivity)
            (hcmp t).1
      _ = (K / k) * (b s / b t) := by field_simp
      _ ≤ (K / k) * (C * (2 : ℝ) ^ ((χ p + η) * ((t : ℝ) - s))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * (K / k) * (2 : ℝ) ^ ((χ p + η) * ((t : ℝ) - s)) := by ring

/-- The fractional bridge (SV-10.10) passes through the normalizer comparison. -/
theorem i06_fractional_transfer (p : Parameters) (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t)
    {k K : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hcmp : ∀ t : ℝ≥0, k * b t ≤ a p (dyadicScale t) ∧ a p (dyadicScale t) ≤ K * b t)
    (hfrac : ∃ kf Kf : ℝ, 0 < kf ∧ 0 < Kf ∧ ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
      kf * b n ≤ b (n + θ) ∧ b (n + θ) ≤ Kf * b n) :
    I06FractionalNormalizerBridgeInput p := by
  obtain ⟨kf, Kf, hkf, hKf, hf⟩ := hfrac
  refine ⟨k * kf / K, K * Kf / k, by positivity, by positivity, fun n θ hθ => ?_⟩
  obtain ⟨h1, h2⟩ := hf n θ hθ
  have hbn := hb n
  constructor
  · calc k * kf / K * a p (dyadicScale n) ≤ k * kf / K * (K * b n) :=
          mul_le_mul_of_nonneg_left (hcmp n).2 (by positivity)
      _ = k * (kf * b n) := by field_simp
      _ ≤ k * b (n + θ) := mul_le_mul_of_nonneg_left h1 hk.le
      _ ≤ a p (dyadicScale (n + θ)) := (hcmp _).1
  · calc a p (dyadicScale (n + θ)) ≤ K * b (n + θ) := (hcmp _).2
      _ ≤ K * (Kf * b n) := mul_le_mul_of_nonneg_left h2 hK.le
      _ = K * Kf / k * (k * b n) := by field_simp
      _ ≤ K * Kf / k * a p (dyadicScale n) :=
          mul_le_mul_of_nonneg_left (hcmp n).1 (by positivity)

/-- A finite extended constant times an integrable exponential correction. -/
theorem i06_exp_factor_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZexp : ∀ u : ℝ, 0 < u → Integrable (fun ω => Real.exp (u * Z ω)) P)
    {c s : ℝ} (hs : 0 < s) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (s * (c + Z ω))) ∂P) < ∞ := by
  have hint : Integrable (fun ω => Real.exp (s * (c + Z ω))) P := by
    have := (hZexp s hs).const_mul (Real.exp (s * c))
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [← Real.exp_add]
    ring_nf
  exact hint.lintegral_lt_top

/-- **XR-F01, inverse crossing moments.** The pinned inverse crossing moment of
every fixed annulus at every order follows from the stationary one at twice the
order (SV-10.11) and `a ≤ K b`, by Cauchy–Schwarz against the correction. -/
theorem i06_inverse_transfer (p : Parameters)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h F : Ω → Distribution p.d) (hh : IsNormalizedLGF h P) (hFm : Measurable F)
    (hcorr : ∀ V : Set (Space p.d), IsCompact V →
      ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧
        (∀ u : ℝ, 0 < u → Integrable (fun ω => Real.exp (u * Z ω)) P) ∧
        ∀ ω (t : ℝ≥0), ∀ x ∈ V,
          |mollify p.ρ (dyadicScale t) (h ω) x - mollify p.ρ (dyadicScale t) (F ω) x| ≤ Z ω)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {K : ℝ} (hK : 0 < K)
    (hcmp : ∀ t : ℝ≥0, a p (dyadicScale t) ≤ K * b t)
    (hinv : ∀ (A : Annulus p.d) (q : ℝ), 0 < q → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, (ENNReal.ofReal (b t) / ENNReal.ofReal (acrossDist p.ξ.1
        (mollify p.ρ (dyadicScale t) (F ω)) A.center A.outer.1 A.inner.1)) ^ q ∂P) ≤ M) :
    I06InverseCrossingMomentsInput p := by
  intro A q hq
  have hd0 : 0 < p.d := by have := p.dimension; omega
  obtain ⟨Z, hZm, hZ0, hZexp, hZ⟩ := hcorr (HigherDimLFPP.DGZ.cbox A.center A.outer.1)
    (isCompact_cbox _ _)
  obtain ⟨M, hM, hMb⟩ := hinv A (2 * q) (by positivity)
  set H : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * q) *
    (Real.log K + p.ξ.1 * Z ω))) ∂P with hHdef
  have hH : H < ∞ := by
    have := i06_exp_factor_finite (P := P) (Z := fun ω => p.ξ.1 * Z ω)
      (fun u hu => by simpa only [mul_assoc] using hZexp (u * p.ξ.1) (mul_pos hu p.ξ.2))
      (c := Real.log K) (s := 2 * q) (by positivity)
    simpa only [hHdef] using this
  refine ⟨M ^ (1 / (2 : ℝ)) * H ^ (1 / (2 : ℝ)),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hH.ne), fun t => ?_⟩
  set ε := dyadicScale t
  let S : Ω → ℝ := fun ω => acrossDist p.ξ.1 (mollify p.ρ ε (F ω)) A.center A.outer.1 A.inner.1
  have hSm : Measurable S :=
    (measurable_acrossDist (fun g : Distribution p.d => continuous_mollify p.ρ ε g)
      (fun x => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest p.ρ ε x))
      _ _ _ _).comp hFm
  have hr0 : (0 : ℝ) ≤ A.inner.1 := A.inner.2.le
  have hSpos : ∀ ω, 0 < S ω := fun ω =>
    acrossDist_pos hd0 (continuous_mollify _ _ _) hr0 A.lt
  let Fx : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (b t) / ENNReal.ofReal (S ω)
  have hFxm : Measurable Fx := measurable_const.div hSm.ennreal_ofReal
  have hBm : Measurable fun ω => Real.log K + p.ξ.1 * Z ω :=
    measurable_const.add (measurable_const.mul hZm)
  have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (a p ε) / crossing p ε A (h ω) ≤
      ENNReal.ofReal (Real.exp (Real.log K + p.ξ.1 * Z ω)) * Fx ω := by
    refine ae_of_all _ fun ω => ?_
    set x := acrossDist p.ξ.1 (mollify p.ρ ε (h ω)) A.center A.outer.1 A.inner.1
    have hx : S ω ≤ Real.exp (p.ξ.1 * Z ω) * x := by
      have hc := acrossDist_le_exp_mul (ξ := p.ξ.1) (c := A.center)
        (continuous_mollify p.ρ ε (F ω)) (continuous_mollify p.ρ ε (h ω)) A.lt (M := Z ω)
        (fun z hz => by rw [abs_sub_comm]; exact hZ ω t z hz.1)
      simpa only [abs_of_pos p.ξ.2] using hc
    have hxpos : 0 < x := acrossDist_pos hd0 (continuous_mollify _ _ _) hr0 A.lt
    have hE : 0 < Real.exp (p.ξ.1 * Z ω) := Real.exp_pos _
    have hlow : S ω / Real.exp (p.ξ.1 * Z ω) ≤ x := by
      rw [div_le_iff₀ hE]; linarith [mul_comm (Real.exp (p.ξ.1 * Z ω)) x]
    calc ENNReal.ofReal (a p ε) / crossing p ε A (h ω)
        ≤ ENNReal.ofReal (a p ε) / ENNReal.ofReal x :=
          ENNReal.div_le_div_left (i06_across_le_crossing p ε A (h ω)) _
      _ = ENNReal.ofReal (a p ε / x) := (ENNReal.ofReal_div_of_pos hxpos).symm
      _ ≤ ENNReal.ofReal (K * b t / (S ω / Real.exp (p.ξ.1 * Z ω))) := by
          apply ENNReal.ofReal_le_ofReal
          exact div_le_div₀ (by have := hb t; positivity) (hcmp t)
            (div_pos (hSpos ω) hE) hlow
      _ = ENNReal.ofReal (Real.exp (Real.log K + p.ξ.1 * Z ω) * (b t / S ω)) := by
          congr 1
          rw [Real.exp_add, Real.exp_log hK]
          field_simp
      _ = ENNReal.ofReal (Real.exp (Real.log K + p.ξ.1 * Z ω)) * Fx ω := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_div_of_pos (hSpos ω)]
  have hlaw : P.map h = HigherDimLQGMetric.normLGFLaw p.d :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  rw [← hlaw]
  refine (lintegral_map_le _ hh.1.measurable.aemeasurable).trans ?_
  refine (i06_moment_transfer_exp_factor P Fx _ _ hq.le hFxm.aemeasurable
    hBm.aemeasurable hdom).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hMb t) (by norm_num)) le_rfl

/-- Every compact subset of a connected open set lies in a bounded connected open
subset (a component of the set cut by a large ball). -/
theorem i06_exists_bounded_connected_open {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (hUc : IsConnected U) {K : Set (Space d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ U' : Set (Space d), IsOpen U' ∧ IsConnected U' ∧ Bornology.IsBounded U' ∧
      K ⊆ U' ∧ U' ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  let S : ℕ → Set (Space d) := fun n => connectedComponentIn (U ∩ ball x₀ (n + 1)) x₀
  have hmem : ∀ n : ℕ, x₀ ∈ U ∩ ball x₀ (n + 1) := fun n =>
    ⟨hx₀, mem_ball_self (by positivity)⟩
  have hSo : ∀ n, IsOpen (S n) := fun n => (hU.inter isOpen_ball).connectedComponentIn
  have hSsub : ∀ n, S n ⊆ U ∩ ball x₀ (n + 1) := fun n => connectedComponentIn_subset _ _
  have hSmono : Monotone S := by
    intro m n hmn
    apply connectedComponentIn_mono
    apply inter_subset_inter_right
    apply ball_subset_ball
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hcover : U ⊆ ⋃ n, S n := by
    intro y hy
    have hpc : IsPathConnected U := (hU.isConnected_iff_isPathConnected).mp hUc
    obtain ⟨γ, hγ⟩ := hpc.joinedIn x₀ hx₀ y hy
    obtain ⟨R, hR⟩ := (isCompact_range γ.continuous).isBounded.subset_ball x₀
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have hrange : range γ ⊆ U ∩ ball x₀ (n + 1) := by
      rintro _ ⟨s, rfl⟩
      exact ⟨hγ s, ball_subset_ball (by linarith) (hR ⟨s, rfl⟩)⟩
    have hsub := (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ hrange
    exact mem_iUnion.mpr ⟨n, hsub ⟨1, γ.target⟩⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover S hSo (hKU.trans hcover) hSmono.directed_le
  exact ⟨S n, hSo n, isConnected_connectedComponentIn_iff.mpr (hmem n),
    isBounded_ball.subset ((hSsub n).trans inter_subset_right), hn,
    (hSsub n).trans inter_subset_left⟩

/-- The pointwise domination used for endpoint moments: on a bounded connected open
subdomain `U' ⊆ U`, the pinned normalized distance is at most an exponential
correction times the stationary normalized distance in `U'`. -/
theorem i06_point_dom (p : Parameters) {ε : Scale} {g G : Distribution p.d}
    {U U' : Set (Space p.d)} (hU'U : U' ⊆ U) (x y : Space p.d) {a' b' k z : ℝ}
    (hb' : 0 < b') (hk : 0 < k) (hab : k * b' ≤ a')
    (hz : ∀ w ∈ U', |mollify p.ρ ε g w - mollify p.ρ ε G w| ≤ z) :
    ENNReal.ofReal a'⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε g U x y ≤
      ENNReal.ofReal (Real.exp (Real.log (1 / k) + p.ξ.1 * z)) *
        (ENNReal.ofReal b'⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε G U' x y) := by
  have hkb : 0 < k * b' := mul_pos hk hb'
  have hinv : ENNReal.ofReal a'⁻¹ ≤ ENNReal.ofReal (1 / k) * ENNReal.ofReal b'⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc a'⁻¹ ≤ (k * b')⁻¹ := inv_anti₀ hkb hab
      _ = 1 / k * b'⁻¹ := by rw [mul_inv, one_div]
  have hmono : lfppDistanceIn p.ξ.1 p.ρ ε g U x y ≤ lfppDistanceIn p.ξ.1 p.ρ ε g U' x y :=
    weightedDistanceIn_anti p.ξ.1 _ hU'U x y
  have hcomp : lfppDistanceIn p.ξ.1 p.ρ ε g U' x y ≤
      ENNReal.ofReal (Real.exp (p.ξ.1 * z)) * lfppDistanceIn p.ξ.1 p.ρ ε G U' x y := by
    have hc := HigherDimLQGMetric.fieldDistIn_le_exp_mul (ξ := p.ξ.1) (V := U') (x := x)
      (y := y) hz
    rw [abs_of_pos p.ξ.2] at hc
    exact hc
  have he : ENNReal.ofReal (Real.exp (Real.log (1 / k) + p.ξ.1 * z)) =
      ENNReal.ofReal (1 / k) * ENNReal.ofReal (Real.exp (p.ξ.1 * z)) := by
    rw [Real.exp_add, Real.exp_log (by positivity), ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal a'⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε g U x y
      ≤ (ENNReal.ofReal (1 / k) * ENNReal.ofReal b'⁻¹) *
          (ENNReal.ofReal (Real.exp (p.ξ.1 * z)) * lfppDistanceIn p.ξ.1 p.ρ ε G U' x y) :=
        mul_le_mul' hinv (hmono.trans hcomp)
    _ = _ := by rw [he]; ring

/-- **XR-F01, endpoint moments.** From the stationary SV-10.12 output with order `q`
and power `β` (bounded `2q` moments, order-`q` Hölder bound) and `k b ≤ a`, the
pinned output holds with order `q/2` and power `β/2`. -/
theorem i06_endpoint_transfer (p : Parameters)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h F : Ω → Distribution p.d) (hh : IsNormalizedLGF h P) (hFm : Measurable F)
    (hcorr : ∀ V : Set (Space p.d), IsCompact V →
      ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧
        (∀ u : ℝ, 0 < u → Integrable (fun ω => Real.exp (u * Z ω)) P) ∧
        ∀ ω (t : ℝ≥0), ∀ x ∈ V,
          |mollify p.ρ (dyadicScale t) (h ω) x - mollify p.ρ (dyadicScale t) (F ω) x| ≤ Z ω)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {k : ℝ} (hk : 0 < k)
    (hcmp : ∀ t : ℝ≥0, k * b t ≤ a p (dyadicScale t))
    (hend : ∃ q β : ℝ, 0 < q ∧ 0 < β ∧
      (∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
        ∀ (x y : Space p.d), x ∈ U → y ∈ U →
          ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t : ℝ≥0,
            (∫⁻ ω, (ENNReal.ofReal (b t)⁻¹ *
              lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U x y) ^ (2 * q) ∂P) ≤ M) ∧
      ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
        ∀ K : Set (Space p.d), IsCompact K → K ⊆ U →
          ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
            ∀ t : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r →
              (∫⁻ ω, (ENNReal.ofReal (b t)⁻¹ *
                lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U x y) ^ q ∂P) ≤
                ENNReal.ofReal (C * ‖x - y‖ ^ β)) :
    I06EndpointMomentsInput p := by
  obtain ⟨q, β, hq, hβ, hpt, hhol⟩ := hend
  have hlaw : P.map h = HigherDimLQGMetric.normLGFLaw p.d :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  -- the Cauchy–Schwarz step on a bounded open subdomain, at any order
  have key : ∀ (r : ℝ), 0 < r → ∀ (U U' : Set (Space p.d)), IsOpen U' → U' ⊆ U →
      Bornology.IsBounded U' → ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ (x y : Space p.d) (t : ℝ≥0),
        (∫⁻ g, (ENNReal.ofReal (a p (dyadicScale t))⁻¹ *
          lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) g U x y) ^ r
            ∂HigherDimLQGMetric.normLGFLaw p.d) ≤
          (∫⁻ ω, (ENNReal.ofReal (b t)⁻¹ *
            lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U' x y) ^ (2 * r) ∂P) ^
              (1 / (2 : ℝ)) * H ^ (1 / (2 : ℝ)) := by
    intro r hr U U' hU'o hU'U hU'b
    obtain ⟨Z, hZm, hZ0, hZexp, hZ⟩ := hcorr (closure U') hU'b.isCompact_closure
    set H : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * r) *
      (Real.log (1 / k) + p.ξ.1 * Z ω))) ∂P with hHdef
    have hH : H < ∞ := by
      have := i06_exp_factor_finite (P := P) (Z := fun ω => p.ξ.1 * Z ω)
        (fun u hu => by simpa only [mul_assoc] using hZexp (u * p.ξ.1) (mul_pos hu p.ξ.2))
        (c := Real.log (1 / k)) (s := 2 * r) (by positivity)
      simpa only [hHdef] using this
    refine ⟨H, hH, fun x y t => ?_⟩
    have hBm : Measurable fun ω => Real.log (1 / k) + p.ξ.1 * Z ω :=
      measurable_const.add (measurable_const.mul hZm)
    have hFxm : Measurable fun ω => ENNReal.ofReal (b t)⁻¹ *
        lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U' x y :=
      measurable_const.mul ((measurable_lfppDistanceIn _ _ _ hU'o x y).comp hFm)
    have hdom : ∀ᵐ ω ∂P, ENNReal.ofReal (a p (dyadicScale t))⁻¹ *
        lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (h ω) U x y ≤
          ENNReal.ofReal (Real.exp (Real.log (1 / k) + p.ξ.1 * Z ω)) *
            (ENNReal.ofReal (b t)⁻¹ *
              lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U' x y) :=
      ae_of_all _ fun ω => i06_point_dom p hU'U x y (hb t) hk (hcmp t)
        (fun w hw => hZ ω t w (subset_closure hw))
    rw [← hlaw]
    refine (lintegral_map_le _ hh.1.measurable.aemeasurable).trans ?_
    exact i06_moment_transfer_exp_factor P _ _ _ hr.le hFxm.aemeasurable
      hBm.aemeasurable hdom
  refine ⟨q / 2, β / 2, by positivity, by positivity, ?_, ?_⟩
  · intro U hU x y hx hy
    obtain ⟨U', hU'o, hU'c, hU'b, hxyU', hU'U⟩ :=
      i06_exists_bounded_connected_open U.isOpen hU
        ((isCompact_singleton.insert x) : IsCompact ({x, y} : Set (Space p.d)))
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
    obtain ⟨M, hM, hMb⟩ := hpt ⟨U', hU'o⟩ hU'c x y (hxyU' (mem_insert _ _))
      (hxyU' (mem_insert_of_mem _ rfl))
    obtain ⟨H, hH, hkey⟩ := key q hq U U' hU'o hU'U hU'b
    refine ⟨M ^ (1 / (2 : ℝ)) * H ^ (1 / (2 : ℝ)),
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hH.ne), fun t => ?_⟩
    rw [show 2 * (q / 2) = q by ring]
    exact (hkey x y t).trans (mul_le_mul' (ENNReal.rpow_le_rpow (hMb t) (by norm_num)) le_rfl)
  · intro U hU K hK hKU
    obtain ⟨U', hU'o, hU'c, hU'b, hKU', hU'U⟩ :=
      i06_exists_bounded_connected_open U.isOpen hU hK hKU
    obtain ⟨C, r, hC, hr, hCb⟩ := hhol ⟨U', hU'o⟩ hU'c K hK hKU'
    obtain ⟨H, hH, hkey⟩ := key (q / 2) (by positivity) U U' hU'o hU'U hU'b
    refine ⟨Real.sqrt C * (H.toReal + 1) ^ (1 / (2 : ℝ)), r, by positivity, hr,
      fun t x hx y hy hxy => ?_⟩
    have h1 := hkey x y t
    rw [show 2 * (q / 2) = q by ring] at h1
    have hHle : H ≤ ENNReal.ofReal (H.toReal + 1) :=
      (ENNReal.le_ofReal_iff_toReal_le hH.ne (by positivity)).mpr (by linarith)
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (C * ‖x - y‖ ^ β) ^ (1 / (2 : ℝ)) *
          ENNReal.ofReal (H.toReal + 1) ^ (1 / (2 : ℝ)) :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hCb t x hx y hy hxy) (by norm_num))
            (ENNReal.rpow_le_rpow hHle (by norm_num))
      _ = ENNReal.ofReal (Real.sqrt C * (H.toReal + 1) ^ (1 / (2 : ℝ)) *
          ‖x - y‖ ^ (β / 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (norm_nonneg _),
            Real.sqrt_eq_rpow, show β * (1 / 2) = β / 2 by ring]
          ring

/-! ## The stationary §10 output and the pinned I06 inputs -/

/-- **SV-10.8**, (11.1) at integer cutoffs, in units of a stationary normalizer `b`:
"for every prescribed `η' > 0` there are `c, C > 0` such that, for integers
`0 ≤ s ≤ t`, `c 2^((χ-η')(t-s)) ≤ b_s/b_t ≤ C 2^((χ+η')(t-s))`." -/
def S10StationaryIntegerRatios (p : Parameters) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s t : ℕ, s ≤ t →
    c * (2 : ℝ) ^ ((χ p - η) * ((t : ℝ) - s)) ≤ b s / b t ∧
    b s / b t ≤ C * (2 : ℝ) ^ ((χ p + η) * ((t : ℝ) - s))

/-- **SV-10.10**, fractional bridge: "there are `k, K > 0` with
`k b_n ≤ b_{n+θ} ≤ K b_n` for all `n ∈ ℕ`, `θ ∈ [0,1]`." -/
def S10StationaryFractionalBridge (b : ℝ≥0 → ℝ) : Prop :=
  ∃ kf Kf : ℝ, 0 < kf ∧ 0 < Kf ∧ ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
    kf * b n ≤ b (n + θ) ∧ b (n + θ) ≤ Kf * b n

/-- **SV-10.11**, uniform inverse crossing moments: "for each `q' > 0` there is
`K_{A,q'} < ∞` with `E[(b_t/D_t(across A))^{q'}] ≤ K_{A,q'}` for every `t ≥ 0`", for
the stationary convolution field `X_t = mollify ρ 2^{-t} F` and every fixed cubical
annulus, with the `ℓ^∞` across distance of the paper. -/
def S10StationaryInverseCrossing (p : Parameters) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Ω → Distribution p.d) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ (A : Annulus p.d) (q : ℝ), 0 < q → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t : ℝ≥0,
    (∫⁻ ω, (ENNReal.ofReal (b t) / ENNReal.ofReal (acrossDist p.ξ.1
      (mollify p.ρ (dyadicScale t) (F ω)) A.center A.outer.1 A.inner.1)) ^ q ∂P) ≤ M

/-- **SV-10.12** and (11.2): "there is a small `p > 0` for which every compact family
of buffered deterministic point geometries has uniformly bounded normalized `2p`
moments for all real `t ≥ 0`. For each compact `K ⊂ U`, `U` connected open, there are
`C, r₀ > 0` such that `E[(D_t(x,y;U)/b_t)^p] ≤ C‖x-y‖^β` for `x, y ∈ K`,
`‖x-y‖ ≤ r₀`", with one `β > 0` (SV-07.14–07.15: `β = min(p,κ)`), for the stationary
convolution field. -/
def S10StationaryEndpointMoments (p : Parameters) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Ω → Distribution p.d) (b : ℝ≥0 → ℝ) : Prop :=
  ∃ q β : ℝ, 0 < q ∧ 0 < β ∧
    (∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ (x y : Space p.d), x ∈ U → y ∈ U →
        ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t : ℝ≥0,
          (∫⁻ ω, (ENNReal.ofReal (b t)⁻¹ *
            lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U x y) ^ (2 * q) ∂P) ≤ M) ∧
    ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ K : Set (Space p.d), IsCompact K → K ⊆ U →
        ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
          ∀ t : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r →
            (∫⁻ ω, (ENNReal.ofReal (b t)⁻¹ *
              lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (F ω) U x y) ^ q ∂P) ≤
              ENNReal.ofReal (C * ‖x - y‖ ^ β)

/-- **Theorem 11.1 items 1–3 in stationary units** (SV-10.8, 10.10, 10.11, 10.12),
for the actual stationary convolution field `X_t = H_{0,∞} * ρ_{2^{-t}}` of every
white noise, kernel and fine version: one positive normalizer `b` satisfies all four.
(For §10, `b_t` is the lower point quantile of `D_t(0,e₁;B₂)` at the fixed high level;
any positive `b` with these four properties is accepted.) This is the producer
contract of PR-SV-10 for I06; the stationary-to-pinned step is proved here. -/
def I06StationaryOutput (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (K : NoiseKernel p.d) (F : Ω → Distribution p.d),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F →
      ∃ b : ℝ≥0 → ℝ, (∀ t, 0 < b t) ∧ S10StationaryIntegerRatios p b ∧
        S10StationaryFractionalBridge b ∧ S10StationaryInverseCrossing p P F b ∧
        S10StationaryEndpointMoments p P F b

/-- **XR-F01, assembled.** The stationary §10 output gives the four pinned I06
inputs. -/
theorem i06_inputs_of_stationary (p : Parameters) (hS : I06StationaryOutput p) :
    I06IntegerNormalizerRatiosInput p ∧ I06FractionalNormalizerBridgeInput p ∧
      I06InverseCrossingMomentsInput p ∧ I06EndpointMomentsInput p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  obtain ⟨κ, hκ⟩ := HigherDimLFPP.exists_isLFPPKernel p.d
  let K : NoiseKernel p.d := ⟨κ, hκ⟩
  have hP := hW.isProbabilityMeasure
  obtain ⟨F, g, hF, hn, hcorr⟩ := i06_correction ⟨p.d, p.dimension⟩ p.ρ hW K
  obtain ⟨b, hb, hrat, hfrac, hinv, hend⟩ := hS hW K F hF
  obtain ⟨Z, -, -, hZexp, hZ⟩ := hcorr (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 2)
    (isCompact_cbox _ _)
  obtain ⟨Minv, hMinv, hMinvb⟩ := hinv (referenceAnnulus p) 1 one_pos
  obtain ⟨q, β, hq, hβ, hpt, hhol⟩ := hend
  have hcubeo : IsOpen (HigherDimLFPP.cube p.d) := HigherDimLFPP.isOpen_cube p.d
  obtain ⟨Mpt, hMpt, hMptb⟩ := hpt ⟨HigherDimLFPP.cube p.d, hcubeo⟩
    ((HigherDimLFPP.convex_cube p.d).isConnected ⟨0, HigherDimLFPP.zero_mem_cube p.d⟩)
    0 (HigherDimLFPP.e₁ p.d) (HigherDimLFPP.zero_mem_cube p.d) (HigherDimLFPP.e₁_mem_cube p.d)
  obtain ⟨k, Kc, hk, hKc, hcmp⟩ := i06_normalizer_comparable p
    (LQGDimension.ExistAsm.stdP) (spherePinnedField F g) F hn hF.measurable Z
    (by simpa only [one_mul] using hZexp 1 one_pos) hZ b hb hMinv
    (fun t => by
      have h1 := hMinvb t
      simp only [ENNReal.rpow_one] at h1
      exact h1)
    (by positivity : (0 : ℝ) < 2 * q) hMpt hMptb
  exact ⟨i06_integer_ratios_transfer p b hb hk hKc hcmp hrat,
    i06_fractional_transfer p b hb hk hKc hcmp hfrac,
    i06_inverse_transfer p _ _ F hn hF.measurable hcorr b hb hKc (fun t => (hcmp t).2) hinv,
    i06_endpoint_transfer p _ _ F hn hF.measurable hcorr b hb hk (fun t => (hcmp t).1)
      ⟨q, β, hq, hβ, hpt, hhol⟩⟩

/-- **I06 from the stationary §10 output** (the pinned transfer XR-F01 proved). -/
theorem i06_holds_of_stationary (p : Parameters) (hQ : 0 < Q p)
    (hS : I06StationaryOutput p) : QuantitativeOutputStatement p := by
  obtain ⟨h1, h2, h3, h4⟩ := i06_inputs_of_stationary p hS
  exact i06_holds p hQ h1 h2 h3 h4

end PositiveQMetric.Interfaces
