import GMCTilings.Normalizer.Local

/-!
# The first passage, and Input 4.H (T4 Corollary 5.7(d))

`sigPath Q z G s = G_{e^{-s}}(z) - Qs`, `passage` is its first passage at `-y`, `zoomField` is `𝔊_y` of T3 Input 4.H.

**Named input.** `Input4H d γ`: the regularity of the radial process, a jointly measurable version of the zoom, and the local limit along level averages: `sup_E |N⁻¹∫_a^{a+N} P(𝔊_y ∈ E) dy - P(h ∈ E)| → 0`.
`Discharge.lean` proves it from block F's `Rerooting.input4H`, whose limit holds on the whole space (T3 and T4 state it on `B(0,R)`).

`ae_bad_subset`: for a regular field, if the zoom radius is large then the radial process is low at a time below `K`: a measurable event, antitone in the level, with vanishing probability
(`tendsto_measure_lowEvent`). This is T3's `σ_y → +∞`, which gives `r_{𝗆,z} → 0` in probability.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `ς(s) = G_{e^{-s}}(z) - Qs`. -/
noncomputable def sigPath (Q : ℝ) (z : Euc d) (G : DistRd d) (s : ℝ) : ℝ := sphereAvg G (Real.exp (-s)) z - Q * s

/-- `σ_y = inf {s : ς(s) = -y}`. -/
noncomputable def passage (Q : ℝ) (z : Euc d) (G : DistRd d) (y : ℝ) : ℝ := sInf {s | sigPath Q z G s = -y}

/-- `r = e^{-σ_y}`. -/
noncomputable def zoomR (Q : ℝ) (z : Euc d) (G : DistRd d) (y : ℝ) : ℝ := Real.exp (-passage Q z G y)

lemma zoomR_pos (Q : ℝ) (z : Euc d) (G : DistRd d) (y : ℝ) : 0 < zoomR Q z G y := Real.exp_pos _

/-- `𝔊_y = G_z(z + e^{-σ_y} ·) - Qσ_y + y`. -/
noncomputable def zoomField (d : ℕ) (γ : ℝ) (z : Euc d) (y : ℝ) (g : DistRd d) : DistRd d :=
  coneMove (coupling d γ) z (zoomR (coupling d γ) z (gZ (alpha d γ) z g) y) y (gZ (alpha d γ) z g)

/-- A field whose radial process at `z` is continuous, with the limits of T4 Corollary 5.7(a). -/
def IsRegularAt (Q : ℝ) (z : Euc d) (G : DistRd d) : Prop :=
  Continuous (sigPath Q z G) ∧ Tendsto (sigPath Q z G) atBot atTop ∧ Tendsto (sigPath Q z G) atTop atBot

/-- **Input 4.H** (T4 Corollary 5.7(d), (a), (c)): the regularity of the radial process, a jointly measurable version of the zoom, and the local limit along level averages, on the whole space of fields. -/
structure Input4H (d : ℕ) (γ : ℝ) : Prop where
  regular : ∀ z ∈ D0 d, ∀ᵐ g ∂normLGFLaw d, IsRegularAt (coupling d γ) z (gZ (alpha d γ) z g)
  joint : ∀ z ∈ D0 d, ∃ Z : ℝ × DistRd d → DistRd d, Measurable Z ∧ ∀ᵐ g ∂normLGFLaw d, ∀ y, zoomField d γ z y g = Z (y, g)
  local_limit : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
    IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P → ∀ z ∈ D0 d, ∀ a η : ℝ, 0 < η → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ E : Set (DistRd d), MeasurableSet E →
      |((ENNReal.ofReal N)⁻¹ * ∫⁻ y in Ioc a (a + N), normLGFLaw d {g | zoomField d γ z y g ∈ E}).toReal - (P.map h).real E| ≤ η

/-! ### A low event -/

/-- The event that the radial process is below `1 - y`, at a rational time below `K`. -/
def lowEvent (Q : ℝ) (z : Euc d) (α K y : ℝ) : Set (DistRd d) :=
  {g | ∃ s : ℚ, (s : ℝ) < K ∧ sigPath Q z (gZ α z g) s < 1 - y}

lemma measurable_sigPath_left (Q : ℝ) (z : Euc d) (α s : ℝ) : Measurable fun g : DistRd d => sigPath Q z (gZ α z g) s := by
  unfold sigPath
  exact ((measurable_sphereAvg_left _ z).comp (measurable_gZ α z)).sub_const _

lemma measurableSet_lowEvent (Q : ℝ) (z : Euc d) (α K y : ℝ) : MeasurableSet (lowEvent Q z α K y) := by
  have : lowEvent Q z α K y = ⋃ s : ℚ, ⋃ _ : (s : ℝ) < K, {g | sigPath Q z (gZ α z g) s < 1 - y} := by
    ext g
    simp [lowEvent]
  rw [this]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurableSet_lt (measurable_sigPath_left Q z α s) measurable_const

lemma lowEvent_antitone (Q : ℝ) (z : Euc d) (α K : ℝ) : Antitone (lowEvent Q z α K) := by
  intro y y' hy g hg
  obtain ⟨s, hs, hl⟩ := hg
  exact ⟨s, hs, by linarith⟩

/-- For a regular field, if the radius of the zoom is above `e^{-K}` then the low event holds. -/
theorem mem_lowEvent_of_zoomR_gt {Q K y : ℝ} {z : Euc d} {α : ℝ} {g : DistRd d} (hg : IsRegularAt Q z (gZ α z g))
    (hr : Real.exp (-K) < zoomR Q z (gZ α z g) y) : g ∈ lowEvent Q z α K y := by
  obtain ⟨hc, hbot, htop⟩ := hg
  set G := gZ α z g with hG
  have hσ : passage Q z G y < K := by
    have := Real.exp_lt_exp.1 hr
    linarith
  -- the set of hitting times is nonempty and bounded below
  have hne : {s | sigPath Q z G s = -y}.Nonempty := by
    have h1 := (hbot.eventually (eventually_gt_atTop (-y))).exists
    have h2 := (htop.eventually (eventually_lt_atBot (-y))).exists
    obtain ⟨s₁, hs₁⟩ := h1
    obtain ⟨s₂, hs₂⟩ := h2
    have hpre : IsPreconnected (univ : Set ℝ) := isPreconnected_univ
    obtain ⟨s, -, hs⟩ := hpre.intermediate_value₂ (a := s₂) (b := s₁) (mem_univ _) (mem_univ _) hc.continuousOn continuousOn_const
      hs₂.le hs₁.le
    exact ⟨s, hs⟩
  have hbdd : BddBelow {s | sigPath Q z G s = -y} := by
    have h1 := (hbot.eventually (eventually_gt_atTop (-y))).exists_forall_of_atBot
    obtain ⟨s₀, hs₀⟩ := h1
    refine ⟨s₀, fun s hs => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have h2 := hs₀ s hlt.le
    rw [show sigPath Q z G s = -y from hs] at h2
    exact lt_irrefl _ h2
  obtain ⟨s, hs, hsK⟩ := exists_lt_of_csInf_lt hne hσ
  -- a rational time nearby
  have hopen : IsOpen {t | sigPath Q z G t < 1 - y} := isOpen_lt hc continuous_const
  have hsmem : s ∈ {t | sigPath Q z G t < 1 - y} ∩ Iio K := by
    refine ⟨?_, hsK⟩
    show sigPath Q z G s < 1 - y
    rw [show sigPath Q z G s = -y from hs]
    linarith
  obtain ⟨q, hq⟩ := (Rat.isDenseEmbedding_coe_real.dense.exists_mem_open (hopen.inter isOpen_Iio) ⟨s, hsmem⟩)
  exact ⟨q, hq.2, hq.1⟩

/-- For a regular field, the low event eventually fails. -/
theorem eventually_notMem_lowEvent {Q K : ℝ} {z : Euc d} {α : ℝ} {g : DistRd d} (hg : IsRegularAt Q z (gZ α z g)) :
    ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → g ∉ lowEvent Q z α K y := by
  obtain ⟨hc, hbot, -⟩ := hg
  set G := gZ α z g with hG
  obtain ⟨s₀, hs₀⟩ := (hbot.eventually (eventually_ge_atTop (0 : ℝ))).exists_forall_of_atBot
  -- bounded below on `[s₀, K]`
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := s₀) (b := max s₀ K)).bddBelow_image hc.continuousOn
  refine ⟨1 - min m 0 + 1, fun y hy ⟨s, hsK, hl⟩ => ?_⟩
  have hlow : min m 0 ≤ sigPath Q z G s := by
    rcases le_total (s : ℝ) s₀ with h1 | h1
    · exact (min_le_right _ _).trans (hs₀ s h1)
    · exact (min_le_left _ _).trans (hm ⟨s, ⟨h1, hsK.le.trans (le_max_right _ _)⟩, rfl⟩)
  linarith

/-- `P(σ_y < K) → 0` as `y → ∞`, through the low event. -/
theorem tendsto_measure_lowEvent {Q : ℝ} {z : Euc d} {α K : ℝ} (hd : 2 ≤ d) (hreg : ∀ᵐ g ∂normLGFLaw d, IsRegularAt Q z (gZ α z g)) :
    Tendsto (fun y => normLGFLaw d (lowEvent Q z α K y)) atTop (𝓝 0) := by
  have := (normLGFLaw_spec d hd).1
  have h1 := tendsto_measure_iInter_atTop (μ := normLGFLaw d) (s := lowEvent Q z α K)
    (fun y => (measurableSet_lowEvent Q z α K y).nullMeasurableSet) (lowEvent_antitone Q z α K) ⟨0, measure_ne_top _ _⟩
  have h0 : normLGFLaw d (⋂ y, lowEvent Q z α K y) = 0 := by
    refine measure_mono_null (t := {g | ¬ IsRegularAt Q z (gZ α z g)}) ?_ hreg
    intro g hg hreg'
    obtain ⟨y₀, hy₀⟩ := eventually_notMem_lowEvent (K := K) hreg'
    exact hy₀ y₀ le_rfl (mem_iInter.1 hg y₀)
  rw [h0] at h1
  exact h1

end GMCTilings.Normalizer
