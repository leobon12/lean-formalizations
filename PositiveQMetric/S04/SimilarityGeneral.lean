import PositiveQMetric.S04.Similarity
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# SV-04.10, general form: any similarity, any compact log-Lipschitz functional

Proposition 4.4, similarity transfer, paper p. 21, source text lines
1084–1095. For a fixed similarity `S(z) = x₀ + r O z` (`r > 0`, `O` orthogonal)
and a positive functional `Φ` whose logarithm is `|ξ|`-Lipschitz for the
supremum norm on the cube `B̄_{R₀}(0)`, the fixed-level log quantiles of
`Φ(H_n ∘ S)` and `Φ(H_n)` differ by `O(√(n+1))`, uniformly in `x₀`, `n ≥ 1` and
the realization (`sim_functional_log_window`).

`H_n ∘ S` is a version of the band `H_{2⁻ⁿ/r,1/r}` for the white noise
`W ∘ V_S` (`IsBandVersion.comp_sim`); on that white noise it is compared with a
version of `H_{2⁻ⁿ,1}` by `similar_band_error_R`, and the latter has the law of
`H_n` (law transfer). Also: a reflection mapping one vector onto another of the
same norm (`exists_isometry_map`), and convexity of similar images.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

/-- SV-04.10 for any similarity and any compact log-Lipschitz positive functional. -/
theorem sim_functional_log_window {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) (O : Space d ≃ₗᵢ[ℝ] Space d) {r : ℝ} (hr : 0 < r) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn (cbox (0 : Space d) R₀) |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ n : ℕ, 1 ≤ n →
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ fun z => Y n (x₀ + r • O z) ω) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ fun z => Y n z ω) (ENNReal.ofReal q))| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨δ, lo, hi, hδ0, hδ1, hlo0, hlo1, hhi0, hhi1, hup, hlow⟩ :=
    e22_probability_margins (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  have hδtop : δ ≠ ∞ := (hδ1.trans ENNReal.one_lt_top).ne
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' hδtop
  obtain ⟨C₁, hC₁, herr⟩ := similar_band_error_R K hr hR₀ hδr
  let Fq := quantileConst lo.toReal + quantileConst hi.toReal + 2 * quantileConst q
  have hFq : 0 ≤ Fq := by
    have := quantileConst_nonneg lo.toReal
    have := quantileConst_nonneg hi.toReal
    have := quantileConst_nonneg q
    dsimp [Fq]; positivity
  -- `Φ` is Borel on continuous fields
  have hG : Measurable fun f : C(Space d, ℝ) => Φ f :=
    measurable_positive_logLipschitz_functional (X := fun z (f : C(Space d, ℝ)) => f z)
      (fun f => f.continuous) (fun z => (ContinuousMap.measurable_iff_eval.1 measurable_id) z)
      (isCompact_cbox (0 : Space d) R₀) hΦ hpos
  refine ⟨ξ * C₁ + ξ * Real.sqrt (Real.log 2) * Fq + 1, by positivity, ?_⟩
  intro x₀ Ω _ P W Y hY n hn
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let a : ℝ := (2 : ℝ)⁻¹ ^ n
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hW' : IsWhiteNoise P (fun f => W (simL2 O x₀ hr f)) := hW.comp_simL2 O x₀ hr
  have hZ : IsBandVersion P (fun f => W (simL2 O x₀ hr f)) K.1 (a / r) (1 / r)
      (fun z => Y n (x₀ + r • O z)) := (hY.band n).comp_sim K.2 O x₀ hr ha
  obtain ⟨X', hX'⟩ := exists_isBandVersion K.2 hW' ha 1
  have hE := herr hW' n hX' hZ
  rw [ENNReal.ofReal_toReal hδtop] at hE
  have hM : 0 ≤ C₁ * Real.sqrt ((n : ℝ) + 1) := by positivity
  have htr := functional_quantile_of_field_error hW' K ha ha1 hX' hZ.continuous
    hZ.measurable (isCompact_cbox (0 : Space d) R₀) hξ Φ hΦ hpos hM hE
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) hlo0 hlo1 hhi0 hhi1
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans hup)
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans_lt hlow)
  have hlaw : P.map (fun ω => Φ fun z => X' z ω) = P.map (fun ω => Φ fun z => Y n z ω) :=
    hX'.map_comp_eq_of_measurable (hY.band n) hW' hW (G := Φ) hG
  rw [hlaw] at htr
  have hlog : Real.log (1 / a) = (n : ℝ) * Real.log 2 := by
    dsimp only [a]; rw [one_div, ← inv_pow, inv_inv, Real.log_pow]
  rw [hlog, ENNReal.toReal_ofReal hq0.le] at htr
  have hsq : Real.sqrt ((n : ℝ) * Real.log 2) ≤
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
    apply Real.sqrt_le_sqrt
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    nlinarith
  refine htr.trans ?_
  have h1 : ξ * Real.sqrt ((n : ℝ) * Real.log 2) * Fq ≤
      ξ * Real.sqrt (Real.log 2) * Fq * Real.sqrt ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hξ.le hFq)
    nlinarith
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  change ξ * (C₁ * Real.sqrt ((n : ℝ) + 1)) + ξ * Real.sqrt ((n : ℝ) * Real.log 2) * Fq ≤ _
  nlinarith

/-- A linear isometry (a reflection) mapping `v` to `w` when `‖v‖ = ‖w‖`. -/
theorem exists_isometry_map {d : ℕ} {v w : Space d} (h : ‖v‖ = ‖w‖) :
    ∃ O : Space d ≃ₗᵢ[ℝ] Space d, O v = w :=
  ⟨Submodule.reflection (ℝ ∙ (v - w))ᗮ, Submodule.reflection_sub h⟩

/-- Similar images of convex sets are convex. -/
theorem convex_sim_image {d : ℕ} (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) (r : ℝ)
    {V : Set (Space d)} (hV : Convex ℝ V) : Convex ℝ ((fun z => x₀ + r • O z) '' V) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, hV hu hv ha hb hab, ?_⟩
  simp only [map_add, map_smul]
  calc x₀ + r • (a • O u + b • O v) = (a + b) • x₀ + r • (a • O u + b • O v) := by
        rw [hab, one_smul]
    _ = a • (x₀ + r • O u) + b • (x₀ + r • O v) := by module

end PositiveQMetric

#print axioms PositiveQMetric.sim_functional_log_window
#print axioms PositiveQMetric.exists_isometry_map
#print axioms PositiveQMetric.convex_sim_image
