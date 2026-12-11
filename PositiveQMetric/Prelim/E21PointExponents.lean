import PositiveQMetric.Prelim.E21PinningInput
import PositiveQMetric.Prelim.E21StationaryCoupling
import PositiveQMetric.Prelim.E22ReferencePoint
import PositiveQMetric.S04.StationaryQuantiles
import PositiveQMetric.S04.SharpBands

/-! Lemma 2.6, last assertion: the sharp, stationary convolution and pinned
convolution point exponents agree. This is the quantitative form: at any fixed
quantile levels `p, q`, the reference point distances `D(0,e₁;(−2,2)^d)` of the
sharp field `H_n`, of the stationary field `X_{n+u}` (`0 ≤ u ≤ 1`), and of the
mollified pinned field `h * ρ_{2^-n}` have log-quantiles within `C √(n+1)` of
each other. So their exponents `lim sup log q/(n log 2)` coincide, at every level.

Proof: E-22's `e22_reference_point_quantiles` (Lemma 2.7), with its two §2.1
inputs supplied here.
* `E22ApproximationInput` comes from (2.15): `stationary_sharp_coupling` through
  S04's `stationary_bounded_shift_approximation`, and S04's
  `sharp_cutoff_difference_prob` for the sharp tag.
* `E22PinningInput` comes from `pinning_correction_input`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- The sharp, stationary and pinned point quantiles differ by `e^{O(√(n+1))}`. -/
theorem point_quantiles_sharp_stationary_pinned {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (K : NoiseKernel d) (ρ : Mollifier d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {F : Ω → Distribution d}
    {g : Ω → C(Space d, ℝ)} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hpre : IsPrePinnedVersion P W K (fineCoarseSum F g))
    (hmeas : Measurable (spherePinnedField F g))
    {H : ℕ → Space d → Ω → ℝ} (hH : ∀ n : ℕ, IsSharpVersion P W K (n : ℝ≥0) (H n))
    {ξ : ℝ} (hξ : 0 < ξ) {p q : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => H n z ω)) p) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
          (fun z => mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z)) q)| ≤
        C * Real.sqrt ((n : ℝ) + 1) ∧
      ∀ u : ℝ≥0, u ≤ 1 →
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => stationaryField ρ ((n : ℝ≥0) + u) (F ω) z))
          p) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
          (fun z => mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z)) q)| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  let R := max (2 * Real.sqrt (d : ℝ)) 2
  have hR : 0 ≤ R := le_trans (by norm_num) (le_max_right _ _)
  -- tags: `none` is the sharp field, `some u` the stationary field at depth `n + u`
  let field : Option (Icc (0 : ℝ≥0) 1) → ℕ → Space d → Ω → ℝ := fun tag =>
    match tag with
    | none => fun n z ω => H n z ω
    | some u => fun n z ω => stationaryField ρ ((n : ℝ≥0) + u.1) (F ω) z
  let tag₀ : Option (Icc (0 : ℝ≥0) 1) := some ⟨0, le_rfl, zero_le_one⟩
  let pinned : ℕ → Space d → Ω → ℝ := fun n z ω =>
    mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z
  have hc : ∀ tag n ω, Continuous fun z => field tag n z ω := by
    rintro (_ | u) n ω
    · exact (hH n).continuous ω
    · exact continuous_stationaryField ρ _ (F ω)
  have hm : ∀ tag n z, Measurable (field tag n z) := by
    rintro (_ | u) n z
    · exact (hH n).measurable z
    · exact (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const)
  have hpc : ∀ n ω, Continuous fun z => pinned n z ω := fun n ω =>
    continuous_mollify ρ _ _
  have hpm : ∀ n z, Measurable (pinned n z) := fun n z =>
    (measurable_mollify ρ _).comp (hmeas.prodMk measurable_const)
  have hbase : ∀ n : ℕ, HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ)⁻¹ ^ (n + 1)) 1 (H (n + 1)) := by
    intro n
    have h := hH (n + 1)
    have he : (dyadicScale (((n + 1 : ℕ)) : ℝ≥0)).1 = (2 : ℝ)⁻¹ ^ (n + 1) := by
      simp only [dyadicScale, NNReal.coe_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, inv_pow]
    change HigherDimLFPP.IsBandVersion P W K.1 (dyadicScale (((n + 1 : ℕ)) : ℝ≥0)).1 1
      (H (n + 1)) at h
    rwa [he] at h
  -- the pinning input
  obtain ⟨T, hT, hpin⟩ := pinning_correction_input (by omega) K ρ hW hg hpre hR
  have hfield₀ : field tag₀ = fun (n : ℕ) (z : Space d) (ω : Ω) =>
      stationaryField ρ (n : ℝ≥0) (F ω) z := by
    funext n z ω
    simp only [field, tag₀, add_zero]
  have hpin' : E22PinningInput P (field tag₀) pinned
      (fun n => volume.withDensity fun y => ENNReal.ofReal (mollifierAt ρ (dyadicScale n) y))
      (fun z ω => g ω z) (fun ω => HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0)
      R T := by
    rw [hfield₀]; exact hpin
  -- the approximation input
  have happrox : E22ApproximationInput P (fun n => H (n + 1)) field R := by
    intro δ hδ0 hδ1
    have hδfin : δ ≠ ∞ := (lt_trans hδ1 ENNReal.one_lt_top).ne
    obtain ⟨A₁, hA₁, h₁⟩ := stationary_bounded_shift_approximation hW K ρ hH
      (stationary_sharp_coupling K ρ hW hF hH) hR δ hδ0 hδ1
    obtain ⟨C₂, hC₂, h₂⟩ := sharp_cutoff_difference_prob K (HigherDimLFPP.Osc.box (0 : Space d) R)
      (HigherDimLFPP.Osc.isCompact_box _ _).isBounded
      (ε := δ.toReal) (ENNReal.toReal_pos hδ0.ne' hδfin)
    let A := max A₁ (C₂ * Real.sqrt 2)
    refine ⟨A, lt_of_lt_of_le hA₁ (le_max_left _ _), ?_⟩
    rintro (_ | u) n
    · -- the sharp tag
      refine le_trans (measure_mono ?_) ((h₂ hW H hH n (n + 1) (by omega)).trans
        (le_of_eq (ENNReal.ofReal_toReal hδfin)))
      rintro ω ⟨z, hz, hlt⟩
      refine ⟨z, hz, ?_⟩
      have hs : C₂ * Real.sqrt (((n + 1 - n : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) ≤
          A * Real.sqrt ((n : ℝ) + 1) := by
        have he : n + 1 - n = 1 := by omega
        rw [he]
        have h1 : Real.sqrt (((1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) ≤
            Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          apply Real.sqrt_le_sqrt
          push_cast
          have := Nat.cast_nonneg (α := ℝ) n
          nlinarith
        calc C₂ * Real.sqrt (((1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1))
            ≤ C₂ * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1 hC₂.le
          _ = C₂ * Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by ring
          _ ≤ A * Real.sqrt ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      have habs : |H (n + 1) z ω - H n z ω| = |field none n z ω - H (n + 1) z ω| := by
        simp only [field]; rw [abs_sub_comm]
      rw [habs]
      exact lt_of_le_of_lt hs hlt
    · -- the stationary tags
      refine le_trans (measure_mono ?_) (h₁ u n)
      rintro ω ⟨z, hz, hlt⟩
      refine ⟨z, hz, lt_of_le_of_lt ?_ hlt⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  obtain ⟨C, hC, hmain⟩ := e22_reference_point_quantiles hd K.2 hW hξ (fun n => H (n + 1))
    hbase field tag₀ pinned hc hm hpc hpm _ _ _ T happrox hpin' hp0 hp1 hq0 hq1
  refine ⟨C, hC, fun n => ⟨hmain n none, fun u hu => ?_⟩⟩
  exact hmain n (some ⟨u, by positivity, hu⟩)

end PositiveQMetric

#print axioms PositiveQMetric.point_quantiles_sharp_stationary_pinned
