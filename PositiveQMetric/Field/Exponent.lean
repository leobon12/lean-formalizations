import PositiveQMetric.Field.ExponentBounds
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The upper distance exponent in (2.9)

The scale carrier is positive throughout, and the filter is the right-hand approach to zero.
The normalizer is the paper's internal point median. Bounds are kept separate from the
definition so that later proofs can identify the upper limit without changing the statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- The filter `ε ↓ 0` on positive approximation scales. -/
def smallScale : Filter Scale := Filter.comap (fun ε : Scale => ε.1) (𝓝[>] (0 : ℝ))

instance smallScale_neBot : NeBot smallScale := by
  apply Filter.comap_neBot (f := 𝓝[>] (0 : ℝ)) (m := fun ε : Scale => ε.1)
  intro s hs
  have hs' : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ s := hs
  obtain ⟨ε, hεs, hε0⟩ := (hs'.and self_mem_nhdsWithin).exists
  exact ⟨⟨ε, hε0⟩, hεs⟩

/-- Projection identifies this filter with the literal right-hand approach to zero. -/
theorem map_val_smallScale : Filter.map (fun ε : Scale => ε.1) smallScale = 𝓝[>] (0 : ℝ) := by
  apply Filter.map_comap_of_mem
  rw [Subtype.range_coe_subtype]
  exact self_mem_nhdsWithin

theorem eventually_smallScale_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ ε in smallScale, ε.1 < r := by
  change {ε : Scale | ε.1 < r} ∈ Filter.comap (fun ε : Scale => ε.1) (𝓝[>] (0 : ℝ))
  exact Filter.mem_comap.mpr ⟨Iio r,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr), subset_rfl⟩

/-- The ratio whose upper limit defines `Q(ξ)`. All logarithms of the median have positive
arguments by `internalPointMedian_pos`. -/
def normalizerLogRatio (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) (ε : Scale) : ℝ :=
  Real.log (internalPointMedian d ξ ρ ε) / Real.log (1 / ε.1)

/-- The source's upper exponent (2.9), using its precise internal normalizer. -/
def upperDistanceExponent (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) : ℝ :=
  (1 / ξ) * (1 + Filter.limsup (normalizerLogRatio d ξ ρ) smallScale)

/-- A logarithmic field-supremum bound controls the entire normalizer ratio. -/
theorem abs_normalizerLogRatio_le (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : Scale) (hε : ε.1 < 1) (C : ℝ)
    (hC : wholeSpaceLaw d {h | ∃ x ∈ HigherDimLFPP.cube d.1,
      C * Real.log (1 / ε.1) ≤ |mollify ρ ε h x|} ≤ (4 : ℝ≥0∞)⁻¹) :
    |normalizerLogRatio d ξ ρ ε| ≤ |ξ| * C := by
  have hlog : 0 < Real.log (1 / ε.1) := Real.log_pos ((one_lt_div ε.2).mpr hε)
  have hb := abs_log_internalPointMedian_le d ξ ρ ε (C * Real.log (1 / ε.1)) hC
  rw [normalizerLogRatio, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
  simpa only [mul_assoc] using hb

/-- Eventual two-sided bounds give a genuine bounded conditional real supremum. -/
theorem normalizerLogRatio_limsup_bounds (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (C : ℝ) (hC : ∀ᶠ ε in smallScale, |normalizerLogRatio d ξ ρ ε| ≤ C) :
    -C ≤ Filter.limsup (normalizerLogRatio d ξ ρ) smallScale ∧
      Filter.limsup (normalizerLogRatio d ξ ρ) smallScale ≤ C := by
  have hlo := hC.mono fun _ h => (abs_le.mp h).1
  have hhi := hC.mono fun _ h => (abs_le.mp h).2
  exact ⟨Filter.le_limsup_of_frequently_le hlo.frequently
    (Filter.isBoundedUnder_of_eventually_le hhi),
    Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le _ hlo) hhi⟩


/-- The source's logarithmic quotient is eventually bounded from both sides, uniformly in
`ξ` after factoring out `|ξ|`. This is proved from Gaussian supremum bounds, with no
assumption that an exponent limit exists. -/
theorem exists_normalizerLogRatio_bounds (d : Dimension) (ρ : Mollifier d.1) :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ, ∀ᶠ ε in smallScale,
      |normalizerLogRatio d ξ ρ ε| ≤ |ξ| * A := by
  obtain ⟨A, ε₀, hA, hε₀, hε₀1, hb⟩ := exists_internalPointMedian_log_bounds d ρ
  refine ⟨A, hA, fun ξ => ?_⟩
  filter_upwards [eventually_smallScale_lt hε₀] with ε hε
  have hlog : 0 < Real.log (1 / ε.1) := Real.log_pos ((one_lt_div ε.2).mpr (hε.trans hε₀1))
  rw [normalizerLogRatio, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
  exact hb ξ ε hε.le

/-- The real `limsup` in (2.9) agrees with the always-defined extended-real `limsup`.
This excludes the conditional-completeness fallback value at both infinite ends. -/
theorem normalizerLogRatio_limsup_coe (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    Filter.limsup (fun ε => (normalizerLogRatio d ξ ρ ε : EReal)) smallScale =
      ((Filter.limsup (normalizerLogRatio d ξ ρ) smallScale : ℝ) : EReal) := by
  obtain ⟨A, hA, hb⟩ := exists_normalizerLogRatio_bounds d ρ
  have hlo := (hb ξ).mono fun _ h => (abs_le.mp h).1
  have hhi := (hb ξ).mono fun _ h => (abs_le.mp h).2
  exact (EReal.coe_strictMono.monotone.map_limsup_of_continuousAt
    (normalizerLogRatio d ξ ρ) continuous_coe_real_ereal.continuousAt
    (Filter.isBoundedUnder_of_eventually_le hhi)
    (Filter.isCoboundedUnder_le_of_eventually_le _ hlo)).symm

/-- Finiteness of the actual upper limit in the source definition, without assuming that
it is a limit or identifying it with a sharp white-noise exponent. -/
theorem normalizerLogRatio_limsup_finite (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    Filter.limsup (fun ε => (normalizerLogRatio d ξ ρ ε : EReal)) smallScale ≠ ⊤ ∧
      Filter.limsup (fun ε => (normalizerLogRatio d ξ ρ ε : EReal)) smallScale ≠ ⊥ := by
  rw [normalizerLogRatio_limsup_coe]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- The full literal source formula in extended reals, identifying its finite value with
our real-valued `Q`. -/
theorem upperDistanceExponent_source_formula (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    (upperDistanceExponent d ξ ρ : EReal) = (1 / ξ : ℝ) *
      (1 + Filter.limsup (fun ε => (normalizerLogRatio d ξ ρ ε : EReal)) smallScale) := by
  rw [normalizerLogRatio_limsup_coe]
  simp only [upperDistanceExponent, EReal.coe_mul, EReal.coe_add, EReal.coe_one]

/-- A quantitative real bound for the source exponent. In particular division by `ξ`
uses the source's strictly positive parameter. -/
theorem exists_upperDistanceExponent_bounds (d : Dimension) (ρ : Mollifier d.1) :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ, 0 < ξ →
      1 / ξ - A ≤ upperDistanceExponent d ξ ρ ∧
        upperDistanceExponent d ξ ρ ≤ 1 / ξ + A := by
  obtain ⟨A, hA, hb⟩ := exists_normalizerLogRatio_bounds d ρ
  refine ⟨A, hA, fun ξ hξ => ?_⟩
  obtain ⟨hlo, hhi⟩ := normalizerLogRatio_limsup_bounds d ξ ρ (|ξ| * A) (hb ξ)
  rw [abs_of_pos hξ] at hlo hhi
  unfold upperDistanceExponent
  rw [show (1 / ξ) * (1 + Filter.limsup (normalizerLogRatio d ξ ρ) smallScale) =
    (1 + Filter.limsup (normalizerLogRatio d ξ ρ) smallScale) / ξ by ring]
  constructor
  · rw [show 1 / ξ - A = (1 - ξ * A) / ξ by field_simp [hξ.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hξ.le
  · rw [show 1 / ξ + A = (1 + ξ * A) / ξ by field_simp [hξ.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hξ.le


/-- On positive scales, approaching zero through the full neighborhood filter is exactly
approaching zero from the right. This is the filter adapter for the first statement draft. -/
theorem smallScale_eq_comap_nhds :
    smallScale = Filter.comap (fun ε : Scale => ε.1) (𝓝 (0 : ℝ)) := by
  unfold smallScale nhdsWithin
  rw [Filter.comap_inf, Filter.comap_principal]
  have he : (fun ε : Scale => ε.1) ⁻¹' Ioi (0 : ℝ) = univ := by
    ext ε
    simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
    exact ε.2
  rw [he, Filter.principal_univ, inf_top_eq]

/-- The extended formula has exactly one real value, as requested by the frozen
extended-carrier draft. The median is first embedded as a positive finite number. -/
theorem upperDistanceExponent_unique_real (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    ∃! Q : ℝ, (1 / ξ : ℝ) *
      (1 + Filter.limsup (fun ε =>
        ((Real.log (1 / ε.1))⁻¹ : ℝ) *
          (ENNReal.ofReal (internalPointMedian d ξ ρ ε)).log) smallScale) = (Q : EReal) := by
  have he : (fun ε : Scale => ((Real.log (1 / ε.1))⁻¹ : ℝ) *
      (ENNReal.ofReal (internalPointMedian d ξ ρ ε)).log) =
      (fun ε => (normalizerLogRatio d ξ ρ ε : EReal)) := by
    funext ε
    rw [ENNReal.log_ofReal_of_pos (internalPointMedian_pos d ξ ρ ε)]
    simp only [normalizerLogRatio, div_eq_mul_inv, EReal.coe_mul]
    exact mul_comm _ _
  rw [he]
  refine ⟨upperDistanceExponent d ξ ρ, (upperDistanceExponent_source_formula d ξ ρ).symm, ?_⟩
  intro Q hQ
  apply EReal.coe_injective
  exact hQ.symm.trans (upperDistanceExponent_source_formula d ξ ρ).symm


/-- Restricting the scale carrier to `0 < ε < 1` preserves the exact approach-to-zero
filter. This is the carrier adapter for the extended-real statement draft. -/
theorem map_smallIntervalScales :
    Filter.map (fun ε : Ioo (0 : ℝ) 1 => (⟨ε.1, ε.2.1⟩ : Scale))
      (Filter.comap (fun ε : Ioo (0 : ℝ) 1 => ε.1) (𝓝[>] (0 : ℝ))) = smallScale := by
  apply Filter.map_injective (m := fun ε : Scale => ε.1) Subtype.val_injective
  rw [Filter.map_map, map_val_smallScale]
  change Filter.map (fun ε : Ioo (0 : ℝ) 1 => ε.1)
    (Filter.comap (fun ε : Ioo (0 : ℝ) 1 => ε.1) (𝓝[>] (0 : ℝ))) = 𝓝[>] (0 : ℝ)
  apply Filter.map_comap_of_mem
  rw [Subtype.range_coe_subtype]
  exact Ioo_mem_nhdsGT (by norm_num)

/-- The real upper-limit formula is unchanged when the frozen surface uses scales below
one. The denominator is strictly positive on this carrier. -/
theorem upperDistanceExponent_smallInterval_formula (d : Dimension) (ξ : ℝ)
    (ρ : Mollifier d.1) :
    upperDistanceExponent d ξ ρ = (1 / ξ) * (1 + Filter.limsup
      (fun ε : Ioo (0 : ℝ) 1 => Real.log (internalPointMedian d ξ ρ ⟨ε.1, ε.2.1⟩) /
        Real.log (1 / ε.1))
      (Filter.comap (fun ε : Ioo (0 : ℝ) 1 => ε.1) (𝓝[>] (0 : ℝ)))) := by
  unfold upperDistanceExponent
  rw [← map_smallIntervalScales, ← Filter.limsup_comp]
  rfl

/-- The parameter domain on which the paper defines `Q(ξ)`. -/
abbrev PositiveCoupling := {ξ : ℝ // 0 < ξ}

/-- Source-domain version of `Q(ξ)`, suitable for the frozen vocabulary. The algebraic
`upperDistanceExponent` above is used only at this strictly positive parameter. -/
def upperExponent (d : Dimension) (ξ : PositiveCoupling) (ρ : Mollifier d.1) : ℝ :=
  upperDistanceExponent d ξ.1 ρ

/-- The source-domain exponent equals the literal finite extended-real upper-limit formula. -/
theorem upperExponent_source_formula (d : Dimension) (ξ : PositiveCoupling)
    (ρ : Mollifier d.1) :
    (upperExponent d ξ ρ : EReal) = (1 / ξ.1 : ℝ) *
      (1 + Filter.limsup (fun ε => (normalizerLogRatio d ξ.1 ρ ε : EReal)) smallScale) :=
  upperDistanceExponent_source_formula d ξ.1 ρ

/-- Quantitative finiteness on the exact source parameter domain. -/
theorem exists_upperExponent_bounds (d : Dimension) (ρ : Mollifier d.1) :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : PositiveCoupling,
      1 / ξ.1 - A ≤ upperExponent d ξ ρ ∧ upperExponent d ξ ρ ≤ 1 / ξ.1 + A := by
  obtain ⟨A, hA, hbounds⟩ := exists_upperDistanceExponent_bounds d ρ
  exact ⟨A, hA, fun ξ => hbounds ξ.1 ξ.2⟩

end PositiveQMetric
