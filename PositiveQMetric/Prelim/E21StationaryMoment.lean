import PositiveQMetric.Prelim.E21GlobalMoment
import PositiveQMetric.Prelim.E21StationaryVariance
import PositiveQMetric.Prelim.E21StationaryIncrement
import PositiveQMetric.Field.Fine
import PositiveQMetric.Field.Stationary
import LQGMetric.Gaussian.SupTailField

/-! Lemma 2.5(1) for the stationary convolution field `X_t = H_{0,∞} * ρ_{2^-t}`
of F-0 (`stationaryField`, paired from an actual fine version of the noise).

Both kernel estimates of the convolution integrand are proved:
point variance (`convolutionVector_norm_sq_le`) and increments
(`convolutionVector_sub_norm_sq_le`). The conclusion is literally the body of
`E21StationaryCompactSupInput` (`PositiveQMetric/S04/Inputs.lean`), for every
fine version of the noise. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal

namespace PositiveQMetric

/-- Exponential moments of the absolute supremum of the stationary
convolution field on every bounded set grow at most exponentially in the
integer cutoff `n`. -/
theorem stationary_field_exp_sup_abs
    {d : ℕ} [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    ∀ V : Set (Space d), Bornology.IsBounded V → ∀ u : ℝ, 0 < u →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Integrable (fun ω => Real.exp
          (u * (⨆ z : V, |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|))) P ∧
        (∫ ω, Real.exp (u * (⨆ z : V,
          |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|)) ∂P) ≤
            Real.exp (C * ((n : ℝ) + 1)) := by
  intro V hV u hu
  have := hW.isProbabilityMeasure
  obtain ⟨L, hL, hinc0⟩ := convolutionVector_sub_norm_sq_le K ρ
  have hinc : ∀ (t : ℝ≥0) (z w : Space d),
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z -
          convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) w‖ ^ 2 ≤
        L * ‖z - w‖ ^ 2 / (dyadicScale t).1 ^ 2 := fun t =>
    hinc0 (dyadicScale t) (dyadicScale_le_one t)
  obtain ⟨Cv, hCv, hvar0⟩ := convolutionVector_norm_sq_le K ρ
  let V₀ := max Cv 1
  have hV₀ : 0 < V₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hvar : ∀ (t : ℝ≥0) (z : Space d),
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z‖ ^ 2 ≤
        V₀ * ((t : ℝ) * Real.log 2 + 1) := by
    intro t z
    have h := hvar0 ⟨1, zero_lt_one⟩ (dyadicScale t) (dyadicScale_le_one t) z
    rw [log_inv_dyadicScale] at h
    have ht : 0 ≤ (t : ℝ) * Real.log 2 := mul_nonneg t.2 (Real.log_pos one_lt_two).le
    have h1 : Cv ≤ V₀ := le_max_left _ _
    have h2 : 1 ≤ V₀ := le_max_right _ _
    nlinarith
  obtain ⟨r, hr⟩ := hV.subset_closedBall (0 : Space d)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hVbox : V ⊆ HigherDimLFPP.Osc.box 0 R := by
    intro z hz i
    have h1 := hr hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at h2
    simp only [PiLp.zero_apply, sub_zero]
    exact h2.trans (h1.trans (le_max_left _ _))
  obtain ⟨C, hC, hglob⟩ := isonormal_field_global_exp_sup_abs (d := d) hL hV₀ hR hu
  refine ⟨C, hC, fun n => ?_⟩
  let t : ℝ≥0 := n
  let a := (dyadicScale t).1
  have ha : 0 < a := (dyadicScale t).2
  have ha1 : a ≤ 1 := dyadicScale_le_one t
  let v := convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t)
  let X : Space d → Ω → ℝ := fun z ω => stationaryField ρ t (Hfine ω) z
  have hloga : Real.log (1 / a) = (n : ℝ) * Real.log 2 := by
    simpa [t] using log_inv_dyadicScale t
  have hvV : ∀ z, ‖v z‖ ^ 2 ≤ V₀ * (Real.log (1 / a) + 1) := by
    intro z
    rw [hloga]
    simpa [t] using hvar t z
  have hXc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    continuous_stationaryField ρ t (Hfine ω)
  have hXm : ∀ z, Measurable (X z) := fun z =>
    (measurable_stationaryField ρ t).comp (hF.measurable.prodMk measurable_const)
  have hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    have h := hF.ae_pairing φ
    rwa [fineVector_eq_wnsFine] at h
  have hX : ∀ z, X z =ᵐ[P] W (v z) := fun z =>
    stationaryField_ae_eq_integral K ρ t hp z
  obtain ⟨hi, he⟩ := hglob hW ha ha1 v hvV (hinc t) X hXc hXm hX 0
  -- pathwise comparison of the supremum over `V` with the supremum over the box
  have hbox : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 R)
  have hbdd : ∀ ω, BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) R => |X z ω|) :=
    fun ω => (isCompact_range ((hXc ω).comp continuous_subtype_val).abs).bddAbove
  have hle : ∀ ω, (⨆ z : V, |X z ω|) ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X z ω| := by
    intro ω
    rcases isEmpty_or_nonempty V with hVe | hVe
    · rw [Real.iSup_of_isEmpty]
      exact Real.iSup_nonneg fun _ => abs_nonneg _
    · exact ciSup_le fun z => le_ciSup (f := fun z : HigherDimLFPP.Osc.box (0 : Space d) R => |X z ω|)
        (hbdd ω) ⟨z.1, hVbox z.2⟩
  have hVm : Measurable fun ω => ⨆ z : V, |X z ω| := by
    rcases isEmpty_or_nonempty V with hVe | hVe
    · simp only [Real.iSup_of_isEmpty]
      exact measurable_const
    · obtain ⟨q, hq⟩ := exists_dense_seq V
      have hseq : (fun ω => ⨆ z : V, |X z ω|) = fun ω => ⨆ k : ℕ, |X (q k) ω| := by
        funext ω
        refine LQGMetric.SupTail.iSup_eq_iSup_denseSeq
          ((hXc ω).comp continuous_subtype_val).abs hq ?_
        obtain ⟨B, hB⟩ := hbdd ω
        refine ⟨B, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact hB ⟨⟨z.1, hVbox z.2⟩, rfl⟩
      rw [hseq]
      exact Measurable.iSup fun k => continuous_abs.measurable.comp (hXm (q k))
  have hexp_le : ∀ ω, Real.exp (u * ⨆ z : V, |X z ω|) ≤
      Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X z ω|) := fun ω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle ω) hu.le)
  have hiV : Integrable (fun ω => Real.exp (u * ⨆ z : V, |X z ω|)) P := by
    refine hi.mono' ((hVm.const_mul u).exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hexp_le ω
  refine ⟨hiV, ?_⟩
  calc
    _ ≤ ∫ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X z ω|) ∂P :=
      integral_mono hiV hi hexp_le
    _ ≤ Real.exp (C * (Real.log (1 / a) + 1)) := he
    _ ≤ Real.exp (C * ((n : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [hloga]
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.stationary_field_exp_sup_abs
