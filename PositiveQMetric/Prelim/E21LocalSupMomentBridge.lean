import PositiveQMetric.Prelim.E21LocalMomentAll
import PositiveQMetric.Prelim.E21StationaryLocalMoment

/-! Lemma 2.5(2), (2.13), for the sharp and the stationary convolution fields
together, in the box form of §4: at integer cutoffs `k`, on the box of radius
`A (1+k)^a 2^(-k)` about any center,
`E exp(u sup H_k), E exp(u sup X_k) ≤ C (1+k)^b 2^(u² k/2)`.

The conclusion is literally the body of `E21LocalSupMomentInput P H X`
(`PositiveQMetric/S04/Inputs.lean`) with `X k = stationaryField ρ k (Hfine ·)`.
The box lies in the Euclidean ball of radius `√d` times its radius
(`Osc.norm_sub_le_of_mem_box`), where (2.13) is proved. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal

namespace PositiveQMetric

/-- Passing from a Euclidean ball to the box it contains. -/
private theorem box_exp_sup_of_ball {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Space d → Ω → ℝ} (hYc : ∀ ω, Continuous fun z => Y z ω)
    (hYm : ∀ z, Measurable (Y z)) {u : ℝ} (hu : 0 ≤ u) (x : Space d) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : Real.sqrt d * r ≤ s) {B : ℝ}
    (hi : Integrable (fun ω => Real.exp (u * ⨆ z : closedBall x s, Y z ω)) P)
    (hle : ∫ ω, Real.exp (u * ⨆ z : closedBall x s, Y z ω) ∂P ≤ B) :
    Integrable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x r, Y z ω)) P ∧
      ∫ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x r, Y z ω) ∂P ≤ B := by
  let Bx := HigherDimLFPP.Osc.box x r
  let Kb := closedBall x s
  have : CompactSpace Bx := isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x r)
  have : Nonempty Bx := ⟨⟨x, fun _ => by simpa using hr⟩⟩
  have hsub : ∀ z : Bx, (z : Space d) ∈ Kb := by
    intro z
    rw [mem_closedBall, dist_eq_norm]
    exact (HigherDimLFPP.Osc.norm_sub_le_of_mem_box hr z.2).trans hrs
  have hbdd : ∀ ω, BddAbove (range fun z : Kb => Y z ω) := fun ω =>
    (isCompact_range (f := fun z : Kb => Y z ω)
      (by
        have : CompactSpace Kb := isCompact_iff_compactSpace.mp (isCompact_closedBall x s)
        exact (hYc ω).comp continuous_subtype_val)).bddAbove
  have hle_pt : ∀ ω, Real.exp (u * ⨆ z : Bx, Y z ω) ≤ Real.exp (u * ⨆ z : Kb, Y z ω) := by
    intro ω
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    exact ciSup_le fun z => le_ciSup (hbdd ω) ⟨z, hsub z⟩
  have hm : Measurable fun ω => ⨆ z : Bx, Y z ω := by
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Bx
    have hseq : (fun ω => ⨆ z : Bx, Y z ω) = fun ω => ⨆ k : ℕ, Y (q k) ω := by
      funext ω
      exact LQGMetric.SupTail.iSup_eq_iSup_seq (X := fun (z : Bx) ω => Y z ω)
        (fun ω => (hYc ω).comp continuous_subtype_val) hq ω
    rw [hseq]
    exact Measurable.iSup fun k => hYm (q k)
  have hiB : Integrable (fun ω => Real.exp (u * ⨆ z : Bx, Y z ω)) P := by
    refine hi.mono' ((hm.const_mul u).exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hle_pt ω
  exact ⟨hiB, (integral_mono hiB hi hle_pt).trans hle⟩

/-- (2.13) for both fields in the box form used by §4. -/
theorem local_sup_moment_sharp_stationary {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) {H : ℕ → Space d → Ω → ℝ}
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) :
    ∀ u : ℝ, 0 < u → ∀ A : ℝ, 0 < A → ∀ a : ℝ, 0 ≤ a →
      ∀ V : Set (Space d), Bornology.IsBounded V →
      ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ k : ℕ, ∀ x ∈ V,
        (Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
            (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω))) P ∧
          (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
            (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω)) ∂P) ≤
            C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2)) ∧
        (Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
            (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))),
              stationaryField ρ (k : ℝ≥0) (Hfine ω) z))) P ∧
          (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
            (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))),
              stationaryField ρ (k : ℝ≥0) (Hfine ω) z)) ∂P) ≤
            C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2)) := by
  intro u hu A hA a ha V _
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  obtain ⟨CH, hCH, hHb⟩ := sharp_field_enlarged_exp_sup K.2 (R := Real.sqrt d * A)
    (by positivity) hu
  obtain ⟨CX, hCX, hXb⟩ := stationary_field_enlarged_exp_sup K ρ (R := Real.sqrt d * A)
    (by positivity) hu
  let C' := max CH CX
  have hC' : 0 < C' := lt_of_lt_of_le hCH (le_max_left _ _)
  refine ⟨Real.exp C', C' * a + 1, Real.exp_pos _, by positivity, fun k x _ => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ 1 + k := by linarith
  let ε := dyadicScale (k : ℝ≥0)
  have hεv : ε.1 = (2 : ℝ) ^ (-(k : ℝ)) := by simp [ε, dyadicScale]
  have hε0 : 0 < ε.1 := ε.2
  have hε1 : ε.1 ≤ 1 := dyadicScale_le_one _
  let bk := (1 + (k : ℝ)) ^ a * ε.1
  have hpow1 : 1 ≤ (1 + (k : ℝ)) ^ a := Real.one_le_rpow hk1 ha
  have hab : ε.1 ≤ bk := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1 hε0.le
  let r := A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))
  have hr : 0 ≤ r := by positivity
  have hrs : Real.sqrt d * r ≤ Real.sqrt d * A * bk := by
    apply le_of_eq
    dsimp [r, bk]
    rw [hεv]
    ring
  have hlogb : Real.log (bk / ε.1) = a * Real.log (1 + k) := by
    rw [show bk / ε.1 = (1 + (k : ℝ)) ^ a from mul_div_cancel_right₀ _ hε0.ne',
      Real.log_rpow (by linarith)]
  have hloga : Real.log (1 / ε.1) = (k : ℝ) * Real.log 2 := by
    simpa using log_inv_dyadicScale (k : ℝ≥0)
  -- the common numerical bound
  have hnum : ∀ C₀ : ℝ, 0 < C₀ → C₀ ≤ C' →
      Real.exp (C₀ * (Real.log (bk / ε.1) + 1) + u ^ 2 * ((k : ℝ) * Real.log 2) / 2) ≤
        Real.exp C' * (1 + (k : ℝ)) ^ (C' * a + 1) * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2) := by
    intro C₀ hC₀ hC₀'
    rw [hlogb]
    have hlog1 : 0 ≤ Real.log (1 + k) := Real.log_nonneg hk1
    have e1 : (1 + (k : ℝ)) ^ (C' * a + 1) = Real.exp ((C' * a + 1) * Real.log (1 + k)) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    have e2 : (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2) = Real.exp (u ^ 2 * (k : ℝ) / 2 * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : C₀ * (a * Real.log (1 + k)) ≤ C' * a * Real.log (1 + k) := by
      have := mul_le_mul_of_nonneg_right hC₀' (mul_nonneg ha hlog1)
      linarith
    nlinarith
  constructor
  · obtain ⟨hi, he⟩ := hHb hW hε0 hε1 hab (hH k) x
    rw [hloga] at he
    have he' := he.trans (hnum CH hCH (le_max_left _ _))
    exact box_exp_sup_of_ball (hH k).continuous (hH k).measurable hu.le x hr hrs hi he'
  · obtain ⟨hi, he⟩ := hXb hW hF (k : ℝ≥0) hab x
    have hkc : (((k : ℝ≥0) : ℝ)) = (k : ℝ) := by simp
    rw [hkc] at he
    have he' := he.trans (hnum CX hCX (le_max_right _ _))
    exact box_exp_sup_of_ball (Y := fun z ω => stationaryField ρ (k : ℝ≥0) (Hfine ω) z)
      (fun ω => continuous_stationaryField ρ _ (Hfine ω))
      (fun z => (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const))
      hu.le x hr hrs hi he'

end PositiveQMetric

#print axioms PositiveQMetric.local_sup_moment_sharp_stationary
