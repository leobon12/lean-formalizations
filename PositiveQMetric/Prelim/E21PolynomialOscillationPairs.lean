import PositiveQMetric.Prelim.E21PolynomialOscillation
import HigherDimLFPP.Exist.Discretize

/-! Equation (2.14) for the sharp field, in the pair form used by §7:
measurability of the oscillation event and its tail along integer cutoffs.
The conclusion is literally the body of `E21PolynomialOscillationInput`
(`PositiveQMetric/S07/Inputs.lean`), with `rscale m` unfolded to its
definition `(2 : ℝ)⁻¹ ^ m`; this file does not import the consumer. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open HigherDimLFPP

namespace PositiveQMetric

/-- (2.14), pair form: for a family of continuous sharp versions `H m` at
the integer cutoffs `2^(-m)`, every pair of points of a fixed cube at
distance at most `A (1+m)^b 2^(-m)` has increment at most `t m`, except on a
measurable event of probability `C exp(-c m² / log(m+2))`, for large `m`. -/
theorem sharp_field_polynomial_oscillation_pairs
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {H : ℕ → Rd d → Ω → ℝ}
    (hH : ∀ m : ℕ, IsBandVersion P W κ ((2 : ℝ) ^ (-(m : ℝ))) 1 (H m)) :
    ∀ R A b : ℝ, 0 < R → 0 < A → 0 ≤ b → ∀ t : ℝ, 0 < t →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
        MeasurableSet {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
          ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R,
            ‖x - y‖ ≤ A * (1 + (m : ℝ)) ^ b * (2 : ℝ)⁻¹ ^ m ∧
            t * m < |H m x ω - H m y ω|} ∧
        P {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
          ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R,
            ‖x - y‖ ≤ A * (1 + (m : ℝ)) ^ b * (2 : ℝ)⁻¹ ^ m ∧
            t * m < |H m x ω - H m y ω|} ≤
          ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log (m + 2))) := by
  intro R A b hR hA hb t ht
  obtain ⟨C, c, hC, hc, hev⟩ := sharp_field_polynomial_oscillation_tail hκ
    (R := A) (S := R) (A := b) (δ := t) hA.le hR.le hb ht 0
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨C, c, hC, hc, ⌈M⌉₊, fun m hm => ?_⟩
  have hmM : M ≤ (m : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hm)
  let r := A * (1 + (m : ℝ)) ^ b * (2 : ℝ)⁻¹ ^ m
  have hr0 : 0 ≤ r := by positivity
  have hr : r = A * ((1 + (m : ℝ)) ^ b * (2 : ℝ) ^ (-(m : ℝ))) := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    ring
  constructor
  · -- measurability through a dense sequence of admissible pairs
    let S := {p : Rd d × Rd d | p.1 ∈ HigherDimLFPP.DGZ.cbox 0 R ∧
      p.2 ∈ HigherDimLFPP.DGZ.cbox 0 R ∧ ‖p.1 - p.2‖ ≤ r}
    have hS0 : Nonempty S := ⟨⟨(0, 0), fun i => by simpa using hR.le,
      fun i => by simpa using hR.le, by simpa using hr0⟩⟩
    obtain ⟨q, hq⟩ := exists_dense_seq S
    have hset : {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R, ‖x - y‖ ≤ r ∧
          t * m < |H m x ω - H m y ω|} =
        ⋃ n : ℕ, {ω | t * m < |H m (q n).1.1 ω - H m (q n).1.2 ω|} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨x, hx, y, hy, hxy, hlt⟩
        have hcont : Continuous fun p : S => |H m p.1.1 ω - H m p.1.2 ω| :=
          ((((hH m).continuous ω).comp continuous_subtype_val.fst).sub
            (((hH m).continuous ω).comp continuous_subtype_val.snd)).abs
        obtain ⟨n, hn⟩ := hq.exists_mem_open (isOpen_lt continuous_const hcont)
          ⟨⟨(x, y), hx, hy, hxy⟩, hlt⟩
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨(q n).1.1, (q n).2.1, (q n).1.2, (q n).2.2.1, (q n).2.2.2, hn⟩
    change MeasurableSet {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R, ‖x - y‖ ≤ r ∧
          t * m < |H m x ω - H m y ω|}
    rw [hset]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (((hH m).measurable _).sub ((hH m).measurable _)))
  · have hsub : {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R, ‖x - y‖ ≤ r ∧
          t * m < |H m x ω - H m y ω|} ⊆
        {ω | ∃ x ∈ Osc.box 0 R,
          ∃ z ∈ Osc.box x (A * ((1 + (m : ℝ)) ^ b * (2 : ℝ) ^ (-(m : ℝ)))),
          ∃ w ∈ Osc.box x (A * ((1 + (m : ℝ)) ^ b * (2 : ℝ) ^ (-(m : ℝ)))),
          t * m < |H m z ω - H m w ω|} := by
      rintro ω ⟨x, hx, y, hy, hxy, hlt⟩
      refine ⟨x, hx, x, fun i => ?_, y, fun i => ?_, hlt⟩
      · rw [sub_self, abs_zero, ← hr]
        exact hr0
      · rw [← hr]
        have h := PiLp.norm_apply_le (y - x) i
        rw [PiLp.sub_apply, Real.norm_eq_abs, norm_sub_rev] at h
        exact h.trans hxy
    exact (measure_mono hsub).trans (hM m hmM hW (hH m))

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_polynomial_oscillation_pairs
