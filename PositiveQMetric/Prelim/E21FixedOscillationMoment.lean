import PositiveQMetric.Prelim.E21WorkingOscillation
import PositiveQMetric.Prelim.E21TailMoment
import LQGMetric.Gaussian.SupTailField

/-! Lemma 2.5(3), last sentence, for the sharp field: with a fixed
enlargement `R` of the cutoff scale `2^(-m)`, the maximal oscillation over
all cells centered in a fixed working box has
`E exp(u O_m) ≤ exp(C sqrt(m+1) + C)`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open HigherDimLFPP

namespace PositiveQMetric

/-- Fixed-enlargement oscillation moment. The supremum ranges over every
center `x` of the working box `box x₀ S` and every pair of points of the
enlarged cell `box x (R 2^(-m))`; the constant is uniform over all white-noise
spaces, continuous versions, centers `x₀`, and real `m ≥ 0`. -/
theorem sharp_field_fixed_oscillation_exp_moment
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R S u : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {m : ℝ}, 0 ≤ m →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ ((2 : ℝ) ^ (-m)) 1 H →
      ∀ x₀ : Rd d,
      Integrable (fun ω => Real.exp (u * ⨆ p : {p : Rd d × Rd d × Rd d //
          p.1 ∈ Osc.box x₀ S ∧ p.2.1 ∈ Osc.box p.1 (R * (2 : ℝ) ^ (-m)) ∧
            p.2.2 ∈ Osc.box p.1 (R * (2 : ℝ) ^ (-m))},
          |H p.1.2.1 ω - H p.1.2.2 ω|)) P ∧
        ∫ ω, Real.exp (u * ⨆ p : {p : Rd d × Rd d × Rd d //
          p.1 ∈ Osc.box x₀ S ∧ p.2.1 ∈ Osc.box p.1 (R * (2 : ℝ) ^ (-m)) ∧
            p.2.2 ∈ Osc.box p.1 (R * (2 : ℝ) ^ (-m))},
          |H p.1.2.1 ω - H p.1.2.2 ω|) ∂P ≤
          Real.exp (C * Real.sqrt (m + 1) + C) := by
  obtain ⟨D, hD, hwork⟩ := sharp_field_working_oscillation_tail hκ hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k := (d : ℝ) * Real.log 2
  have hk : 0 ≤ k := mul_nonneg (Nat.cast_nonneg d) hlog2.le
  let c := (d : ℝ) * Real.log (2 * S + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  let X := k + c + Real.log 2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let C := 2 * u + u * (D + 1) + D * (u + 1) ^ 2 / 4 + u * Real.sqrt (D * X) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {m} hm {H} hH x₀ => ?_⟩
  have := hW.isProbabilityMeasure
  let a := (2 : ℝ) ^ (-m)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  let r := R * a
  have hr : 0 ≤ r := mul_nonneg hR ha.le
  let T := {p : Rd d × Rd d × Rd d //
    p.1 ∈ Osc.box x₀ S ∧ p.2.1 ∈ Osc.box p.1 r ∧ p.2.2 ∈ Osc.box p.1 r}
  let f : T → Ω → ℝ := fun p ω => |H p.1.2.1 ω - H p.1.2.2 ω|
  let O : Ω → ℝ := fun ω => ⨆ p : T, f p ω
  change Integrable (fun ω => Real.exp (u * O ω)) P ∧
    ∫ ω, Real.exp (u * O ω) ∂P ≤ Real.exp (C * Real.sqrt (m + 1) + C)
  have hT0 : Nonempty T := ⟨⟨(x₀, x₀, x₀), fun i => by simpa using hS,
    fun i => by simpa using hr, fun i => by simpa using hr⟩⟩
  -- every point of an enlarged cell lies in the box of radius `S + r`
  have hbig : ∀ p : T, p.1.2.1 ∈ Osc.box x₀ (S + r) ∧ p.1.2.2 ∈ Osc.box x₀ (S + r) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := p.2
    constructor
    · intro i
      have := abs_sub_le (p.1.2.1 i) (p.1.1 i) (x₀ i)
      linarith [h1 i, h2 i]
    · intro i
      have := abs_sub_le (p.1.2.2 i) (p.1.1 i) (x₀ i)
      linarith [h1 i, h3 i]
  have hcont : ∀ ω, Continuous fun p : T => f p ω := by
    intro ω
    exact (((hH.continuous ω).comp (continuous_subtype_val.snd.fst)).sub
      ((hH.continuous ω).comp (continuous_subtype_val.snd.snd))).abs
  have hbdd : ∀ ω, BddAbove (range fun p : T => f p ω) := by
    intro ω
    obtain ⟨B, hB⟩ := (Osc.isCompact_box x₀ (S + r)).exists_bound_of_continuousOn
      (hH.continuous ω).continuousOn
    refine ⟨B + B, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := hB _ (hbig p).1
    have h2 := hB _ (hbig p).2
    rw [Real.norm_eq_abs] at h1 h2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have : SeparableSpace T := inferInstance
  obtain ⟨q, hq⟩ := exists_dense_seq T
  have hOseq : O = fun ω => ⨆ n : ℕ, f (q n) ω := by
    funext ω
    exact LQGMetric.SupTail.iSup_eq_iSup_denseSeq (hcont ω) hq (hbdd ω)
  have hOm : Measurable O := by
    rw [hOseq]
    exact Measurable.iSup fun n => continuous_abs.measurable.comp
      ((hH.measurable _).sub (hH.measurable _))
  have hO0 : ∀ ω, 0 ≤ O ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  -- the Gaussian shift
  let Tm := Real.sqrt (D * (k * m + c + Real.log 2))
  have hTm : 0 ≤ Tm := Real.sqrt_nonneg _
  let M := D + Tm + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV : 0 < D / 2 := by positivity
  have hloga : Real.log (1 / a) = m * Real.log 2 := by
    rw [one_div, Real.log_inv]
    dsimp [a]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  have hcard : ((Osc.grid x₀ S a).card : ℝ) ≤ Real.exp (k * m + c) := by
    have hcardpos : 0 < ((Osc.grid x₀ S a).card : ℝ) := by
      have := Osc.one_le_card_grid x₀ S a
      exact_mod_cast (by omega : 0 < (Osc.grid x₀ S a).card)
    rw [← Real.exp_log hcardpos]
    apply Real.exp_le_exp.mpr
    have h₁ := SupB.log_card_grid_le x₀ hS ha
    have h₂ := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha ha1 hS
    simp only [mul_one] at h₂
    rw [hloga] at h₂
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [k, c]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hd]
  have htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | M + t ≤ O ω} ≤ 2 * Real.exp (-t ^ 2 / (2 * (D / 2))) := by
    intro t ht
    have hp := hwork hW ha le_rfl ha1 hH x₀ hS (t := Tm + t) (by positivity)
    rw [div_self ha.ne', Real.log_one, zero_add, mul_one] at hp
    have hsub : {ω | M + t ≤ O ω} ⊆
        {ω | ∃ x ∈ Osc.box x₀ S, ∃ z ∈ Osc.box x (R * a), ∃ w ∈ Osc.box x (R * a),
          D + (Tm + t) < |H z ω - H w ω|} := by
      intro ω hω
      have hlt : D + (Tm + t) < O ω := by
        have : D + (Tm + t) < M + t := by dsimp [M]; linarith
        exact this.trans_le hω
      obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨p.1.1, p.2.1, p.1.2.1, p.2.2.1, p.1.2.2, p.2.2.2, hp⟩
    have hbound : ((Osc.grid x₀ S a).card : ℝ) *
        (4 * Real.exp (-(Tm + t) ^ 2 / D)) ≤ 2 * Real.exp (-t ^ 2 / (2 * (D / 2))) := by
      have hT2 : Tm ^ 2 = D * (k * m + c + Real.log 2) :=
        Real.sq_sqrt (by have := mul_nonneg hk hm; positivity)
      have hexp : -(Tm + t) ^ 2 / D ≤ -(k * m + c) - Real.log 2 - t ^ 2 / D := by
        have h1 : Tm ^ 2 / D = k * m + c + Real.log 2 := by
          rw [hT2]; field_simp
        have h2 : -(Tm + t) ^ 2 / D = -(Tm ^ 2 / D) - 2 * Tm * t / D - t ^ 2 / D := by
          field_simp; ring
        rw [h2, h1]
        have : 0 ≤ 2 * Tm * t / D := by positivity
        linarith
      calc
        _ ≤ Real.exp (k * m + c) * (4 * Real.exp (-(k * m + c) - Real.log 2 - t ^ 2 / D)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
            (by norm_num)) (by positivity) (by positivity)
        _ = 2 * Real.exp (-t ^ 2 / (2 * (D / 2))) := by
          have hsplit : Real.exp (-(k * m + c) - Real.log 2 - t ^ 2 / D) =
              Real.exp (-(k * m + c)) * Real.exp (-Real.log 2) *
                Real.exp (-t ^ 2 / (2 * (D / 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            field_simp
            ring
          rw [hsplit, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2),
            Real.exp_neg (k * m + c)]
          have hpos : Real.exp (k * m + c) ≠ 0 := (Real.exp_pos _).ne'
          field_simp
          ring
    calc
      P.real {ω | M + t ≤ O ω} ≤ P.real {ω | ∃ x ∈ Osc.box x₀ S, ∃ z ∈ Osc.box x (R * a),
          ∃ w ∈ Osc.box x (R * a), D + (Tm + t) < |H z ω - H w ω|} :=
        measureReal_mono hsub
      _ ≤ ((Osc.grid x₀ S a).card : ℝ) * (4 * Real.exp (-(Tm + t) ^ 2 / D)) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hp
      _ ≤ _ := hbound
  obtain ⟨hi, he⟩ := exp_moment_of_gaussian_upper_tail hO0 hOm.aemeasurable hM hV hu htail
  refine ⟨hi, he.trans ?_⟩
  have hTmle : Tm ≤ Real.sqrt (D * X) * Real.sqrt (m + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : k * m ≤ k * (m + 1) := mul_le_mul_of_nonneg_left (by linarith) hk
    have h2 : c ≤ c * (m + 1) := le_mul_of_one_le_right hc (by linarith)
    have h3 : Real.log 2 ≤ Real.log 2 * (m + 1) := le_mul_of_one_le_right hlog2.le (by linarith)
    have : k * m + c + Real.log 2 ≤ X * (m + 1) := by dsimp [X]; nlinarith
    calc D * (k * m + c + Real.log 2) ≤ D * (X * (m + 1)) :=
          mul_le_mul_of_nonneg_left this hD.le
      _ = D * X * (m + 1) := by ring
  have hs1 : 1 ≤ Real.sqrt (m + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m + 1 by linarith)
  calc
    (1 + 2 * u) * Real.exp (u * M + D / 2 * (u + 1) ^ 2 / 2) ≤
        Real.exp (2 * u) * Real.exp (u * M + D / 2 * (u + 1) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * u)]) (by positivity)
    _ = Real.exp (2 * u + (u * M + D / 2 * (u + 1) ^ 2 / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * Real.sqrt (m + 1) + C) := by
      apply Real.exp_le_exp.mpr
      have huT := mul_le_mul_of_nonneg_left hTmle hu.le
      have hsq : 0 ≤ Real.sqrt (D * X) := Real.sqrt_nonneg _
      have hrest : 0 ≤ 2 * u + u * (D + 1) + D * (u + 1) ^ 2 / 4 + 1 := by positivity
      have hCs : (2 * u + u * (D + 1) + D * (u + 1) ^ 2 / 4 + 1) ≤
          (2 * u + u * (D + 1) + D * (u + 1) ^ 2 / 4 + 1) * Real.sqrt (m + 1) :=
        le_mul_of_one_le_right hrest hs1
      dsimp [M, C]
      nlinarith [mul_nonneg hu.le hsq]

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_fixed_oscillation_exp_moment
