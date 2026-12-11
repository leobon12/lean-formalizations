import PositiveQMetric.Prelim.E21LocalMoment

/-! Local moments for every enlargement radius, including radii exceeding
the upper cutoff. This is the radius/cutoff form of (2.13). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open HigherDimLFPP

namespace PositiveQMetric

/-- Local moments on a ball of radius `R*b`, for any `b ≥ a`. -/
theorem sharp_field_enlarged_exp_sup
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ 1 → a ≤ b →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H → ∀ g : Rd d,
      Integrable (fun ω => Real.exp (u * (⨆ z : closedBall g (R * b), H z ω))) P ∧
        ∫ ω, Real.exp (u * (⨆ z : closedBall g (R * b), H z ω)) ∂P ≤
          Real.exp (C * (Real.log (b / a) + 1) + u ^ 2 * Real.log (1 / a) / 2) := by
  obtain ⟨C₁, hC₁, hsmall⟩ := sharp_field_local_exp_sup hκ hR hu
  obtain ⟨L₀, hL₀, hinc⟩ := exists_norm_bandVec_sub_sq_le hκ
  let L := L₀ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  let c := (d : ℝ) * Real.log (2 * R + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  obtain ⟨C₀, hC₀, hmean⟩ := supMean_le_linear d L hc
  let C := max C₁ (u * C₀) + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_left C₁ (u * C₀)]
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a b} ha ha1 hab {H} hH g => ?_⟩
  let v := Real.log (b / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr hab)
  by_cases hb1 : b ≤ 1
  · obtain ⟨hi, he⟩ := hsmall hW ha hab hb1 hH g
    refine ⟨hi, he.trans (Real.exp_le_exp.mpr ?_)⟩
    have hCC : C₁ ≤ C := by dsimp [C]; linarith [le_max_left C₁ (u * C₀)]
    exact add_le_add (mul_le_mul_of_nonneg_right hCC (by linarith : 0 ≤ v + 1)) le_rfl
  have hb : 0 < b := ha.trans_le hab
  have hbV : Real.log (1 / a) ≤ v + 1 := by
    have h : Real.log (1 / a) ≤ Real.log (b / a) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)
    change Real.log (1 / a) ≤ v + 1
    linarith
  have hℓ : (d : ℝ) * Real.log (2 * (R * b) / a + 1) ≤ d * (v + 1) + c := by
    have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha hab hR
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [v, c]
    nlinarith [mul_le_mul_of_nonneg_left h hd]
  have hinc' : ∀ z w : Rd d,
      ‖bandVec κ a 1 z - bandVec κ a 1 w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    refine (hinc a ha 1 z w).trans ?_
    gcongr
    dsimp [L]
    linarith
  obtain ⟨hbox, _, _, _⟩ := SupB.bandSup_bounds hκ hW ha ha1 hH hL hinc'
    (V := v + 1) (by linarith) hbV g (R := R * b) (by positivity) hℓ
  have hiH : Integrable (fun ω => ⨆ z : closedBall g (R * b), H z ω) P := by
    have h := (band_local_sup_mean hW ha hH hL.le hinc' g
      (r := R * b / a) (by positivity)).1
    rw [div_mul_cancel₀ _ ha.ne'] at h
    exact h
  let K := closedBall g (R * b)
  let B := Osc.box g (R * b)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall g _)
  have : Nonempty K := ⟨⟨g, mem_closedBall_self (by positivity)⟩⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp (Osc.isCompact_box g _)
  have hsub : ∀ ω, (⨆ z : K, H z ω) ≤ ⨆ z : B, H z ω := by
    intro ω
    have hbound : BddAbove (range fun z : B => H z ω) :=
      (isCompact_range ((hH.continuous ω).comp continuous_subtype_val)).bddAbove
    refine ciSup_le fun z => le_ciSup hbound ⟨z, fun i => ?_⟩
    have hz : ‖(z : Rd d) - g‖ ≤ R * b := by
      simpa only [K, mem_closedBall, dist_eq_norm] using z.property
    exact (show |z.val i - g i| ≤ ‖(z : Rd d) - g‖ from
      PiLp.norm_apply_le (z.val - g) i).trans hz
  have hm : ∫ ω, (⨆ z : K, H z ω) ∂P ≤ C₀ * (v + 1) :=
    (integral_mono hiH hbox.1 hsub).trans (hbox.2.trans (hmean hv))
  have hvar : ∀ z : K, Var[H z; P] ≤ (Real.sqrt (Real.log (1 / a))) ^ 2 := by
    intro z
    have hlog := Real.log_nonneg ((one_le_div ha).mpr ha1)
    rw [Real.sq_sqrt hlog, (hH.hasLaw_log hW hκ ha ha1 z).variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ hlog]
  obtain ⟨hi, he⟩ := gaussian_sup_exp_moment
    ((hH.isGaussianProcess hW).comp_right (fun z : K => z.val))
    (fun z => hH.integral_eq_zero hW z)
    (fun ω => (hH.continuous ω).comp continuous_subtype_val) hiH
    (Real.sqrt_nonneg _) hvar hu.le
  refine ⟨hi, he.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Real.sq_sqrt (Real.log_nonneg ((one_le_div ha).mpr ha1))]
  change u * (∫ ω, (⨆ z : K, H z ω) ∂P) + u ^ 2 * Real.log (1 / a) / 2 ≤
    C * (v + 1) + u ^ 2 * Real.log (1 / a) / 2
  have hmul := mul_le_mul_of_nonneg_left hm hu.le
  have hCC : u * C₀ ≤ C := by dsimp [C]; linarith [le_max_right C₁ (u * C₀)]
  nlinarith [mul_le_mul_of_nonneg_right hCC (by linarith : 0 ≤ v + 1)]

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_enlarged_exp_sup
