import PositiveQMetric.Prelim.E21LocalMean
import PositiveQMetric.Prelim.E21LinearMean
import HigherDimLFPP.Field.SupBounds

/-! The centered local supremum of the sharp field on an enlarged ball has
mean `O(log(b/a) + 1)`, with no contribution from the point variance
`log(1/a)`. This is the mean bound inside the proofs of
`sharp_field_local_exp_sup` and `sharp_field_enlarged_exp_sup`, exported for
the stationary field. Splitting at the enlarged radius `b` (when `b ≤ 1`): the
band `(b,1)` has bounded local mean, and the band `(a,b)` has variance `log(b/a)`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open HigherDimLFPP

namespace PositiveQMetric

/-- `E sup_{closedBall(g, R b)} H ≤ C (log(b/a) + 1)` for a sharp field at cutoff `a`. -/
theorem sharp_field_enlarged_sup_mean
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ 1 → a ≤ b →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H → ∀ g : Rd d,
      Integrable (fun ω => ⨆ z : closedBall g (R * b), H z ω) P ∧
        ∫ ω, (⨆ z : closedBall g (R * b), H z ω) ∂P ≤ C * (Real.log (b / a) + 1) := by
  obtain ⟨L₀, hL₀, hinc⟩ := exists_norm_bandVec_sub_sq_le hκ
  let L := L₀ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hinc' : ∀ a : ℝ, 0 < a → ∀ (b : ℝ) (z w : Rd d),
      ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro a ha b z w
    refine (hinc a ha b z w).trans ?_
    gcongr
    dsimp [L]
    linarith
  let c := (d : ℝ) * Real.log (2 * R + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  obtain ⟨C₀, hC₀, hmean⟩ := supMean_le_linear d L hc
  let D := Osc.blockConst d L R
  have hD : 0 ≤ D := Osc.blockConst_nonneg d hR
  let C := D + C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a b} ha ha1 hab {H} hH g => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  let v := Real.log (b / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hℓ : (d : ℝ) * Real.log (2 * (R * b) / a + 1) ≤ d * (v + 1) + c := by
    have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha hab hR
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [v, c]
    nlinarith [mul_le_mul_of_nonneg_left h hd]
  have hiH : Integrable (fun ω => ⨆ z : closedBall g (R * b), H z ω) P := by
    have h := (band_local_sup_mean hW ha hH hL.le (hinc' a ha 1) g
      (r := R * b / a) (by positivity)).1
    rw [div_mul_cancel₀ _ ha.ne'] at h
    exact h
  refine ⟨hiH, ?_⟩
  let K := closedBall g (R * b)
  let B := Osc.box g (R * b)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall g _)
  have : Nonempty K := ⟨⟨g, mem_closedBall_self (by positivity)⟩⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp (Osc.isCompact_box g _)
  have hKB : ∀ z : K, (z : Rd d) ∈ B := by
    intro z i
    have hn : ‖(z : Rd d) - g‖ ≤ R * b := by
      simpa only [K, mem_closedBall, dist_eq_norm] using z.property
    exact (show |z.val i - g i| ≤ ‖(z : Rd d) - g‖ from
      PiLp.norm_apply_le (z.val - g) i).trans hn
  have hCv : (D + C₀) * (v + 1) ≤ C * (v + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    dsimp [C]; linarith
  by_cases hb1 : b ≤ 1
  · obtain ⟨Hc, hHc⟩ := exists_isBandVersion hκ hW hb 1
    have hHf := SupB.sub_isBandVersion hκ hW ha hab hb1 hH hHc
    obtain ⟨hiF, _, _, _⟩ := SupB.bandSup_bounds hκ hW ha hab hHf hL (hinc' a ha b)
      (V := v + 1) (by linarith) (by change v ≤ v + 1; linarith) g
      (R := R * b) (by positivity) hℓ
    have hiC := band_local_sup_mean hW hb hHc hL.le (hinc' b hb 1) g hR
    have hsplit : ∀ ω, (⨆ z : K, H z ω) ≤
        (⨆ z : K, Hc z ω) + (⨆ z : B, H z ω - Hc z ω) := by
      intro ω
      have hbc : BddAbove (range fun z : K => Hc z ω) :=
        (isCompact_range ((hHc.continuous ω).comp continuous_subtype_val)).bddAbove
      have hbf : BddAbove (range fun z : B => H z ω - Hc z ω) :=
        (isCompact_range (((hH.continuous ω).sub (hHc.continuous ω)).comp
          continuous_subtype_val)).bddAbove
      refine ciSup_le fun z => ?_
      have h₁ := le_ciSup hbc z
      have h₂ := le_ciSup hbf (⟨z, hKB z⟩ : B)
      linarith
    have h := integral_mono hiH (hiC.1.add hiF.1) hsplit
    simp only [Pi.add_apply] at h
    rw [integral_add hiC.1 hiF.1] at h
    have hf := hiF.2.trans (hmean hv)
    have hc' := hiC.2
    change ∫ ω, (⨆ z : K, Hc z ω) ∂P ≤ D at hc'
    change ∫ ω, (⨆ z : K, H z ω) ∂P ≤ C * (v + 1)
    nlinarith [mul_nonneg hD hv]
  · have hbV : Real.log (1 / a) ≤ v + 1 := by
      have h : Real.log (1 / a) ≤ Real.log (b / a) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)
      change Real.log (1 / a) ≤ v + 1
      linarith
    obtain ⟨hbox, _, _, _⟩ := SupB.bandSup_bounds hκ hW ha ha1 hH hL (hinc' a ha 1)
      (V := v + 1) (by linarith) hbV g (R := R * b) (by positivity) hℓ
    have hsub : ∀ ω, (⨆ z : K, H z ω) ≤ ⨆ z : B, H z ω := by
      intro ω
      have hbound : BddAbove (range fun z : B => H z ω) :=
        (isCompact_range ((hH.continuous ω).comp continuous_subtype_val)).bddAbove
      exact ciSup_le fun z => le_ciSup hbound ⟨z, hKB z⟩
    have hm : ∫ ω, (⨆ z : K, H z ω) ∂P ≤ C₀ * (v + 1) :=
      (integral_mono hiH hbox.1 hsub).trans (hbox.2.trans (hmean hv))
    change ∫ ω, (⨆ z : K, H z ω) ∂P ≤ C * (v + 1)
    have : C₀ * (v + 1) ≤ (D + C₀) * (v + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_enlarged_sup_mean
