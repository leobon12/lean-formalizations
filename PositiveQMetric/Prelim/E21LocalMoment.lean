import PositiveQMetric.Prelim.E21SupMoment
import PositiveQMetric.Prelim.E21LocalMean
import PositiveQMetric.Prelim.E21LinearMean
import HigherDimLFPP.Field.Version
import HigherDimLFPP.Field.SupBounds

/-! The sharper local Gaussian moment estimate of Lemma 2.5(2), in
radius/cutoff variables. For radius `R*b` and `a ≤ b ≤ 1`, the extra
factor is a power of `b/a`, while the exact point-variance factor is
`exp(u² log(1/a)/2)`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open HigherDimLFPP

namespace PositiveQMetric

/-- Sharp local exponential moments. The logarithmic-width form becomes
(2.13) for a polynomial enlargement `b/a = C (1+m)^A`. -/
theorem sharp_field_local_exp_sup
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H → ∀ g : Rd d,
      Integrable (fun ω => Real.exp (u * (⨆ z : closedBall g (R * b), H z ω))) P ∧
        ∫ ω, Real.exp (u * (⨆ z : closedBall g (R * b), H z ω)) ∂P ≤
          Real.exp (C * (Real.log (b / a) + 1) + u ^ 2 * Real.log (1 / a) / 2) := by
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
  let C := u * (D + C₀) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a b} ha hab hb1 {H} hH g => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have ha1 : a ≤ 1 := hab.trans hb1
  let v := Real.log (b / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hℓ : (d : ℝ) * Real.log (2 * (R * b) / a + 1) ≤ d * (v + 1) + c := by
    have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha hab hR
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [v, c]
    nlinarith [mul_le_mul_of_nonneg_left h hd]
  obtain ⟨Hc, hHc⟩ := exists_isBandVersion hκ hW hb 1
  have hHf := SupB.sub_isBandVersion hκ hW ha hab hb1 hH hHc
  obtain ⟨hiF, _, _, _⟩ := SupB.bandSup_bounds hκ hW ha hab hHf hL (hinc' a ha b)
    (V := v + 1) (by linarith) (by change v ≤ v + 1; linarith) g
    (R := R * b) (by positivity) hℓ
  have hiC := band_local_sup_mean hW hb hHc hL.le (hinc' b hb 1) g hR
  have hradius : (R * b / a) * a = R * b := div_mul_cancel₀ _ ha.ne'
  have hiH : Integrable (fun ω => ⨆ z : closedBall g (R * b), H z ω) P := by
    have h := (band_local_sup_mean hW ha hH hL.le (hinc' a ha 1) g
      (r := R * b / a) (by positivity)).1
    rw [hradius] at h
    exact h
  let K := closedBall g (R * b)
  let B := Osc.box g (R * b)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall g _)
  have : Nonempty K := ⟨⟨g, mem_closedBall_self (by positivity)⟩⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp (Osc.isCompact_box g _)
  have : Nonempty B := ⟨⟨g, fun _ => by simpa using (mul_nonneg hR hb.le)⟩⟩
  have hsplit : ∀ ω, (⨆ z : K, H z ω) ≤
      (⨆ z : K, Hc z ω) + (⨆ z : B, H z ω - Hc z ω) := by
    intro ω
    have hbc : BddAbove (range fun z : K => Hc z ω) :=
      (isCompact_range ((hHc.continuous ω).comp continuous_subtype_val)).bddAbove
    have hbf : BddAbove (range fun z : B => H z ω - Hc z ω) :=
      (isCompact_range (((hH.continuous ω).sub (hHc.continuous ω)).comp
        continuous_subtype_val)).bddAbove
    refine ciSup_le fun z => ?_
    have hz : (z : Rd d) ∈ B := by
      intro i
      have hn : ‖(z : Rd d) - g‖ ≤ R * b := by
        simpa only [K, mem_closedBall, dist_eq_norm] using z.property
      exact (show |z.val i - g i| ≤ ‖(z : Rd d) - g‖ from
        PiLp.norm_apply_le (z.val - g) i).trans hn
    have h₁ := le_ciSup hbc z
    have h₂ := le_ciSup hbf (⟨z, hz⟩ : B)
    linarith
  have hmH : ∫ ω, (⨆ z : K, H z ω) ∂P ≤ (D + C₀) * (v + 1) := by
    have h := integral_mono hiH (hiC.1.add hiF.1) hsplit
    simp only [Pi.add_apply] at h
    rw [integral_add hiC.1 hiF.1] at h
    have hf := hiF.2.trans (hmean hv)
    have hc' := hiC.2
    change ∫ ω, (⨆ z : K, Hc z ω) ∂P ≤ D at hc'
    nlinarith [mul_nonneg hD hv]
  have hXg : IsGaussianProcess (fun z : K => H z) P :=
    (hH.isGaussianProcess hW).comp_right Subtype.val
  have hvar : ∀ z : K, Var[H z; P] ≤ (Real.sqrt (Real.log (1 / a))) ^ 2 := by
    intro z
    have hlog := Real.log_nonneg ((one_le_div ha).mpr ha1)
    rw [Real.sq_sqrt hlog, (hH.hasLaw_log hW hκ ha ha1 z).variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ hlog]
  obtain ⟨hi, he⟩ := gaussian_sup_exp_moment hXg (fun z => hH.integral_eq_zero hW z)
    (fun ω => (hH.continuous ω).comp continuous_subtype_val) hiH
    (Real.sqrt_nonneg _) hvar hu.le
  refine ⟨hi, he.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Real.sq_sqrt (Real.log_nonneg ((one_le_div ha).mpr ha1))]
  have hmul := mul_le_mul_of_nonneg_left hmH hu.le
  dsimp [C]
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_local_exp_sup
