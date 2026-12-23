import NonposCharge.Proofs.S11ConReg
import NonposCharge.Proofs.S11Win
import NonposCharge.Proofs.S11Mar

/-!
# `prop:contract`, part 3: a typical outcome is good (Step 1)

Windows of type `(0,ω)` have the law of the triple under `P_ω` (`le_windowLaw_zero`). So Lemma 11.3 (c), (d) with `b = 0`, `B = 1` and the Borel-Cantelli lemma give (R1) and (R2); (R3) is Lemma 11.4.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con

variable {d : ℕ}

/-- The Borel-Cantelli lemma for bounds `2^{-J}`, `J ≥ J₀`. -/
theorem ae_eventually_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : ℕ → Set Ω} {J₀ : ℕ}
    (h : ∀ J : ℕ, J₀ ≤ J → μ (S J) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(J : ℝ)))) : ∀ᵐ x ∂μ, ∃ J₁ : ℕ, ∀ J : ℕ, J₁ ≤ J → x ∉ S J := by
  have h1 : ∀ J : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(J : ℝ))) = (2⁻¹ : ℝ≥0∞) ^ J := fun J => by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h2 : ∑' J, μ (S (J + J₀)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' J : ℕ, (2⁻¹ : ℝ≥0∞) ^ J) ?_ (ENNReal.tsum_le_tsum fun J => ?_)
    · rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top
    · refine (h _ (Nat.le_add_left _ _)).trans ?_
      rw [h1]
      exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (Nat.le_add_right _ _)
  filter_upwards [ae_eventually_notMem h2] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  refine ⟨N + J₀, fun J hJ => ?_⟩
  have := hN (J - J₀) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

theorem coarseC_zero (V : A.Field K ω) (p : Triple d) : V.coarseC 0 p = 0 := by
  refine ContinuousMap.ext fun x => ?_
  have h0 : ∀ x : Space d, V.1.H 0 ((0 : ℕ) : ℝ) x p = 0 := fun x => by simpa using V.1.band_self 0 x p
  rw [ScaleData.Field.coarseC_apply, h0, h0, sub_self]; rfl

/-- Outer measures for windows of type `(0,ω)`: `c = 0`. -/
theorem le_windowLaw_zero (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (S : Set (C(Space d, ℝ) × Triple d)) :
    A.law ω {q | ((0 : C(Space d, ℝ)), q) ∈ S} ≤ V.windowLaw 0 S := by
  have := hA.isProbabilityMeasure ω
  have h1 : V.coarseC 0 = fun _ => (0 : C(Space d, ℝ)) := funext fun p => coarseC_zero V p
  rw [ScaleData.Field.windowLaw, h1, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
  exact Measure.le_map_apply measurable_prodMk_left.aemeasurable S

/-- **Step 1**: a typical outcome is good. -/
theorem ae_good [MeasurableSpace O] {Pi : Measure O} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    (hne : IsUnequal A Pi) :
    ∃ (C₇ : ℝ) (L₃ : ℕ), 1 ≤ C₇ ∧ ∀ᵐ ω ∂Pi, ∀ V : A.Field K ω, ∀ᵐ p ∂A.law ω, IsGood ξ (charge K ξ) C₇ (A.kD · ω) (V.1.levels p) p.2.1 p.2.2 L₃ := by
  have hA := hS.toIsScaleFamily
  obtain ⟨⟨G, hG, -, -, hc, -⟩, C₇, hC₇, G', hG', hlow⟩ := window_properties hd hξ hq hS hN
  obtain ⟨L₃, Js, hc⟩ := hc (1 / 5) (by norm_num) 1
  obtain ⟨JB, hlow⟩ := hlow 1 le_rfl
  refine ⟨C₇, L₃, hC₇, ?_⟩
  filter_upwards [hG, hG', hN, marks_everywhere hd hξ hq hS hN hne] with ω h1 h2 h3 h4 V
  have b1 := ae_eventually_of_bound fun J hJ => (le_windowLaw_zero hA V _).trans ((hc ω h1 V 0 J hJ).trans_eq (by rw [one_mul]))
  have b2 := ae_eventually_of_bound fun J hJ => (le_windowLaw_zero hA V _).trans ((hlow J hJ ω h2 V 0).trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by have : (0 : ℝ) ≤ J := Nat.cast_nonneg _; linarith : -((1 + 2) * (J : ℝ)) ≤ -(J : ℝ)))))
  filter_upwards [b1, b2, hA.regular ω, h3.2.1, h4] with p p1 p2 hreg hle hmark
  have hη : V.winEta ((0 : C(Space d, ℝ)), p) = V.1.levels p := by
    funext l x; exact zero_add _
  have hD : V.winD ξ ((0 : C(Space d, ℝ)), p) = p.2.1 := tilt_zero ξ hreg.1
  have hE : V.winE ξ ((0 : C(Space d, ℝ)), p) = p.2.2 := tilt_zero ξ hreg.2
  refine ⟨fun l => V.1.continuous_H (Nat.cast_nonneg l) p, (hA.cocycle A.kD (Or.inl rfl)).1 ω, hreg.1, hreg.2, fun x y => by simpa using hle x y, ?_, ?_, hmark⟩
  · obtain ⟨J, hJ⟩ := p2
    have h5 := not_not.1 (hJ J le_rfl)
    simp only [hD, hE, Real.sqrt_one, mul_one] at h5
    exact ⟨J, h5⟩
  · obtain ⟨J, hJ⟩ := p1
    refine ⟨J, fun J' hJ' => ?_⟩
    have h5 := not_not.1 (hJ J' hJ')
    simp only [ScaleData.Field.SubCertified, hη, hD, hE] at h5
    exact h5

end NonposCharge.Proofs.Con
