import SubcriticalLimit.SkelT1
import SubcriticalLimit.A17Topology
import SubcriticalLimit.Cn2Cont
import NonposCharge.Proofs.S16Rea

/-!
# Theorem A from `StA16` and `A17Topology`

`critical_topology_of : StA16 d → (the type of critical_topology)`. Theorem A itself is `Proofs.critical_topology`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.Skel

variable {d : ℕ}

/-- `L^{-θ'} ≤ c L^{-θ}` for `L = log(1/r) ≥ log 2` and `θ ≤ θ'` -/
theorem log_weaken {θ θ' : ℝ} (h : θ ≤ θ') : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ C : ℝ,
    C * Real.log (1 / r) ^ (-θ') ≤ max C 0 * c * Real.log (1 / r) ^ (-θ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 ^ (-(θ' - θ)), Real.rpow_pos_of_pos h2 _, fun r h0 h1 C => ?_⟩
  have hL : Real.log 2 ≤ Real.log (1 / r) := Real.log_le_log two_pos (by rw [le_div_iff₀ h0]; linarith)
  have hL0 := h2.trans_le hL
  have e : Real.log (1 / r) ^ (-θ') = Real.log (1 / r) ^ (-(θ' - θ)) * Real.log (1 / r) ^ (-θ) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have h3 : Real.log (1 / r) ^ (-(θ' - θ)) ≤ Real.log 2 ^ (-(θ' - θ)) := Real.rpow_le_rpow_of_nonpos h2 hL (by linarith)
  have h4 := Real.rpow_nonneg hL0.le (-θ)
  rw [e, mul_assoc]
  exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right h3 h4) (mul_nonneg (Real.rpow_nonneg hL0.le _) h4) (le_max_right _ _)

/-- a compact set lies in a closed ball of radius a natural number -/
theorem exists_nat_ball {K : Set (Space d)} (hK : IsCompact K) : ∃ R : ℕ, ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge r
  exact ⟨R, fun x hx => (hr x hx).trans hR⟩

/-- An almost sure property of `S.h` for all Setups holds almost surely for the law of the field. -/
theorem ae_law_of_setup [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) (A : Set (Distribution d))
    (hA : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, S.h ω ∈ A) : ∀ᵐ g ∂normLGFLaw d, g ∈ A := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  have := S₀.isProbabilityMeasure
  exact Proofs.ae_mem_of_noise hd A hA S₀ (normLGFLaw d) id measurable_id (by rw [Measure.map_id, ST.map_eq_normLGFLaw (by omega) (S₀.isNormalizedLGF_h hd)])

/-- From the law to every normalized field. -/
theorem ae_field_of_law (hd : 3 ≤ d) {p : Distribution d → Prop} (hp : ∀ᵐ g ∂normLGFLaw d, p g) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, p (h ω) :=
  ae_of_ae_map hh.1.measurable.aemeasurable (by rwa [ST.map_eq_normLGFLaw (by omega) hh])

theorem thetaMax_pos (hd : 3 ≤ d) : 0 < zetaC d / (2 * √(2 * d)) := by
  obtain ⟨θ, h1, h2⟩ := ST.thetaRange_nonempty (d := d) (by omega)
  exact h1.trans h2

/-- **Theorem A from `StA16`**: the type of `critical_topology`. -/
theorem critical_topology_of (hd : 3 ≤ d) (h16 : ∀ [NeZero d], StA16 d) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric (zetaC d) (Q d (zetaC d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, HasCriticalTopology (D (h ω)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  have h1 := ae_law_of_setup hd K {g | ∀ θ : ℚ, (θ : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d))) → ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
      D g (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-(θ : ℝ)))} fun S =>
    ae_all_iff.2 fun θ => by
      by_cases hθ : (θ : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d)))
      · filter_upwards [ae_all_iff.2 fun R => h16 K S D hD θ hθ R] with ω hω _ R using (hω R).1
      · exact Eventually.of_forall fun _ h => absurd h hθ
  filter_upwards [ae_field_of_law hd h1 P h hh, A17.ae_finite_and_topology hd (ST.zetaC_pos (by omega)) hD P h hh] with ω h2 h3
  obtain ⟨θ₀, h01, h02⟩ := exists_rat_btwn (thetaMax_pos hd)
  obtain ⟨h4, h5⟩ := h3 θ₀ h01 (h2 θ₀ ⟨h01, h02⟩)
  refine ⟨h4, h5, fun K hK θ hθ => ?_, fun x hx => ?_⟩
  · obtain ⟨θ', h6, h7⟩ := exists_rat_btwn hθ.2
    obtain ⟨R, hR⟩ := exists_nat_ball hK
    obtain ⟨C, hC⟩ := h2 θ' ⟨hθ.1.trans h6, h7⟩ R
    obtain ⟨c, -, hc⟩ := log_weaken h6.le
    exact ⟨max C 0 * c, fun x hx y hy h0 h1 => (hC x y (hR x hx) (hR y hy) h0 h1).trans (ENNReal.ofReal_le_ofReal (hc _ h0 h1 C))⟩
  · have h8 : (x + HigherDimLFPP.e₁ d) ≠ x := fun h => ST.e₁_ne_zero (by omega : 0 < d) (by simpa using h : HigherDimLFPP.e₁ d = 0).symm
    exact (h4 x _).ne (hx _ h8)

/-- the metric of Theorem A as a `ContMetric`, for the law of the field -/
theorem ae_contMetric (hd : 3 ≤ d) (h16 : ∀ [NeZero d], StA16 d) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric (zetaC d) (Q d (zetaC d)) D) :
    ∀ᵐ g ∂normLGFLaw d, ∃ M : ContMetric d, ∀ x y, D g (x, y) = ENNReal.ofReal (M.1 (x, y)) := by
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  filter_upwards [critical_topology_of hd h16 hD (normLGFLaw d) id (ST.isNormalizedLGF_law (by omega))] with g hg using Cn2.N3 hg

end SubcriticalLimit.Skel
