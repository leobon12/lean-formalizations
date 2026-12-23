import NonposCharge.Proofs.S10OneD
import NonposCharge.Proofs.S10Sys

/-!
# Proposition 10.6 (`prop:onesided`), one-sided comparison

Almost every outcome is a `GoodPair` (Corollaries 10.3 and 10.4, and the Borel-Cantelli lemma); then `le_of_goodPair` applies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

namespace One

/-- The Borel-Cantelli lemma for the bound in Corollary 10.3 with `R = J`, `i = 0`, `B = 1`. -/
theorem ae_eventually_of_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} (m Js : ℕ) (C : ℝ) (G : ℕ → α → Prop)
    (h : ∀ J : ℕ, 1 ≤ J → Js ≤ J → μ {p | ¬ G J p} ≤ ENNReal.ofReal (C * (J : ℝ) ^ m * (2 : ℝ) ^ (-(1 * (J : ℝ))))) :
    ∀ᵐ p ∂μ, ∀ᶠ J : ℕ in atTop, G J p := by
  have hle : ∀ n : ℕ, μ {p | ¬ G (n + (Js + 1)) p} ≤
      ENNReal.ofReal (C * (((n + (Js + 1) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + (Js + 1)))) := fun n => by
    refine (h (n + (Js + 1)) (by omega) (by omega)).trans_eq ?_
    rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, mul_assoc]
  have hsum : Summable fun n : ℕ => C * (((n + (Js + 1) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + (Js + 1))) :=
    ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n) (Js + 1)).2
      (summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))).mul_left C
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hle))] with p hp
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hp
  refine eventually_atTop.2 ⟨n₀ + (Js + 1), fun J hJ => ?_⟩
  have h2 := hn₀ (J - (Js + 1)) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h2
  exact not_not.1 h2

end One

/-- **Proposition 10.6** (`prop:onesided`), one-sided comparison; `R_j = κ'_j(ω)/κ_j(ω)`, `Rb = R̄`. -/
theorem one_sided_comparison (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (A : ScaleData d O)
    (hA : IsScaleFamily K ξ A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ω : O) (Rb : ℝ), 0 < Rb →
      (∃ᶠ J : ℕ in atTop, (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (A.kE j ω : ℝ) / A.kD j ω ≤ Rb}) →
      ∀ᵐ p ∂A.law ω, LeMul (C₀ * Rb) p := by
  obtain ⟨C₂, hC₂, hlow⟩ := uniform_lower_bound hd hξ hq A hA
  obtain ⟨L, Js, C, hcert⟩ := certified_labels_scaleFamily hd hξ hq A hA (1 / 32) (by norm_num) 1
  obtain ⟨C₀, hC₀, h⟩ := One.le_of_goodPair hd hξ (charge K ξ) L hC₂
  refine ⟨C₀, hC₀, fun ω Rb hRb hratio => ?_⟩
  obtain ⟨V⟩ := hA.nonempty_field ω
  have hae := One.ae_eventually_of_tail (μ := A.law ω) d Js C (fun J p => ∀ x ∈ cbox (0 : Space d) J, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
      ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 32 * J)
    fun J hJ hJs => by
      have h1 := hcert ω V 0 J J hJ hJs
      simpa only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, zero_add] using h1
  filter_upwards [hlow ω, hA.regular ω, hae] with p h1 h2 h3
  exact h hRb ⟨continuous_levels V.1 p, h2.1, h2.2, h1, h3, hratio⟩

end NonposCharge.Proofs
