import SmallParameterAllDim.Conformal.Improve.Defs
import SmallParameterAllDim.Conformal.BiLip

/-!
# The iteration replacing [C]'s optimal constant `C*` (packet C14)

`mobCovLE_of_biLip_improve : MobBiLipLE d ξ Q D → MobImprove d ξ Q D → MobCovLE d ξ Q D` ([C] Prop 4.6, (4.14)–(4.15),
with the iteration of SmallGammaGeodesics' ruling G21 in place of the infimum `C*`; port of
`SmallGammaGeodesics.CC.confCovLE_of_biLip_improve`, `SmallGammaGeodesics/Core/Interfaces.lean:244`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 2. The iteration replaces `C*` -/

/-- the iteration `C ↦ 1 + δ + θ (C − 1 − δ)` in closed form -/
theorem mob_iter_closed (θ δ M : ℝ) (k : ℕ) :
    1 + δ + θ * ((1 + δ + θ ^ k * M) - 1 - δ) = 1 + δ + θ ^ (k + 1) * M := by
  ring

/-- **The iteration replaces `C*`** ([C] Prop 4.6; port of `SmallGammaGeodesics.CC.confCovLE_of_biLip_improve`):
the initial comparison (C12, `MobBiLipLE`) and the improvement step give the one-sided comparison `MobCovLE`. -/
theorem mobCovLE_of_biLip_improve {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hB : MobBiLipLE d ξ Q D)
    (hI : MobImprove d ξ Q D) : MobCovLE d ξ Q D := by
  intro ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc
  obtain ⟨C₀, -, hB'⟩ := hB
  obtain ⟨θ, hθ0, hθ1, hI'⟩ := hI
  have hB0 := hB' ϕ σ W V hϕ P h hbar f hh hhb hf hc
  -- the bound with `C = 1 + δ + θ^k M δ`, `M δ = max C₀ (1+δ) - 1 - δ ≥ 0`
  have key : ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤
        ENNReal.ofReal (1 + δ + θ ^ k * (max C₀ (1 + δ) - 1 - δ)) * (D (h ω)).internal V z w := by
    intro δ hδ k
    have hM : 0 ≤ max C₀ (1 + δ) - 1 - δ := by
      have := le_max_right C₀ (1 + δ); linarith
    induction k with
    | zero =>
      filter_upwards [hB0] with ω hω z hz w hw
      refine (hω z hz w hw).trans (mul_le_mul_left ?_ _)
      refine ENNReal.ofReal_le_ofReal ?_
      have := le_max_left C₀ (1 + δ); simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      have hC : 1 + δ ≤ 1 + δ + θ ^ k * (max C₀ (1 + δ) - 1 - δ) := by
        have : 0 ≤ θ ^ k * (max C₀ (1 + δ) - 1 - δ) := mul_nonneg (pow_nonneg hθ0 k) hM
        linarith
      have := hI' δ hδ _ hC ϕ σ W V hϕ P h hbar f hh hhb hf hc ih
      simpa only [mob_iter_closed] using this
  -- countably many `δ = 1/(n+1)` and `k`
  have hall : ∀ᵐ ω ∂P, ∀ n k : ℕ, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤
        ENNReal.ofReal (1 + (1 / ((n : ℝ) + 1)) +
          θ ^ k * (max C₀ (1 + (1 / ((n : ℝ) + 1))) - 1 - (1 / ((n : ℝ) + 1)))) *
          (D (h ω)).internal V z w := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact key _ (by positivity) k
  filter_upwards [hall] with ω hω z hz w hw
  set a := mobMetric D ϕ V (hbar ω) (f ω) z w
  set b := (D (h ω)).internal V z w
  by_cases hb : b = ⊤
  · rw [hb]; exact le_top
  -- for each `n`, a bound with factor `1 + 2/(n+1)`
  have hn : ∀ n : ℕ, a ≤ ENNReal.ofReal (1 + 2 / ((n : ℝ) + 1)) * b := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδdef
    have hδ : 0 < δ := by positivity
    set M : ℝ := max C₀ (1 + δ) - 1 - δ
    have hlim : Tendsto (fun k : ℕ => θ ^ k * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M
    rw [zero_mul] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    refine (hω n k z hz w hw).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h2 : 2 / ((n : ℝ) + 1) = δ + δ := by rw [hδdef]; ring
    rw [h2]; linarith
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + 2 / ((n : ℝ) + 1)) * b) atTop
      (𝓝 (ENNReal.ofReal 1 * b)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hb)
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      simpa [div_eq_mul_inv] using this
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add this
  rw [ENNReal.ofReal_one, one_mul] at htend
  exact ge_of_tendsto' htend hn

end SmallParameterAllDim.Mob

end
