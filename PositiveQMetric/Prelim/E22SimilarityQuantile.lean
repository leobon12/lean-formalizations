import PositiveQMetric.Prelim.E22SimilarityCoupling
import PositiveQMetric.Prelim.E22FieldError
import PositiveQMetric.Prelim.E22Quantile
import HigherDimLFPP.Exist.Scaling

/-! Uniform similarity comparison for every bounded joined point problem. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal

namespace PositiveQMetric

theorem e22_similarity_quantiles
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R ρ ξ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hξ : 0 < ξ)
    {δ p q lo hi : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hlo0 : 0 < lo) (hlo1 : lo < 1) (hhi0 : 0 < hi) (hhi1 : hi < 1)
    (hup : p + (δ + δ) ≤ hi) (hlow : lo + (δ + δ) < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a < 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H →
      ∀ {U : Set (Rd d)}, IsOpen U → U ⊆ Osc.box (0 : Rd d) R →
      ∀ {x y : Rd d}, x ≠ y → PcwJoined U x y →
      ∀ (O : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {r : ℝ}, 0 < r → ρ ≤ r → r ≤ 1 →
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun w => H (z + r • O w) ω) U x y) p) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun w => H w ω) U x y) q)| ≤
        C * Real.sqrt (Real.log (1 / a) + 1) := by
  obtain ⟨A, hA, hcouple⟩ := e22_similarity_coupling hκ hR hρ hρ1 hδ0 hδ1
  let K₁ := quantileConst lo.toReal + quantileConst hi.toReal + 2 * quantileConst p.toReal
  let K₂ := quantileConst p.toReal + quantileConst q.toReal
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, quantileConst]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂, quantileConst]; positivity
  refine ⟨ξ * (A + K₁ + K₂), by positivity, ?_⟩
  intro Ω _ P W hW a ha ha1 H hH U hU hUK x y hxy hj O z r hr hρr hr1
  have hW' := hW.comp_simL2 O z hr
  obtain ⟨F, hF, herror⟩ := hcouple hW ha ha1.le hH O z hr hρr hr1
  have herrorU : P {ω | ∃ w ∈ U,
      A * Real.sqrt (Real.log (1 / a) + 1) < |H (z + r • O w) ω - F w ω|} ≤ δ + δ := by
    refine (measure_mono (t := {ω | ∃ w ∈ Osc.box (0 : Rd d) R,
      A * Real.sqrt (Real.log (1 / a) + 1) < |H (z + r • O w) ω - F w ω|}) ?_).trans herror
    intro ω hω
    obtain ⟨w, hw, he⟩ := hω
    exact ⟨w, hUK hw, he⟩
  have hφ : ∀ ω, Continuous fun w => H (z + r • O w) ω :=
    fun ω => (hH.continuous ω).comp (continuous_const.add (O.continuous.const_smul r))
  have hψ : ∀ w, Measurable fun ω => H (z + r • O w) ω := fun _ => hH.measurable _
  have hbounded : Bornology.IsBounded U := (Osc.isCompact_box (0 : Rd d) R).isBounded.subset hUK
  have herr := e22_lfpp_quantile_of_field_error hκ hW' ha ha1 hF hφ hψ hU hbounded
    hxy hj hξ (mul_nonneg hA.le (Real.sqrt_nonneg _)) herrorU
    hp0 hp1 hlo0 hlo1 hhi0 hhi1 hup hlow
  have hlaw := hF.map_comp_eq_of_measurable hH hW' hW
    (G := fun f : Rd d → ℝ => lfppDistOn ξ f U x y)
    (measurable_lfppDistOn_continuousMap hU ξ x y)
  rw [hlaw] at herr
  have hlevels := e22_log_quantile_levels hκ hW ha ha1 hH
    (Osc.isCompact_box (0 : Rd d) R) hUK hξ.ne' hxy hj hp0 hp1 hq0 hq1
  rw [abs_of_pos hξ] at hlevels
  have hv : Real.sqrt (Real.log (1 / a)) ≤ Real.sqrt (Real.log (1 / a) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have htri := abs_sub_le
    (Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => lfppDistOn ξ (fun w => H (z + r • O w) ω) U x y) p))
    (Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => lfppDistOn ξ (fun w => H w ω) U x y) p))
    (Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => lfppDistOn ξ (fun w => H w ω) U x y) q))
  dsimp [K₁, K₂] at *
  have hg₁ := mul_le_mul_of_nonneg_left hv (mul_nonneg hξ.le hK₁)
  have hg₂ := mul_le_mul_of_nonneg_left hv (mul_nonneg hξ.le hK₂)
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_similarity_quantiles
