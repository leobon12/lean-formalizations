import ChargeContinuity.SkelS1
import ChargeContinuity.SkelP
import ChargeContinuity.SkelR2

/-!
# Derivations between the steps of Section 8, part 5: `StP6`, `StP7`(a), `StR9` → `StS1`, `StS2`, the order of the constants

`p6_both`: in the frame `SNode` of `StS1`, `StR9` (with the cap and the probability of `StP6`) supplies the hypothesis of `StP6` with `b' = 1+ε`, for the ordered pairs `(t,s)` and `(s,t)`: this is the estimate from which `StS1` is derived (`SkelS1`). `p7_both`: the same for `StP7`(a), used by `StS2`, for each density `φ`.
Here `b₁` is before `U, w, p`, so `p' = b₁ + 1` can be chosen before the template, as `StS1`, `StS2` want.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-- the conclusion of `StP6` with `b' + ε = 1 + 2ε` -/
theorem p6_both (h6 : ∀ K : NoiseKernel d, StP6 K) (h9 : StR9 d) : SNode d fun K _χ D a b => ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p → ∃ (Λ Φ Φ' : ℝ → ℝ) (C c : ℝ), A1.InT Λ ∧ A1.InT Φ ∧ A1.InT Φ' ∧ 0 < C ∧ 0 < c ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → |t - s| ≤ 1 / Φ' (1 / ε) → ∀ n : ℕ, Φ (1 / ε) ≤ n → |t - s| * n ≤ c * ε →
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ (C * Real.exp (-(c * (n / Λ (1 / ε))))) fun ω =>
          ∀ x ∈ Kc, ∀ y ∈ Kc, wdist (D t (S.h ω)).toExtMetric w U x y ≤ ENNReal.ofReal (Real.exp (n / Λ (1 / ε))) →
            ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ + ‖y - y'‖ ≤ Real.exp (-(c * (n / Λ (1 / ε)))) ∧
              wdist (D s (S.h ω)).toExtMetric w U x' y' ≤ ENNReal.ofReal (1 + ε + ε) * wdist (D t (S.h ω)).toExtMetric w U x y + ENNReal.ofReal (Real.exp (-(c * (n / Λ (1 / ε))))) := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, H6⟩ := h6 K
  obtain ⟨q₀, q₁, hq₀, hq₁, H9⟩ := h9 K
  refine ⟨min p₀ q₀, min p₁ q₁, by positivity, by positivity, fun χ a b => ?_⟩
  obtain ⟨b₀, H9'⟩ := H9 χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hcal hcb => ?_⟩
  obtain ⟨pS, MS, b₁, hpS, -, -, hb₁, H6'⟩ := H6 χ D a b β θ R (hW.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨Φ', hΦ', H9''⟩ := H9' D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) wB Pw pw η hcal hcb MS pS hpS
  refine ⟨b₁, hb₁, fun U w p Pl Kc hU hp => ?_⟩
  obtain ⟨Λ, Φ, C, c, hΛ, hΦ, hC, hc, H⟩ := H6' (5 / 4) (by norm_num) U w p Pl Kc hU hp
  exact ⟨Λ, Φ, Φ', C, c, hΛ, hΦ, hΦ', hC, hc, fun t ht s hs ε hε hε' hts n hn hn' {_ _ _} S =>
    H t ht s hs ε (1 + ε) hε hε' (by linarith) (by linarith) (H9'' ε hε hε' t ht s hs hts) n hn hn' S S.h (Or.inl rfl)⟩

/-- the conclusion of `StP7`(a) with `b' + ε = 1 + 2ε` -/
theorem p7_both (h7 : ∀ K : NoiseKernel d, StP7a K) (h9 : StR9 d) : SNode d fun K χ D a b => ∀ φ : PinDensity (Space d), ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p → ∃ (Λ Φ Φ' : ℝ → ℝ) (C c : ℝ), A1.InT Λ ∧ A1.InT Φ ∧ A1.InT Φ' ∧ 0 < C ∧ 0 < c ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → |t - s| ≤ 1 / Φ' (1 / ε) → ∀ n : ℕ, Φ (1 / ε) ≤ n → |t - s| * n ≤ c * ε →
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ (C * Real.exp (-(c * (n / Λ (1 / ε))))) fun ω =>
          ∀ x ∈ Kc, ∀ y ∈ Kc, wdist (D t (S.h ω)).toExtMetric w U x y ≤ ENNReal.ofReal (Real.exp (n / Λ (1 / ε))) →
            ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c * δ * (n / Λ (1 / ε)) → RegPt φ (S.h ω) (chg χ s) δ H k₀ x → RegPt φ (S.h ω) (chg χ s) δ H k₀ y →
              wdist (D s (S.h ω)).toExtMetric w U x y ≤ ENNReal.ofReal (1 + ε + ε) * wdist (D t (S.h ω)).toExtMetric w U x y + ENNReal.ofReal (Real.exp (-(c * δ * (n / Λ (1 / ε))))) := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, H6⟩ := h7 K
  obtain ⟨q₀, q₁, hq₀, hq₁, H9⟩ := h9 K
  refine ⟨min p₀ q₀, min p₁ q₁, by positivity, by positivity, fun χ a b => ?_⟩
  obtain ⟨b₀, H9'⟩ := H9 χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hcal hcb φ => ?_⟩
  obtain ⟨pS, MS, b₁, hpS, -, -, hb₁, H6'⟩ := H6 χ D a b β θ R (hW.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨Φ', hΦ', H9''⟩ := H9' D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) wB Pw pw η hcal hcb MS pS hpS
  refine ⟨b₁, hb₁, fun U w p Pl Kc hU hp => ?_⟩
  obtain ⟨Λ, Φ, C, c, hΛ, hΦ, hC, hc, H⟩ := H6' φ (5 / 4) (by norm_num) U w p Pl Kc hU hp
  exact ⟨Λ, Φ, Φ', C, c, hΛ, hΦ, hΦ', hC, hc, fun t ht s hs ε hε hε' hts n hn hn' {_ _ _} S =>
    H t ht s hs ε (1 + ε) hε hε' (by linarith) (by linarith) (H9'' ε hε hε' t ht s hs hts) n hn hn' S S.h (Or.inl rfl)⟩

end ChargeContinuity.SkelS
