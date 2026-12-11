import PositiveQMetric.S21.ChainLocalField
import PositiveQMetric.S21.VisitedFar

/-!
# SV-21.3 → SV-21.9: the canonical density of the actual metric from S15-type inputs

`S21CanonicalSlackDensity` for a strong canonical rule and the actual unit, from
Lemma 13.14's chain inputs in S15's intrinsic version form, the unit-window
decoupling and the rate conditions (the composite of the reductions of SV-21.3);
it feeds both the Theorem 1.2 assembly and SV-21.9's far visited-mass environment.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **The canonical density for the actual metric and unit** (outer ratio `64`,
`α = C/2`) from S15-type inputs. -/
theorem s21_canonicalDensity_actual (p : Parameters) (hQ : 0 ≤ Q p) (Ecan : Rule p)
    (hEs : Strong p Ecan) {C AH κc δ₀ pH b Λ pu : ℝ} {ℓ ℓu : ℕ} {M : ℝ≥0∞}
    (hC : 0 < C) (hκc : 0 < κc) (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 0 < pH) (hM : M < ⊤)
    (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)))
    (hin : ∀ ρ : ℝ, 0 < ρ → S21ChainCoreVersionInputs p Ecan C κc δ₀ ρ ℓ pH M)
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
      AH)
    (hℓu : 0 < ℓu) (hpu : 0 < pu) (hΛ : s21UnitLambda p ℓu pu ≤ Λ)
    (hdec : S21UnitWindowDecoupling p Λ ℓu pu) :
    S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  have hcomps := s21_coreEnvComponents_versions p Ecan (by linarith : C / 2 < C) hκc hδ₀ hℓ
    hpH hM hb hcapb hrate hβ hAH hin (s21_unitRatioWindow_of_lambda p hQ hℓu hpu hΛ hdec)
  exact s21_canonical_density_of_sites _ _ _ _
    (s21_siteChainDensity_of_coreEnv (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) hC (by linarith : C / 2 < C) hκc.le
      (s21_ae_continuous_val p Ecan hEs) (fun r hr z g => s21Unit_pos p hr z g)
      (s21_coreEnvDensity_of_components _ _ _ _ hcomps))

end PositiveQMetric

#print axioms PositiveQMetric.s21_canonicalDensity_actual

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **The constraints on the constants are met in the paper's order**: a connector
coefficient `κc > 0` (depending only on `p`, `C`, `pH`, `ℓ`) satisfies both rate conditions;
then for every core-moment bound `M < ∞` a tail-cap level `b` exists; then every `Λ` is
dominated by all large `A_H`. -/
theorem s21_constants_order (p : Parameters) {C pH : ℝ} {ℓ : ℕ} (hC : 0 < C) (hpH : 0 < pH)
    (hℓ : 0 < ℓ) :
    ∃ κc : ℝ, 0 < κc ∧
      1 + 2 * p.d * Real.log 64 ≤
        Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
      1 + 2 * p.d * Real.log 64 + 1 ≤
        2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
      ∀ M : ℝ≥0∞, M < ⊤ → ∃ b : ℝ, 0 ≤ b ∧
        1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
          (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
        ∀ Λ : ℝ, ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set a₀ := max 1 (max (160 * (1 + 2 * p.d * Real.log 64 + (s21GaussKappa p pH ℓ + 1) / 3))
    (p.ξ.1 / 2 * (2 + 2 * p.d * Real.log 64 + 2 * (Q p + 1) * Real.log 64))) with ha₀
  have ha₀1 : 1 ≤ a₀ := le_max_left _ _
  have hexp : 1 < Real.exp a₀ := Real.one_lt_exp_iff.mpr (by linarith)
  set κc := C / 2 / (Real.exp a₀ - 1) with hκc
  have hκc0 : 0 < κc := div_pos (by positivity) (by linarith)
  have hne : Real.exp a₀ - 1 ≠ 0 := by linarith
  have hκe : (Real.exp a₀ - 1) * κc = C / 2 := by
    rw [hκc, mul_div_assoc', mul_div_right_comm, div_self hne, one_mul]
  have hratio : (C - C / 2 + κc) / κc = Real.exp a₀ := by
    rw [div_eq_iff hκc0.ne']
    linear_combination (-1 : ℝ) * hκe
  have ha : Real.log ((C - C / 2 + κc) / κc) = a₀ := by rw [hratio, Real.log_exp]
  refine ⟨κc, hκc0, ?_, ?_, fun M hM => ?_⟩
  · rw [ha]
    have : 160 * (1 + 2 * p.d * Real.log 64 + (s21GaussKappa p pH ℓ + 1) / 3) ≤ a₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · rw [ha]
    have h1 : p.ξ.1 / 2 * (2 + 2 * p.d * Real.log 64 + 2 * (Q p + 1) * Real.log 64) ≤ a₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 2 + 2 * p.d * Real.log 64 + 2 * (Q p + 1) * Real.log 64 ≤ 2 * a₀ / p.ξ.1 := by
      rw [le_div_iff₀ hξ]; nlinarith
    linarith
  · have hK : 0 < pH * (ℓ : ℝ) := by have : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ; positivity
    obtain ⟨b, hb, hcapb⟩ := S15.exists_exponential_tail_cap (M := ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal) ENNReal.toReal_nonneg hK
    exact ⟨b, hb, hcapb, fun Λ => ⟨_, fun AH hAH => hAH⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_constants_order

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- `s21_canonicalDensity_actual` with SV-21.3's chain inputs in S15's literal
local-field form. -/
theorem s21_canonicalDensity_actual_localField (p : Parameters) (hQ : 0 ≤ Q p) (Ecan : Rule p)
    (hEs : Strong p Ecan) {C AH κc δ₀ pH b Λ pu : ℝ} {ℓ ℓu : ℕ} {M' : ℝ≥0∞}
    {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hC : 0 < C) (hκc : 0 < κc) (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 0 < pH) (hM' : M' < ⊤)
    (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
        Real.exp (pH * (ℓ : ℝ)))
    (hin : ∀ ρ : ℝ, 0 < ρ → S21ChainLocalFieldInputs p Ecan C κc δ₀ ρ ℓ pH M' S ev)
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
      AH)
    (hℓu : 0 < ℓu) (hpu : 0 < pu) (hΛ : s21UnitLambda p ℓu pu ≤ Λ)
    (hdec : S21UnitWindowDecoupling p Λ ℓu pu) :
    S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH :=
  s21_canonicalDensity_actual p hQ Ecan hEs hC hκc hδ₀ hℓ hpH
    (s21RetainedMomentBound_lt_top p pH ℓ hM') hb hcapb
    (fun ρ hρ => s21_versionInputs_of_localFieldInputs p Ecan hρ hpH ev hev (hin ρ hρ))
    hrate hβ hAH hℓu hpu hΛ hdec

end PositiveQMetric

#print axioms PositiveQMetric.s21_canonicalDensity_actual_localField
