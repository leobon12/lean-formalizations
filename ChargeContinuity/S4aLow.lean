import ChargeContinuity.B11
import ChargeContinuity.B5Main
import ChargeContinuity.B3
import ChargeContinuity.B7
import ChargeContinuity.B6Main
import ChargeContinuity.P4
import ChargeContinuity.A6Main

/-!
# `StS4a`: the Hölder lower bound for each parameter, almost surely, with one exponent on `[a,b]`

`ae_lowB`: from `StB2`(b) for one parameter `t` and the family with units (`StA4u`), by Borel–Cantelli in `n`. The exponent `b₁` depends on `K`, `a`, `b`, `χ(a)` only, since `|χ|` is bounded on `[a,b]` by `StB7`(a).
`ae_lsc`: hence `M_t` is lsc on `U × U` (`StA6`(b)), for weights with an exponent `p > b₁`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S4a
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem stB7 (K : NoiseKernel d) : StB7 d K := B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))

theorem ae_lowB (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ U : Set (Space d), Bornology.IsBounded U → ∀ t ∈ Icc a b,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P, ∃ m : ℝ, 0 < m ∧ A6.LowB (D t (N.h ω)).toExtMetric U m b₁ := by
  obtain ⟨pm, hpm, H⟩ := B2.main (B1.main K) hd
  obtain ⟨-, b₁, hb₁, H⟩ := H b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨κ, hκ, hD', hu⟩ := (A4u.main K hd).2 χ D hD (min pm (1 / 2)) (lt_min hpm one_half_pos) ((min_le_right _ _).trans_lt one_half_lt_one)
  refine ⟨b₁, hb₁, fun U hU t ht Ω _ P N => ?_⟩
  have ht0 := ha.trans_le ht.1
  obtain ⟨c, C, hc, hC, H⟩ := H U hU
  have hlow : Low K (fun t g => ST.smul (κ t) (hκ t) (D t g)) {t} 1 pm := fun S => (hu.low t ht0 S).le (min_le_left _ _)
  have hpar : IsPar K χ (fun t g => ST.smul (κ t) (hκ t) (D t g)) b (|χ a| + √(2 * d) * (b - a)) {t} :=
    ⟨hD', countable_singleton t, by rintro _ rfl; exact ht0, by rintro _ rfl; exact ht.2, by rintro _ rfl; exact P4.chi_bound hd (stB7 K) hD ha _ ht⟩
  have hs : Summable fun n : ℕ => C * Real.exp (-c * n) := by
    have h1 := (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)).mul_left C
    simpa only [mul_comm] using h1
  filter_upwards [B11.ae_eventually_of_off hs (fun n => by positivity) (k₀ := 0) fun n _ => H χ _ {t} 1 hpar one_pos le_rfl hlow N N.h (Or.inr rfl) n] with ω hω
  obtain ⟨n, hn⟩ := hω.exists
  refine ⟨(κ t)⁻¹ * Real.exp (-C * n), mul_pos (inv_pos.2 (hκ t)) (Real.exp_pos _), fun x hx y hy => ?_⟩
  have h1 := hn t rfl x hx y hy
  rw [ST.smul_apply, one_mul] at h1
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (κ t)⁻¹)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (hκ t)).le, ← ENNReal.ofReal_mul (inv_pos.2 (hκ t)).le, inv_mul_cancel₀ (hκ t).ne', ENNReal.ofReal_one, one_mul, ← mul_assoc] at h2
  exact h2

/-- **`M_s` is lsc on `U × U` for all `s ∈ S`**, almost surely -/
theorem ae_lsc (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) : ∃ p₀ : ℝ, ∀ p : ℝ, p₀ ≤ p →
    ∀ (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)), IsTpl p c R w Pl → ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P),
      ∀ᵐ ω ∂P, ∀ s ∈ S, LowerSemicontinuousOn (fun q : Space d × Space d => Mloc D w (Metric.ball c R) (N.h ω) s q.1 q.2) (Metric.ball c R ×ˢ Metric.ball c R) := by
  obtain ⟨b₁, hb₁, h⟩ := ae_lowB hd hD (b := b) ha
  refine ⟨b₁ + 1, fun p hp c R w Pl hw S hSc hS Ω _ P N => ?_⟩
  have := N.isProbabilityMeasure
  have hadm : AllChargeCovariance.IsAdmissible N.h P := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd N).field
  refine (ae_ball_iff hSc).2 fun s hs => ?_
  filter_upwards [h (Metric.ball c R) Metric.isBounded_ball s (hS hs) N, A7.ae_reg (hD s (ha.trans_le (hS hs).1)) P _ hadm] with ω ⟨m, hm, hl⟩ hR
  exact A6.lowerSemicontinuousOn_wdist Metric.isOpen_ball Metric.isBounded_ball hw.weight hb₁.le (by linarith) hR hm hl

end ChargeContinuity.S4a
