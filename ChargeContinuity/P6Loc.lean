import ChargeContinuity.SkelP
import ChargeContinuity.SkelD
import ChargeContinuity.SkelB2
import ChargeContinuity.A6Main
import ChargeContinuity.A4Pin

/-!
# `StP6`, part 1: what `StD1` and `StB7`(a) give for a working field

* `ae_reg_work`: the metrics of a working field are locally regular.
* `LocP`: the lower bound (a) of `StD1` and the join of two regular points (b), with fixed margin.
* `loc`: `LocP` off probability `C e^{-cN}`, with constants which serve both working fields and every `t ∈ [a,b]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P6

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem isAdmissible_work {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hd : 2 ≤ d) {S : Setup K μ} {g : Ω → Distr d} (hg : IsWorkField S g) : AllChargeCovariance.IsAdmissible (E := Space d) g μ := by
  have h : AllChargeCovariance.IsAdmissible (E := Space d) S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  rcases hg with rfl | rfl
  · exact h
  · exact A4.isAdmissible_pinF (pinA d) 0 one_pos h

theorem ae_reg_work (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Setup K μ} {g : Ω → Distr d} (hg : IsWorkField S g) :
    ∀ᵐ ω ∂μ, Tkt.Reg (D t (g ω)).toExtMetric :=
  haveI := S.isProbabilityMeasure
  A7.ae_reg (hD t ht) μ g (isAdmissible_work hd hg)

/-- **(a) and (b) of `StD1`** in the form used here -/
structure LocP (M : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (q b₁ c₁ ρ C N : ℝ) (Φ : ℝ → ℝ) : Prop where
  low : A6.LowB M (Metric.closedBall 0 ρ) (Real.exp (-(C * N))) b₁
  join : ∀ δ k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ,
    RegPt φ g q δ 0 k₀ x → RegPt φ g q δ 0 k₀ y → ‖x - y‖ ≤ msh k → intDist M (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (C * Real.exp (-(c₁ * δ * k)))

omit [NeZero d] in
theorem LocP.of_locEv {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w₀ C C' N : ℝ} {Φ Φ' : ℝ → ℝ} (h : LocEv M φ g χ t b₁ c₁ ρ L w₀ C N Φ) (hC : C ≤ C') (hN : 0 ≤ N) (hΦ : ∀ x, 1 ≤ x → Φ x ≤ Φ' x) :
    LocP M φ g (chg χ t) b₁ c₁ ρ C' N Φ' where
  low := fun x hx y hy => (ENNReal.ofReal_le_ofReal (by gcongr)).trans (h.low x hx y hy)
  join := fun δ k₀ hδ hδ1 hk₀ k hk x hx y hy h1 h2 h3 => by
    have h4 : C * (N + k₀) ≤ C' * (N + k₀) := by gcongr
    refine (h.join δ 0 k₀ hδ hδ1 hk₀ k ((add_le_add h4 (hΦ _ (one_le_one_div hδ hδ1))).trans hk) x hx y hy h1 h2 h3).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_zero, zero_sub]
    gcongr

/-- **`StD1` and `StB7`(a) for the working fields.** `b₁`, `c₁` do not depend on `φ`, `ρ`. -/
theorem loc (hd : 2 ≤ d) (h1 : StD1 d) (h7 : StB7 d K) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ b₁ c₁ : ℝ, 0 < b₁ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ → ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ A1.InT Φ ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
          Off μ (C * Real.exp (-(c * N))) fun ω => LocP (D t (g ω)).toExtMetric φ (g ω) (chg χ t) b₁ c₁ ρ C N Φ := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := h1 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨b₁, c₁, hb₁, hc₁, hc₁1, h⟩ := h a b (|χ a| + √(2 * d) * (b - a))
  refine ⟨b₁, c₁, hb₁, hc₁, hc₁1, fun φ ρ hρ => ?_⟩
  have hΛ : ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + √(2 * d) * (b - a) := fun t ht => by
    have h3 := (h7 hd χ D hW.fam).1 a t hW.pos (hW.pos_of_mem ht)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
    have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
    linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]
  obtain ⟨C, c, Φ, hC, hc, hΦ, h2⟩ := h χ D β θ R hW hΛ .sph φ ρ 0 1 hρ le_rfl one_pos
  obtain ⟨C', c', Φ', hC', hc', hΦ', h2'⟩ := h χ D β θ R hW hΛ (.pin (pinA d)) φ ρ 0 1 hρ le_rfl one_pos
  have hexp : ∀ N : ℝ, 1 ≤ N → Real.exp (-(c * N)) ≤ Real.exp (-(min c c' * N)) ∧ Real.exp (-(c' * N)) ≤ Real.exp (-(min c c' * N)) := fun N hN =>
    ⟨by gcongr; exact min_le_left _ _, by gcongr; exact min_le_right _ _⟩
  refine ⟨C + C', min c c', fun x => Φ x + Φ' x, by positivity, lt_min hc hc', hΦ.add hΦ', fun S g hg t ht N hN => ?_⟩
  obtain ⟨ν, hν, rfl⟩ := hg.exists_nf
  rcases hν with rfl | rfl
  · refine ((h2 S t ht N hN).mono fun ω hω => LocP.of_locEv hω (by linarith) (by linarith) fun x hx => by linarith [hΦ'.one_le x hx]).le ?_
    have := (hexp N hN).1
    gcongr; linarith
  · refine ((h2' S t ht N hN).mono fun ω hω => LocP.of_locEv hω (by linarith) (by linarith) fun x hx => by linarith [hΦ.one_le x hx]).le ?_
    have := (hexp N hN).2
    gcongr; linarith

end ChargeContinuity.P6
