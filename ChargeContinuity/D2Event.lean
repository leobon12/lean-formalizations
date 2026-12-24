import ChargeContinuity.D2Core
import ChargeContinuity.A2xPin
import ChargeContinuity.B1
import ChargeContinuity.B2
import ChargeContinuity.B3
import ChargeContinuity.B5Main

/-!
# `StD2`, part 5: the event

`event`: off probability `Ce^{-N}`, the estimates `Ev` hold with the slack `ηk` for all `η ∈ (0,1]` and all `k ≥ N + Φ(1/η)` at once. Uses: `StA2`(c) and its shifted form, `StB2`(a), `StB5`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.D2

variable {d : ℕ} [NeZero d]

theorem event (K : NoiseKernel d) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (b Λ ρ : ℝ) (φ : PinDensity (Space d)), 0 < ρ → ∃ (A Λ' C : ℝ) (Φ : ℝ → ℝ), 1 ≤ A ∧ 0 < C ∧ InT Φ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R t : ℝ), IsPar K χ D b Λ {t} → 0 ≤ β → β < √(2 * d) → 0 < θ → θ ≤ 1 → 1 ≤ R → Low K D {t} θ pm → Up K χ D β {t} R pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ Rep : Ω → ℕ → Set (Space d), ∀ N : ℝ, 0 ≤ N → Off P (C * Real.exp (-N)) fun ω => ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k : ℕ, N + Φ (1 / η) ≤ k →
        Ev (fun s => (D s (S.h ω)).toExtMetric) (fun j x => S.H 0 j x ω) (smoothAvg φ (S.h ω)) (Rep ω) χ t θ R A Λ' ρ η k := by
  obtain ⟨p2, hp2, h2⟩ := B2.main (B1.main K) hd
  obtain ⟨p5, hp5, h5⟩ := B5.main (B3.main K) hd
  refine ⟨min p2 p5, lt_min hp2 hp5, fun b Λ ρ φ hρ => ?_⟩
  have hF : Bornology.IsBounded (Metric.closedBall (0 : Space d) (ρ + 1)) := Metric.isBounded_closedBall
  have hA : 1 ≤ 8 * ((d : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨c₂, C₂, Φ₂, hc₂, hC₂, hΦ₂, h2⟩ := (h2 b Λ).1 _ hF
  obtain ⟨Λ', c₅, C₅, Φ₅, -, hc₅, hC₅, hΦ₅, h5⟩ := h5 b Λ (ρ + 1) (8 * (d + 1)) (by linarith) le_rfl
  obtain ⟨c₀, C₀, hc₀, hC₀, h0⟩ := A2.H_osc_tail K hd φ hF 1
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := A2x.main_s K hd φ _ hF (Polynomial.X + 1) 20 (by norm_num)
  obtain ⟨Φ₁, hΦ₁, h1'⟩ := thr hC₁.le
  obtain ⟨C, Φ, hC, hΦ, hu⟩ := unif (c := min (min c₀ c₁) (min c₅ c₂)) (C := C₀ + C₁ + (C₅ + C₂)) (by positivity) (by positivity) (hΦ₁.add (hΦ₅.add hΦ₂))
  refine ⟨8 * (d + 1), Λ', C, Φ, hA, hC, hΦ, fun χ D β θ R t hpar hβ hβ' hθ hθ1 hR hlow hup {Ω _ P} S => ?_⟩
  obtain ⟨Rep, -, h5⟩ := h5 χ D β {t} R hpar hβ hβ' hR (hup.mono Subset.rfl le_rfl (min_le_right _ _)) S
  refine ⟨Rep, hu (fun η k ω => Ev (fun s => (D s (S.h ω)).toExtMetric) (fun j x => S.H 0 j x ω) (smoothAvg φ (S.h ω)) (Rep ω) χ t θ R (8 * (d + 1)) Λ' ρ η k) (fun η η' k ω _ h1 h2 => h2.mono hθ.le (by linarith) h1) fun η k hη hη1 hk => ?_⟩
  have hx : 1 ≤ 1 / η := (one_le_div hη).2 hη1
  have g1 := hΦ₁.pos hx
  have g2 := hΦ₂.pos hx
  have g5 := hΦ₅.pos hx
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have e0 : Off P (B5.Pr c₀ C₀ η k) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ η * k := by
    refine (measure_mono fun ω hω => ?_).trans ((h0 S k (η * k) (by positivity)).trans_eq (by rw [B5.Pr]; congr 5; ring))
    have hω : ¬ ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ η * k := hω
    push Not at hω
    obtain ⟨x, hx, hlt⟩ := hω
    exact ⟨x, hx, x, by simp, by simpa using hlt⟩
  have e1 : Off P (B5.Pr c₁ C₁ η k) fun ω => ∀ l : ℕ, (l : ℝ) ≤ 20 * Real.log (k + 2) → ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), ∀ y : Space d, ‖x - y‖ ≤ (k + 1) * msh k → |smoothAvg φ (S.h ω) (k + l) y - smoothAvg φ (S.h ω) k x| ≤ η * k := by
    have h3 := h1' η k hη hη1 (by linarith)
    refine ((h1 S k (η * k) (by linarith)).mono fun ω hω l hl x hx y hy => hω l hl x hx y (by simpa using hy)).le (le_of_eq ?_)
    rw [B5.Pr]; congr 4; ring
  have e5 := h5 S.h (Or.inr rfl) η k hη hη1 (by linarith)
  have e2 := h2 χ D {t} θ hpar hθ hθ1 (hlow.mono Subset.rfl le_rfl (min_le_left _ _)) S S.h (Or.inr rfl) η k hη hη1 (by linarith)
  have n0 := B5.pr_nonneg (c := c₀) (ε := η) hC₀.le k
  have n1 := B5.pr_nonneg (c := c₁) (ε := η) hC₁.le k
  have n5 := B5.pr_nonneg (c := c₅) (ε := η) hC₅.le k
  have n2 := B5.pr_nonneg (c := c₂) (ε := η) hC₂.le k
  refine (((e0.and e1 n0 n1).and (Off.and e5 e2 n5 n2) (add_nonneg n0 n1) (add_nonneg n5 n2)).mono fun ω hω => ⟨hω.1.1, hω.1.2, hω.2.1, fun x hx γ u w h3 h4 h5 => ?_⟩).le ?_
  · exact (add_le_add (B5.pr_add hC₀.le hC₁.le k) (B5.pr_add hC₅.le hC₂.le k)).trans (B5.pr_add (by positivity) (by positivity) k)
  · have h6 := hω.2.2 t rfl x hx γ u w h3 h4 h5
    rwa [neg_mul] at h6

end ChargeContinuity.D2
