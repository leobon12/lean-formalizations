import AlmostSureLFPP.SkelD2
import AlmostSureLFPP.SkelCOut

/-!
# Convergence in probability for the compact convolution, every charge: the start of the theorem of page 1 and of Corollary 1.1

`start`: for every `ϱ` there are one unit `m` and one LQG metric `D₀` of the charge with `m_ε^{-1} D_h^ε → D₀(h)` in probability: from `PositiveQMetric.StatementProvider.theorem12` (`d ≥ 3`, `q > 0`) and from C5' (the other rows).
`StAsc d` is what the steps B12 and B13 give together: convergence in probability ⇒ `ConvergesAlmostSurely`, all worlds (`asc_of_ch` in `SkelChSeamB.lean`).
The two main theorems are derived in `SkelChSeamD.lean`: `lfpp_tendsto_ae_of_ch`, `convolution_converges_of_ch`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun ofCont)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel

variable {d : ℕ}

/-- **B12 with B13, for all worlds**: if `m_ε^{-1} T_ε → D_h` in probability, for some deterministic `m > 0`, then almost surely through all real `ε ↓ 0`, and simultaneously for `h + f`, `f` bounded continuous. The cutoff field of `h + f` is `W.cut o ε + cutF o ε f`. No regularity of `m` is assumed: `m_ε` divided by the median of a
shell converges by D1, D2. -/
def StAsc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ m : Scale → ℝ, (∀ ε, 0 < m ε) → ConvP P ψ m (W.cut o) (fun ω => D (W.h ω)) →
    ConvergesAlmostSurely P ψ m (fun ε ω => W.cut o ε ω) (fun ε ω f x => W.cut o ε ω x + cutF o ε f x) fun ω => D (W.h ω)

theorem exists_support (ϱ : Mollifier d) : ∃ ρ₀ : ℝ, tsupport ϱ.1 ⊆ Metric.closedBall 0 ρ₀ := (Metric.isBounded_iff_subset_closedBall 0).1 ϱ.1.hasCompactSupport.isCompact.isBounded

/-! ### One unit and one metric -/

theorem convP_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℝ} {m : Scale → ℝ} {φ : Scale → Ω → C(Space d, ℝ)} {D D' : Ω → LSCMetric (Space d)} (h : ∀ᵐ ω ∂P, D ω = D' ω) (H : ConvP P ψ m φ D) : ConvP P ψ m φ D' := fun ε hε => by
  obtain ⟨s, hs, H⟩ := H ε hε
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, H] with ω h1 h2
  exact h1 ▸ h2

/-- **A1, the start for `d ≥ 3`, `q > 0`**: Theorem 1.2 of `PositiveQMetric`. -/
theorem start_pos (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) (hq : 0 < setCharge K ψ) (ϱ : Mollifier d) : ∃ m : Scale → ℝ, (∀ ε, 0 < m ε) ∧ ∃ D₀ : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (setCharge K ψ) D₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D₀ (h ω) := by
  let p : Assembly.Parameters := ⟨d, hd, ⟨ψ, hψ⟩, ϱ⟩
  have hQ : setCharge K ψ = Assembly.Q p := AllChargeCovariance.ST.setCharge_eq_Q p K hq
  have hu : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
  have hu0 : 0 < STMTREC.upperExponent p := by rw [hu]; exact_mod_cast hQ ▸ hq
  obtain ⟨q, hq1, -, -, D₀, hD₀, -, hJ, -⟩ := StatementProvider.theorem12 hu0
  have hqQ : q.1 = setCharge K ψ := (EReal.coe_injective (hq1.symm.trans hu)).trans hQ.symm
  have hs : IsStrongMetric ψ (setCharge K ψ) D₀ := by
    have hS : Assembly.Strong p D₀ := ⟨hQ ▸ hq, hD₀.1, by unfold Assembly.ExactCovariance; rw [← hQ, ← hqQ]; exact hD₀.2⟩
    have h1 := (S01.strong_iff_isStrongAssignment p D₀).1 hS
    rw [← hQ] at h1
    exact (AllChargeCovariance.ST.isStrongMetric_iff_of_pos hd K hψ hq D₀).2 h1
  refine ⟨Assembly.a p, (Interfaces.i01_holds p).1, D₀, .higher hψ hd hs, fun {Ω} _ P _ h hh ε hε => ?_⟩
  obtain ⟨s, hs, H⟩ := hJ P h hh ε hε
  exact ⟨s, hs, H.mono fun ω hω => hω.1⟩

/-- **The start in all cases** (A1, A2, A3). -/
theorem start (h3 : Nzr.ChargeEq d) (h2 : Nzr.ChargePlane) (c5 : StC5p d) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) :
    ∃ m : Scale → ℝ, (∀ ε, 0 < m ε) ∧ ∃ D₀ : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D₀ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D₀ (h ω) := by
  have hc := isCh_lfppCharge h3 h2 hd hψ ϱ₀ ha₀ ha₀'
  by_cases hcase : d = 2 ∨ lfppCharge ψ ϱ₀ a₀ ≤ 0
  · obtain ⟨D, hD, hDN⟩ := Nzr.exists_normalizedBy h3 h2 hd hψ ϱ₀ ha₀ ha₀' (.shell ha₀ ha₀')
    exact ⟨_, ST.aEps_pos hd ψ ϱ ha₀ ha₀', D, hD, c5 hd ψ _ hψ hc hcase ϱ a₀ ha₀ ha₀' D hD ((ST.isNormalizedBy_shell_iff hd hD a₀).1 hDN)⟩
  · push Not at hcase
    have hd3 : 3 ≤ d := by omega
    obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    have e := h3 hd3 hψ ϱ₀ ha₀ ha₀' K
    rw [e] at hcase ⊢
    exact start_pos hd3 K hψ hcase.2 ϱ

end AlmostSureLFPP.Skel
