import CriticalCase.CD.Deficit.Sum
import CriticalCase.CD.Deficit.JX
import CriticalCase.CD.Deficit.Osc
import CriticalCase.CD.Deficit.VisitsPlug

/-!
# SUM, unconditional (PLUG-9)

Every conditional theorem of `CriticalCase/CD/Deficit/Sum.lean` and `CriticalCase/CD/Deficit/JX.lean` (P-CD-SUM) with
the landed headlines of OSC and VIS supplied (plug-in from `planning/reports/P-CD-SUM.md`, "Plug-in"):
`hOSC` ← OSC `CriticalCase.CD.Deficit.ae_eventually_oscCol_le` (`CriticalCase/CD/Deficit/Osc.lean`) and
`hVIS` ← VIS `CriticalCase.CD.Deficit.ae_eventually_card_visits_le` (`CriticalCase/CD/Deficit/VisitsPlug.lean`).
The `@fun` form is needed because the binders have implicit arguments `{R C₀ ε}` after explicit ones.
White-noise space `Ω : Type` (ruling CR17; the ProbeA context of the SUM card has `Type*`), context `[NeZero d]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

open ConformalDimension.Chaos (bandField gridN jX)

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **SUM headline** (PACKETS-CD.md, card SUM, verbatim at `Ω : Type`; Lemma 6.1 at `Q = √(2d)`, (6.4) in
cell-chain form, CD l. 890–897, proof l. 945–949), unconditional: for `R ≥ 0`, `η > 0`, `0 < θ < η/(2√(2d))`,
`C₀ > 0`, almost surely, for all large `m`, every `x ∈ B̄(0, R)` has
`∑_{n ≥ 0} sup_{t ∈ [m+n, m+n+1]} sup_{‖y − x‖ ≤ C₀ e^{−(m+n)}} e^{−η V_t(y)} ≤ m^{−θ}`. -/
theorem Deficit.ae_tsum_cellDeficit_le
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R η θ C₀ : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d)))
    (hC₀ : 0 < C₀) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
      ∑' n : ℕ, ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1), ⨆ y ∈ closedBall x (C₀ * Real.exp (-(m + n : ℕ))),
        ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω)) ≤ ENNReal.ofReal ((m : ℝ) ^ (-θ)) :=
  Deficit.ae_tsum_cellDeficit_le_of
    (@fun _ _ _ _ _ hd hW _ _ _ hR hC₀ hε => Deficit.ae_eventually_oscCol_le hd hW hR hC₀ hε)
    (@fun _ _ _ _ _ hd hW _ _ hR hB => Deficit.ae_eventually_card_visits_le hd hW hR hB)
    hd hW hR hη hθ hθη hC₀

/-- **Node `cd.lem.6.1#discrete`** (6.4), unconditional: for compact `K`, `η > 0`, `0 < θ < η/(2√(2d))`, almost
surely, for all large `m`, every `x ∈ K` has `∑_{n ≥ m} e^{−η V_n(x)} ≤ m^{−θ}` (the series converges). -/
theorem Deficit.ae_tsum_exp_defV_le
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      Summable (fun n : ℕ => Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω)) ∧
        ∑' n : ℕ, Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω) ≤ (m : ℝ) ^ (-θ) :=
  Deficit.ae_tsum_exp_defV_le_of
    (@fun _ _ _ _ _ hd hW _ _ _ hR hC₀ hε => Deficit.ae_eventually_oscCol_le hd hW hR hC₀ hε)
    (@fun _ _ _ _ _ hd hW _ _ hR hB => Deficit.ae_eventually_card_visits_le hd hW hR hB)
    hd hW hK hη hθ hθη

/-- **Node `cd.lem.6.1#integral-version`**, unconditional: same quantifiers; `t ↦ e^{−η V_t(x)}` is integrable on
`(m, ∞)` and `∫_m^∞ e^{−η V_t(x)} dt ≤ m^{−θ}`. -/
theorem Deficit.ae_integral_exp_defV_le
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      IntegrableOn (fun t => Real.exp (-η * Deficit.defV P W t x ω)) (Ioi (m : ℝ)) ∧
        ∫ t in Ioi (m : ℝ), Real.exp (-η * Deficit.defV P W t x ω) ≤ (m : ℝ) ^ (-θ) :=
  Deficit.ae_integral_exp_defV_le_of
    (@fun _ _ _ _ _ hd hW _ _ _ hR hC₀ hε => Deficit.ae_eventually_oscCol_le hd hW hR hC₀ hε)
    (@fun _ _ _ _ _ hd hW _ _ hR hB => Deficit.ae_eventually_card_visits_le hd hW hR hB)
    hd hW hK hη hθ hθη

/-- **Node `cd.lem.6.1`** (Lemma 6.1 at `Q = √(2d)`), unconditional: the discrete and integral forms of (6.4) on
one almost-sure event. -/
theorem Deficit.lemma61
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      (Summable (fun n : ℕ => Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω)) ∧
        ∑' n : ℕ, Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω) ≤ (m : ℝ) ^ (-θ)) ∧
      (IntegrableOn (fun t => Real.exp (-η * Deficit.defV P W t x ω)) (Ioi (m : ℝ)) ∧
        ∫ t in Ioi (m : ℝ), Real.exp (-η * Deficit.defV P W t x ω) ≤ (m : ℝ) ^ (-θ)) :=
  Deficit.lemma61_of
    (@fun _ _ _ _ _ hd hW _ _ _ hR hC₀ hε => Deficit.ae_eventually_oscCol_le hd hW hR hC₀ hε)
    (@fun _ _ _ _ _ hd hW _ _ hR hB => Deficit.ae_eventually_card_visits_le hd hW hR hB)
    hd hW hK hη hθ hθη

/-- **Node `cd.eq.6.12#compact-exhaustion`** (CD l. 1025–1027), unconditional: for `ξ > 0`, `0 < θ < ξ/(2√(2d))`,
almost surely, for every compact `K`, the integral version of (6.4) with `η = ξ` holds eventually and the tails
`m ↦ ∫_m^∞ e^{ξ(H_t(x) − γt)} dt` tend to `0` uniformly on `K`. -/
theorem Deficit.ae_compactExhaustion
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {ξ θ : ℝ} (hξ : 0 < ξ) (hθ : 0 < θ)
    (hθξ : θ < ξ / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K →
      (∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
        IntegrableOn (fun t => Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) (Ioi (m : ℝ)) ∧
          ∫ t in Ioi (m : ℝ), Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) ≤ (m : ℝ) ^ (-θ)) ∧
      TendstoUniformlyOn (fun (m : ℝ) (x : Rd d) =>
        ∫ t in Ioi m, Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) 0 atTop K :=
  Deficit.ae_compactExhaustion_of
    (@fun _ _ _ _ _ hd hW _ _ _ hR hC₀ hε => Deficit.ae_eventually_oscCol_le hd hW hR hC₀ hε)
    (@fun _ _ _ _ _ hd hW _ _ hR hB => Deficit.ae_eventually_card_visits_le hd hW hR hB)
    hd hW hξ hθ hθξ

/-- **Node `cd.eq.6.12`** (CD (6.12), l. 1020–1028; ProbeA statement), unconditional: for `ξ > 0`, almost surely
`J_X(x)` is finite and positive for every `x`, `x ↦ J_X(x)` is continuous, the tails vanish uniformly on compacts and
`J_X`, `J_X⁻¹` are bounded on compacts. -/
theorem Deficit.ae_jX_crit
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, (∀ x, IntegrableOn (fun t => Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) (Ioi 0)) ∧
      (∀ x, 0 < jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω) ∧
      Continuous (fun x => jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω) ∧
      (∀ K : Set (Rd d), IsCompact K → ∀ ε > 0, ∃ m : ℝ, ∀ x ∈ K,
        ∫ t in Ioi m, Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) ≤ ε) ∧
      (∀ K : Set (Rd d), IsCompact K → ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ K,
        a ≤ jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω ∧ jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω ≤ b) :=
  Deficit.ae_jX_crit_of
    (@fun _ _ _ _ _ hd hW _ _ _ hR hC₀ hε => Deficit.ae_eventually_oscCol_le hd hW hR hC₀ hε)
    (@fun _ _ _ _ _ hd hW _ _ hR hB => Deficit.ae_eventually_card_visits_le hd hW hR hB)
    hd hW hξ

end CriticalCase.CD
