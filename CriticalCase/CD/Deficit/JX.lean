import CriticalCase.CD.Deficit.Sum
import ConformalDimension.Chaos.InwardIntegral

/-!
# Packet SUM, second part: the inward integral `J_X` (6.12) at `Q = γ_c = √(2d)` (CD l. 1020–1028; blueprint
`CD-C.md` §3.6)

Notation: `H_t(x) = bandField P W t x`, `γ = √(2d)`, `J_X(x) = ∫_0^∞ e^{ξ(H_t(x) − γ t)} dt`
(`ConformalDimension.Chaos.jX`).

* `Deficit.ae_compactExhaustion_of` (node `cd.eq.6.12#compact-exhaustion`, conditional on OSC and VIS): almost surely,
  simultaneously for every compact `K`, the integral version of (6.4) with `η = ξ` holds on `K`, and the tails
  `∫_m^∞ e^{ξ(H_t(x) − γt)} dt` tend to `0` uniformly on `K`.
* `Deficit.ae_jX_crit_of` (node `cd.eq.6.12`, conditional on OSC and VIS): almost surely `J_X` is finite, positive and
  continuous, with uniformly vanishing tails on compacts, and `J_X`, `J_X⁻¹` are bounded on compacts. Continuity: the
  truncations `∫_0^m` are continuous (joint continuity of the band field) and converge locally uniformly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

open ConformalDimension.Chaos (bandField gridN jX isBandField_bandField continuous_jX_integrand)

variable {d : ℕ}

/-- `e^{−ξ V_t(x)} = e^{ξ(H_t(x) − γ t)}`. -/
theorem Deficit.exp_neg_defV_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (ξ t : ℝ)
    (x : Rd d) (ω : Ω) :
    Real.exp (-ξ * Deficit.defV P W t x ω) = Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) := by
  simp only [Deficit.defV]; congr 1; ring

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

set_option linter.unusedVariables false in
/-- **Node `cd.eq.6.12#compact-exhaustion`** (contract `cd.eq.6.12#compact-exhaustion@crit-1`; CD l. 1025–1027),
conditional on OSC's and VIS's plan headlines (plan rule D-6; closes nothing). For `ξ > 0` and a fixed
`0 < θ < ξ/(2√(2d))`: almost surely, simultaneously for every compact `K`,
(i) for all large `m`, every `x ∈ K` has `t ↦ e^{ξ(H_t(x) − γt)}` integrable on `(m, ∞)` with
`∫_m^∞ e^{ξ(H_t(x) − γt)} dt ≤ m^{−θ}` (the integral version of (6.4) with `η = ξ`), and
(ii) the tails `m ↦ ∫_m^∞ e^{ξ(H_t(x) − γt)} dt` (`m` real) tend to `0` uniformly on `K`.
Countable exhaustion by the balls `B̄(0, j)`, `j ∈ ℕ`. -/
theorem Deficit.ae_compactExhaustion_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    (hVIS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B),
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
        (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
          Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {ξ θ : ℝ} (hξ : 0 < ξ) (hθ : 0 < θ)
    (hθξ : θ < ξ / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K →
      (∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
        IntegrableOn (fun t => Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) (Ioi (m : ℝ)) ∧
          ∫ t in Ioi (m : ℝ), Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) ≤ (m : ℝ) ^ (-θ)) ∧
      TendstoUniformlyOn (fun (m : ℝ) (x : Rd d) =>
        ∫ t in Ioi m, Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) 0 atTop K := by
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) j,
      IntegrableOn (fun t => Real.exp (-ξ * Deficit.defV P W t x ω)) (Ioi (m : ℝ)) ∧
        ∫ t in Ioi (m : ℝ), Real.exp (-ξ * Deficit.defV P W t x ω) ≤ (m : ℝ) ^ (-θ) :=
    ae_all_iff.2 fun j =>
      Deficit.ae_integral_exp_defV_le_of hOSC hVIS hd hW (isCompact_closedBall _ _) hξ hθ hθξ
  filter_upwards [hall] with ω hω K hK
  obtain ⟨r, -, hr⟩ := Deficit.exists_closedBall_of_isCompact hK
  obtain ⟨j, hj⟩ := exists_nat_ge r
  have hKj : K ⊆ closedBall (0 : Rd d) j := hr.trans (closedBall_subset_closedBall hj)
  simp only [Deficit.exp_neg_defV_eq] at hω
  have hrate : ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      IntegrableOn (fun t => Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) (Ioi (m : ℝ)) ∧
        ∫ t in Ioi (m : ℝ), Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) ≤ (m : ℝ) ^ (-θ) :=
    (hω j).mono fun m hm x hx => hm x (hKj hx)
  refine ⟨hrate, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (-θ) < ε :=
    ((tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)
  obtain ⟨m₀, hm₀⟩ := (hrate.and hsmall).exists
  filter_upwards [eventually_ge_atTop (m₀ : ℝ)] with m hm x hx
  obtain ⟨hI, hle⟩ := hm₀.1 x hx
  have hnn : ∀ t, 0 ≤ Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) := fun t =>
    (Real.exp_pos _).le
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t _ => hnn t)]
  calc ∫ t in Ioi m, Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))
      ≤ ∫ t in Ioi (m₀ : ℝ), Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) :=
        setIntegral_mono_set hI (Eventually.of_forall fun t => hnn t) (Ioi_subset_Ioi hm).eventuallyLE
    _ ≤ (m₀ : ℝ) ^ (-θ) := hle
    _ < ε := hm₀.2

set_option linter.unusedVariables false in
/-- **Node `cd.eq.6.12`** (contract `cd.eq.6.12@crit-1`; CD (6.12), l. 1020–1028), conditional on OSC's and VIS's plan
headlines (plan rule D-6; closes nothing). For `ξ > 0`, almost surely: for every `x` the integrand
`t ↦ e^{ξ(H_t(x) − γt)}` is integrable on `(0, ∞)` (`J_X(x)` is finite), `J_X(x) > 0`, `x ↦ J_X(x)` is continuous,
the tails `∫_m^∞` vanish uniformly on every compact set, and `J_X`, `J_X⁻¹` are bounded on every compact set
(`0 < a ≤ J_X ≤ b`). The critical twin of `ConformalDimension.Chaos.IsBandField.ae_jX` (whose exponential tail is
replaced by the uniform vanishing). -/
theorem Deficit.ae_jX_crit_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    (hVIS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B),
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
        (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
          Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, (∀ x, IntegrableOn (fun t => Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t))) (Ioi 0)) ∧
      (∀ x, 0 < jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω) ∧
      Continuous (fun x => jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω) ∧
      (∀ K : Set (Rd d), IsCompact K → ∀ ε > 0, ∃ m : ℝ, ∀ x ∈ K,
        ∫ t in Ioi m, Real.exp (ξ * (bandField P W t x ω - Real.sqrt (2 * d) * t)) ≤ ε) ∧
      (∀ K : Set (Rd d), IsCompact K → ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ K,
        a ≤ jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω ∧ jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω ≤ b) := by
  set γ := Real.sqrt (2 * d) with hγdef
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  set θ : ℝ := ξ / (4 * γ) with hθdef
  have hθ : 0 < θ := by positivity
  have hθξ : θ < ξ / (2 * γ) := by
    rw [hθdef]; exact div_lt_div_of_pos_left hξ (by positivity) (by linarith)
  have hH := isBandField_bandField hW
  filter_upwards [Deficit.ae_compactExhaustion_of hOSC hVIS hd hW hξ hθ hθξ] with ω hω
  set g : Rd d → ℝ → ℝ := fun x t => Real.exp (ξ * (bandField P W t x ω - γ * t)) with hg
  have hgc : ∀ x, Continuous (g x) := fun x => continuous_jX_integrand hH ξ γ x ω
  have hnn : ∀ x t, 0 ≤ g x t := fun x t => (Real.exp_pos _).le
  -- finiteness
  have hint : ∀ x, IntegrableOn (g x) (Ioi 0) := by
    intro x
    obtain ⟨m, hm⟩ := (hω {x} isCompact_singleton).1.exists
    have h1 : IntegrableOn (g x) (Ioi (m : ℝ)) := (hm x rfl).1
    have h0 : IntegrableOn (g x) (Ioc 0 (m : ℝ)) := (hgc x).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg m)]
    exact h0.union h1
  -- positivity
  have hpos : ∀ x, 0 < jX (bandField P W) ξ γ x ω := fun x => by
    rw [jX, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => hnn x t) (hint x)]
    have hsupp : Function.support (g x) = univ := Function.support_eq_univ fun t => (Real.exp_pos _).ne'
    rw [hsupp, univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  -- continuity: the truncations converge locally uniformly
  have hjoint : Continuous (Function.uncurry g) :=
    Real.continuous_exp.comp (continuous_const.mul (((hH.continuous ω).comp continuous_swap).sub
      (continuous_const.mul continuous_snd)))
  have hloc : TendstoLocallyUniformly (fun (m : ℝ) (x : Rd d) => ∫ t in (0 : ℝ)..m, g x t)
      (fun x => jX (bandField P W) ξ γ x ω) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have hU := (hω K hK).2
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε, eventually_ge_atTop 0] with m hm hm0 x hx
    have e : jX (bandField P W) ξ γ x ω - ∫ t in (0 : ℝ)..m, g x t = ∫ t in Ioi m, g x t := by
      rw [jX, ← intervalIntegral.integral_interval_add_Ioi (hint x) ((hint x).mono_set (Ioi_subset_Ioi hm0))]
      ring
    have h := hm x hx
    rw [Pi.zero_apply, dist_zero_left] at h
    rw [Real.dist_eq, e]
    exact h
  have hcont : Continuous fun x => jX (bandField P W) ξ γ x ω :=
    hloc.continuous (Frequently.of_forall fun m =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 m)
  refine ⟨hint, hpos, hcont, fun K hK ε hε => ?_, fun K hK => ?_⟩
  · obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.1 (hω K hK).2 ε hε).exists
    refine ⟨m, fun x hx => ?_⟩
    have h := hm x hx
    rw [Pi.zero_apply, dist_zero_left] at h
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h.le)
  · rcases K.eq_empty_or_nonempty with hK0 | hKne
    · exact ⟨1, 1, one_pos, fun x hx => by rw [hK0] at hx; exact absurd hx (notMem_empty x)⟩
    obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    obtain ⟨x₂, hx₂, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
    exact ⟨jX (bandField P W) ξ γ x₁ ω, jX (bandField P W) ξ γ x₂ ω, hpos x₁, fun x hx => ⟨hmin hx, hmax hx⟩⟩

end CriticalCase.CD
