import CriticalCase.CD.Radial.Stationary

/-!
# R6: short buffers, (4.2) at `a = 0` with an arbitrary linear rate (packet P-CD-R6)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Lemma 4.1 (4.2) (statement l. 484–490, proof l. 516–524);
blueprint `blueprint/CD-R.md` §R6 (Proposition R6.1, (4.2')); plan `planning/PACKETS-CD.md`, card R6; contract GCR-C2
(linear rate `C₁ e^{−B' Σ A_i}` for every `B'` instead of the paper's `exp(−c Σ A_i² + C Σ A_i)`).

**Early start** (plan rule D-6, ruling CR16): the predecessors R2b, R2d, R4 are not proved yet, so the headline is
delivered as the conditional theorem `measure_short_buffers_le_crit_of`, whose only extra hypotheses are the plan
headlines of R2b (`fwdY_reversible`), R2d (`map_uShift_critLaw`) and R4 (`decay_product_crit`), verbatim, as `Prop`
binders. It closes no node.

**Route** (SIMPLER than CD-R R6.1's Lyapunov chain, report P-CD-R6 F1): the exponential Markov inequality and R4's
product decay. On `{t(c_i + c₁A_i) − t(c_i) < D ∀ i}` one has `e^{−p Σ T_i} ≥ e^{−p D |S|}`, so
`P_*(·) ≤ ∏_i e^{pD} C e^{−√(2p') c₁ A_i}`; with `√(2p') = (B' + 1)/c₁` each factor is `≤ e^{−B' A_i}` once
`A_i ≥ log(e^{pD} C + 1)`. Measurability of the event (the clock at `a = 0` is measurable only on `critGood`) comes
from R2d's `Stationary.tC` and R1's `ae_critGood_critLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ}

namespace Buffers

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- The event "all buffers short" differs from a measurable set only off `critGood`, which is `P_*`-null:
its measure is that of its intersection with `critGood`, a measurable set. -/
theorem measurableSet_short_inter_critGood (hξ : 0 < ξ) (D : ℝ) (S : Finset ℕ) (b e : ℕ → ℝ) :
    MeasurableSet ({ω : envSpace d | ∀ i ∈ S, tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i) < D} ∩ critGood d ξ) := by
  have h : {ω : envSpace d | ∀ i ∈ S, tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i) < D} ∩ critGood d ξ =
      (⋂ i ∈ S, {ω : envSpace d | Stationary.tC ξ (e i, ω) - Stationary.tC ξ (b i, ω) < D}) ∩ critGood d ξ := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => by rw [Stationary.tC_of_mem h2, Stationary.tC_of_mem h2]; exact h1 i hi, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => by rw [← Stationary.tC_of_mem h2, ← Stationary.tC_of_mem (u := b i) h2]; exact h1 i hi,
        h2⟩
  rw [h]
  have hm : ∀ u : ℝ, Measurable fun ω : envSpace d => Stationary.tC ξ (u, ω) := fun u =>
    (Stationary.measurable_tC hξ).comp (measurable_const.prodMk measurable_id)
  refine MeasurableSet.inter ?_ (measurableSet_critGood ξ)
  exact Finset.measurableSet_biInter S fun i _ =>
    measurableSet_lt ((hm (e i)).sub (hm (b i))) measurable_const

/-- Exponential Markov inequality for the event "all durations short" (no measurability of the clock needed:
the event is measured through its trace on `critGood`). -/
theorem measure_short_le_lintegral (hξ : 0 < ξ) [IsProbabilityMeasure μG] {p D : ℝ} (hp : 0 ≤ p)
    (S : Finset ℕ) (b e : ℕ → ℝ) :
    critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i) < D} ≤
      ENNReal.ofReal (Real.exp (p * D * S.card)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i))))
          ∂(critLaw d ξ μG) := by
  set s := {ω : envSpace d | ∀ i ∈ S, tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i) < D}
  set μ := critLaw d ξ μG
  have hG := (ae_critGood_critLaw (μG := μG) hξ).2
  have hdiff : μ (s \ critGood d ξ) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hG.mono fun ω hω h' => h'.2 hω)
  have hsG := measurableSet_short_inter_critGood (d := d) hξ D S b e
  calc μ s = μ (s ∩ critGood d ξ) + μ (s \ critGood d ξ) :=
        (measure_inter_add_sdiff s (measurableSet_critGood ξ)).symm
    _ = ∫⁻ ω, (s ∩ critGood d ξ).indicator 1 ω ∂μ := by
        rw [hdiff, add_zero, lintegral_indicator_one hsG]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (p * D * S.card)) *
          ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i)))) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ s ∩ critGood d ξ
        · rw [indicator_of_mem hω, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_)
          have hsum : ∑ i ∈ S, (tClock ξ 0 ω (e i) - tClock ξ 0 ω (b i)) ≤ ∑ _i ∈ S, D :=
            Finset.sum_le_sum fun i hi => (hω.1 i hi).le
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          nlinarith [mul_le_mul_of_nonneg_left hsum hp]
        · rw [indicator_of_notMem hω]; exact bot_le
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Buffers

open Buffers

set_option linter.unusedVariables false in
/-- **R6 headline, conditional form** (CD Lemma 4.1 (4.2), l. 484–490 / 516–524, in the form (4.2') of CD-R R6.1 —
contract GCR-C2; plan rule D-6, ruling CR16). Fix `D ≥ 1`, `c₁ > 0`, `B' > 0`. There are `A₀, C₁` such that for
deterministic intervals `[c_i, c_i + c₁ A_i]` (`i ∈ S`) with disjoint interiors and `A_i ≥ A₀`,
`P_*(t(c_i + c₁ A_i) − t(c_i) < D ∀ i ∈ S) ≤ C₁ e^{−B' Σ_i A_i}`.
The extra hypotheses are exactly the plan headlines of the start predecessors: `hR2b` = R2b `fwdY_reversible`,
`hR2d` = R2d `map_uShift_critLaw`, `hR4` = R4 `decay_product_crit` (universally closed). Only `hR4` is used (with R1's
`ae_critGood_critLaw` and R2d's measurable clock `Stationary.tC`); `hG`, `hD` enter only through `hR4`. -/
theorem measure_short_buffers_le_crit_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR4 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {p p' : ℝ}, 0 < p' → p' < p →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i - b i)))))
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {D c₁ B' : ℝ} (hD : 1 ≤ D) (hc₁ : 0 < c₁) (hB' : 0 < B') :
    ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) := by
  -- the rate: `√(2p') = (B' + 1)/c₁`, `p = p' + 1`
  set r : ℝ := (B' + 1) / c₁ with hr
  have hr0 : 0 < r := by positivity
  set p' : ℝ := r ^ 2 / 2 with hp'
  have hp'0 : 0 < p' := by positivity
  set p : ℝ := p' + 1 with hp
  have hp0 : 0 ≤ p := by positivity
  have hsq : Real.sqrt (2 * p') = r := by
    rw [show 2 * p' = r ^ 2 by rw [hp']; ring]; exact Real.sqrt_sq hr0.le
  obtain ⟨C, hC, hdec⟩ := hR4 hξ hG hp'0 (lt_add_one p')
  set K : ℝ := Real.exp (p * D) * C with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hC
  refine ⟨max (1 / c₁) (Real.log (K + 1)), 1, lt_max_of_lt_left (by positivity), zero_le_one, ?_⟩
  intro S c A hA hdisj
  have hA1 : ∀ i ∈ S, c i + 1 ≤ c i + c₁ * A i := fun i hi => by
    have h1 : 1 / c₁ ≤ A i := le_trans (le_max_left _ _) (hA i hi)
    have : 1 ≤ c₁ * A i := by rwa [div_le_iff₀' hc₁] at h1
    linarith
  have hb := hdec S c (fun i => c i + c₁ * A i) hA1 hdisj
  -- each factor: `e^{pD} C e^{−(B'+1) A_i} ≤ e^{−B' A_i}`
  have hfac : ∀ i ∈ S, ENNReal.ofReal (Real.exp (p * D)) *
      ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i + c₁ * A i - c i)))) ≤
        ENNReal.ofReal (Real.exp (-(B' * A i))) := by
    intro i hi
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (K + 1) ≤ A i := le_trans (le_max_right _ _) (hA i hi)
    have hKA : K ≤ Real.exp (A i) := by
      have := Real.exp_le_exp.2 hlog
      rw [Real.exp_log (by linarith)] at this
      linarith
    have he : Real.sqrt (2 * p') * (c i + c₁ * A i - c i) = A i + B' * A i := by
      rw [hsq, hr]; field_simp; ring
    rw [he, neg_add, Real.exp_add, ← mul_assoc, ← mul_assoc, ← hK]
    calc K * Real.exp (-A i) * Real.exp (-(B' * A i)) ≤ 1 * Real.exp (-(B' * A i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact hKA
      _ = Real.exp (-(B' * A i)) := one_mul _
  calc critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D}
      ≤ ENNReal.ofReal (Real.exp (p * D * S.card)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S,
            (tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i)))) ∂(critLaw d ξ μG) :=
        measure_short_le_lintegral hξ hp0 S c (fun i => c i + c₁ * A i)
    _ ≤ ENNReal.ofReal (Real.exp (p * D * S.card)) *
          ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i + c₁ * A i - c i)))) := by
        gcongr
    _ = ∏ i ∈ S, (ENNReal.ofReal (Real.exp (p * D)) *
          ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i + c₁ * A i - c i))))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← Real.exp_nat_mul]
        congr 3; ring
    _ ≤ ∏ i ∈ S, ENNReal.ofReal (Real.exp (-(B' * A i))) := Finset.prod_le_prod hfac
    _ = ENNReal.ofReal (1 * Real.exp (-(B' * ∑ i ∈ S, A i))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, one_mul,
          Finset.mul_sum, ← Finset.sum_neg_distrib]

/-! ### Node contracts (conditional; they close nothing until the predecessors land) -/

set_option linter.unusedVariables false in
/-- **Node `cd.lem.4.1#eq4.2`** (contract `cd.lem.4.1#eq4.2@crit-1` under GCR-C2; CD Lemma 4.1 (4.2), statement
l. 484–490, proof l. 516–524), conditional form: for each fixed `D` and proportionality constant `c₁` there are
`A₀, C₁` with `P_*[t(sup I_i) − t(inf I_i) < D ∀ i] ≤ C₁ e^{−B' Σ_i A_i}` for disjoint deterministic
`I_i = [c_i, c_i + c₁ A_i]`, `A_i ≥ A₀`, and every `B' > 0` (the linear rate of GCR-C2 replaces the paper's
`exp(−c Σ A_i² + C Σ A_i)`; every consumer — Lemma 4.3, Prop 4.6 — uses a large linear rate). Same hypotheses as
`measure_short_buffers_le_crit_of`. -/
theorem cd_lem41_eq42_crit_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR4 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {p p' : ℝ}, 0 < p' → p' < p →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i - b i)))))
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
    ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) :=
  fun hD hc₁ hB' => measure_short_buffers_le_crit_of hR2b hR2d hR4 hξ hG hD hc₁ hB'

set_option linter.unusedVariables false in
/-- **Node `cd.lem.4.1`** (contract `cd.lem.4.1@crit-1`, CD Lemma 4.1, statement l. 476–490, proof l. 494–524;
contracts GCR-C2/C2′), conditional form: (4.1) in R5's form (4.1') and (4.2) in the form (4.2') of R6. Extra
hypotheses: the start predecessors' headlines (R2b, R2d, R4) and, because the node also needs `cd.lem.4.1#eq4.1`
(closure predecessor R5, card "to close nodes also"), R5's plan headline `lintegral_prod_duration_rpow_le_crit` as
`hR5`. A conditional helper under a distinct name: it closes nothing. -/
theorem cd_lem41_crit_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR4 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {p p' : ℝ}, 0 < p' → p' < p →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i - b i)))))
    (hR5 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)))
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    (∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b))) ∧
    (∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i)))) :=
  ⟨fun hb hb2 hg₀ => hR5 hξ hG hb hb2 hg₀, cd_lem41_eq42_crit_of hR2b hR2d hR4 hξ hG⟩

end CriticalCase.CD.Radial
