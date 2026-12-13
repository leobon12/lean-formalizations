import HigherDimLQGContinuity.Core.Interfaces
import HigherDimLQGContinuity.Norm.Rho
import HigherDimLQGContinuity.Param.Defs
import HigherDimLQGMetric.Sec4.Lemma41Uniform
import LQGMetric.Statement.LFPP
import Mathlib.Basic.Real.Pointwise

/-!
# Median normalization and law transfer (packet PF-NORM of `planning/PLAN-F.md`)

F p. 2, (1.4) and p. 19–20 (§8): the metrics of Theorem 1.1 / Corollary 8.2 are normalized so that a positively
homogeneous functional `Φ` of the metric has lower median one (`Φ = eval (0, e₁)`: `IsLowerMedianOne`; `Φ = faceDist d`:
`IsFaceMedianOne`). Since the mean-log normalization `ρ^E = e^{-logMean E} E` (HDC `rho`) is a deterministic positive
multiple of `E`, a median-one metric is `ρ^E / med Φ(ρ^E)`.

Main results:
* `lowerMedian_const_mul`: `med(c X) = c · med X` for `c > 0`, **any** measure and **any** `X` (no measurability: the
  lower median is defined through the outer measure, and the threshold set scales by `c`);
* `rho_eq_smul_of_median` / `eq_rho_div_median_of_median`: the normalization identity holds **for every `g`** with no
  hypothesis besides `hΦ` and `hN` (no strong-metric property, integrability or `d ≥ 2` needed — `rho` is literally
  `e^{-logMean E} • E` by `HigherDimLQGContinuity.rho_apply`);
* `ae_eq_rho_div_median`: the plan's statement (a corollary; its extra hypotheses are unused);
* `map_eq_normLGFLaw`, `eLpNorm_comp_of_isNormalizedLGF`: law transfer of `eLpNorm`/`MemLp` from `normLGFLaw d` to any
  pinned LGF (`HigherDimLQGMetric.l9b_map_eq_normLGFLaw` + Mathlib's `eLpNorm_map_measure`, `memLp_map_measure_iff`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal Pointwise

variable {d : ℕ}

/-- The lower median scales exactly under positive constants, for every measure and every (possibly non-measurable)
`X`. -/
theorem lowerMedian_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (X : α → ℝ) {c : ℝ} (hc : 0 < c) :
    LQGMetric.lowerMedian μ (fun x => c * X x) = c * LQGMetric.lowerMedian μ X := by
  unfold LQGMetric.lowerMedian
  have hset : {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ μ {x | c * X x ≤ m}} =
      c • {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ μ {x | X x ≤ m}} := by
    ext m
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [Set.mem_ofPred_eq, smul_eq_mul]
    have : {x | c * X x ≤ m} = {x | X x ≤ c⁻¹ * m} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    rw [this]
  rw [hset, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- `ρ^E_g = e^{-logMean E} • E_g` as continuous functions. -/
theorem rho_val_eq_smul (E : DistRd d → ContMetric d) (g : DistRd d) :
    (rho E g).1 = Real.exp (-logMean E) • (E g).1 := by
  ext p
  rw [rho_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- The lower median of a positively homogeneous functional of `ρ^E` is `e^{-logMean E}` times that of `E`. -/
theorem lowerMedian_rho {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : DistRd d → ContMetric d) (Φ : C(Rd d × Rd d, ℝ) → ℝ) (hΦ : ∀ c : ℝ, 0 < c → ∀ F, Φ (c • F) = c * Φ F)
    (G : α → DistRd d) :
    LQGMetric.lowerMedian μ (fun x => Φ (rho E (G x)).1) =
      Real.exp (-logMean E) * LQGMetric.lowerMedian μ (fun x => Φ (E (G x)).1) := by
  simp only [rho_val_eq_smul, hΦ _ (Real.exp_pos _)]
  exact lowerMedian_const_mul μ _ (Real.exp_pos _)

/-- **Normalization identity, everywhere.** If `med Φ(E) = 1` under `μ`, then `E_g = ρ^E_g / med Φ(ρ^E)` for every
`g`. -/
theorem rho_eq_smul_of_median (μ : Measure (DistRd d)) {E : DistRd d → ContMetric d}
    (Φ : C(Rd d × Rd d, ℝ) → ℝ) (hΦ : ∀ c : ℝ, 0 < c → ∀ F, Φ (c • F) = c * Φ F)
    (hN : LQGMetric.lowerMedian μ (fun g => Φ (E g).1) = 1) (g : DistRd d) :
    (E g).1 = (LQGMetric.lowerMedian μ (fun g' => Φ (rho E g').1))⁻¹ • (rho E g).1 := by
  have h := lowerMedian_rho μ E Φ hΦ id
  simp only [id] at h
  rw [h, hN, mul_one, rho_val_eq_smul, inv_smul_smul₀ (Real.exp_pos _).ne']

set_option linter.unusedVariables false in
/-- **PF-NORM (plan statement).** A strong metric normalized by a positively homogeneous functional `Φ` is
`ρ / med Φ(ρ)`. Only `hΦ` and `hN` are used: the identity holds for every `g` (`rho_eq_smul_of_median`). -/
theorem ae_eq_rho_div_median (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    (hint : Integrable (fun g => Real.log ((E g).1 (0, e₁ d))) (normLGFLaw d))
    (Φ : C(Rd d × Rd d, ℝ) → ℝ) (hΦ : ∀ c : ℝ, 0 < c → ∀ F, Φ (c • F) = c * Φ F)
    (hN : LQGMetric.lowerMedian (normLGFLaw d) (fun g => Φ (E g).1) = 1) :
    ∀ᵐ g ∂(normLGFLaw d), (E g).1 =
      (LQGMetric.lowerMedian (normLGFLaw d) (fun g' => Φ (rho E g').1))⁻¹ • (rho E g).1 :=
  Eventually.of_forall (rho_eq_smul_of_median _ Φ hΦ hN)

/-- The law of every pinned LGF on a probability space is `normLGFLaw d` (`d ≥ 2`). -/
theorem map_eq_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) : P.map h = normLGFLaw d :=
  l9b_map_eq_normLGFLaw hd hh

/-- **PF-NORM (plan statement), law transfer.** `eLpNorm` and `MemLp` of a functional `F` of the field are the same
under `normLGFLaw d` and on every pinned LGF. -/
theorem eLpNorm_comp_of_isNormalizedLGF (hd : 2 ≤ d) {F : DistRd d → ℝ} (hF : AEStronglyMeasurable F (normLGFLaw d))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (p : ℝ≥0∞) :
    eLpNorm (fun ω => F (h ω)) p P = eLpNorm F p (normLGFLaw d) ∧
      (MemLp (fun ω => F (h ω)) p P ↔ MemLp F p (normLGFLaw d)) := by
  have hmap := map_eq_normLGFLaw hd P hh
  have hm : AEMeasurable h P := hh.1.measurable.aemeasurable
  rw [← hmap] at hF ⊢
  exact ⟨(eLpNorm_map_measure hF hm).symm, (memLp_map_measure_iff hF hm).symm⟩

end SmallParameterAllDim.F
