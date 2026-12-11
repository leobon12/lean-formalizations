import LBMHigherDim.ConeLBM.Coupling.Increase
import LBMHigherDim.Spectral.Diverge

/-!
# Lower bounds for the coupled cone measure at the dyadic scales (proof of Proposition L6.8 (d))

Deterministic tools for the divergence of the cone clock. With `t_n = n log 2`, `β'' = β − 2ε`:
* `exists_cplDens_ge`: on `CplGood`, `e^{−α(4εt_n + K)} |y|^{−αβ''} 1_{y≠0} ≤ e^{αφ(y)} 1_{y≠0}` for `|y| ≤ 2·2^n`, and
  `S(−t_n) ≥ −εt_n − K` (sublinearity of `S⋆`, `S`), so `µ⋆ ≥ D_n µ_{h−β'' log|·|}` on `B̄(0, 2·2^n)`
  (`cplGMC_ge_restrict`);
* `scaleMeasure_restrict_closedBall`: dilation commutes with restriction to balls centred at `0`;
* `IsKatoPB.mono`: `𝒦_pb` is closed under domination.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **The density lower bound at scale `2^n`** (proof of Proposition L6.8 (d)): on `CplGood`, for `ε > 0` there is `K` with,
for every `n` and `|y| ≤ 2·2^n`, `e^{−α(4ε n log 2 + K)} |y|^{−α(β−2ε)} 1_{y≠0} ≤ e^{αφ(y)} 1_{y≠0}`, and
`S(−n log 2) ≥ −ε n log 2 − K`. -/
theorem exists_cplDens_ge {α β ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω) :
    ∃ K : ℝ, (∀ n : ℕ, ∀ y : Rd d, ‖y‖ ≤ 2 * 2 ^ n →
      ENNReal.ofReal (Real.exp (-(α * (4 * ε * (n * Real.log 2) + K)))) * logDensity α (β - 2 * ε) y ≤
        cplDens α β ω y) ∧
      ∀ n : ℕ, -(ε * (n * Real.log 2)) - K ≤ radPathM ω.1 (-(n * Real.log 2)) := by
  obtain ⟨C₁, hC₁⟩ := hω.subStar ε hε
  obtain ⟨C₂, hC₂⟩ := hω.sub ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * ε * Real.log 2 + |C₁| + |C₂|, fun n y hy => ?_, fun n => ?_⟩
  · set tn : ℝ := n * Real.log 2 with htn
    have htn0 : 0 ≤ tn := by positivity
    by_cases hy0 : y = 0
    · simp [hy0, logDensity_zero]
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    rw [cplDens_of_ne ω hy0, logDensity_of_ne hy0]
    set t := -Real.log ‖y‖ with ht
    have hlog : Real.log ‖y‖ ≤ Real.log 2 + tn := by
      have h1 := Real.log_le_log hpos hy
      rwa [Real.log_mul two_ne_zero (pow_ne_zero _ two_ne_zero), Real.log_pow] at h1
    have hts : -tn - Real.log 2 ≤ t := by rw [ht]; linarith
    have hφ : cplPhi β ω y = ω.2 t - radPathM ω.1 t + β * t := by
      simp only [cplPhi, radialValue, ht]; ring
    have hrpow : ‖y‖ ^ (-(α * (β - 2 * ε))) = Real.exp (α * (β - 2 * ε) * t) := by
      rw [Real.rpow_def_of_pos hpos, ht]; ring_nf
    rw [hrpow, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hφ]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := hC₁ t
    have h2 := hC₂ t
    have h3 := neg_abs_le (ω.2 t)
    have h4 := le_abs_self (radPathM ω.1 t)
    have h5 := le_abs_self C₁
    have h6 := le_abs_self C₂
    have hkey : ε * t - ε * |t| ≥ -(2 * ε * tn) - 2 * ε * Real.log 2 := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0]; nlinarith
      · rw [abs_of_neg h0]; nlinarith
    have hin : -(4 * ε * tn + (4 * ε * Real.log 2 + |C₁| + |C₂|)) + (β - 2 * ε) * t ≤
        ω.2 t - radPathM ω.1 t + β * t := by nlinarith
    nlinarith
  · have h2 := hC₂ (-(n * Real.log 2))
    have h3 := neg_abs_le (radPathM ω.1 (-(n * Real.log 2)))
    have h6 := le_abs_self C₂
    have h0 : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
    rw [abs_neg, abs_of_nonneg h0] at h2
    nlinarith [abs_nonneg C₁, mul_pos hε hl2]

/-- On `CplGood`, `S(−n log 2) = h_{2^n}(0)`. -/
theorem radPathM_neg_eq_sphereAvg {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω) (n : ℕ) :
    radPathM ω.1 (-(n * Real.log 2)) = sphereAvg ω.1 ((2 : ℝ) ^ n) 0 := by
  rw [radPathM_eq hω.radial, radialPath_apply hω.radial, GMCTilings.radialProfile, neg_neg, Real.exp_nat_mul,
    Real.exp_log two_pos]

/-- **`𝒦_pb` is closed under domination.** -/
theorem IsKatoPB.mono {μ ν : Measure (Euc d)} (hμ : IsKatoPB μ) (h : ν ≤ μ) : IsKatoPB ν := by
  obtain ⟨hlf, a, ha, hpb⟩ := hμ
  refine ⟨Measure.isLocallyFiniteMeasure_of_le (H := hlf) h, a, ha, fun R hR => ?_⟩
  obtain ⟨C, hC⟩ := hpb R hR
  exact ⟨C, fun x hx r hr => (h _).trans (hC x hx r hr)⟩

/-- Dilation commutes with restriction to balls centred at `0`. -/
theorem scaleMeasure_restrict_closedBall (ν : Measure (Euc d)) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    GMCTilings.scaleMeasure 0 c (ν.restrict (closedBall 0 (c * R))) =
      (GMCTilings.scaleMeasure 0 c ν).restrict (closedBall 0 R) := by
  have hinv : Measurable fun x : Euc d => c⁻¹ • (x - 0) := (measurable_const_smul _).comp (measurable_id.sub_const _)
  ext A hA
  rw [GMCTilings.scaleMeasure, GMCTilings.scaleMeasure, Measure.smul_apply, Measure.restrict_apply hA,
    Measure.smul_apply, Measure.map_apply hinv hA, Measure.map_apply hinv (hA.inter measurableSet_closedBall),
    Measure.restrict_apply (hinv hA)]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff, sub_zero, norm_smul, norm_inv,
    Real.norm_of_nonneg hc.le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [inv_mul_le_iff₀ hc]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [inv_mul_le_iff₀ hc] at h2; exact h2⟩

/-- **The domination at scale `2^n`**: `D_n µ_{h−β'' log|·|, α}|_{B̄(0, 2^n·2)} ≤ µ⋆` under the density bound of
`exists_cplDens_ge`. -/
theorem cplGMC_ge_restrict {α β β'' : ℝ} {ω : DistRd d × C(ℝ, ℝ)} {D R : ℝ}
    (hK : ∀ y : Rd d, ‖y‖ ≤ R → ENNReal.ofReal D * logDensity α β'' y ≤ cplDens α β ω y) :
    ENNReal.ofReal D • ((canonGMC α ω.1).withDensity (logDensity α β'')).restrict (closedBall 0 R) ≤
      cplGMC α β ω := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_closedBall),
    cplGMC, withDensity_apply _ hs, smul_eq_mul, ← lintegral_const_mul _ (measurable_logDensity α β'')]
  calc ∫⁻ y in s ∩ closedBall 0 R, ENNReal.ofReal D * logDensity α β'' y ∂(canonGMC α ω.1)
      ≤ ∫⁻ y in s ∩ closedBall 0 R, cplDens α β ω y ∂(canonGMC α ω.1) :=
        setLIntegral_mono (measurable_cplDens α β ω) fun y hy => hK y (mem_closedBall_zero_iff.1 hy.2)
    _ ≤ ∫⁻ y in s, cplDens α β ω y ∂(canonGMC α ω.1) := lintegral_mono_set inter_subset_left

/-- Restriction to a fixed set is a measurable operation on measures. -/
theorem measurable_restrict_comp {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)} (hM : Measurable M)
    (B : Set (Euc d)) (hB : MeasurableSet B) : Measurable fun x => (M x).restrict B := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [Measure.restrict_apply hS]
  exact (Measure.measurable_coe (hS.inter hB)).comp hM

end LBMHigherDim
