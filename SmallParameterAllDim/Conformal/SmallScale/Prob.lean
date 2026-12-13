import HigherDimLQGMetric.LfppTight.LogCovDominated
import HigherDimLQGMetric.Sphere.Conv
import HigherDimLFPP.Field.LogEnergy

/-!
# Pairings with small test functions are small in probability (packet C9)

In the comparison of `blueprint/C.md` Prop 3.4 (website note [C], p. 9, Lemma 3.1's "convergence" step) the coordinates
of the pulled-back field `g ↦ ⟨h, τ_n g⟩` and of the similarity field `g ↦ ⟨h, τ_S g⟩` differ by the pairing of `h` with
the mean-zero test function `τ_n g − τ_S g`, whose sup norm tends to `0` with supports in a fixed ball. This file proves
that such pairings tend to `0` in probability, uniformly over all whole-space LGFs:

* `integrable_log_norm_sub_closedBall`: `log |x − y|` is integrable on `B̄_R × B̄_R` (HigherDimLFPP's small-ball
  criterion `HigherDimLFPP.integrable_log_norm_sub_of_smallBall`);
* `abs_logCovRd_le_sq`: `|logCovRd φ φ| ≤ C_R ‖φ‖_∞²` for `φ` supported in `B̄_R` (HDM's
  `l6a_abs_logCovRd_le_energy` with the dominating measure `‖φ‖_∞ · Leb|_{B̄_R}`);
* `prob_le_logCovRd`: Chebyshev, `P(ε ≤ |⟨h, φ⟩|) ≤ logCovRd φ φ / ε²` for mean-zero `φ`;
* `tendsto_prob_pairing`: the sequential statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `log |x − y|` is integrable for the product of Lebesgue measure restricted to a closed ball. -/
theorem integrable_log_norm_sub_closedBall (hd : 1 ≤ d) (R : ℝ) :
    Integrable (fun p : Rd d × Rd d => Real.log ‖p.1 - p.2‖)
      ((volume.restrict (closedBall (0 : Rd d) R)).prod (volume.restrict (closedBall (0 : Rd d) R))) := by
  set μR : Measure (Rd d) := volume.restrict (closedBall (0 : Rd d) R) with hμR
  have : IsFiniteMeasure μR := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  set V1 : ℝ := volume.real (closedBall (0 : Rd d) 1) with hV1
  set VR : ℝ := volume.real (closedBall (0 : Rd d) R) with hVR
  have hV10 : 0 ≤ V1 := measureReal_nonneg
  have hVR0 : 0 ≤ VR := measureReal_nonneg
  refine HigherDimLFPP.integrable_log_norm_sub_of_smallBall (A := V1 + VR) (D := |R|) (by positivity) ?_ ?_
  · intro z s hs
    have hle1 : μR.real (closedBall z s) ≤ s ^ d * V1 := by
      have h1 : μR.real (closedBall z s) ≤ volume.real (closedBall z s) :=
        ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_apply_le _ _)
      rw [Measure.addHaar_real_closedBall' volume z hs.le, finrank_euclideanSpace_fin] at h1
      exact h1
    have hle2 : μR.real (closedBall z s) ≤ VR := by
      have h2 : μR.real (closedBall z s) ≤ μR.real univ := measureReal_mono (subset_univ _)
      have h3 : μR.real univ = VR := by
        simp only [Measure.real, hμR, Measure.restrict_apply_univ, hVR]
      linarith
    rcases le_total s 1 with h | h
    · have hsd : s ^ d ≤ s := pow_le_of_le_one hs.le h (by omega)
      have : s ^ d * V1 ≤ s * V1 := mul_le_mul_of_nonneg_right hsd hV10
      nlinarith
    · nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact hz.trans (le_abs_self R)

/-- **The log covariance of a bounded function with support in a ball**: `|logCovRd φ φ| ≤ C_R c²` when `|φ| ≤ c` and
`φ = 0` off `B̄_R`. -/
theorem abs_logCovRd_le_sq (hd : 1 ≤ d) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Rd d → ℝ) (c : ℝ), Measurable φ → Integrable φ → 0 ≤ c → (∀ x, |φ x| ≤ c) →
      (∀ x, R < ‖x‖ → φ x = 0) → |logCovRd φ φ| ≤ C * c ^ 2 := by
  set μR : Measure (Rd d) := volume.restrict (closedBall (0 : Rd d) R) with hμR
  have : IsFiniteMeasure μR := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hint := integrable_log_norm_sub_closedBall hd R
  refine ⟨∫ p, |Real.log ‖p.1 - p.2‖| ∂(μR.prod μR), integral_nonneg fun _ => abs_nonneg _, ?_⟩
  intro φ c hφm hφi hc hφc hφ0
  set lam : Measure (Rd d) := ENNReal.ofReal c • μR with hlam
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure lam := ⟨by
    rw [hlam, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hdom : posM (fun x => |φ x|) ≤ lam := by
    have h1 : (fun z => ENNReal.ofReal |φ z|) ≤
        (closedBall (0 : Rd d) R).indicator (fun _ => ENNReal.ofReal c) := by
      intro z
      by_cases hz : z ∈ closedBall (0 : Rd d) R
      · rw [indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal (hφc z)
      · rw [indicator_of_notMem hz]
        have hz' : R < ‖z‖ := by
          rw [mem_closedBall, dist_zero_right, not_le] at hz
          exact hz
        show ENNReal.ofReal |φ z| ≤ 0
        rw [hφ0 z hz', abs_zero, ENNReal.ofReal_zero]
    calc posM (fun x => |φ x|) = volume.withDensity (fun z => ENNReal.ofReal |φ z|) := rfl
      _ ≤ volume.withDensity ((closedBall (0 : Rd d) R).indicator (fun _ => ENNReal.ofReal c)) :=
          withDensity_mono (ae_of_all _ h1)
      _ = lam := by rw [withDensity_indicator measurableSet_closedBall, withDensity_const]
  have hprod : lam.prod lam = ENNReal.ofReal c • ENNReal.ofReal c • μR.prod μR := by
    rw [hlam, Measure.prod_smul_left, Measure.prod_smul_right]
  have hlog : Integrable (fun p : Rd d × Rd d => Real.log ‖p.1 - p.2‖) (lam.prod lam) := by
    rw [hprod]
    exact (hint.smul_measure hct).smul_measure hct
  have h := l6a_abs_logCovRd_le_energy φ hφi hφm lam hdom hlog
  rw [hprod, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    smul_eq_mul] at h
  calc |logCovRd φ φ| ≤ c * (c * ∫ p, |Real.log ‖p.1 - p.2‖| ∂(μR.prod μR)) := h
    _ = (∫ p, |Real.log ‖p.1 - p.2‖| ∂(μR.prod μR)) * c ^ 2 := by ring

/-- **Chebyshev for the pairing with a mean-zero test function**. -/
theorem prob_le_logCovRd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |h ω φ.1|} ≤ ENNReal.ofReal (logCovRd φ.1 φ.1 / ε ^ 2) := by
  have hG := hh.gaussian.hasGaussianLaw_eval φ
  have hvar : variance (fun ω => h ω φ.1) P = logCovRd φ.1 φ.1 := by
    rw [← covariance_self hG.aemeasurable, hh.covariance_eq]
  have key := meas_ge_le_variance_div_sq hG.memLp_two hε
  have hmean : P[fun ω => h ω φ.1] = 0 := hh.centered φ
  rw [hvar] at key
  simp only [hmean, sub_zero] at key
  exact key

/-- **Pairings with small test functions are small in probability**: for whole-space LGFs `h n`, mean-zero test
functions `φ n` vanishing off `B̄_R` with `|φ n| ≤ c n → 0`, `P_n(ε ≤ |⟨h n, φ n⟩|) → 0`. -/
theorem tendsto_prob_pairing (hd : 1 ≤ d) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {h : ∀ n, Ω n → DistRd d} (hh : ∀ n, IsWholeSpaceLGF (h n) (P n))
    {R : ℝ} {φ : ℕ → TestRd d} (hφ0 : ∀ n, ∫ x, φ n x = 0) (hsupp : ∀ n x, R < ‖x‖ → φ n x = 0)
    {c : ℕ → ℝ} (hc : ∀ n x, |φ n x| ≤ c n) (hc0 : Tendsto c atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |h n ω (φ n)|}) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := abs_logCovRd_le_sq hd R
  have hbound : ∀ n, P n {ω | ε ≤ |h n ω (φ n)|} ≤ ENNReal.ofReal (C * c n ^ 2 / ε ^ 2) := by
    intro n
    refine (prob_le_logCovRd (hh n) ⟨φ n, hφ0 n⟩ hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcn : 0 ≤ c n := (abs_nonneg _).trans (hc n 0)
    have h1 := hC (φ n) (c n) (φ n).continuous.measurable
      ((φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport) hcn (hc n) (hsupp n)
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans h1) (by positivity)
  have hlim : Tendsto (fun n => ENNReal.ofReal (C * c n ^ 2 / ε ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun n => C * c n ^ 2 / ε ^ 2) atTop (𝓝 (C * 0 ^ 2 / ε ^ 2)) :=
      ((hc0.pow 2).const_mul C).div_const _
    rw [show C * (0 : ℝ) ^ 2 / ε ^ 2 = 0 by ring] at this
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hbound

end SmallParameterAllDim.Mob
