import GMCTilings.GMC.Vague
import HigherDimLQGMetric.Sphere.Cov
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Markov.Covariance
import HigherDimLQGMetric.Sphere.Scaling

/-!
# The covariance of the normalized field on all test functions (T3 Definition 4.A, ARCHITECTURE request A8)

`IsNormalizedLGF h P` speaks only of mean-zero test functions and of the normalization `h_1(0) = 0`. Here: the pairings with **all** test functions
form a centred Gaussian process, with

`Cov(h(φ), h(ψ)) = ∬ φ(x) (-log|x-y|) ψ(y) - (∫ψ) A(φ) - (∫φ) A(ψ) + (∫φ)(∫ψ) κ_σ`,

where `A(φ) = ∫ (∫ -log|u-y| φ(y) dy) σ(du)`. This is `∬ C φ ⊗ ψ` with `C(x,y) = -log|x-y| + ℓ(x) + ℓ(y) - c₀`, in the form that needs no Fubini.
The proof approximates `σ` by `sphMol ε 0 1` and passes to the limit in `logCovRd`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `A(φ) = ∫ (∫ -log|u-y| φ(y) dy) σ(du)`. -/
noncomputable def sphA (φ : TestRd d) : ℝ := ∫ u, markovLogPot φ u ∂(unitSphereProb d)

/-- The bilinear form of the covariance, on all test functions. -/
noncomputable def covBil (φ ψ : TestRd d) : ℝ :=
  logCovRd φ ψ - (∫ y, ψ y) * sphA φ - (∫ x, φ x) * sphA ψ + (∫ x, φ x) * (∫ y, ψ y) * kappaSphere d

/-- `h` is the field of Definition 4.A on `(Ω, P)`. -/
structure IsCovField {Ω : Type*} [MeasurableSpace Ω] (h : Ω → DistRd d) (P : Measure Ω) : Prop where
  measurable : Measurable h
  gaussian : IsGaussianProcess (fun (φ : TestRd d) (ω : Ω) => h ω φ) P
  centered : ∀ φ : TestRd d, ∫ ω, h ω φ ∂P = 0
  cov : ∀ φ ψ : TestRd d, cov[fun ω => h ω φ, fun ω => h ω ψ; P] = covBil φ ψ

/-- `κ_σ` is the self-energy of the unit sphere. -/
theorem kappaSphere_eq_sphEnergy (d : ℕ) : kappaSphere d = sphEnergy d := by
  unfold kappaSphere sphEnergy
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  show -∫ b, Real.log ‖a - b‖ ∂(unitSphereProb d) = sphPot d a
  rw [← integral_neg]
  rfl

theorem continuous_markovLogPot (hd : 1 ≤ d) (φ : TestRd d) : Continuous (markovLogPot φ) :=
  (markov_contDiff_logPot hd φ).continuous

/-- `∫ g d(sphLaw 1 0 ε) → ∫ g dσ` for continuous `g`. -/
theorem tendsto_integral_sphLaw (hd : 1 ≤ d) {g : Rd d → ℝ} (hg : Continuous g) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x ∂(sphLaw 1 (0 : Rd d) (ε n))) atTop (𝓝 (∫ u, g u ∂(unitSphereProb d))) := by
  have := isProbabilityMeasure_unitSphereProb hd
  have hbp : IsProbabilityMeasure (bumpLaw d) := isProbabilityMeasure_bumpLaw
  have hprod : ∀ e : ℝ, ∫ x, g x ∂(sphLaw 1 (0 : Rd d) e) =
      ∫ p, g ((0 : Rd d) + (1 : ℝ) • p.1 + e • p.2) ∂((unitSphereProb d).prod (bumpLaw d)) := by
    intro e
    rw [sphLaw, integral_map (measurable_sphLawFun 1 0 e).aemeasurable hg.aestronglyMeasurable]
  simp_rw [hprod]
  have hlim : ∫ u, g u ∂(unitSphereProb d) =
      ∫ p, g ((0 : Rd d) + (1 : ℝ) • p.1 + (0 : ℝ) • p.2) ∂((unitSphereProb d).prod (bumpLaw d)) := by
    simp only [zero_add, one_smul, zero_smul, add_zero]
    have := integral_prod_mul (μ := unitSphereProb d) (ν := bumpLaw d) (fun u => g u) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this.symm
  rw [hlim]
  -- dominated convergence: eventually `|ε n| ≤ 1`, and then the integrand is bounded
  have hev : ∀ᶠ n in atTop, |ε n| ≤ 1 := by
    have := hε.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Rd d) 2).exists_bound_of_continuousOn hg.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun n => ?_) ?_
    (integrable_const _) ?_
  · exact (hg.comp (by fun_prop)).aestronglyMeasurable
  · have hnorm := ae_prod_norm d
    filter_upwards [hev] with n hn
    filter_upwards [hnorm] with p hp
    refine hC _ ?_
    rw [mem_closedBall_zero_iff]
    have := norm_sphLawFun_le hp 1 (0 : Rd d) (ε n)
    simp only [norm_zero, abs_one, zero_add] at this
    have h3 : ‖(0 : Rd d) + (1 : ℝ) • p.1 + ε n • p.2‖ ≤ 1 + |ε n| := by simpa using this
    linarith
  · refine ae_of_all _ fun p => ?_
    refine (hg.tendsto _).comp ?_
    refine Tendsto.add tendsto_const_nhds ?_
    exact hε.smul_const p.2

theorem sphMol_isBddSupp (φ : TestRd d) : ∃ M D, IsBddSupp (fun z => φ z) M D := exists_isBddSupp_testOn φ

/-- `∫ g τ = ∫ g d(τ dz)`, for nonnegative measurable `τ`. -/
theorem integral_mul_eq_integral_posM (τ : TestRd d) (hτ : ∀ x, 0 ≤ τ x) (g : Rd d → ℝ) :
    ∫ x, g x * τ x = ∫ x, g x ∂(posM τ) := by
  rw [posM, integral_withDensity_eq_integral_toReal_smul τ.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hτ x), smul_eq_mul]
  ring

/-- The scale sequence. -/
noncomputable def covEps (n : ℕ) : ℝ := approxScale n 0

theorem covEps_pos (n : ℕ) : 0 < covEps n := approxScale_pos le_rfl n

theorem tendsto_covEps : Tendsto covEps atTop (𝓝 0) := tendsto_approxScale 0

/-- `τ_n = sphMol ε_n 0 1`. -/
noncomputable def covTau (d : ℕ) (n : ℕ) : TestRd d := sphMol (covEps n) 0 1

theorem covTau_nonneg (n : ℕ) (x : Rd d) : 0 ≤ covTau d n x := sphMol_nonneg (covEps_pos n) _ _ _

theorem integral_covTau (hd : 1 ≤ d) (n : ℕ) : ∫ y, covTau d n y = 1 := integral_sphMol hd (covEps_pos n) _ _

theorem posM_covTau (hd : 1 ≤ d) (n : ℕ) : posM (covTau d n) = sphLaw 1 0 (covEps n) := posM_sphMol hd (covEps_pos n) _ _

/-- `B(φ, τ_n) → A(φ)`. -/
theorem tendsto_logCovRd_covTau (hd : 1 ≤ d) (φ : TestRd d) :
    Tendsto (fun n => logCovRd φ (covTau d n)) atTop (𝓝 (sphA φ)) := by
  have e : ∀ n, logCovRd φ (covTau d n) = ∫ x, markovLogPot φ x ∂(sphLaw 1 (0 : Rd d) (covEps n)) := by
    intro n
    rw [markov_logCovRd_eq_integral_logPot hd, integral_mul_eq_integral_posM _ (covTau_nonneg n), posM_covTau hd]
  simp_rw [e]
  exact tendsto_integral_sphLaw hd (continuous_markovLogPot hd φ) tendsto_covEps

/-- The mutual energy of `sphLaw` and of the sphere: integration of the potential of the sphere. -/
theorem integral_log_sphLaw_prod_sphere (hd : 2 ≤ d) (e : ℝ) :
    ∫ p, -Real.log ‖p.1 - p.2‖ ∂((sphLaw 1 (0 : Rd d) e).prod (unitSphereProb d)) =
      ∫ x, sphPot d x ∂(sphLaw 1 (0 : Rd d) e) := by
  have := isProbabilityMeasure_sphLaw (show 1 ≤ d by omega) 1 (0 : Rd d) e
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hσ : sphLaw 1 (0 : Rd d) 0 = unitSphereProb d := by
    rw [sphLaw_zero, sphMeas]
    convert Measure.map_id using 2
    funext u
    simp
  have hP := logPairable_sphLaw hd one_pos one_pos one_pos one_pos (0 : Rd d) 0 0 0 e 0 0 0
  have hint : Integrable (fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖)
      ((sphLaw 1 (0 : Rd d) e).prod (sphLaw 1 (0 : Rd d) 0)) :=
    (hP.integrable_prod (HigherDimLFPP.FieldAux.le_add_four₁ _ _ _ _)
      (HigherDimLFPP.FieldAux.le_add_four₄ _ _ _ _)).neg
  rw [hσ] at hint
  rw [integral_prod (fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖) hint]
  rfl

theorem integral_log_sphere_prod_sphLaw (hd : 2 ≤ d) (e : ℝ) :
    ∫ p, -Real.log ‖p.1 - p.2‖ ∂((unitSphereProb d).prod (sphLaw 1 (0 : Rd d) e)) =
      ∫ x, sphPot d x ∂(sphLaw 1 (0 : Rd d) e) := by
  have := isProbabilityMeasure_sphLaw (show 1 ≤ d by omega) 1 (0 : Rd d) e
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  rw [← integral_log_sphLaw_prod_sphere hd e]
  exact logEnergy_comm _ _

/-- `B(τ_n, τ_n) → κ_σ`. -/
theorem tendsto_logCovRd_covTau_self (hd : 2 ≤ d) :
    Tendsto (fun n => logCovRd (covTau d n) (covTau d n)) atTop (𝓝 (kappaSphere d)) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have := isProbabilityMeasure_unitSphereProb hd1
  have hσ : sphLaw 1 (0 : Rd d) 0 = unitSphereProb d := by
    rw [sphLaw_zero, sphMeas]
    convert Measure.map_id using 2
    funext u
    simp
  have hpot := tendsto_integral_sphLaw hd1 (continuous_sphPot hd) tendsto_covEps
  have hS : ∫ u, sphPot d u ∂(unitSphereProb d) = kappaSphere d := by
    rw [kappaSphere_eq_sphEnergy]; rfl
  rw [hS] at hpot
  obtain ⟨C, _, hC⟩ := exists_abs_logCov_sphLaw_le (d := d) hd
  -- the four-term expansion
  have hexp : ∀ n, logCovRd (covTau d n) (covTau d n) =
      HigherDimLFPP.logCov (sphLaw 1 (0 : Rd d) (covEps n)) (sphLaw 1 (0 : Rd d) 0)
          (sphLaw 1 (0 : Rd d) (covEps n)) (sphLaw 1 (0 : Rd d) 0) +
        2 * (∫ x, sphPot d x ∂(sphLaw 1 (0 : Rd d) (covEps n))) - kappaSphere d := by
    intro n
    obtain ⟨M, D, hb⟩ := exists_isBddSupp_testOn (covTau d n)
    rw [logCovRd_eq_logCovF hb hb, logCovF_eq_integral_posM hb.measurable hb.measurable (covTau_nonneg n) (covTau_nonneg n),
      posM_covTau hd1, HigherDimLFPP.logCov, hσ, integral_log_sphLaw_prod_sphere hd, integral_log_sphere_prod_sphLaw hd]
    have hI : ∫ p, -Real.log ‖p.1 - p.2‖ ∂((unitSphereProb d).prod (unitSphereProb d)) = kappaSphere d := by
      have hP := logPairable_sphLaw hd one_pos one_pos one_pos one_pos (0 : Rd d) 0 0 0 0 0 0 0
      have hint : Integrable (fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖)
          ((sphLaw 1 (0 : Rd d) 0).prod (sphLaw 1 (0 : Rd d) 0)) :=
        (hP.integrable_prod (HigherDimLFPP.FieldAux.le_add_four₁ _ _ _ _)
          (HigherDimLFPP.FieldAux.le_add_four₄ _ _ _ _)).neg
      rw [hσ] at hint
      rw [integral_prod (fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖) hint, ← hS]
      rfl
    rw [hI]
    ring
  simp_rw [hexp]
  have hlog : Tendsto (fun n => HigherDimLFPP.logCov (sphLaw 1 (0 : Rd d) (covEps n)) (sphLaw 1 (0 : Rd d) 0)
      (sphLaw 1 (0 : Rd d) (covEps n)) (sphLaw 1 (0 : Rd d) 0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun n => abs_nonneg _) (g := fun n => C * covEps n) (fun n => ?_) ?_
    · have h1 := hC 1 1 1 1 one_pos one_pos one_pos one_pos 0 0 0 0 (covEps n) 0 (covEps n) 0
      simp only [sub_self, norm_zero, abs_zero, zero_add, sub_zero, min_self, div_one] at h1
      rw [Real.sqrt_mul_self (abs_nonneg _), abs_of_pos (covEps_pos n)] at h1
      exact h1
    · simpa using tendsto_covEps.const_mul C
  have := (hlog.add (hpot.const_mul 2)).sub_const (kappaSphere d)
  convert this using 2
  ring

/-- The mean-zero approximation `φ - (∫φ) τ_n`. -/
noncomputable def covApprox (hd : 1 ≤ d) (n : ℕ) (φ : TestRd d) : TestRd0 d :=
  ⟨φ - (∫ x, φ x) • covTau d n, by
    have e : (fun x => (φ - (∫ x, φ x) • covTau d n) x) = fun x => φ x - (∫ x, φ x) * covTau d n x := by
      funext x
      simp [smul_eq_mul]
    rw [e, integral_sub (integrable_testOn φ) ((integrable_testOn _).const_mul _), integral_const_mul,
      integral_covTau hd, mul_one, sub_self]⟩

theorem logCovRd_covApprox (hd : 1 ≤ d) (n : ℕ) (φ ψ : TestRd d) :
    logCovRd (covApprox hd n φ).1 (covApprox hd n ψ).1 =
      logCovRd φ ψ - (∫ y, ψ y) * logCovRd φ (covTau d n) - (∫ x, φ x) * logCovRd ψ (covTau d n) +
        (∫ x, φ x) * (∫ y, ψ y) * logCovRd (covTau d n) (covTau d n) := by
  simp only [covApprox]
  rw [markov_logCovRd_sub_const_mul_left hd, markov_logCovRd_comm hd φ, markov_logCovRd_comm hd (covTau d n),
    markov_logCovRd_sub_const_mul_left hd, markov_logCovRd_sub_const_mul_left hd,
    markov_logCovRd_comm hd ψ φ, markov_logCovRd_comm hd (covTau d n) φ]
  ring

/-- **The field on all test functions** (T3 Definition 4.A). -/
theorem IsNormalizedLGF.isCovField (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) : IsCovField h P := by
  have hd1 : 1 ≤ d := by omega
  have := hh.1.gaussian.isProbabilityMeasure
  have hm : ∀ φ : TestRd d, Measurable fun ω => h ω φ := fun φ =>
    (measurable_distOn_apply φ).comp hh.1.measurable
  have hlim : ∀ φ : TestRd d, ∀ᵐ ω ∂P, Tendsto (fun n => h ω (covApprox hd1 n φ).1) atTop (𝓝 (h ω φ)) := by
    intro φ
    filter_upwards [hh.1.ae_tendsto_sphProc hd le_rfl one_pos (0 : Rd d), hh.2] with ω h1 h2
    rw [sphProc_zero, h2] at h1
    have h3 := (tendsto_const_nhds (x := h ω φ)).sub (h1.const_mul (∫ x, φ x))
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr fun n => ?_
    simp only [covApprox, map_sub, map_smul, smul_eq_mul]
    rfl
  have hG : ∀ n, IsGaussianProcess (fun (φ : TestRd d) (ω : Ω) => h ω (covApprox hd1 n φ).1) P := fun n =>
    hh.1.gaussian.comp_right (covApprox hd1 n)
  have hc : ∀ n (φ : TestRd d), ∫ ω, h ω (covApprox hd1 n φ).1 ∂P = 0 := fun n φ => hh.1.centered _
  refine ⟨hh.1.measurable, ?_, ?_, ?_⟩
  · exact LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto hG hc hm hlim
  · intro φ
    exact (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto
      (Y := fun n ω => h ω (covApprox hd1 n φ).1)
      (fun n => (hG n).hasGaussianLaw_eval φ) (fun n => hc n φ) (hm φ).aemeasurable (hlim φ)).2.1
  · intro φ ψ
    have hcov := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto hG hc hm hlim φ ψ
    refine tendsto_nhds_unique hcov ?_
    have e : ∀ n, cov[fun ω => h ω (covApprox hd1 n φ).1, fun ω => h ω (covApprox hd1 n ψ).1; P] =
        logCovRd (covApprox hd1 n φ).1 (covApprox hd1 n ψ).1 := fun n => hh.1.covariance_eq _ _
    simp_rw [e, logCovRd_covApprox]
    unfold covBil
    exact ((tendsto_const_nhds.sub ((tendsto_logCovRd_covTau hd1 φ).const_mul _)).sub
      ((tendsto_logCovRd_covTau hd1 ψ).const_mul _)).add ((tendsto_logCovRd_covTau_self hd).const_mul _)

end GMCTilings
