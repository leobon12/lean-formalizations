import SmallParameterAllDim.F.LawSeg
import SmallParameterAllDim.F.LawKernel
import SmallParameterAllDim.Frozen.F.Defs.FirstOrderVar
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import GaussianLQG.Energy.SegmentsBasic
import LQGMetric.Field.CircleAvgIndep
import LQGMetric.Field.CircleAvgLimit
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# F's limit law (packet PF-LAW): `theorem11_law` and `firstOrderVar_two`

F: source/first-order-every-dimension-2026-10-26.pdf, p. 3 (Theorem 1.1, (1.11): "The limit is a centered
nondegenerate Gaussian. Its variance is (1.11). In dimension two this equals 3/8."), p. 2 ((1.1)–(1.3)).

Proof (any probability space carrying a pinned LGF `h`, `d ≥ 2`, `ε_n = 2^{-n}`, `μ = μ_[0,e₁]`, `σ = σ_d`):
1. `X_n = ⟨h, segBump n 0 e₁⟩` is the `n`-th mollified segment pairing of the frozen `segPairing`
   (`apply_segBump`); its increments have `E[(X_{n+1} - X_n)²] = logCov(A_{n+1}, A_n, A_{n+1}, A_n) ≤ C 2^{-n}`
   with `A_n = mollLaw μ ε_n` (transport bound), so `X_n` converges a.s. (Chebyshev + Borel–Cantelli,
   `LQGMetric.CircleAvg.ae_tendsto_of_sq_incr_le`) and the limit is `segPairing (h ω) 0 e₁` a.s.
2. `Y_n = ⟨h, σ * ψ_{ε_n}⟩ → h_1(0) = 0` a.s. (the pin), so `Z_n = X_n - Y_n → H_d` a.s.; `Z_n` is a mean-zero
   pairing, hence centred Gaussian with variance `logCov(A_n, S_n, A_n, S_n)`, `S_n = mollLaw σ ε_n`.
3. A.s. limits of centred Gaussians are centred Gaussians with the limit variance
   (`LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto`); `logCov(A_n, S_n, A_n, S_n) → logCov(μ, σ, μ, σ)` by the
   transport bound.
4. `logCov(μ, σ, μ, σ) = I(μ, μ) - 2 I(μ, σ) + I(σ, σ) = 3/2 + 2 ∫₀¹ j_d(te₁) dt - c_d = d² · (1.11)`
   (`logCov_seg_sphere`), using GaussianLQG's `∫₀¹∫₀¹ -log|s - t| = 3/2`, `I(μ, σ) = -∫₀¹ j_d(te₁) dt` and
   `I(σ, σ) = -c_d` (`sphEnergy_eq_neg_cConst`, rotation invariance).
Positivity of (1.11) and the value at `d = 2` are in `SmallParameterAllDim/F/LawKernel.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)

namespace SmallParameterAllDim.FLaw

variable {d : ℕ}

/-! ### The two base measures -/

theorem ae_segMeasure_norm_le (hd : 1 ≤ d) :
    ∀ᵐ x ∂(segMeasure (0 : Rd d) (e₁ d)), ‖x‖ ≤ 1 := by
  rw [segMeasure, ae_map_iff (by fun_prop : Measurable fun s : ℝ => (0 : Rd d) + s • (e₁ d - 0)).aemeasurable
    (measurableSet_le measurable_norm measurable_const), ae_restrict_iff' measurableSet_Icc]
  refine ae_of_all _ fun t ht => ?_
  rw [zero_add, sub_zero, norm_smul, HigherDimLFPP.norm_e₁ (by omega), mul_one, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact ht.2

theorem two_le_two_pow (hd : 2 ≤ d) : (2 : ℝ) ≤ 2 ^ d := by
  have := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show 1 ≤ d by omega)
  simpa using this

theorem growthBound_seg (hd : 2 ≤ d) :
    HigherDimLFPP.GrowthBound (segMeasure (0 : Rd d) (e₁ d)) (2 ^ d) 1 := by
  have h := HigherDimLFPP.Upper.segMeasure_growthBound (x := (0 : Rd d)) (y := e₁ d)
    (HigherDimLFPP.e₁_ne_zero (by omega)).symm
  rw [sub_zero, HigherDimLFPP.norm_e₁ (by omega)] at h
  have h' : HigherDimLFPP.GrowthBound (segMeasure (0 : Rd d) (e₁ d)) 2 1 := h
  exact growthBound_mono_const h' (two_le_two_pow hd) one_pos

/-- Growth constant `2^d` at scale one and support radius two. -/
def Adm (d : ℕ) (μ : Measure (Rd d)) : Prop :=
  HigherDimLFPP.GrowthBound μ (2 ^ d) 1 ∧ ∀ᵐ x ∂μ, ‖x‖ ≤ 2

theorem adm_mollLaw {μ : Measure (Rd d)} [IsProbabilityMeasure μ]
    (g : HigherDimLFPP.GrowthBound μ (2 ^ d) 1) (s : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {ε : ℝ} (hε : |ε| ≤ 1) :
    Adm d (mollLaw μ ε) :=
  ⟨growthBound_mollLaw (by positivity) one_pos g ε,
    (ae_mollLaw_norm_le μ ε s).mono fun x hx => by linarith⟩

theorem adm_seg (hd : 2 ≤ d) {ε : ℝ} (hε : |ε| ≤ 1) :
    Adm d (mollLaw (segMeasure (0 : Rd d) (e₁ d)) ε) :=
  adm_mollLaw (growthBound_seg hd) (ae_segMeasure_norm_le (by omega)) hε

theorem adm_sph (hd : 2 ≤ d) {ε : ℝ} (hε : |ε| ≤ 1) : Adm d (mollLaw (unitSphereProb d) ε) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  exact adm_mollLaw (growthBound_unitSphereProb hd) (ae_unitSphereProb_norm_le d) hε

/-- The transport bound for admissible probability measures. -/
theorem exists_abs_logCov_adm_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ₁ μ₂ μ₃ μ₄ : Measure (Rd d)) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] (u v : ℝ),
      0 ≤ u → 0 ≤ v → Adm d μ₁ → Adm d μ₂ → Adm d μ₃ → Adm d μ₄ →
      HigherDimLFPP.CoupledWithin μ₁ μ₂ u → HigherDimLFPP.CoupledWithin μ₃ μ₄ v →
      |HigherDimLFPP.logCov μ₁ μ₂ μ₃ μ₄| ≤ C * Real.sqrt (u * v) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_logCov_le d (2 ^ d) 2
  exact ⟨C, hC0, fun μ₁ μ₂ μ₃ μ₄ _ _ _ _ u v hu hv a₁ a₂ a₃ a₄ c₁ c₂ =>
    hC μ₁ μ₂ μ₃ μ₄ u v hu hv a₁.1 a₂.1 a₃.1 a₄.1 a₁.2 a₂.2 a₃.2 a₄.2 c₁ c₂⟩

theorem coupledWithin_adm {μ ν : Measure (Rd d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Adm d μ) (hν : Adm d ν) : HigherDimLFPP.CoupledWithin μ ν 4 := by
  have := coupledWithin_of_bdd μ ν hμ.2 hν.2
  norm_num at this
  exact this

/-! ### Scales -/

/-- `ε_n = 2^{-n}`. -/
def epsN (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem epsN_pos (n : ℕ) : 0 < epsN n := by unfold epsN; positivity

theorem abs_epsN_le (n : ℕ) : |epsN n| ≤ 1 := by
  rw [abs_of_pos (epsN_pos n)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem abs_epsN_succ_sub (n : ℕ) : |epsN (n + 1) - epsN n| = (1 / 2) ^ n * (1 / 2) := by
  unfold epsN
  rw [← inv_pow, ← inv_pow, pow_succ, one_div,
    show (2 : ℝ)⁻¹ ^ n * 2⁻¹ - 2⁻¹ ^ n = -(2⁻¹ ^ n * 2⁻¹) by ring, abs_neg,
    abs_of_pos (by positivity)]

theorem tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  unfold epsN
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ### Convergence of the variances -/

/-- `logCov(A_n, S_n, A_n, S_n) → logCov(μ, σ, μ, σ)`. -/
theorem tendsto_logCov_moll (hd : 2 ≤ d) :
    Tendsto (fun n => HigherDimLFPP.logCov (mollLaw (segMeasure (0 : Rd d) (e₁ d)) (epsN n))
        (mollLaw (unitSphereProb d) (epsN n)) (mollLaw (segMeasure (0 : Rd d) (e₁ d)) (epsN n))
        (mollLaw (unitSphereProb d) (epsN n))) atTop
      (𝓝 (HigherDimLFPP.logCov (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d)
        (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d))) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  obtain ⟨C, hC0, hC⟩ := exists_abs_logCov_adm_le d
  set μ := segMeasure (0 : Rd d) (e₁ d)
  set σ := unitSphereProb d
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have aμ0 : Adm d (mollLaw μ 0) := adm_seg hd h0
  have aσ0 : Adm d (mollLaw σ 0) := adm_sph hd h0
  rw [mollLaw_zero] at aμ0 aσ0
  have aA : ∀ n, Adm d (mollLaw μ (epsN n)) := fun n => adm_seg hd (abs_epsN_le n)
  have aS : ∀ n, Adm d (mollLaw σ (epsN n)) := fun n => adm_sph hd (abs_epsN_le n)
  have cA : ∀ n, HigherDimLFPP.CoupledWithin (mollLaw μ (epsN n)) μ (epsN n) := fun n => by
    have := coupledWithin_mollLaw μ (epsN n) 0
    rwa [mollLaw_zero, sub_zero, abs_of_pos (epsN_pos n)] at this
  have cS : ∀ n, HigherDimLFPP.CoupledWithin (mollLaw σ (epsN n)) σ (epsN n) := fun n => by
    have := coupledWithin_mollLaw σ (epsN n) 0
    rwa [mollLaw_zero, sub_zero, abs_of_pos (epsN_pos n)] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set b : ℕ → ℝ := fun n => 4 * (C * Real.sqrt (4 * epsN n)) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 4 * epsN n) atTop (𝓝 0) := by
      simpa using tendsto_epsN.const_mul 4
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul C
    rw [Real.sqrt_zero, mul_zero] at h2
    have h3 := h2.const_mul 4
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb0
  rw [Real.norm_eq_abs, logCov_sub_logCov]
  have he := (epsN_pos n).le
  have k1 := hC _ _ _ _ (epsN n) 4 he (by norm_num) (aA n) aμ0 (aA n) (aS n) (cA n)
    (coupledWithin_adm (aA n) (aS n))
  have k2 := hC _ _ _ _ (epsN n) 4 he (by norm_num) (aS n) aσ0 (aA n) (aS n) (cS n)
    (coupledWithin_adm (aA n) (aS n))
  have k3 := hC _ _ _ _ 4 (epsN n) (by norm_num) he aμ0 aσ0 (aA n) aμ0
    (coupledWithin_adm aμ0 aσ0) (cA n)
  have k4 := hC _ _ _ _ 4 (epsN n) (by norm_num) he aμ0 aσ0 (aS n) aσ0
    (coupledWithin_adm aμ0 aσ0) (cS n)
  rw [mul_comm (epsN n) 4] at k1 k2
  refine (abs_sub_add_sub_le _ _ _ _).trans ?_
  simp only [hb]
  linarith

/-! ### The energies of the segment and the sphere -/

theorem logPairable_seg_sph (hd : 2 ≤ d) :
    HigherDimLFPP.LogPairable (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d)
      (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have aμ0 : Adm d (mollLaw (segMeasure (0 : Rd d) (e₁ d)) 0) := adm_seg hd h0
  have aσ0 : Adm d (mollLaw (unitSphereProb d) 0) := adm_sph hd h0
  rw [mollLaw_zero] at aμ0 aσ0
  exact HigherDimLFPP.logPairable_of_growthBound one_pos one_pos aμ0.1 aσ0.1 aμ0.1 aσ0.1
    aμ0.2 aσ0.2 aμ0.2 aσ0.2

theorem integral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- `I(μ_[0,e₁], μ_[0,e₁]) = 3/2`. -/
theorem logEnergy_seg_self (hd : 2 ≤ d) :
    logEnergy (segMeasure (0 : Rd d) (e₁ d)) (segMeasure (0 : Rd d) (e₁ d)) = 3 / 2 := by
  have hP := logPairable_seg_sph hd
  have hint : Integrable (fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖)
      ((segMeasure (0 : Rd d) (e₁ d)).prod (segMeasure (0 : Rd d) (e₁ d))) :=
    (hP.integrable_prod (HigherDimLFPP.FieldAux.le_add_four₁ _ _ _ _)
      (HigherDimLFPP.FieldAux.le_add_four₁ _ _ _ _)).neg
  set f : ℝ → Rd d := fun s => (0 : Rd d) + s • (e₁ d - 0) with hf
  have hfm : Measurable f := by fun_prop
  have hmap : (segMeasure (0 : Rd d) (e₁ d)).prod (segMeasure (0 : Rd d) (e₁ d)) =
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map (Prod.map f f) :=
    Measure.map_prod_map _ _ hfm hfm
  have hFm : Measurable fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖ :=
    (measurable_fst.sub measurable_snd).norm.log.neg
  have hnorm : ∀ s t : ℝ, ‖f s - f t‖ = |s - t| := fun s t => by
    simp only [hf, zero_add, sub_zero]
    rw [← sub_smul, norm_smul, HigherDimLFPP.norm_e₁ (by omega), mul_one, Real.norm_eq_abs]
  rw [hmap] at hint
  have hint' := (integrable_map_measure hFm.aestronglyMeasurable (hfm.prodMap hfm).aemeasurable).1 hint
  have hint'' : Integrable (fun q : ℝ × ℝ => -Real.log |q.1 - q.2|)
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))) := by
    refine hint'.congr (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, hnorm]
  unfold logEnergy
  rw [hmap, integral_map (hfm.prodMap hfm).aemeasurable hFm.aestronglyMeasurable]
  simp only [Prod.map_fst, Prod.map_snd, hnorm]
  rw [integral_prod _ hint'', integral_Icc_eq_intervalIntegral]
  have hin : ∀ s : ℝ, ∫ t in Icc (0 : ℝ) 1, -Real.log |s - t| =
      ∫ t in (0 : ℝ)..1, -Real.log |s - t| := fun s => integral_Icc_eq_intervalIntegral _
  simp_rw [hin]
  exact GaussianLQG.integral_integral_neg_log_abs_sub

theorem integral_seg_eq {g : Rd d → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(segMeasure (0 : Rd d) (e₁ d)) = ∫ t in (0 : ℝ)..1, g (t • e₁ d) := by
  rw [segMeasure, integral_map (by fun_prop : Measurable fun s : ℝ => (0 : Rd d) + s • (e₁ d - 0)).aemeasurable
    hg.aestronglyMeasurable, integral_Icc_eq_intervalIntegral]
  simp only [zero_add, sub_zero]

/-- `I(μ_[0,e₁], σ_d) = -∫₀¹ j_d(te₁) dt`. -/
theorem logEnergy_seg_sph (hd : 2 ≤ d) :
    logEnergy (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d) =
      -∫ t in (0 : ℝ)..1, jFun d (t • e₁ d) := by
  have hP := logPairable_seg_sph hd
  have hint : Integrable (fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖)
      ((segMeasure (0 : Rd d) (e₁ d)).prod (unitSphereProb d)) :=
    (hP.integrable_prod (HigherDimLFPP.FieldAux.le_add_four₁ _ _ _ _)
      (HigherDimLFPP.FieldAux.le_add_four₂ _ _ _ _)).neg
  unfold logEnergy
  rw [integral_prod _ hint]
  have hin : ∀ x : Rd d, ∫ u, -Real.log ‖(x, u).1 - (x, u).2‖ ∂(unitSphereProb d) = -jFun d x := by
    intro x
    rw [jFun, ← integral_neg]
  simp_rw [hin]
  rw [integral_neg, integral_seg_eq (continuous_jFun hd)]

theorem sphMeas_one_zero : sphMeas 1 (0 : Rd d) = unitSphereProb d := by
  unfold sphMeas
  simp only [zero_add, one_smul]
  exact Measure.map_id'

/-- **`d² · (1.11)` is the energy of `μ_[0,e₁] - σ_d`**: `logCov(μ, σ, μ, σ) = 3/2 + 2∫₀¹ j_d(te₁) dt - c_d`. -/
theorem logCov_seg_sphere (hd : 2 ≤ d) :
    HigherDimLFPP.logCov (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d)
        (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d) =
      3 / 2 + 2 * (∫ t in (0 : ℝ)..1, jFun d (t • e₁ d)) - cConst d := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hσ : logEnergy (unitSphereProb d) (unitSphereProb d) = -cConst d := by
    have := logEnergy_sphMeas_self hd one_pos (0 : Rd d)
    rw [sphMeas_one_zero, Real.log_one, neg_zero, zero_add, sphEnergy_eq_neg_cConst hd] at this
    exact this
  rw [logCov_eq_logEnergy, logEnergy_comm (unitSphereProb d), logEnergy_seg_self hd,
    logEnergy_seg_sph hd, hσ]
  ring

theorem logCov_seg_sphere_eq (hd : 2 ≤ d) :
    HigherDimLFPP.logCov (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d)
        (segMeasure (0 : Rd d) (e₁ d)) (unitSphereProb d) = (d : ℝ) ^ 2 * firstOrderVar d := by
  have hd0 : (d : ℝ) ^ 2 ≠ 0 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    positivity
  rw [logCov_seg_sphere hd, firstOrderVar, ← mul_assoc, mul_one_div_cancel hd0, one_mul]

/-! ### The law -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The law of `H_d`**: on every pinned LGF (`d ≥ 2`), `segPairing (h ω) 0 e₁` is a centred Gaussian with
variance `d² · (1.11)`. -/
theorem hasGaussianLaw_segPairing (hd : 2 ≤ d) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    HasGaussianLaw (fun ω => segPairing (h ω) 0 (e₁ d)) P ∧
      P[fun ω => segPairing (h ω) 0 (e₁ d)] = 0 ∧
      Var[fun ω => segPairing (h ω) 0 (e₁ d); P] = (d : ℝ) ^ 2 * firstOrderVar d := by
  have hW := hh.1
  have : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  set μ := segMeasure (0 : Rd d) (e₁ d)
  set σ := unitSphereProb d
  obtain ⟨C, hC0, hC⟩ := exists_abs_logCov_adm_le d
  -- the mollified segment pairings converge a.s.
  have hX : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (segBump n 0 (e₁ d))) atTop
      (𝓝 (segPairing (h ω) 0 (e₁ d))) := by
    have key : ∀ n : ℕ, Integrable (fun ω => (h ω (segBump (n + 1) 0 (e₁ d)) -
          h ω (segBump n 0 (e₁ d))) ^ 2) P ∧
        ∫ ω, (h ω (segBump (n + 1) 0 (e₁ d)) - h ω (segBump n 0 (e₁ d))) ^ 2 ∂P ≤
          C * (1 / 2) * (1 / 2) ^ n := by
      intro n
      have hm : ∫ x, segBump (n + 1) 0 (e₁ d) x = ∫ x, segBump n 0 (e₁ d) x := by
        rw [integral_segBump, integral_segBump]
      obtain ⟨hi, he⟩ := hW.integral_sq_sub hm (segBump_nonneg _ _ _) (segBump_nonneg _ _ _)
      rw [posM_segBump, posM_segBump] at he
      refine ⟨hi, ?_⟩
      rw [he]
      have hu : 0 ≤ |epsN (n + 1) - epsN n| := abs_nonneg _
      have hb := hC _ _ _ _ _ _ hu hu (adm_seg hd (abs_epsN_le (n + 1))) (adm_seg hd (abs_epsN_le n))
        (adm_seg hd (abs_epsN_le (n + 1))) (adm_seg hd (abs_epsN_le n))
        (coupledWithin_mollLaw μ _ _) (coupledWithin_mollLaw μ _ _)
      rw [Real.sqrt_mul_self hu, abs_epsN_succ_sub] at hb
      unfold epsN at hb
      calc _ ≤ _ := (le_abs_self _).trans hb
        _ = C * (1 / 2) * (1 / 2) ^ n := by ring
    have hconv := LQGMetric.CircleAvg.ae_tendsto_of_sq_incr_le
      (X := fun n ω => h ω (segBump n 0 (e₁ d))) (fun n => (key n).1) (by norm_num) (by norm_num)
      fun n => (key n).2
    filter_upwards [hconv] with ω hω
    obtain ⟨a, ha⟩ := hω
    have ha' : Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂μ) atTop (𝓝 a) :=
      ha.congr fun n => apply_segBump (h ω) n 0 (e₁ d)
    have hlim : segPairing (h ω) 0 (e₁ d) = a := ha'.limUnder_eq
    rw [hlim]
    exact ha
  -- the mollified sphere averages tend to the pin `h_1(0) = 0`
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (sphMol (epsN n) 0 1)) atTop (𝓝 0) := by
    filter_upwards [hW.ae_tendsto_sphProc hd le_rfl one_pos (0 : Rd d), hh.2] with ω hω h0
    rw [sphProc_zero, h0] at hω
    refine hω.congr fun n => ?_
    rw [approxScale_zero]
    rfl
  have hm : ∀ n, ∫ x, segBump n 0 (e₁ d) x = ∫ x, sphMol (epsN n) (0 : Rd d) 1 x := fun n => by
    rw [integral_segBump, integral_sphMol hd1 (epsN_pos n)]
  set Z : ℕ → Ω → ℝ := fun n ω => h ω (segBump n 0 (e₁ d)) - h ω (sphMol (epsN n) 0 1) with hZdef
  have hG : ∀ n, HasGaussianLaw (Z n) P := fun n => hW.hasGaussianLaw_sub (hm n)
  have hc : ∀ n, P[Z n] = 0 := fun n => hW.integral_sub_eq_zero (hm n)
  have hZ : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (segPairing (h ω) 0 (e₁ d))) := by
    filter_upwards [hX, hY] with ω h1 h2
    simpa using h1.sub h2
  have hZm : AEMeasurable (fun ω => segPairing (h ω) 0 (e₁ d)) P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hG n).aemeasurable) hZ
  obtain ⟨hGZ, hcZ, hVar⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG hc hZm hZ
  have hVn : ∀ n, Var[Z n; P] = HigherDimLFPP.logCov (mollLaw μ (epsN n)) (mollLaw σ (epsN n))
      (mollLaw μ (epsN n)) (mollLaw σ (epsN n)) := fun n => by
    rw [← covariance_self (hG n).aemeasurable]
    simp only [hZdef]
    rw [hW.covariance_sub_sub (hm n) (hm n) (segBump_nonneg _ _ _)
      (sphMol_nonneg (epsN_pos n) _ _) (segBump_nonneg _ _ _) (sphMol_nonneg (epsN_pos n) _ _),
      posM_segBump, posM_sphMol hd1 (epsN_pos n), sphLaw_one_zero]
    rfl
  simp_rw [hVn] at hVar
  refine ⟨hGZ, hcZ, ?_⟩
  rw [← logCov_seg_sphere_eq hd]
  exact tendsto_nhds_unique hVar (tendsto_logCov_moll hd)

end SmallParameterAllDim.FLaw

/-! ### The frozen statements (texts byte-identical to the anchors' statements) -/

namespace SmallParameterAllDim.FLaw.Final

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim

/-- **The limit law** (F p. 3, (1.11)). For `d ≥ 2` the variance (1.11) is positive, and on every pinned LGF the
limit `H_d / d = ⟨h, μ_[0,e₁]⟩ / d` has law `N(0, (1.11))`. -/
theorem theorem11_law :
    ∀ d : ℕ, 2 ≤ d →
      0 < firstOrderVar d ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        P.map (fun ω => segPairing (h ω) 0 (e₁ d) / d) = ProbabilityTheory.gaussianReal 0 (firstOrderVar d).toNNReal := by
  intro d hd
  have hpos := FLaw.firstOrderVar_pos hd
  refine ⟨hpos, fun {Ω} _ P _ h hh => ?_⟩
  obtain ⟨hG, hc, hV⟩ := FLaw.hasGaussianLaw_segPairing hd hh
  have hmap := hG.map_eq_gaussianReal
  rw [hc, hV] at hmap
  have e : (fun ω => segPairing (h ω) 0 (e₁ d) / d) =
      (fun x : ℝ => x / d) ∘ fun ω => segPairing (h ω) 0 (e₁ d) := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hG.aemeasurable, hmap,
    ProbabilityTheory.gaussianReal_map_div_const, zero_div]
  congr 1
  have hd0 : (d : ℝ) ^ 2 ≠ 0 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    positivity
  ext
  simp only [NNReal.coe_div, NNReal.coe_mk]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hpos.le, mul_div_cancel_left₀ _ hd0]

/-- **(1.11) at `d = 2`** (F p. 3): `firstOrderVar 2 = 3/8`. -/
theorem firstOrderVar_two : firstOrderVar 2 = 3 / 8 :=
  FLaw.firstOrderVar_two_eq

end SmallParameterAllDim.FLaw.Final
