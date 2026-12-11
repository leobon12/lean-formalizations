import GMCTilings.GMC.SphereKernel
import HigherDimLQGMetric.Sphere.Cont

/-!
# T3 Lemma 4.C(d), Lemma 4.K(b): the sphere average normalization

`IsNormalizedLGF.tendsto_eLpNorm_sphere_sub`: for a test function `φ`, `∫ φ(x) r^{β²/2} e^{β H_r(x)} dx → μ_{H,β}(φ)` in `L²` as `r ↓ 0`. This identifies the measure of
Definition 4.B with the paper's measure of Section 1. It holds on all of `ℝ^d`, not only on `V₀`: the covariance bounds hold on every bounded set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `∫ g d(sphLaw r x ε_n) → ∫ g(x + r u) dσ(u)`. -/
theorem tendsto_integral_sphLaw' (hd : 1 ≤ d) {g : Rd d → ℝ} (hg : Continuous g) (r : ℝ) (x : Rd d) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, g w ∂(sphLaw r x (ε n))) atTop (𝓝 (∫ u, g (x + r • u) ∂(unitSphereProb d))) := by
  have := isProbabilityMeasure_unitSphereProb hd
  have hbp : IsProbabilityMeasure (bumpLaw d) := isProbabilityMeasure_bumpLaw
  have hprod : ∀ e : ℝ, ∫ w, g w ∂(sphLaw r x e) =
      ∫ p, g (x + r • p.1 + e • p.2) ∂((unitSphereProb d).prod (bumpLaw d)) := by
    intro e
    rw [sphLaw, integral_map (measurable_sphLawFun r x e).aemeasurable hg.aestronglyMeasurable]
  simp_rw [hprod]
  have hlim : ∫ u, g (x + r • u) ∂(unitSphereProb d) =
      ∫ p, g (x + r • p.1 + (0 : ℝ) • p.2) ∂((unitSphereProb d).prod (bumpLaw d)) := by
    simp only [zero_smul, add_zero]
    have := integral_prod_mul (μ := unitSphereProb d) (ν := bumpLaw d) (fun u => g (x + r • u)) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this.symm
  rw [hlim]
  have hev : ∀ᶠ n in atTop, |ε n| ≤ 1 := by
    have := hε.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Rd d) (‖x‖ + |r| + 2)).exists_bound_of_continuousOn hg.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun n => ?_) ?_
    (integrable_const _) ?_
  · exact (hg.comp (by fun_prop)).aestronglyMeasurable
  · have hnorm := ae_prod_norm d
    filter_upwards [hev] with n hn
    filter_upwards [hnorm] with p hp
    refine hC _ ?_
    rw [mem_closedBall_zero_iff]
    have := norm_sphLawFun_le hp r x (ε n)
    linarith
  · refine ae_of_all _ fun p => ?_
    refine (hg.tendsto _).comp ?_
    refine Tendsto.add tendsto_const_nhds ?_
    exact hε.smul_const p.2

/-- `covBil(τ_n, m) → C(σ_{r,x}, m)`, for a test function `m` of unit mass. -/
theorem tendsto_covBil_sphMol (hd : 2 ≤ d) {m : TestRd d} (hm : ∫ y, m y = 1) (r : ℝ) (x : Rd d) :
    Tendsto (fun n => covBil (sphMol (covEps n) x r) m) atTop (𝓝 (potS m r x - lrS r x - sphA m + kappaSphere d)) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := tendsto_integral_sphLaw' hd1 (continuous_markovLogPot hd1 m) r x tendsto_covEps
  have h2 := tendsto_integral_sphLaw' hd1 (continuous_sphPot (d := d) hd) r x tendsto_covEps
  refine ((h1.sub h2).sub_const (sphA m)).add_const (kappaSphere d) |>.congr fun n => ?_
  have hτ := sphMol_nonneg (d := d) (covEps_pos n) x r
  have hpos := posM_sphMol hd1 (covEps_pos n) x r
  have hint := integral_sphMol hd1 (covEps_pos n) x r
  unfold covBil
  rw [hm, hint, logCovRd_eq_integral_mul_pot, sphA_eq_integral hd (sphMol (covEps n) x r)]
  have e1 : ∫ y, sphMol (covEps n) x r y * markovLogPot m y = ∫ w, markovLogPot m w ∂(sphLaw r x (covEps n)) := by
    rw [← hpos, ← integral_mul_eq_integral_posM _ hτ]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have e2 : ∫ y, sphMol (covEps n) x r y * sphPot d y = ∫ w, sphPot d w ∂(sphLaw r x (covEps n)) := by
    rw [← hpos, ← integral_mul_eq_integral_posM _ hτ]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [e1, e2]
  ring

/-- An a.s. limit of pairings is centred Gaussian, with its exponential moments. -/
theorem IsCovField.exp_of_ae_tendsto (hC : IsCovField h P) {a : ℕ → TestRd d} {Z : Ω → ℝ} (hZ : Measurable Z)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (a n)) atTop (𝓝 (Z ω))) (β : ℝ) :
    MemLp Z 2 P ∧ Integrable (fun ω => Real.exp (β * Z ω)) P ∧ ∫ ω, Real.exp (β * Z ω) ∂P = Real.exp (β ^ 2 * Var[Z; P] / 2) := by
  have := hC.isProb
  obtain ⟨hG, h0, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto (Y := fun n ω => h ω (a n)) (fun n => hC.hasGaussianLaw (a n))
    (fun n => hC.centered (a n)) hZ.aemeasurable hlim
  have hmap : P.map Z = gaussianReal 0 (Var[Z; P]).toNNReal := by
    rw [hG.map_eq_gaussianReal, h0]
  have hint : Integrable (fun ω => Real.exp (β * Z ω)) P := by
    have h1 : Integrable (fun x : ℝ => Real.exp (β * x)) (gaussianReal 0 (Var[Z; P]).toNNReal) := integrable_exp_mul_gaussianReal β
    rw [← hmap] at h1
    exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).1 h1
  refine ⟨hG.memLp_two, hint, ?_⟩
  have hL : HasLaw Z (gaussianReal 0 (Var[Z; P]).toNNReal) P := ⟨hZ.aemeasurable, hmap⟩
  have := mgf_gaussianReal hL β
  unfold mgf at this
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)] at this
  simp only [mul_comm β] at this ⊢
  rw [this]
  congr 1
  ring

theorem covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

section Normalized

variable (hH : IsNormalizedLGF h P)
include hH

theorem IsNormalizedLGF.ae_tendsto_sphMol (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : Rd d) :
    ∀ᵐ ω ∂P, Tendsto (fun n => h ω (sphMol (covEps n) x r)) atTop (𝓝 (sphereAvg (h ω) r x)) := by
  filter_upwards [hH.1.ae_tendsto_sphProc hd le_rfl hr x] with ω hω
  rw [sphProc_zero] at hω
  exact hω

theorem IsNormalizedLGF.measurable_sphereAvg_joint (hd : 2 ≤ d) : Measurable fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2 :=
  measurable_sphereAvg_uncurry (IsNormalizedLGF.isCovField hd hH).measurable

theorem IsNormalizedLGF.measurable_sphereAvg (hd : 2 ≤ d) (r : ℝ) (x : Rd d) : Measurable fun ω => sphereAvg (h ω) r x := by
  have h1 := IsNormalizedLGF.measurable_sphereAvg_joint hH hd
  have h2 : Measurable fun ω : Ω => ((ω, (r, x)) : Ω × ℝ × Rd d) := measurable_id.prodMk measurable_const
  exact Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2) (f := fun ω : Ω => ((ω, (r, x)) : Ω × ℝ × Rd d)) h1 h2

/-- `Var H_r(x) = -log r + 2 κ_σ - 2 ℓ_r(x)`. -/
theorem IsNormalizedLGF.variance_sphereAvg (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : Rd d) :
    Var[fun ω => sphereAvg (h ω) r x; P] = -Real.log r + 2 * kappaSphere d - 2 * lrS r x := by
  have e : (fun ω => sphereAvg (h ω) r x) =ᵐ[P] fun ω => sphereAvg (h ω) r x - sphereAvg (h ω) 1 0 := by
    filter_upwards [hH.2] with ω hω
    rw [hω, sub_zero]
  rw [variance_congr e, hH.1.variance_sphereAvg_sub_eq hd hr one_pos x 0, kappaSphere_eq_sphEnergy, Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub]
  have e2 : ∫ u, sphPot d ((1 : ℝ)⁻¹ • (x + r • u - 0)) ∂(unitSphereProb d) = lrS r x := by
    unfold lrS
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp
  rw [e2]

/-- `Cov(H_r(x), H_s(y)) = I(σ_{r,x}, σ_{s,y}) - ℓ_r(x) - ℓ_s(y) + κ_σ`. -/
theorem IsNormalizedLGF.covariance_sphereAvg (hd : 2 ≤ d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : Rd d) :
    cov[fun ω => sphereAvg (h ω) r x, fun ω => sphereAvg (h ω) s y; P] =
      logEnergy (sphMeas r x) (sphMeas s y) - lrS r x - lrS s y + kappaSphere d := by
  have hd1 : 1 ≤ d := by omega
  have e : ∀ (r : ℝ) (x : Rd d), (fun ω => sphereAvg (h ω) r x) =ᵐ[P] fun ω => sphereAvg (h ω) r x - sphereAvg (h ω) 1 0 := fun r x => by
    filter_upwards [hH.2] with ω hω
    rw [hω, sub_zero]
  rw [covariance_congr_ae (e r x) (e s y), hH.1.covariance_sphereAvg_sub hd hr one_pos hs one_pos x 0 y 0, logCov_eq_logEnergy,
    logEnergy_sphMeas_one hd hr]
  have := isProbabilityMeasure_sphMeas hd1 (1 : ℝ) (0 : Rd d)
  have := isProbabilityMeasure_sphMeas hd1 s y
  rw [logEnergy_comm (sphMeas 1 0) (sphMeas s y), logEnergy_sphMeas_one hd hs, logEnergy_sphMeas_self hd one_pos, Real.log_one, neg_zero, zero_add,
    kappaSphere_eq_sphEnergy]

/-- `Cov(H_r(x), H(m)) = ∫ pot(m)(x + r u) dσ(u) - ℓ_r(x) - A(m) + κ_σ`, for `m` of unit mass. -/
theorem IsNormalizedLGF.covariance_sphereAvg_apply (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : Rd d) {m : TestRd d} (hm : ∫ y, m y = 1) :
    cov[fun ω => sphereAvg (h ω) r x, fun ω => h ω m; P] = potS m r x - lrS r x - sphA m + kappaSphere d := by
  have hC := IsNormalizedLGF.isCovField hd hH
  have := hC.isProb
  let τ : ℕ → Bool → TestRd d := fun n b => if b then sphMol (covEps n) x r else m
  let Y : Bool → Ω → ℝ := fun b ω => if b then sphereAvg (h ω) r x else h ω m
  have hG : ∀ n, IsGaussianProcess (fun (b : Bool) (ω : Ω) => h ω (τ n b)) P := fun n => hC.gaussian.comp_right (τ n)
  have hc : ∀ n (b : Bool), ∫ ω, h ω (τ n b) ∂P = 0 := fun n b => hC.centered _
  have hYm : ∀ b, Measurable (Y b) := by
    intro b
    cases b
    · exact hC.measurable_apply m
    · exact IsNormalizedLGF.measurable_sphereAvg hH hd r x
  have hlim : ∀ b, ∀ᵐ ω ∂P, Tendsto (fun n => h ω (τ n b)) atTop (𝓝 (Y b ω)) := by
    intro b
    cases b
    · exact ae_of_all _ fun ω => tendsto_const_nhds
    · exact IsNormalizedLGF.ae_tendsto_sphMol hH hd hr x
  have h1 := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto hG hc hYm hlim true false
  have e : ∀ n, cov[fun ω => h ω (τ n true), fun ω => h ω (τ n false); P] = covBil (sphMol (covEps n) x r) m := fun n => hC.cov _ _
  simp only [e] at h1
  exact tendsto_nhds_unique h1 (tendsto_covBil_sphMol hd hm r x)

/-- The density of the sphere normalization. -/
noncomputable def sphD (β : ℝ) (g : DistRd d) (r : ℝ) (x : Rd d) : ℝ := r ^ (β ^ 2 / 2) * Real.exp (β * sphereAvg g r x)

/-- The exponent of `E[sphD(x) sphD(y)]`. -/
noncomputable def kSS (β r : ℝ) (x y : Rd d) : ℝ :=
  3 * β ^ 2 * kappaSphere d - 2 * β ^ 2 * lrS r x - 2 * β ^ 2 * lrS r y + β ^ 2 * logEnergy (sphMeas r x) (sphMeas r y)

/-- The exponent of `E[sphD(x) D_δ(y)]`. -/
noncomputable def kSM (β r δ : ℝ) (x y : Rd d) : ℝ :=
  3 * β ^ 2 * kappaSphere d - 2 * β ^ 2 * lrS r x - 2 * β ^ 2 * sphA (mollTest δ y) + β ^ 2 * potS (mollTest δ y) r x

theorem IsNormalizedLGF.integral_sphD_mul (hd : 2 ≤ d) (β : ℝ) {r : ℝ} (hr : 0 < r) (x y : Rd d) :
    Integrable (fun ω => sphD β (h ω) r x * sphD β (h ω) r y) P ∧
      ∫ ω, sphD β (h ω) r x * sphD β (h ω) r y ∂P = Real.exp (kSS β r x y) := by
  have hC := IsNormalizedLGF.isCovField hd hH
  have := hC.isProb
  have hXm := IsNormalizedLGF.measurable_sphereAvg hH hd r x
  have hYm := IsNormalizedLGF.measurable_sphereAvg hH hd r y
  have hl1 := IsNormalizedLGF.ae_tendsto_sphMol hH hd hr x
  have hl2 := IsNormalizedLGF.ae_tendsto_sphMol hH hd hr y
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (sphMol (covEps n) x r + sphMol (covEps n) y r)) atTop
      (𝓝 (((fun ω => sphereAvg (h ω) r x) + fun ω => sphereAvg (h ω) r y) ω)) := by
    filter_upwards [hl1, hl2] with ω h1 h2
    exact (h1.add h2).congr fun n => (map_add (h ω) _ _).symm
  obtain ⟨-, hi, he⟩ := hC.exp_of_ae_tendsto (hXm.add hYm) hlim β
  have hXL := (hC.exp_of_ae_tendsto hXm hl1 β).1
  have hYL := (hC.exp_of_ae_tendsto hYm hl2 β).1
  rw [variance_add hXL hYL, IsNormalizedLGF.variance_sphereAvg hH hd hr x, IsNormalizedLGF.variance_sphereAvg hH hd hr y,
    IsNormalizedLGF.covariance_sphereAvg hH hd hr hr x y] at he
  have e : ∀ ω, sphD β (h ω) r x * sphD β (h ω) r y = r ^ (β ^ 2 / 2) * r ^ (β ^ 2 / 2) *
      Real.exp (β * ((fun ω => sphereAvg (h ω) r x) + fun ω => sphereAvg (h ω) r y) ω) := fun ω => by
    unfold sphD
    simp only [Pi.add_apply]
    rw [mul_add, Real.exp_add]
    ring
  simp_rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add]
  unfold kSS
  congr 1
  ring

theorem IsNormalizedLGF.integral_sphD_mul_gmcDens (hd : 2 ≤ d) (β : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x y : Rd d) :
    Integrable (fun ω => sphD β (h ω) r x * gmcDens β (h ω) δ y) P ∧
      ∫ ω, sphD β (h ω) r x * gmcDens β (h ω) δ y ∂P = Real.exp (kSM β r δ x y) := by
  have hd1 : 1 ≤ d := by omega
  have hC := IsNormalizedLGF.isCovField hd hH
  have := hC.isProb
  set m := mollTest δ y with hm
  have hXm := IsNormalizedLGF.measurable_sphereAvg hH hd r x
  have hYm := hC.measurable_apply m
  have hl1 := IsNormalizedLGF.ae_tendsto_sphMol hH hd hr x
  have hl2 : ∀ᵐ ω ∂P, Tendsto (fun _ : ℕ => h ω m) atTop (𝓝 (h ω m)) := ae_of_all _ fun ω => tendsto_const_nhds
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (sphMol (covEps n) x r + m)) atTop
      (𝓝 (((fun ω => sphereAvg (h ω) r x) + fun ω => h ω m) ω)) := by
    filter_upwards [hl1, hl2] with ω h1 h2
    exact (h1.add h2).congr fun n => (map_add (h ω) _ _).symm
  obtain ⟨-, hi, he⟩ := hC.exp_of_ae_tendsto (hXm.add hYm) hlim β
  have hXL := (hC.exp_of_ae_tendsto hXm hl1 β).1
  have hYL := hC.memLp_apply m
  rw [variance_add hXL hYL, IsNormalizedLGF.variance_sphereAvg hH hd hr x, hC.variance_apply,
    IsNormalizedLGF.covariance_sphereAvg_apply hH hd hr x (m := m) (integral_mollTest hδ y), hm, covBil_mollTest_self hd1 hδ y] at he
  have e : ∀ ω, sphD β (h ω) r x * gmcDens β (h ω) δ y = r ^ (β ^ 2 / 2) * (gmcConst d β * δ ^ (β ^ 2 / 2)) *
      Real.exp (β * ((fun ω => sphereAvg (h ω) r x) + fun ω => h ω (mollTest δ y)) ω) := fun ω => by
    unfold sphD gmcDens mollField
    simp only [Pi.add_apply]
    rw [mul_add, Real.exp_add]
    ring
  simp_rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  unfold gmcConst kSM
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Normalized

/-- **Fubini for a product of two integrated densities.** -/
theorem integral_mul_of_kernel [IsProbabilityMeasure P] {D₁ D₂ : Ω → Rd d → ℝ} (hD₁ : Measurable fun q : Ω × Rd d => D₁ q.1 q.2)
    (hD₂ : Measurable fun q : Ω × Rd d => D₂ q.1 q.2) (h1 : ∀ ω x, 0 ≤ D₁ ω x) (h2 : ∀ ω x, 0 ≤ D₂ ω x) {f g : Rd d → ℝ} (hf : Continuous f) (hg : Continuous g)
    {K : Rd d × Rd d → ℝ} (hK : ∀ p : Rd d × Rd d, Integrable (fun ω => D₁ ω p.1 * D₂ ω p.2) P) (hKe : ∀ p : Rd d × Rd d, ∫ ω, D₁ ω p.1 * D₂ ω p.2 ∂P = K p)
    (hint : Integrable fun p : Rd d × Rd d => ‖f p.1‖ * ‖g p.2‖ * K p) :
    Integrable (fun ω => (∫ x, f x * D₁ ω x) * ∫ y, g y * D₂ ω y) P ∧
      ∫ ω, (∫ x, f x * D₁ ω x) * (∫ y, g y * D₂ ω y) ∂P = ∫ p : Rd d × Rd d, f p.1 * g p.2 * K p := by
  let F : Ω × (Rd d × Rd d) → ℝ := fun z => f z.2.1 * g z.2.2 * (D₁ z.1 z.2.1 * D₂ z.1 z.2.2)
  have hFm : Measurable F := by
    have h3 : Measurable fun z : Ω × (Rd d × Rd d) => D₁ z.1 z.2.1 := hD₁.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h4 : Measurable fun z : Ω × (Rd d × Rd d) => D₂ z.1 z.2.2 := hD₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact ((hf.measurable.comp (measurable_fst.comp measurable_snd)).mul (hg.measurable.comp (measurable_snd.comp measurable_snd))).mul (h3.mul h4)
  have hpt : ∀ ω, (∫ x, f x * D₁ ω x) * (∫ y, g y * D₂ ω y) = ∫ p : Rd d × Rd d, F (ω, p) := by
    intro ω
    rw [← integral_prod_mul (f := fun x => f x * D₁ ω x) (g := fun y => g y * D₂ ω y), Measure.volume_eq_prod]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F]
    ring
  have hE : ∀ p : Rd d × Rd d, ∫ ω, F (ω, p) ∂P = f p.1 * g p.2 * K p := by
    intro p
    simp only [F]
    rw [integral_const_mul, hKe]
  have hEn : ∀ p : Rd d × Rd d, ∫ ω, ‖F (ω, p)‖ ∂P = ‖f p.1‖ * ‖g p.2‖ * K p := by
    intro p
    have e : ∀ ω, ‖F (ω, p)‖ = ‖f p.1‖ * ‖g p.2‖ * (D₁ ω p.1 * D₂ ω p.2) := fun ω => by
      simp only [F, norm_mul, Real.norm_of_nonneg (h1 ω p.1), Real.norm_of_nonneg (h2 ω p.2)]
    simp_rw [e]
    rw [integral_const_mul, hKe]
  have hFint : Integrable F (P.prod (volume : Measure (Rd d × Rd d))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p => ?_, ?_⟩
    · simp only [F]
      exact (hK p).const_mul _
    · simp_rw [hEn]
      exact hint
  refine ⟨?_, ?_⟩
  · exact hFint.integral_prod_left.congr (ae_of_all _ fun ω => (hpt ω).symm)
  · simp_rw [hpt]
    rw [integral_integral_swap (f := fun ω p => F (ω, p)) hFint]
    exact integral_congr_ae (ae_of_all _ hE)

/-! ### The three kernels -/

/-- The bound shared by the three kernels. -/
theorem exp_three_le {β κ a b L D B c : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hL : L ≤ -Real.log D + c) (hD : 0 < D) :
    Real.exp (3 * β ^ 2 * κ - 2 * β ^ 2 * a - 2 * β ^ 2 * b + β ^ 2 * L) ≤ Real.exp (3 * β ^ 2 * κ + 4 * β ^ 2 * B + β ^ 2 * c) * D ^ (-β ^ 2) := by
  rw [Real.rpow_def_of_pos hD, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 := sq_nonneg β
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  have h3 : -(2 * β ^ 2 * a) ≤ 2 * β ^ 2 * B := by nlinarith [h1.1]
  have h4 : -(2 * β ^ 2 * b) ≤ 2 * β ^ 2 * B := by nlinarith [h2.1]
  have h5 : β ^ 2 * L ≤ β ^ 2 * (-Real.log D + c) := mul_le_mul_of_nonneg_left hL h0
  nlinarith

theorem exp_kSS_le (hd : 2 ≤ d) (β : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {R : ℝ} {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hxy : x ≠ y) :
    Real.exp (kSS β r x y) ≤ Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (2 * cSph d)) * rz (β ^ 2) (x - y) :=
  exp_three_le (abs_lrS_le hd hr hr1 hx) (abs_lrS_le hd hr hr1 hy) ((logEnergy_sphMeas_le hd hr hr hxy))
    (norm_pos_iff.2 (sub_ne_zero.2 hxy))

theorem exp_kSM_le (hd : 2 ≤ d) (β : ℝ) {r δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hxy : x ≠ y) :
    Real.exp (kSM β r δ x y) ≤ Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (cSph d + cPotUp d)) * rz (β ^ 2) (x - y) := by
  have hb : |sphA (mollTest δ y)| ≤ 2 ^ d + Real.log (R + 2) := by
    refine (abs_sphA_mollTest_le hd hδ hδ1 y).trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  refine exp_three_le (abs_lrS_le hd hr hr1 hx) hb ?_ (norm_pos_iff.2 (sub_ne_zero.2 hxy))
  have := potS_mollTest_le hd hδ hr hxy
  linarith

theorem tendsto_exp_kSS (hd : 2 ≤ d) (β : ℝ) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun r => Real.exp (kSS β r x y)) (𝓝[>] 0) (𝓝 (q2K β x y)) := by
  unfold kSS q2K
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  exact (((tendsto_lrS hd x).const_mul _ |>.const_sub _).sub ((tendsto_lrS hd y).const_mul _)).add
    ((tendsto_logEnergy_sphMeas hd hxy).const_mul _)

theorem tendsto_exp_kSM (hd : 2 ≤ d) (β : ℝ) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun r => Real.exp (kSM β r r x y)) (𝓝[>] 0) (𝓝 (q2K β x y)) := by
  unfold kSM q2K
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  exact (((tendsto_lrS hd x).const_mul _ |>.const_sub _).sub ((tendsto_sphA_mollTest hd y).const_mul _)).add
    ((tendsto_potS_mollTest hd hxy).const_mul _)

theorem measurable_kSS (hd : 2 ≤ d) (β : ℝ) {r : ℝ} (hr : 0 < r) : Measurable fun p : Rd d × Rd d => Real.exp (kSS β r p.1 p.2) := by
  unfold kSS
  have h1 := measurable_lrS (d := d) hd r
  exact Real.measurable_exp.comp (((measurable_const.sub ((h1.comp measurable_fst).const_mul _)).sub ((h1.comp measurable_snd).const_mul _)).add
    ((measurable_logEnergy_sphMeas hd hr).const_mul _))

theorem measurable_kSM (hd : 2 ≤ d) (β : ℝ) {r δ : ℝ} (hδ : 0 < δ) : Measurable fun p : Rd d × Rd d => Real.exp (kSM β r δ p.1 p.2) := by
  have hd1 : 1 ≤ d := by omega
  unfold kSM
  have h1 := measurable_lrS (d := d) hd r
  have h2 := (continuous_sphA_mollTest (d := d) hd hδ).measurable
  exact Real.measurable_exp.comp (((measurable_const.sub ((h1.comp measurable_fst).const_mul _)).sub ((h2.comp measurable_snd).const_mul _)).add
    ((measurable_potS_mollTest hd1 hδ r).const_mul _))

theorem measurable_exp_aK (hd : 2 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) : Measurable fun p : Rd d × Rd d => Real.exp (aK β δ δ p.1 p.2) := by
  have hd1 : 1 ≤ d := by omega
  unfold aK
  have h2 := (continuous_sphA_mollTest (d := d) hd hδ).measurable
  exact Real.measurable_exp.comp (((measurable_const.sub ((h2.comp measurable_fst).const_mul _)).sub ((h2.comp measurable_snd).const_mul _)).add
    ((continuous_logCovRd_mollTest (d := d) hd1 hδ).measurable.const_mul _))

/-- The limits of the three kernels. -/
theorem kernel_limits (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) {f g : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ((∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.exp (kSS β r p.1 p.2)) ∧
      Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (kSS β r p.1 p.2)) (𝓝[>] 0) (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * q2K β p.1 p.2))) ∧
    ((∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.exp (kSM β r r p.1 p.2)) ∧
      Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (kSM β r r p.1 p.2)) (𝓝[>] 0) (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * q2K β p.1 p.2))) ∧
    Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (aK β r r p.1 p.2)) (𝓝[>] 0) (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * q2K β p.1 p.2)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ0 := sq_nonneg β
  have hκ : β ^ 2 < d := by linarith
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine ⟨tendsto_integral_kernel hd1 hκ0 hκ hf hfc hg hgc (hI.mono fun r hr => measurable_kSS hd2 β hr.1)
      (Eventually.of_forall fun r p => (Real.exp_pos _).le) (fun R => ⟨_, hI.mono fun r hr p h1 h2 h3 => exp_kSS_le hd2 β hr.1 hr.2 h1 h2 h3⟩) ?_,
    tendsto_integral_kernel hd1 hκ0 hκ hf hfc hg hgc (hI.mono fun r hr => measurable_kSM hd2 β hr.1)
      (Eventually.of_forall fun r p => (Real.exp_pos _).le) (fun R => ⟨_, hI.mono fun r hr p h1 h2 h3 => exp_kSM_le hd2 β hr.1 hr.2 hr.1 hr.2 h1 h2 h3⟩) ?_,
    (tendsto_integral_kernel hd1 hκ0 hκ hf hfc hg hgc (hI.mono fun r hr => measurable_exp_aK hd2 β hr.1)
      (Eventually.of_forall fun r p => (Real.exp_pos _).le) (fun R => ⟨_, hI.mono fun r hr p h1 h2 h3 => exp_aK_self_le hd2 β hr.1 hr.2 h1 h2 h3⟩) ?_).2⟩
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact tendsto_exp_kSS hd2 β hp
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact tendsto_exp_kSM hd2 β hp
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact tendsto_exp_aK hd2 β hp

theorem sphD_nonneg (β : ℝ) (g : DistRd d) {r : ℝ} (hr : 0 < r) (x : Rd d) : 0 ≤ sphD β g r x :=
  mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le

section Final

variable (hH : IsNormalizedLGF h P)
include hH

theorem IsNormalizedLGF.measurable_sphD_joint (hd : 2 ≤ d) (β : ℝ) (r : ℝ) : Measurable fun q : Ω × Rd d => sphD β (h q.1) r q.2 := by
  have h1 := IsNormalizedLGF.measurable_sphereAvg_joint hH hd
  have h2 : Measurable fun q : Ω × Rd d => ((q.1, (r, q.2)) : Ω × ℝ × Rd d) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have h3 : Measurable fun q : Ω × Rd d => sphereAvg (h q.1) r q.2 :=
    Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2) (f := fun q : Ω × Rd d => ((q.1, (r, q.2)) : Ω × ℝ × Rd d)) h1 h2
  unfold sphD
  exact measurable_const.mul (Real.measurable_exp.comp (h3.const_mul β))

/-- `E(Λ_r - μ^r(φ))² → 0`, where `Λ_r = ∫ φ(x) r^{β²/2} e^{β H_r(x)} dx`. -/
theorem IsNormalizedLGF.tendsto_integral_sq_sphere_sub_gmcInt (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun ω => ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2) P) ∧
      Tendsto (fun r => ∫ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hC := IsNormalizedLGF.isCovField hd2 hH
  have := hC.isProb
  obtain ⟨⟨hi₁, hl₁⟩, ⟨hi₂, hl₂⟩, hl₃⟩ := kernel_limits hd hβ hφ hφc hφ hφc
  obtain ⟨⟨hn₁, -⟩, ⟨hn₂, -⟩, -⟩ := kernel_limits hd hβ hφ.norm hφc.norm hφ.norm hφc.norm
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hkey : ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun ω => ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2) P ∧
      ∫ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 ∂P =
        (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (kSS β r p.1 p.2)) - 2 * (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (kSM β r r p.1 p.2)) +
          ∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (aK β r r p.1 p.2) := by
    filter_upwards [hI, hn₁, hn₂] with r hr h1 h2
    have hS := IsNormalizedLGF.measurable_sphD_joint hH hd2 β r
    have hG := hC.measurable_gmcDens β hr.1
    obtain ⟨i1, e1⟩ := integral_mul_of_kernel (P := P) (D₁ := fun ω x => sphD β (h ω) r x) (D₂ := fun ω x => sphD β (h ω) r x) hS hS
      (fun ω x => sphD_nonneg β _ hr.1 x) (fun ω x => sphD_nonneg β _ hr.1 x) hφ hφ (K := fun p => Real.exp (kSS β r p.1 p.2))
      (fun p => (IsNormalizedLGF.integral_sphD_mul hH hd2 β hr.1 p.1 p.2).1) (fun p => (IsNormalizedLGF.integral_sphD_mul hH hd2 β hr.1 p.1 p.2).2) h1
    obtain ⟨i2, e2⟩ := integral_mul_of_kernel (P := P) (D₁ := fun ω x => sphD β (h ω) r x) (D₂ := fun ω x => gmcDens β (h ω) r x) hS hG
      (fun ω x => sphD_nonneg β _ hr.1 x) (fun ω x => (gmcDens_pos β _ hr.1 x).le) hφ hφ (K := fun p => Real.exp (kSM β r r p.1 p.2))
      (fun p => (IsNormalizedLGF.integral_sphD_mul_gmcDens hH hd2 β hr.1 hr.1 p.1 p.2).1)
      (fun p => (IsNormalizedLGF.integral_sphD_mul_gmcDens hH hd2 β hr.1 hr.1 p.1 p.2).2) h2
    obtain ⟨i3, -, e3⟩ := hC.integral_gmcInt_mul hd2 β hr.1 hr.2 hr.1 hr.2 hφ hφc hφ hφc
    have i2' : Integrable (fun ω => (∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ) P := i2
    have e2' : ∫ ω, (∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ ∂P = ∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (kSM β r r p.1 p.2) := e2
    have ex : ∀ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 =
        (∫ x, φ x * sphD β (h ω) r x) * (∫ x, φ x * sphD β (h ω) r x) - 2 * ((∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ) +
          gmcInt β (h ω) r φ * gmcInt β (h ω) r φ := fun ω => by ring
    simp_rw [ex]
    have i4 : Integrable (fun ω => (∫ x, φ x * sphD β (h ω) r x) * (∫ x, φ x * sphD β (h ω) r x) -
        2 * ((∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ)) P := i1.sub (i2'.const_mul 2)
    refine ⟨i4.add i3, ?_⟩
    rw [integral_add i4 i3, integral_sub i1 (i2'.const_mul 2), integral_const_mul, e1, e2', e3]
  refine ⟨hkey.mono fun r hr => hr.1, ?_⟩
  have hlim := ((hl₁.sub (hl₂.const_mul 2)).add hl₃)
  have e0 : (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * q2K β p.1 p.2) - 2 * (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * q2K β p.1 p.2) +
      ∫ p : Rd d × Rd d, φ p.1 * φ p.2 * q2K β p.1 p.2 = 0 := by ring
  rw [e0] at hlim
  refine hlim.congr' ?_
  filter_upwards [hkey] with r hr
  exact hr.2.symm

/-- **T3 Lemma 4.C(d), Lemma 4.K(b).** For a test function `φ`, `∫ φ(x) r^{β²/2} e^{β H_r(x)} dx → μ_{H,β}(φ)` in `L²` as `r ↓ 0`, on all of `ℝ^d`. -/
theorem IsNormalizedLGF.tendsto_eLpNorm_sphere_sub (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun r => eLpNorm (fun ω => (∫ x, φ x * (r ^ (β ^ 2 / 2) * Real.exp (β * sphereAvg (h ω) r x))) - ∫ x, φ x ∂gmc β (h ω)) 2 P) (𝓝[>] 0) (𝓝 0) := by
  have hd2 : 2 ≤ d := by omega
  have hC := IsNormalizedLGF.isCovField hd2 hH
  have := hC.isProb
  obtain ⟨hiS, hlS⟩ := IsNormalizedLGF.tendsto_integral_sq_sphere_sub_gmcInt hH hd hβ hφ hφc
  obtain ⟨A, hA, hrate⟩ := hC.exists_eLpNorm_gmcInt_sub_le hd hβ hφ hφc
  have hL := hC.measurable_integral_gmc β hφ hφc
  have hlim1 : Tendsto (fun r => ENNReal.ofReal (Real.sqrt (∫ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 ∂P))) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (Real.continuous_sqrt.tendsto _ |>.comp hlS)
    simpa using this
  have hlim2 : Tendsto (fun r : ℝ => ENNReal.ofReal (A * r)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => A * δ) (𝓝 0) (𝓝 (A * 0)) := tendsto_id.const_mul A
    rw [mul_zero] at h0
    simpa using ENNReal.tendsto_ofReal (h0.mono_left nhdsWithin_le_nhds)
  have hsum := hlim1.add hlim2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => bot_le) ?_
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [hI, hiS] with r hr hir
  have hJm : Measurable fun ω => gmcInt β (h ω) r φ := (measurable_gmcInt β hr.1 φ hφ.measurable).comp hC.measurable
  have hΛm : Measurable fun ω => ∫ x, φ x * sphD β (h ω) r x := by
    have hj : Measurable fun q : Ω × Rd d => φ q.2 * sphD β (h q.1) r q.2 :=
      (hφ.measurable.comp measurable_snd).mul (IsNormalizedLGF.measurable_sphD_joint hH hd2 β r)
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  have e : (fun ω => (∫ x, φ x * (r ^ (β ^ 2 / 2) * Real.exp (β * sphereAvg (h ω) r x))) - ∫ x, φ x ∂gmc β (h ω)) =
      (fun ω => (∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) + fun ω => gmcInt β (h ω) r φ - ∫ x, φ x ∂gmc β (h ω) := by
    funext ω
    simp [sphD]
  rw [e]
  refine (eLpNorm_add_le (hΛm.sub hJm).aestronglyMeasurable (hJm.sub hL).aestronglyMeasurable (by norm_num)).trans (add_le_add ?_ (hrate r hr.1 hr.2))
  refine eLpNorm_two_le_of_integral_sq_le hir (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]

end Final

end GMCTilings
