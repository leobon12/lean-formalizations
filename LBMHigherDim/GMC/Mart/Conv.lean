import LBMHigherDim.GMC.Mart.Closure
import LBMHigherDim.GMC.Martingale
import LBMHigherDim.GMC.VagueSeq

/-!
# A.s. vague convergence for every Gaussian martingale approximation (blueprint L1, Proposition L1.10)

* `aestronglyMeasurable_of_tendsto_ae_of_measurable`: an a.s. limit of `m`-measurable real functions is
  `m`-a.e.-strongly measurable;
* `IsGaussMartApprox.aestronglyMeasurable_integral_canonGMC`: `µ(f)` is `ℱ_∞`-measurable up to null sets — it is the a.s.
  limit of the Gram–Schmidt masses `M_{(m)}(f w_α)`, each a measurable function of finitely many `(h, ψ_i)`, which are
  `ℱ_∞`-measurable mod `P` by (M3);
* `IsGaussMartApprox.ae_tendsto_integral_martGMC`: `µ_{(n)}(f) → µ(f)` a.s. (Lévy's upward theorem and the closure identity);
* **`IsGaussMartApprox.ae_isVagueLimitSeq_martGMC`**: a.s. `µ_{(n)} → Ψ_α(h)` vaguely.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- An a.s. limit of `m`-measurable real functions is `m`-a.e.-strongly measurable. -/
theorem aestronglyMeasurable_of_tendsto_ae_of_measurable {Ω : Type*} [m0 : MeasurableSpace Ω]
    {m : MeasurableSpace Ω} {μ : Measure[m0] Ω} {G : ℕ → Ω → ℝ} (hG : ∀ k, Measurable[m] (G k)) {g : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => G k ω) atTop (𝓝 (g ω))) : AEStronglyMeasurable[m] g μ := by
  classical
  set S : Set Ω := {ω | ∃ c, Tendsto (fun k => G k ω) atTop (𝓝 c)} with hSdef
  have hS : MeasurableSet[m] S := by
    let _ : MeasurableSpace Ω := m
    exact measurableSet_exists_tendsto hG
  set g' : Ω → ℝ := fun ω => if hω : ∃ c, Tendsto (fun k => G k ω) atTop (𝓝 c) then hω.choose else 0 with hg'
  have hconv : ∀ ω, Tendsto (fun k => S.indicator (G k) ω) atTop (𝓝 (g' ω)) := by
    intro ω
    by_cases hω : ω ∈ S
    · have hω' : ∃ c, Tendsto (fun k => G k ω) atTop (𝓝 c) := hω
      simp only [Set.indicator_of_mem hω, hg', hω', ↓reduceDIte]
      exact hω'.choose_spec
    · have hω' : ¬∃ c, Tendsto (fun k => G k ω) atTop (𝓝 c) := hω
      simp only [Set.indicator_of_notMem hω, hg', hω', ↓reduceDIte]
      exact tendsto_const_nhds
  have hg'm : Measurable[m] g' := by
    let _ : MeasurableSpace Ω := m
    exact measurable_of_tendsto_metrizable (fun k => (hG k).indicator hS) (tendsto_pi_nhds.2 hconv)
  refine ⟨g', hg'm.stronglyMeasurable, ?_⟩
  filter_upwards [hlim] with ω hω
  have hS' : ∃ c, Tendsto (fun k => G k ω) atTop (𝓝 c) := ⟨_, hω⟩
  simp only [hg', hS', ↓reduceDIte]
  exact tendsto_nhds_unique hω hS'.choose_spec

/-- Two locally finite measures with the same integrals along the countable family `cutoffBall`, `vagueFam` are equal
on `C_c`. -/
theorem integral_eq_of_family {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hcut : ∀ n, ∫ x, cutoffBall d n x ∂ν = ∫ x, cutoffBall d n x ∂μ)
    (hfam : ∀ n j, ∫ x, vagueFam d n j x ∂ν = ∫ x, vagueFam d n j x ∂μ) {g : Rd d → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : ∫ x, g x ∂ν = ∫ x, g x ∂μ := by
  obtain ⟨n, hn⟩ := exists_vagueFam_approx hg hgc
  set c := ∫ x, cutoffBall d (n + 1) x ∂μ with hc
  have hc0 : 0 ≤ c := integral_nonneg (cutoffBall_nonneg (n + 1))
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨j, hj⟩ := hn (ε / (2 * c + 1)) (by positivity)
  have h1 := abs_integral_sub_le_of_le (μ := ν) hg hgc (continuous_vagueFam n j) (hasCompactSupport_vagueFam n j)
    (continuous_cutoffBall (n + 1)) (hasCompactSupport_cutoffBall (n + 1)) hj
  have h2 := abs_integral_sub_le_of_le (μ := μ) hg hgc (continuous_vagueFam n j) (hasCompactSupport_vagueFam n j)
    (continuous_cutoffBall (n + 1)) (hasCompactSupport_cutoffBall (n + 1)) hj
  rw [hcut, ← hc, hfam] at h1
  rw [← hc] at h2
  rw [Real.dist_eq]
  have h3 : |∫ x, g x ∂ν - ∫ x, g x ∂μ| ≤ ε / (2 * c + 1) * c + ε / (2 * c + 1) * c := by
    calc |∫ x, g x ∂ν - ∫ x, g x ∂μ|
        = |(∫ x, g x ∂ν - ∫ x, vagueFam d n j x ∂μ) - (∫ x, g x ∂μ - ∫ x, vagueFam d n j x ∂μ)| := by ring_nf
      _ ≤ |∫ x, g x ∂ν - ∫ x, vagueFam d n j x ∂μ| + |∫ x, g x ∂μ - ∫ x, vagueFam d n j x ∂μ| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  refine h3.trans ?_
  have : ε / (2 * c + 1) * c + ε / (2 * c + 1) * c = ε * (2 * c / (2 * c + 1)) := by field_simp; ring
  rw [this]
  calc ε * (2 * c / (2 * c + 1)) ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
    _ = ε := mul_one ε

section Approx

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}

omit [IsProbabilityMeasure P] in
/-- The Gram–Schmidt mass `M_{(m)}(F)[h]` is a.s. equal to an `ℱ_∞`-measurable function ((M3)). -/
theorem IsGaussMartApprox.exists_measurable_wickMass (happ : IsGaussMartApprox P h ℱ hn) (γ : ℝ) {F : Rd d → ℝ}
    (hF : Measurable F) (m : ℕ) : ∃ G : Ω → ℝ, Measurable[⨆ n, ℱ n] G ∧
      (fun ω => (wickMass γ m (h ω) F).toReal) =ᵐ[P] G := by
  choose g hgm hgeq using fun i : ℕ => happ.exhaust (gsTest d i)
  set Φ : (ℕ → ℝ) → ℝ≥0∞ := fun c => ∫⁻ x, ENNReal.ofReal (F x * Real.exp (γ * ∑ i ∈ Finset.range m,
    c i * kernelPot (gsTest d i) x - γ ^ 2 / 2 * gsVar d m x)) with hΦdef
  have hΦ : Measurable Φ := by
    have : Measurable fun p : (ℕ → ℝ) × Rd d => ENNReal.ofReal (F p.2 * Real.exp (γ * ∑ i ∈ Finset.range m,
        p.1 i * kernelPot (gsTest d i) p.2 - γ ^ 2 / 2 * gsVar d m p.2)) := by
      refine ((hF.comp measurable_snd).mul (Real.measurable_exp.comp ?_)).ennreal_ofReal
      exact ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_kernelPot _).comp measurable_snd)).const_mul γ).sub
        (((measurable_gsVar d m).comp measurable_snd).const_mul _)
    exact this.lintegral_prod_right'
  have heq : ∀ g : DistRd d, wickMass γ m g F = Φ fun i => g (gsTest d i) := fun g => rfl
  refine ⟨fun ω => (Φ fun i => g i ω).toReal, ?_, ?_⟩
  · let _ : MeasurableSpace Ω := ⨆ n, ℱ n
    exact (hΦ.comp (measurable_pi_iff.2 fun i => (hgm i).measurable)).ennreal_toReal
  · filter_upwards [ae_all_iff.2 hgeq] with ω hω
    simp only [heq]
    congr 2
    funext i
    exact hω i

/-- **`µ(f)` is `ℱ_∞`-measurable mod `P`** ((M3) with the Gram–Schmidt approximation). -/
theorem IsGaussMartApprox.aestronglyMeasurable_integral_canonGMC (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) (α : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) : AEStronglyMeasurable[⨆ n, ℱ n] (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) P := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  set F : Rd d → ℝ := fun x => f x * gmcWeight d α x with hFdef
  have hFc : Continuous F := hf.mul (continuous_gmcWeight hd α)
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
  choose G hGm hGeq using fun m => happ.exists_measurable_wickMass α hFc.measurable m
  refine @aestronglyMeasurable_of_tendsto_ae_of_measurable Ω mΩ (⨆ n, ℱ n) P G hGm _ ?_
  filter_upwards [hc.ae_isVagueLimitSeq_gsWick hd α, ae_all_iff.2 hGeq, ae_integral_canonGMC_eq_wick hh α f]
    with ω hv hG he
  rw [he]
  refine (hv.2 F hFc hfc.mul_right).congr fun m => ?_
  rw [integral_gsWick_eq_toReal_wickMass α m (h ω) hFc.measurable hF0]
  exact hG m

/-- **`µ_{(n)}(f) → µ(f)` a.s.** for `f ≥ 0` in `C_c` (Lévy's upward theorem, the closure identity, (M3)). -/
theorem IsGaussMartApprox.ae_tendsto_integral_martGMC_of_nonneg (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, f x ∂(martGMC P α hn n ω)) atTop (𝓝 (∫ x, f x ∂(canonGMC α (h ω)))) := by
  let 𝔽 : Filtration ℕ mΩ := ⟨ℱ, happ.mono, happ.le⟩
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le happ.le
  set μf : Ω → ℝ := fun ω => ∫ x, f x ∂(canonGMC α (h ω)) with hμf
  have hμi : Integrable μf P := integrable_integral_canonGMC hd hh hα hα2 hf hfc hf0
  have h1 := tendsto_ae_condExp (ℱ := 𝔽) (μ := P) μf
  have h2 : P[μf | ⨆ n, ℱ n] =ᵐ[P] μf :=
    condExp_of_aestronglyMeasurable' hle (happ.aestronglyMeasurable_integral_canonGMC hd hh α hf hfc hf0) hμi
  have h3 := ae_all_iff.2 fun n => happ.integral_martGMC_ae_eq_condExp hd hh hα hα2 hf hfc hf0 n
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  have h1' : Tendsto (fun n => P[μf | ℱ n] ω) atTop (𝓝 (P[μf | ⨆ n, ℱ n] ω)) := h1
  rw [h2] at h1'
  exact h1'.congr fun n => (h3 n).symm

/-- **`µ_{(n)}(f) → µ(f)` a.s.** for every `f ∈ C_c`. -/
theorem IsGaussMartApprox.ae_tendsto_integral_martGMC (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, f x ∂(martGMC P α hn n ω)) atTop (𝓝 (∫ x, f x ∂(canonGMC α (h ω)))) := by
  have hpc : HasCompactSupport fun x => max (f x) 0 := hfc.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hnc : HasCompactSupport fun x => max ((-f) x) 0 := hfc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hp := happ.ae_tendsto_integral_martGMC_of_nonneg hd hh hα hα2 (hf.max continuous_const) hpc
    fun x => le_max_right _ _
  have hn' := happ.ae_tendsto_integral_martGMC_of_nonneg hd hh hα hα2 (hf.neg.max continuous_const) hnc
    fun x => le_max_right _ _
  have hsplit : ∀ (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ],
      ∫ x, f x ∂μ = ∫ x, max (f x) 0 ∂μ - ∫ x, max ((-f) x) 0 ∂μ := by
    intro μ _
    rw [← integral_sub (integrable_of_cc (hf.max continuous_const) hpc)
      (integrable_of_cc (hf.neg.max continuous_const) hnc)]
    congr 1
    funext x
    simp only [Pi.neg_apply]
    rcases le_total (f x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  filter_upwards [hp, hn'] with ω h₁ h₂
  have := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  rw [hsplit (canonGMC α (h ω))]
  refine (h₁.sub h₂).congr fun n => ?_
  have := happ.isLocallyFiniteMeasure_martGMC hd α n ω
  rw [hsplit (martGMC P α hn n ω)]

/-- **Proposition L1.10 (a.s. vague convergence) for every Gaussian martingale approximation and every subcritical
`α`**: a.s. `µ_{h,α,(n)} → Ψ_α(h)` vaguely. -/
theorem IsGaussMartApprox.ae_isVagueLimitSeq_martGMC (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) :
    ∀ᵐ ω ∂P, IsVagueLimitSeq (fun n => martGMC P α hn n ω) (canonGMC α (h ω)) := by
  have h1 : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun n => ∫ x, cutoffBall d k x ∂(martGMC P α hn n ω)) atTop
      (𝓝 (∫ x, cutoffBall d k x ∂(canonGMC α (h ω)))) :=
    ae_all_iff.2 fun k => happ.ae_tendsto_integral_martGMC hd hh hα hα2 (continuous_cutoffBall k)
      (hasCompactSupport_cutoffBall k)
  have h2 : ∀ᵐ ω ∂P, ∀ k j, Tendsto (fun n => ∫ x, vagueFam d k j x ∂(martGMC P α hn n ω)) atTop
      (𝓝 (∫ x, vagueFam d k j x ∂(canonGMC α (h ω)))) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => happ.ae_tendsto_integral_martGMC hd hh hα hα2
      (continuous_vagueFam k j) (hasCompactSupport_vagueFam k j)
  filter_upwards [h1, h2] with ω h1 h2
  have hlf := fun n => happ.isLocallyFiniteMeasure_martGMC hd α n ω
  have hμ := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  obtain ⟨ν, hν⟩ := exists_isVagueLimitSeq_of_family hlf (fun k => ⟨_, h1 k⟩) (fun k j => ⟨_, h2 k j⟩)
  have := hν.1
  have heq : ∀ g : Rd d → ℝ, Continuous g → HasCompactSupport g →
      ∫ x, g x ∂ν = ∫ x, g x ∂(canonGMC α (h ω)) :=
    fun g hg hgc => integral_eq_of_family
      (fun k => tendsto_nhds_unique (hν.2 _ (continuous_cutoffBall k) (hasCompactSupport_cutoffBall k)) (h1 k))
      (fun k j => tendsto_nhds_unique (hν.2 _ (continuous_vagueFam k j) (hasCompactSupport_vagueFam k j)) (h2 k j))
      hg hgc
  exact ⟨hμ, fun g hg hgc => (heq g hg hgc) ▸ hν.2 g hg hgc⟩

end Approx

end LBMHigherDim
