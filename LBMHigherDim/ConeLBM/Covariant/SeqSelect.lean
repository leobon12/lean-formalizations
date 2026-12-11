import LBMHigherDim.GMC.VagueSeq
import LBMHigherDim.GMC.L1Phase.MollIdent
import LBMHigherDim.GMC.Kernel
import LBMHigherDim.GMC.Canon
import LBMHigherDim.GMC.Martingale
import GMCTilings.Cone.Spherical

/-!
# A deterministic sequence of mollifier scales along which the mollified GMC converges a.s. (blueprint L6, Lemma L6.5 (c))

* `exists_seq_ae_tendsto_zero` (abstract): if `∫⁻ X_i(δ) dP → 0` as `δ → 0⁺` for every member `i` of a countable family, there is
  a deterministic `δ_k → 0⁺` with `X_i(δ_k) → 0` a.s. for every `i` (choose `δ_k` with `∫⁻ X_i(δ_k) ≤ 2^{-k}` for `i ≤ k`; the
  tails are summable).
* `isVagueLimitSeq_of_family`: convergence of `∫ f dμ_k` to `∫ f dν` for GMCTilings' countable family (`cutoffBall`, `vagueFam`)
  gives `μ_k → ν` vaguely.
* **`exists_seq_ae_isVagueLimitSeq_canonGMC`** (Lemma L6.5 (c)): for `0 < α`, `α² < 2d`, there is a deterministic `δ_k → 0⁺` such
  that for `normLGFLaw`-a.e. `H`, GMCTilings' mollified GMC `gmcApprox α H δ_k` converges vaguely to `canonGMC α H`
  (GMC1's `L¹` identification `tendsto_lintegral_abs_gmcInt_sub_wickGMC`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Selection of a deterministic sequence.** -/
theorem exists_seq_ae_tendsto_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Countable ι] [Nonempty ι]
    {X : ι → ℝ → Ω → ℝ≥0∞} (hXm : ∀ i δ, 0 < δ → AEMeasurable (X i δ) P)
    (hX : ∀ i, Tendsto (fun δ => ∫⁻ ω, X i δ ω ∂P) (𝓝[>] 0) (𝓝 0)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => X i (δ k) ω) atTop (𝓝 0) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hsel : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / ((k : ℝ) + 1) ∧
      ∀ i ∈ Finset.range (k + 1), ∫⁻ ω, X (e i) δ ω ∂P ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (k + 1), ∫⁻ ω, X (e i) δ ω ∂P ≤ (1 / 2 : ℝ≥0∞) ^ k :=
      (Finset.eventually_all _).2 fun i _ =>
        (hX (e i)).eventually (Iic_mem_nhds (ENNReal.pow_pos (by norm_num) k))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1 / ((k : ℝ) + 1)) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨δ, hδ1, hδ2⟩ := (h2.and h1).exists
    exact ⟨δ, hδ1.1, hδ1.2, hδ2⟩
  choose δ hδ0 hδ1 hδ2 using hsel
  refine ⟨δ, hδ0, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k => (hδ0 k).le) fun k => (hδ1 k).le
  rw [ae_all_iff]
  intro x
  obtain ⟨i, rfl⟩ := he x
  have hm : ∀ k, AEMeasurable (X (e i) (δ (k + i))) P := fun k => hXm _ _ (hδ0 _)
  have hsum : ∫⁻ ω, ∑' k, X (e i) (δ (k + i)) ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) ?_ ?_
    · rw [ENNReal.tsum_geometric]
      norm_num
    · exact ENNReal.tsum_le_tsum fun k => (hδ2 (k + i) i (Finset.mem_range.2 (by omega))).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum] with ω hω
  exact (tendsto_add_atTop_iff_nat i).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)

/-- Two locally finite measures with the same integrals on GMCTilings' countable family are equal. -/
theorem eq_of_integral_vagueFam {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hfam : ∀ n j, ∫ x, vagueFam d n j x ∂μ = ∫ x, vagueFam d n j x ∂ν) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  obtain ⟨n, hn⟩ := exists_vagueFam_approx f.continuous f.hasCompactSupport
  refine eq_of_forall_dist_le fun ε hε => ?_
  set A := ∫ x, cutoffBall d (n + 1) x ∂μ with hA
  set B := ∫ x, cutoffBall d (n + 1) x ∂ν with hB
  have hA0 : 0 ≤ A := integral_nonneg fun x => cutoffBall_nonneg _ x
  have hB0 : 0 ≤ B := integral_nonneg fun x => cutoffBall_nonneg _ x
  have hC : 0 < A + B + 1 := by linarith
  obtain ⟨j, hj⟩ := hn (ε / (A + B + 1)) (by positivity)
  have h1 := abs_integral_sub_le_of_le (μ := μ) f.continuous f.hasCompactSupport (continuous_vagueFam n j)
    (hasCompactSupport_vagueFam n j) (continuous_cutoffBall (n + 1)) (hasCompactSupport_cutoffBall (n + 1)) hj
  have h2 := abs_integral_sub_le_of_le (μ := ν) f.continuous f.hasCompactSupport (continuous_vagueFam n j)
    (hasCompactSupport_vagueFam n j) (continuous_cutoffBall (n + 1)) (hasCompactSupport_cutoffBall (n + 1)) hj
  rw [Real.dist_eq]
  have e : ∫ x, f x ∂μ - ∫ x, f x ∂ν = (∫ x, f x ∂μ - ∫ x, vagueFam d n j x ∂μ) -
      (∫ x, f x ∂ν - ∫ x, vagueFam d n j x ∂ν) := by rw [hfam n j]; ring
  rw [e]
  calc _ ≤ |∫ x, f x ∂μ - ∫ x, vagueFam d n j x ∂μ| + |∫ x, f x ∂ν - ∫ x, vagueFam d n j x ∂ν| := abs_sub _ _
    _ ≤ ε / (A + B + 1) * A + ε / (A + B + 1) * B := add_le_add h1 h2
    _ = ε * ((A + B) / (A + B + 1)) := by field_simp
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hC).2 (by linarith)) hε.le
    _ = ε := mul_one ε

/-- Convergence on the countable family to the integrals of `ν` gives `μ_k → ν` vaguely. -/
theorem isVagueLimitSeq_of_family {μs : ℕ → Measure (Rd d)} {ν : Measure (Rd d)}
    (hlf : ∀ k, IsLocallyFiniteMeasure (μs k)) [IsLocallyFiniteMeasure ν]
    (hcut : ∀ n, Tendsto (fun k => ∫ x, cutoffBall d n x ∂μs k) atTop (𝓝 (∫ x, cutoffBall d n x ∂ν)))
    (hfam : ∀ n j, Tendsto (fun k => ∫ x, vagueFam d n j x ∂μs k) atTop (𝓝 (∫ x, vagueFam d n j x ∂ν))) :
    IsVagueLimitSeq μs ν := by
  obtain ⟨μ, hμ⟩ := exists_isVagueLimitSeq_of_family hlf (fun n => ⟨_, hcut n⟩) fun n j => ⟨_, hfam n j⟩
  have := hμ.1
  have e : μ = ν := eq_of_integral_vagueFam fun n j =>
    tendsto_nhds_unique (hμ.2 _ (continuous_vagueFam n j) (hasCompactSupport_vagueFam n j)) (hfam n j)
  rwa [e] at hμ

theorem max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- The nonnegative countable family: `cutoffBall n`, `(vagueFam n j)⁺`, `(vagueFam n j)⁻`. -/
noncomputable def posFam (d : ℕ) : ℕ ⊕ (ℕ × ℕ × Bool) → Rd d → ℝ
  | .inl n => cutoffBall d n
  | .inr (n, j, true) => fun x => max (vagueFam d n j x) 0
  | .inr (n, j, false) => fun x => max (-vagueFam d n j x) 0

theorem continuous_posFam (i : ℕ ⊕ (ℕ × ℕ × Bool)) : Continuous (posFam d i) := by
  rcases i with n | ⟨n, j, b⟩
  · exact continuous_cutoffBall n
  · cases b
    · exact (continuous_vagueFam n j).neg.max continuous_const
    · exact (continuous_vagueFam n j).max continuous_const

theorem hasCompactSupport_posFam (i : ℕ ⊕ (ℕ × ℕ × Bool)) : HasCompactSupport (posFam d i) := by
  rcases i with n | ⟨n, j, b⟩
  · exact hasCompactSupport_cutoffBall n
  · cases b
    · exact (hasCompactSupport_vagueFam n j).neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
    · exact (hasCompactSupport_vagueFam n j).comp_left (g := fun t : ℝ => max t 0) (by simp)

theorem posFam_nonneg (i : ℕ ⊕ (ℕ × ℕ × Bool)) (x : Rd d) : 0 ≤ posFam d i x := by
  rcases i with n | ⟨n, j, b⟩
  · exact cutoffBall_nonneg n x
  · cases b
    · exact le_max_right _ _
    · exact le_max_right _ _

theorem isLocallyFiniteMeasure_gmcApprox (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) :
    IsLocallyFiniteMeasure (gmcApprox β h δ) := by
  rw [gmcApprox_eq]
  exact IsLocallyFiniteMeasure.withDensity_ofReal (continuous_gmcDens β h hδ)

/-- `∫ f dΨ_α(g) = ∫ f w_α d𝔐_α(g)` when `g_1(0) = 0`. -/
theorem integral_canonGMC_of_sphereAvg (hd : 2 ≤ d) (α : ℝ) {g : DistRd d} (h0 : sphereAvg g 1 0 = 0) (f : Rd d → ℝ) :
    ∫ x, f x ∂(canonGMC α g) = ∫ x, f x * gmcWeight d α x ∂(wickGMC α g) := by
  unfold canonGMC
  rw [h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul, neg_zero, addConst_zero,
    integral_withDensity_eq_integral_toReal_smul (continuous_gmcWeight hd α).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul]
  ring

theorem measurable_integral_canonGMC_of_nonneg (α : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    Measurable fun g : DistRd d => ∫ x, f x ∂(canonGMC α g) := by
  have e : (fun g : DistRd d => ∫ x, f x ∂(canonGMC α g)) =
      fun g => (∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC α g)).toReal := by
    funext g
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
  rw [e]
  exact ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp (measurable_canonGMC' α)).ennreal_toReal

/-- **Lemma L6.5 (c)**: a deterministic `δ_k → 0⁺` along which the mollified GMC of the normalized LGF converges vaguely to
`Ψ_α(H)` almost surely (`0 < α`, `α² < 2d`). -/
theorem exists_seq_ae_isVagueLimitSeq_canonGMC (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (fun k => gmcApprox α H (δ k)) (canonGMC α H) := by
  have hcov := isCovField_normLGFLaw (d := d) hd
  have := isProbabilityMeasure_normLGFLaw' (d := d) hd
  set X : ℕ ⊕ (ℕ × ℕ × Bool) → ℝ → DistRd d → ℝ≥0∞ := fun i δ H =>
    ENNReal.ofReal |gmcInt α H δ (posFam d i) - ∫ x, posFam d i x ∂(canonGMC α H)| with hXdef
  have hXm : ∀ i δ, 0 < δ → AEMeasurable (X i δ) (normLGFLaw d) := fun i δ hδ =>
    (((measurable_gmcInt α hδ _ (continuous_posFam i).measurable).sub
      (measurable_integral_canonGMC_of_nonneg α (continuous_posFam i) (posFam_nonneg i))).abs.ennreal_ofReal).aemeasurable
  have hX : ∀ i, Tendsto (fun δ => ∫⁻ H, X i δ H ∂normLGFLaw d) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have h := hcov.tendsto_lintegral_abs_gmcInt_sub_wickGMC hd hα hα2 (continuous_posFam i) (hasCompactSupport_posFam i)
      (posFam_nonneg i)
    refine h.congr fun δ => lintegral_congr_ae ?_
    filter_upwards [GMCTilings.Cone.ae_sphereAvg_one_normLGFLaw hd] with H hH
    simp only [hXdef, id, integral_canonGMC_of_sphereAvg hd α hH]
  obtain ⟨δ, hδ0, hδ, hae⟩ := exists_seq_ae_tendsto_zero hXm hX
  refine ⟨δ, hδ0, hδ, ?_⟩
  filter_upwards [hae] with H hH
  have := isLocallyFiniteMeasure_canonGMC hd α H
  have hlf : ∀ k, IsLocallyFiniteMeasure (gmcApprox α H (δ k)) := fun k =>
    isLocallyFiniteMeasure_gmcApprox α H (hδ0 k)
  -- convergence on the nonnegative family
  have hconv : ∀ i, Tendsto (fun k => ∫ x, posFam d i x ∂(gmcApprox α H (δ k))) atTop
      (𝓝 (∫ x, posFam d i x ∂(canonGMC α H))) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hH i)
    refine h1.congr fun k => ?_
    simp only [Function.comp_apply, hXdef, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
    rw [integral_gmcApprox α H (hδ0 k)]
  have hsplit : ∀ (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (n j : ℕ),
      ∫ x, vagueFam d n j x ∂μ = ∫ x, posFam d (.inr (n, j, true)) x ∂μ - ∫ x, posFam d (.inr (n, j, false)) x ∂μ := by
    intro μ _ n j
    rw [← integral_sub (integrable_of_cc (continuous_posFam _) (hasCompactSupport_posFam _))
      (integrable_of_cc (continuous_posFam _) (hasCompactSupport_posFam _))]
    exact integral_congr_ae (ae_of_all _ fun x => (max_sub_max_neg _).symm)
  refine isVagueLimitSeq_of_family hlf (fun n => hconv (.inl n)) fun n j => ?_
  rw [hsplit]
  exact ((hconv (.inr (n, j, true))).sub (hconv (.inr (n, j, false)))).congr fun k => (hsplit _ n j).symm

end LBMHigherDim
