import LBMHigherDim.ConeLBM.CovPalm.Ident

/-!
# Lemma L6.5 (b) for `covGMC`: fields with a singularity at the origin (blueprint L6, Lemma L6.5 (b))

For a field `H + φ` with `φ` locally integrable and continuous off the origin (e.g. `φ = −α log|·|`, or the cone's `φ`):

* `tendsto_integral_gmcSeq_add_off`: if `μ^{δ_k}_H → μ` vaguely (`δ_k → 0⁺`), then `μ^{δ_k}_{H+φ} → e^{αφ} μ` vaguely off the
  origin (`μ^δ_{H+φ}(ψ) = μ^δ_H(ψ e^{αφ^{(δ)}})`, GMCTilings' `gmcInt_add_distOfFun`, and `φ^{(δ)} → φ` uniformly on the
  compact support of `ψ`, GMCTilings' `exists_abs_mollFun_sub_le`);
* `covGMC_add_of_isVagueLimitSeq`: hence, if `μ` has no atoms and `e^{αφ} μ` is locally finite,
  `covGMC α δ (H + φ) = e^{αφ} μ` (`covLim_of_tendsto_off`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ} {δ : ℕ → ℝ}

theorem mollFun_eq_mollField {φ : Rd d → ℝ} (hφ : LocallyIntegrable φ) (ε : ℝ) (x : Rd d) :
    mollFun φ ε x = mollField (distOfFun φ) ε x := by
  unfold mollField mollFun
  rw [distOfFun_apply hφ]

theorem continuous_mollFun {φ : Rd d → ℝ} (hφ : LocallyIntegrable φ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (mollFun φ ε) := by
  have e : mollFun φ ε = mollField (distOfFun φ) ε := funext (mollFun_eq_mollField hφ ε)
  rw [e]
  exact continuous_mollField_right _ hε

theorem integral_gmcSeq_add (hδ : ∀ k, 0 < δ k) (H : DistRd d) {φ : Rd d → ℝ} (hφ : LocallyIntegrable φ) (k : ℕ)
    (ψ : Rd d → ℝ) :
    ∫ x, ψ x ∂(gmcSeq α δ (H + distOfFun φ) k) =
      ∫ x, ψ x * Real.exp (α * mollFun φ (δ k) x) ∂(gmcSeq α δ H k) := by
  rw [gmcSeq, gmcSeq, integral_gmcApprox _ _ (hδ k), integral_gmcApprox _ _ (hδ k), gmcInt_add_distOfFun α H hφ]

/-- `ψ e^{αφ}` is continuous when `φ` is continuous on a neighbourhood of the support of `ψ`. -/
theorem continuous_mul_exp_of_tsupport {ψ φ : Rd d → ℝ} (hψ : Continuous ψ) {U : Set (Rd d)} (hU : IsOpen U)
    (hφc : ContinuousOn φ U) (hψU : tsupport ψ ⊆ U) : Continuous fun x => ψ x * Real.exp (α * φ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact hψ.continuousAt.mul (((hφc.continuousAt (hU.mem_nhds (hψU hx))).const_mul α).rexp)
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with y hy
    rw [hy, Pi.zero_apply, zero_mul]

/-- **Lemma L6.5 (b), the convergence off the origin.** -/
theorem tendsto_integral_gmcSeq_add_off (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    {H : DistRd d} {μ : Measure (Rd d)} (hH : IsVagueLimitSeq (gmcSeq α δ H) μ)
    {φ : Rd d → ℝ} (hφl : LocallyIntegrable φ) (hφc : ContinuousOn φ {0}ᶜ)
    {ψ : Rd d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : tsupport ψ ⊆ {0}ᶜ) :
    Tendsto (fun k => ∫ x, ψ x ∂(gmcSeq α δ (H + distOfFun φ) k)) atTop
      (𝓝 (∫ x, ψ x * Real.exp (α * φ x) ∂μ)) := by
  have := hH.1
  have hlf : ∀ k, IsLocallyFiniteMeasure (gmcSeq α δ H k) := fun k => isLocallyFiniteMeasure_gmcApprox α H (hδ k)
  have hU : IsOpen ({0}ᶜ : Set (Rd d)) := isOpen_compl_singleton
  have hK : IsCompact (tsupport ψ) := hψc
  have hg : Continuous fun x => ψ x * Real.exp (α * φ x) := continuous_mul_exp_of_tsupport hψ hU hφc hψ0
  have hgc : HasCompactSupport fun x => ψ x * Real.exp (α * φ x) := hψc.mul_right
  have hgk : ∀ k, Continuous fun x => ψ x * Real.exp (α * mollFun φ (δ k) x) := fun k =>
    hψ.mul ((continuous_mollFun hφl (hδ k)).const_mul α).rexp
  have hgkc : ∀ k, HasCompactSupport fun x => ψ x * Real.exp (α * mollFun φ (δ k) x) := fun _ => hψc.mul_right
  have hab : Continuous fun x => |ψ x| := hψ.abs
  have habc : HasCompactSupport fun x => |ψ x| := hψc.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφc.mono hψ0)
  have hb := hH.2 _ hg hgc
  have hB := hH.2 _ hab habc
  simp_rw [integral_gmcSeq_add hδ H hφl]
  -- the difference tends to `0`
  have hdiff : Tendsto (fun k => ∫ x, ψ x * Real.exp (α * mollFun φ (δ k) x) ∂(gmcSeq α δ H k) -
      ∫ x, ψ x * Real.exp (α * φ x) ∂(gmcSeq α δ H k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set B : ℝ := ∫ x, |ψ x| ∂μ + 1 with hBdef
    have hB0 : 0 < B := by
      have : 0 ≤ ∫ x, |ψ x| ∂μ := integral_nonneg fun x => abs_nonneg _
      linarith
    set C : ℝ := 2 * (|α| + 1) * Real.exp (|α| * M) with hC
    have hC0 : 0 < C := by positivity
    set ε : ℝ := min (1 / (|α| + 1)) (η / (2 * C * B)) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨δ₀, hδ₀, hunif⟩ := exists_abs_mollFun_sub_le hU hK hψ0 hφl hφc hε0
    have hev1 : ∀ᶠ k in atTop, δ k < δ₀ := hδ0 (Iio_mem_nhds hδ₀)
    have hev2 : ∀ᶠ k in atTop, ∫ x, |ψ x| ∂(gmcSeq α δ H k) < B := hB (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (hev1.and hev2).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hk1, hk2⟩ := hN k hk
    rw [Real.dist_eq, sub_zero]
    have hpt : ∀ x, |ψ x * Real.exp (α * mollFun φ (δ k) x) - ψ x * Real.exp (α * φ x)| ≤ (C * ε) * |ψ x| := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have h1 := hunif (δ k) (hδ k) hk1 x hx
        have h2 : |φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
        have hαε : |α * (mollFun φ (δ k) x - φ x)| ≤ 1 := by
          rw [abs_mul]
          calc |α| * |mollFun φ (δ k) x - φ x| ≤ (|α| + 1) * ε :=
                mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
            _ ≤ (|α| + 1) * (1 / (|α| + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = 1 := by field_simp
        have h3 := Real.abs_exp_sub_one_le hαε
        have e : ψ x * Real.exp (α * mollFun φ (δ k) x) - ψ x * Real.exp (α * φ x) =
            ψ x * Real.exp (α * φ x) * (Real.exp (α * (mollFun φ (δ k) x - φ x)) - 1) := by
          rw [mul_sub, mul_sub, mul_one, mul_assoc, ← Real.exp_add]
          ring_nf
        rw [e, abs_mul, abs_mul, Real.abs_exp]
        have h4 : Real.exp (α * φ x) ≤ Real.exp (|α| * M) := by
          refine Real.exp_le_exp.2 ?_
          calc α * φ x ≤ |α * φ x| := le_abs_self _
            _ = |α| * |φ x| := abs_mul _ _
            _ ≤ |α| * M := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have h5 : |α * (mollFun φ (δ k) x - φ x)| ≤ (|α| + 1) * ε := by
          rw [abs_mul]
          exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
        calc |ψ x| * Real.exp (α * φ x) * |Real.exp (α * (mollFun φ (δ k) x - φ x)) - 1|
            ≤ |ψ x| * Real.exp (|α| * M) * (2 * ((|α| + 1) * ε)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) (h3.trans ?_) (abs_nonneg _)
                (by positivity)
              linarith
          _ = C * ε * |ψ x| := by rw [hC]; ring
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    have hle := abs_integral_sub_le_of_le (μ := gmcSeq α δ H k) (hgk k) (hgkc k) hg hgc hab habc hpt
    have hI0 : 0 ≤ ∫ x, |ψ x| ∂(gmcSeq α δ H k) := integral_nonneg fun x => abs_nonneg _
    calc _ ≤ C * ε * ∫ x, |ψ x| ∂(gmcSeq α δ H k) := hle
      _ ≤ C * (η / (2 * C * B)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le) hk2.le hI0 (by positivity)
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have := hdiff.add hb
  simpa using this

theorem measurableSet_winGood_gmcSeq (hδ : ∀ k, 0 < δ k) (f : DistRd d) (j : ℕ) :
    MeasurableSet (winGood (gmcSeq α δ f) j) :=
  measurable_prodMk_left (measurableSet_winGood (μs := gmcSeq α δ) (fun f k => isLocallyFiniteMeasure_gmcSeq hδ f k)
    (fun j k ψ hψ _ => measurable_integral_locSeq_gmcSeq hδ j k hψ) j)

/-- **Lemma L6.5 (b) for `covGMC`**: if `μ^{δ_k}_H → μ` vaguely, `μ` has no atoms, `φ` is measurable, locally integrable and
continuous off the origin, and `e^{αφ} μ` is locally finite, then `covGMC α δ (H + φ) = e^{αφ} μ`. -/
theorem covGMC_add_of_isVagueLimitSeq (hd : 1 ≤ d) (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    {H : DistRd d} {μ : Measure (Rd d)} (hH : IsVagueLimitSeq (gmcSeq α δ H) μ) (hatom : ∀ x, μ {x} = 0)
    {φ : Rd d → ℝ} (hφm : Measurable φ) (hφl : LocallyIntegrable φ) (hφc : ContinuousOn φ {0}ᶜ)
    [IsLocallyFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (Real.exp (α * φ x)))] :
    covGMC α δ (H + distOfFun φ) = μ.withDensity fun x => ENNReal.ofReal (Real.exp (α * φ x)) := by
  refine covLim_of_tendsto_off hd (measurable_locLim_gmcSeq hδ _) (measurableSet_winGood_gmcSeq hδ _)
    (fun x => withDensity_absolutelyContinuous _ _ (hatom x)) fun ψ hψ hψc hψ0 => ?_
  have h := tendsto_integral_gmcSeq_add_off hδ hδ0 hH hφl hφc hψ hψc hψ0
  have hfm : Measurable fun x => ENNReal.ofReal (Real.exp (α * φ x)) :=
    (Real.measurable_exp.comp (hφm.const_mul α)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm (Real.exp _)]
  exact h

/-- `e^{α · (−α log|x|)} = |x|^{−α²}` off the origin. -/
theorem withDensity_exp_logIns_eq_gmcLog {H : DistRd d} (hatom : canonGMC α H {0} = 0) :
    ((canonGMC α H).withDensity fun x => ENNReal.ofReal (Real.exp (α * logIns α 0 x))) = gmcLog α α 0 H := by
  rw [gmcLog]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 hatom] with x hx
  have hx0 : x ≠ 0 := hx
  rw [indicator_of_mem (show x ∈ ({0}ᶜ : Set (Rd d)) from hx0), logIns, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.2 hx0)]
  congr 2
  ring

/-- **Lemma L6.5 (b) for the field `H − α log|·|`** (deterministic): `covGMC α δ (H − α log|·|) = |·|^{−α²} μ_H`. -/
theorem covGMC_logD_of_isVagueLimitSeq (hd : 1 ≤ d) (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    {H : DistRd d} (hH : IsVagueLimitSeq (gmcSeq α δ H) (canonGMC α H)) (hatom : ∀ x, canonGMC α H {x} = 0)
    [hlf : IsLocallyFiniteMeasure (gmcLog α α 0 H)] :
    covGMC α δ (H + Rerooting.logD α 0) = gmcLog α α 0 H := by
  have hW := withDensity_exp_logIns_eq_gmcLog (α := α) (H := H) (hatom 0)
  have : IsLocallyFiniteMeasure
      ((canonGMC α H).withDensity fun x => ENNReal.ofReal (Real.exp (α * logIns α 0 x))) := hW ▸ hlf
  rw [← hW]
  exact covGMC_add_of_isVagueLimitSeq hd hδ hδ0 hH hatom (measurable_logIns α 0) (locallyIntegrable_logIns hd α 0)
    (continuousOn_logIns α 0)

end LBMHigherDim
