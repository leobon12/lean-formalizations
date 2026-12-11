import LBMHigherDim.ConeLBM.CovPalm.LogField
import LBMHigherDim.Spectral.Discharge
import LBMHigherDim.TimeChange.Path
import LBMHigherDim.Coupling.Time

/-!
# The good pairs of `𝕄` (blueprint L6, Proposition L6.11, "`𝕄(𝒢ᶜ) = 0`"; Lemma L6.4 (d); Lemma L6.13 (d) (i))

For the fields `g_{c,H} = H − α log|·| + c` of `𝕄 = brownSusp d α`:

* `ae_covGMC_logD`: a.s. `𝔐(H − α log|·|) = |·|^{−α²} µ_H` (`= specGMC d γ α H`), which is in `𝒦_pb` with a strictly
  increasing divergent clock from every start (Proposition L3.6, `ae_specGMC_lbm'`), for `𝔐 = covGMC α δ` and `δ` as in
  Lemma L6.5 (c) (Lemma L6.5 (b), `covGMC_logD_of_isVagueLimitSeq`);
* `isGoodClock_of_mem_tcGoodSet`: a two-sided path whose two branches lie in `Λ*` (`tcGoodSet`) has a good clock
  (GMCTilings' `glueClock`, `isGoodClock_of_tendsto`); `isGoodClock_smul`: the constants (Lemma L6.4 (d));
* **`ae_brownSusp_goodM`**: `𝕄`-a.e. pair is good.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Constants (Lemma L6.4 (d)) -/

theorem approxR_smul (c : ℝ≥0∞) (ν : Measure (Euc d)) (ε : ℝ) (w : PathR d) (s : ℝ) :
    approxR (c • ν) ε w s = c.toReal * approxR ν ε w s := by
  simp only [approxR, mollDens_smul]
  exact intervalIntegral.integral_const_mul _ _

theorem isLocallyFiniteMeasure_smul_of_ne_top {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {c : ℝ≥0∞}
    (hct : c ≠ ⊤) : IsLocallyFiniteMeasure (c • ν) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hUν⟩ := (IsLocallyFiniteMeasure.finiteAtNhds (μ := ν) x).exists_mem_basis (Filter.basis_sets _)
  exact ⟨U, hU, by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hct.lt_top hUν⟩

/-- `F_{cν, w} = c F_{ν, w}` for `0 < c < ∞`, and the clock stays good. -/
theorem isGoodClock_smul {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d} (hg : IsGoodClock ν w)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    IsGoodClock (c • ν) w ∧ clkR (c • ν) w = fun s => c.toReal * clkR ν w s := by
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have := isLocallyFiniteMeasure_smul_of_ne_top (ν := ν) hct
  refine isGoodClock_of_tendsto (fun s => ?_) (continuous_const.mul hg.continuous)
    (fun a b hab => mul_lt_mul_of_pos_left (hg.strictMono hab) hcr) fun U => ?_
  · simp_rw [approxR_smul]
    exact (hg.tendsto_at s).const_mul _
  · obtain ⟨s, hs⟩ := hg.surjective (U / c.toReal)
    exact ⟨s, by rw [hs]; field_simp⟩

/-! ### The two branches -/

/-- A two-sided path whose two branches are in `Λ*` has a good clock. -/
theorem isGoodClock_of_mem_tcGoodSet {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d}
    (hp : posR w ∈ tcGoodSet ν) (hn : negR w ∈ tcGoodSet ν) : IsGoodClock ν w := by
  have hfp := isFullClock_clock_of_mem hp
  have hfn := isFullClock_clock_of_mem hn
  refine (isGoodClock_of_tendsto (G := glueClock (clock ν (posR w)) (clock ν (negR w))) (fun s => ?_)
    (continuous_glueClock hfp hfn) (strictMono_glueClock hfp hfn) (surjective_glueClock hfp hfn)).1
  have := tendsto_approxR_of_branches (ν := ν) (w := w) (c := 1) (A := clock ν (posR w)) (B := clock ν (negR w))
    (fun t => by simpa only [one_mul] using hp.1.tendsto t) (fun t => by simpa only [one_mul] using hn.1.tendsto t) s
  simpa only [one_mul, dya] using this

/-! ### Almost surely -/

section AE

variable {γ : ℝ} {δ : ℕ → ℝ}

/-- **Lemma L6.5 (b) for `H − α log|·|`, almost surely**, with Proposition L3.6: `𝔐(H − α log|·|) = |·|^{−α²} µ_H`, in
`𝒦_pb`, with a strictly increasing divergent clock from every start. -/
theorem ae_covGMC_logD (hγ : Subcritical d γ) (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (alpha d γ) δ H) (canonGMC (alpha d γ) H)) :
    ∀ᵐ H ∂normLGFLaw d, covGMC (alpha d γ) δ (H + logD (alpha d γ) 0) = gmcLog (alpha d γ) (alpha d γ) 0 H ∧
      IsKatoPB (gmcLog (alpha d γ) (alpha d γ) 0 H) ∧
      ∀ x : Euc d, ∀ᵐ b ∂(bm x), b ∈ tcGoodSet (gmcLog (alpha d γ) (alpha d γ) 0 H) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw' (d := d) hd
  have hα0 : 0 ≤ alpha d γ := hγ.alpha_pos.le
  have hαlt : alpha d γ < Real.sqrt (2 * d) := (Real.lt_sqrt hα0).2 hγ.alpha_sq_lt_two_mul
  have hna := canonNoAtomsInput_of_lt_sqrt.{0} hd hα0 hαlt (normLGFLaw_spec d hd).2.1
  have hspec := ae_specGMC_lbm' hγ (β := alpha d γ) (hγ.alpha_lt_two.trans hγ.coupling_gt_two)
  filter_upwards [hconv, hna, hspec] with H hH hat hs
  have hK : IsKatoPB (gmcLog (alpha d γ) (alpha d γ) 0 H) := hs.1
  have := hK.1
  exact ⟨covGMC_logD_of_isVagueLimitSeq (by omega) hδ hδ0 hH hat, hK, fun x => ae_mem_tcGoodSet hd hK hs.2.2.1 x⟩

theorem measurable_brownSuspMap (α : ℝ) :
    Measurable fun y : (ℝ × DistRd d) × PathR d => ((addConst (y.1.2 + logD α 0) y.1.1, y.2) : DistRd d × PathR d) := by
  refine Measurable.prodMk (Measurable.addConst ?_ (measurable_fst.comp measurable_fst)) measurable_snd
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun y : (ℝ × DistRd d) × PathR d => y.1.2 φ + logD α 0 φ
  exact ((measurable_distOn_apply φ).comp (measurable_snd.comp measurable_fst)).add_const _

/-- For a.e. `H`, every constant `c` and a.e. two-sided path `w`, the pair `(H − α log|·| + c, w)` is good. -/
theorem ae_ae_goodM (hγ : Subcritical d γ) (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (alpha d γ) δ H) (canonGMC (alpha d γ) H)) :
    ∀ᵐ H ∂normLGFLaw d, ∀ᵐ w ∂bmR d, ∀ c : ℝ,
      (addConst (H + logD (alpha d γ) 0) c, w) ∈ goodM (covGMC (alpha d γ) δ) := by
  filter_upwards [ae_covGMC_logD hγ hδ hδ0 hconv] with H ⟨he, hK, htc⟩
  have := hK.1
  have h0 : ∀ᵐ b ∂euclideanWienerLaw d, b ∈ tcGoodSet (gmcLog (alpha d γ) (alpha d γ) 0 H) := by
    rw [← bm_zero_eq]
    exact htc 0
  filter_upwards [ae_branches h0, ae_bmR_zero] with w hw hw0 c
  refine ⟨hw0, ?_⟩
  show GoodQ (covGMC (alpha d γ) δ (addConst (H + logD (alpha d γ) 0) c)) w
  rw [covGMC_addConst hδ, he]
  have := isLocallyFiniteMeasure_smul_of_ne_top (ν := gmcLog (alpha d γ) (alpha d γ) 0 H)
    (ENNReal.ofReal_ne_top (r := Real.exp (alpha d γ * c)))
  exact (isGoodClock_smul (isGoodClock_of_mem_tcGoodSet hw.1 hw.2) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).1.goodQ

/-- **`𝕄(𝒢ᶜ) = 0`** (blueprint L6, Proposition L6.11): `𝕄`-a.e. pair is good for `𝔐 = covGMC α δ`. -/
theorem ae_brownSusp_goodM (hγ : Subcritical d γ) (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq (alpha d γ) δ H) (canonGMC (alpha d γ) H)) :
    ∀ᵐ x ∂brownSusp d (alpha d γ), x ∈ goodM (covGMC (alpha d γ) δ) := by
  have hd := hγ.two_le
  have := (normLGFLaw_spec d hd).1
  have hS := (isCovGMC_covGMC (d := d) (α := alpha d γ) hδ).measurableSet_goodM
  have hmap := measurable_brownSuspMap (d := d) (alpha d γ)
  rw [brownSusp]
  refine (ae_map_iff (p := fun x => x ∈ goodM (covGMC (alpha d γ) δ)) hmap.aemeasurable hS).2 ?_
  refine (Measure.ae_prod_mem_iff_ae_ae_mem (hmap hS)).2 ?_
  have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := normLGFLaw d)).ae
    (ae_ae_goodM hγ hδ hδ0 hconv)
  filter_upwards [h] with q hq
  filter_upwards [hq] with w hw
  exact hw q.1

end AE

end LBMHigherDim
