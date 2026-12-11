import MinkowskiContent.Identify.Indep
import LBMHigherDim.GMC.Mart.Closure

/-!
# Lévy's upward theorem along `𝓖_n` (packet MC-7)

* `exists_coarseNoise_approx`: every white-noise vector `v` is the `L²` limit of vectors vanishing on the fine regions
  `(0, e^{-k}) × ℝ^d` (`v · 1{p.1 ∉ (0, e^{-k})}`; dominated convergence).
* `aestronglyMeasurable_wn_iSup_filt`: hence `W(v)` is a.e. measurable for `𝓕_∞ = ⨆_k 𝓕_k` (Chebyshev, a.s. convergent
  subsequence).
* `aestronglyMeasurable_integral_canonGMC_iSup`: every pairing of `h̄` is a.s. a white-noise variable (CD's `hbar_ae`),
  so `µ(f) = ∫ f dcanonGMC(h̄)` is a.e. measurable for `⨆_n 𝓖_n` (LBM's `aestronglyMeasurable_comp_of_eval`).
* **`ae_tendsto_condExp_gSigma`** (Lévy's upward theorem): `E[µ(f) | 𝓖_n] → µ(f)` a.s.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)
open ConformalDimension.Chaos (hbar)
open MinkowskiContent.Field
open LBMHigherDim (canonGMC)

namespace MinkowskiContent.Identify

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## White-noise variables are `𝓕_∞`-measurable -/

/-- The fine region `(0, e^{-k}) × ℝ^d`. -/
def fineRegion (d : ℕ) (k : ℕ) : Set (ℝ × Rd d) := {p | p.1 ∈ Ioo 0 (Real.exp (-(k : ℝ)))}

theorem measurableSet_fineRegion (k : ℕ) : MeasurableSet (fineRegion d k) :=
  measurable_fst measurableSet_Ioo

theorem eventually_notMem_fineRegion (p : ℝ × Rd d) : ∀ᶠ k : ℕ in atTop, p ∉ fineRegion d k := by
  by_cases hp : 0 < p.1
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
    refine eventually_atTop.2 ⟨k, fun j hj hmem => ?_⟩
    have h1 : Real.exp (-(j : ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      have := Real.add_one_le_exp (j : ℝ)
      have : (k : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    exact absurd (hmem.2.trans_le h1) (not_lt.2 hk.le)
  · exact Eventually.of_forall fun k hmem => hp hmem.1

/-- **Coarse approximation of white-noise vectors**: `v` is the `L²` limit of vectors vanishing a.e. on the fine
regions `(0, e^{-k}) × ℝ^d`. -/
theorem exists_coarseNoise_approx (v : WN d) :
    ∃ u : ℕ → WN d, (∀ k : ℕ, u k ∈ coarseNoiseSpace (Real.exp (-(k : ℝ)))) ∧
      Tendsto (fun k => ‖u k - v‖ ^ 2) atTop (𝓝 0) := by
  have hv := Lp.memLp v
  set u : ℕ → WN d := fun k => (hv.indicator (measurableSet_fineRegion k).compl).toLp _ with hu
  have hcoe : ∀ k, (u k : ℝ × Rd d → ℝ) =ᵐ[volume] (fineRegion d k)ᶜ.indicator v := fun k =>
    MemLp.coeFn_toLp _
  refine ⟨u, fun k => ?_, ?_⟩
  · change ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p.1 ∈ Ioo 0 (Real.exp (-(k : ℝ))) →
      (u k : ℝ × Rd d → ℝ) p = 0
    filter_upwards [hcoe k] with p hp hp1
    rw [hp, Set.indicator_of_notMem (by simpa [fineRegion] using hp1)]
  · have hnorm : ∀ k, ‖u k - v‖ ^ 2 = ∫ p, (fineRegion d k).indicator (fun p => (v p) ^ 2) p := by
      intro k
      rw [← real_inner_self_eq_norm_sq, HigherDimLQGMetric.wns_inner_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u k) v, hcoe k] with p h1 h2
      rw [h1, Pi.sub_apply, h2]
      by_cases hp : p ∈ fineRegion d k
      · simp [hp, sq]
      · simp [hp]
    simp_rw [hnorm]
    have hint : Integrable (fun p => (v p) ^ 2) := (memLp_two_iff_integrable_sq
      (Lp.aestronglyMeasurable v)).1 hv
    have hlim := tendsto_integral_of_dominated_convergence (fun p => (v p) ^ 2)
      (F := fun k => (fineRegion d k).indicator (fun p => (v p) ^ 2)) (f := fun _ => (0 : ℝ))
      (fun k => (hint.indicator (measurableSet_fineRegion k)).aestronglyMeasurable) hint
      (fun k => ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        by_cases hp : p ∈ fineRegion d k
        · rw [Set.indicator_of_mem hp, abs_sq]
        · simp only [Set.indicator_of_notMem hp, abs_zero]; exact sq_nonneg _)
      (ae_of_all _ fun p => tendsto_const_nhds.congr' <|
        (eventually_notMem_fineRegion p).mono fun k hk => (Set.indicator_of_notMem hk _).symm)
    simpa using hlim

/-- **White-noise variables are `𝓕_∞`-measurable** up to null sets. -/
theorem aestronglyMeasurable_wn_iSup_filt (hW : IsWhiteNoise P W) (v : WN d) :
    AEStronglyMeasurable[⨆ k : ℕ, filt P W k] (W v) P := by
  have := hW.isProbabilityMeasure
  obtain ⟨u, hu, hconv⟩ := exists_coarseNoise_approx v
  have hmeas : TendstoInMeasure P (fun k => W (u k)) atTop (W v) := by
    refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
    have hb : ∀ k, P {ω | ε ≤ dist (W (u k) ω) (W v ω)} ≤ ENNReal.ofReal (‖u k - v‖ ^ 2 / ε ^ 2) := by
      intro k
      have hc := meas_ge_le_variance_div_sq (hW.memLp (u k - v) 2 (by norm_num)) hε
      rw [hW.integral_eq_zero, hW.variance_eq] at hc
      refine le_trans (le_of_eq (measure_congr ?_)) hc
      filter_upwards [hW.sub_ae (u k) v] with ω hω
      rw [Real.dist_eq, hω, sub_zero]
    have ht : Tendsto (fun k => ENNReal.ofReal (‖u k - v‖ ^ 2 / ε ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using hconv.div_const (ε ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun k => bot_le) hb
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  refine LBMHigherDim.aestronglyMeasurable_of_tendsto_ae_sub (F := fun j => W (u (ns j))) (fun j => ?_) hns
  have hm : Measurable[filt P W (ns j)] (W (u (ns j))) :=
    measurable_filt_of_ae_eq (hW.measurable _) (hu (ns j)) EventuallyEq.rfl
  exact ⟨_, (hm.mono (le_iSup (fun k : ℕ => filt P W k) (ns j)) le_rfl).stronglyMeasurable,
    EventuallyEq.rfl⟩

/-! ## `µ(f)` is `𝓖_∞`-measurable; Lévy's upward theorem -/

theorem iSup_filt_le_iSup_gFilt [NeZero d] (hW : IsWhiteNoise P W) :
    (⨆ k : ℕ, filt P W k) ≤ ⨆ n : ℕ, (gFilt hW : ℕ → MeasurableSpace Ω) n :=
  iSup_mono fun k => filt_le_gSigma (k : ℝ)

/-- `µ(f) = ∫ f dcanonGMC(h̄)` is a.e. measurable for `⨆_n 𝓖_n`. -/
theorem aestronglyMeasurable_integral_canonGMC_iSup [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (γ : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    AEStronglyMeasurable[⨆ n : ℕ, (gFilt hW : ℕ → MeasurableSpace Ω) n]
      (fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω))) P := by
  have hG : Measurable fun g : DistRd d => ∫ x, f x ∂(canonGMC γ g) :=
    LBMHigherDim.measurable_integral_of_measurable (LBMHigherDim.measurable_canonGMC' γ)
      (fun g => LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ g) hf hfc
  refine LBMHigherDim.aestronglyMeasurable_comp_of_eval (fun φ => ?_) hG
  obtain ⟨g, hg, hfg⟩ := aestronglyMeasurable_wn_iSup_filt hW
    (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ) - (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim d)
  exact ⟨g, hg.mono (iSup_filt_le_iSup_gFilt hW),
    (ConformalDimension.Chaos.hbar_ae hd hW φ).trans hfg⟩

/-- **Lévy's upward theorem along `𝓖_n`**: `E[µ(f) | 𝓖_n] → µ(f)` almost surely. -/
theorem ae_tendsto_condExp_gSigma [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => P[fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) | gSigma P W n] ω) atTop
      (𝓝 (∫ x, f x ∂(canonGMC γ (hbar P W ω)))) := by
  have := hW.isProbabilityMeasure
  set μf : Ω → ℝ := fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) with hμf
  have hint : Integrable μf P := LBMHigherDim.integrable_integral_canonGMC hd
    (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW) hγ hγd hf hfc hf0
  have hle : (⨆ n : ℕ, (gFilt hW : ℕ → MeasurableSpace Ω) n) ≤ ‹MeasurableSpace Ω› :=
    iSup_le fun n => (gFilt hW).le n
  have hlim := tendsto_ae_condExp (μ := P) (ℱ := gFilt hW) μf
  have heq : P[μf | ⨆ n : ℕ, (gFilt hW : ℕ → MeasurableSpace Ω) n] =ᵐ[P] μf :=
    condExp_of_aestronglyMeasurable' hle (aestronglyMeasurable_integral_canonGMC_iSup hd hW γ hf hfc) hint
  filter_upwards [hlim, heq] with ω h1 h2
  rw [h2] at h1
  exact h1

end MinkowskiContent.Identify
