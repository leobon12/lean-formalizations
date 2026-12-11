import LBMHigherDim.GMC.L1Phase.MollConv
import LBMHigherDim.GMC.Ident.Core

/-!
# Identification of the mollifier limit in the `L¹` phase (packet LBM-GMC1; blueprint L1, Thm L1.7 (iv), Prop L1.10)

* `exists_tendsto_lintegral_abs_of_cauchy`: an `L¹`-Cauchy family `(X_δ)_{δ ↓ 0}` has an `L¹` limit (completeness of `L¹`);
* **`GMCTilings.IsCovField.tendsto_lintegral_abs_gmcInt_sub_wickGMC`**: for `0 < α`, `α² < 2d` and `f ≥ 0` in `C_c`,
  `µ^δ(f) → ∫ f w_α d𝔐_α(h)` in `L¹(P)` as `δ ↓ 0` through all reals. Same argument as GMC2B's `L²` identification
  (`Core.lean`), with `L¹` convergence: `E[µ^{δ_k}(f) | ℱ_n] = W_{Π_n ρ}(f n_δ) → M_{(n)}(f w)`, the conditional expectation
  is an `L¹` contraction, the limit is a.e. `ℱ_∞`-measurable, and Lévy's upward theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem lintegral_ofReal_abs_eq_eLpNorm {g : Ω → ℝ} : ∫⁻ ω, ENNReal.ofReal |g ω| ∂P = eLpNorm g 1 P := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_congr fun ω => (Real.enorm_eq_ofReal_abs (g ω)).symm

/-- An `L¹`-Cauchy family indexed by `δ ↓ 0` has an `L¹` limit. -/
theorem exists_tendsto_lintegral_abs_of_cauchy {X : ℝ → Ω → ℝ} (hX : ∀ δ, 0 < δ → Integrable (X δ) P)
    (hC : Tendsto (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal |X p.1 ω - X p.2 ω| ∂P) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0)) :
    ∃ L : Ω → ℝ, Integrable L P ∧ Tendsto (fun δ => ∫⁻ ω, ENNReal.ofReal |X δ ω - L ω| ∂P) (𝓝[>] 0) (𝓝 0) := by
  set δs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδs
  have hδpos : ∀ k, 0 < δs k := fun k => by simp only [hδs]; positivity
  have hδ0 : Tendsto δs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδpos⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ k, MemLp (X (δs k)) 1 P := fun k => memLp_one_iff_integrable.2 (hX _ (hδpos k))
  set F : ℕ → Lp ℝ 1 P := fun k => (hmem k).toLp _ with hF
  have hpair : Tendsto (fun n : ℕ × ℕ => (δs n.1, δs n.2)) atTop (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
    rw [← prod_atTop_atTop_eq]
    exact (hδ0.comp tendsto_fst).prodMk (hδ0.comp tendsto_snd)
  have hcs : CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hC.comp hpair)
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, hF, dist_eq_norm]
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    congr 1
    rw [← lintegral_ofReal_abs_eq_eLpNorm]
    rfl
  obtain ⟨Lim, hLim⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Lim, (memLp_one_iff_integrable.1 (Lp.memLp Lim)), ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hLim
  have hseq : Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal |X (δs k) ω - Lim ω| ∂P) atTop (𝓝 0) := by
    refine hLim.congr fun k => ?_
    rw [← lintegral_ofReal_abs_eq_eLpNorm]
    refine lintegral_congr_ae ?_
    filter_upwards [(hmem k).coeFn_toLp] with ω hω
    simp only [Pi.sub_apply, hF, hω]
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hpu : Tendsto (fun n => (u n, δs n)) atTop (𝓝[>] 0 ×ˢ 𝓝[>] 0) := hu.prodMk hδ0
  have h3 := (hC.comp hpu).add hseq
  rw [add_zero] at h3
  have hupos : ∀ᶠ n in atTop, 0 < u n := hu.eventually self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hupos] with n hun
  simp only [Function.comp_apply]
  rw [← lintegral_add_left' (f := fun ω => ENNReal.ofReal |X (u n) ω - X (δs n) ω|)
    (by exact ((hX _ hun).aemeasurable.sub (hX _ (hδpos n)).aemeasurable).abs.ennreal_ofReal)]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_sub_le (X (u n) ω) (X (δs n) ω) (Lim ω)
  linarith

end General

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Identification in the `L¹` phase**: `µ^δ(f) → ∫ f w_α d𝔐_α(h)` in `L¹(P)` (`0 < α`, `α² < 2d`, `f ≥ 0` in `C_c`). -/
theorem _root_.GMCTilings.IsCovField.tendsto_lintegral_abs_gmcInt_sub_wickGMC (hd : 2 ≤ d) (hh : IsCovField h P)
    {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun δ => ∫⁻ ω, ENNReal.ofReal |gmcInt α (h ω) δ f -
      ∫ x, f x * gmcWeight d α x ∂(wickGMC α (h ω))| ∂P) (𝓝[>] 0) (𝓝 0) := by
  set F : Rd d → ℝ := fun x => f x * gmcWeight d α x with hFdef
  have hFc : Continuous F := hf.mul (continuous_gmcWeight hd α)
  have hFcs : HasCompactSupport F := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
  have hXint : ∀ δ, 0 < δ → δ ≤ 1 → Integrable (fun ω => gmcInt α (h ω) δ f) P := fun δ hδ hδ1 =>
    (hh.memLp_gmcInt hd α hδ hδ1 hf hfc).integrable one_le_two
  -- an `L¹` limit
  obtain ⟨L, hLint, hL⟩ := exists_tendsto_lintegral_abs_of_cauchy (X := fun δ ω => gmcInt α (h ω) (min δ 1) f)
    (fun δ hδ => hXint _ (lt_min hδ one_pos) (min_le_right _ _)) (by
      refine (hh.tendsto_lintegral_abs_gmcInt_sub hd hα hα2 hf hfc hf0).congr' ?_
      filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT one_pos)] with p hp
      simp only [min_eq_left hp.1.2, min_eq_left hp.2.2])
  have hL' : Tendsto (fun δ => ∫⁻ ω, ENNReal.ofReal |gmcInt α (h ω) δ f - L ω| ∂P) (𝓝[>] 0) (𝓝 0) := by
    refine hL.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
    simp only [min_eq_left hδ.2]
  -- along a sequence
  set δs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hδs
  have hδI : ∀ k, δs k ∈ Ioc (0 : ℝ) 1 := fun k => by
    simp only [hδs, mem_Ioc]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hδ0 : Tendsto δs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hδI k).1⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, hδs, Nat.cast_add, Nat.cast_one]
    ring_nf
  set X : ℕ → Ω → ℝ := fun k ω => gmcInt α (h ω) (δs k) f with hXdef
  have hXi : ∀ k, Integrable (X k) P := fun k => hXint _ (hδI k).1 (hδI k).2
  have hXL : Tendsto (fun k => eLpNorm (X k - L) 1 P) atTop (𝓝 0) := by
    refine (hL'.comp hδ0).congr fun k => ?_
    simp only [Function.comp_apply, hXdef]
    rw [← lintegral_ofReal_abs_eq_eLpNorm]
    rfl
  -- (1) `E[L | ℱ_n] = M_{(n)}(F)`
  have hcond : ∀ n, P[L | gsSigma d h n] =ᵐ[P] fun ω => (wickMass α n (h ω) F).toReal := by
    intro n
    have h1 : Tendsto (fun k => eLpNorm (P[X k | gsSigma d h n] - P[L | gsSigma d h n]) 1 P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hXL (fun _ => bot_le) fun k => ?_
      have e := (condExp_sub (m := gsSigma d h n) (hXi k) hLint).symm
      rw [eLpNorm_congr_ae e]
      exact eLpNorm_condExp_le_eLpNorm _ le_rfl
    have h2 : TendstoInMeasure P (fun k => P[X k | gsSigma d h n]) atTop P[L | gsSigma d h n] :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun k => integrable_condExp.1) integrable_condExp.1 h1
    obtain ⟨ns, hns, hae⟩ := h2.exists_seq_tendsto_ae
    have h3 : ∀ᵐ ω ∂P, ∀ k, P[X k | gsSigma d h n] ω = (projMass α n (δs k) f (h ω)).toReal :=
      ae_all_iff.2 fun k => hh.condExp_gmcInt hd α n (hδI k).1 (hδI k).2 hf hfc hf0
    filter_upwards [hae, h3] with ω hω1 hω2
    have h4 : Tendsto (fun k => (projMass α n (δs k) f (h ω)).toReal) atTop (𝓝 ((wickMass α n (h ω) F).toReal)) :=
      (ENNReal.tendsto_toReal (wickMass_lt_top hFc hFcs α n (h ω)).ne).comp
        ((tendsto_projMass hd α n hf hfc hf0 (h ω)).comp hδ0)
    exact tendsto_nhds_unique hω1 ((h4.comp hns.tendsto_atTop).congr fun i => (hω2 (ns i)).symm)
  -- (2) `L` is a.e. `ℱ_∞`-measurable
  have hLae : AEStronglyMeasurable[⨆ n, gsSigma d h n] L P := by
    have h2 : TendstoInMeasure P X atTop L :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun k => (hXi k).aestronglyMeasurable)
        hLint.aestronglyMeasurable hXL
    obtain ⟨ns, -, hae⟩ := h2.exists_seq_tendsto_ae
    exact aestronglyMeasurable_of_tendsto_ae_sub (fun i => hh.aestronglyMeasurable_iSup_gsSigma hd
      (measurable_gmcInt α (hδI (ns i)).1 f hf.measurable)) hae
  obtain ⟨L', hL'sm, hLL'⟩ := hLae
  have hL'int : Integrable L' P := hLint.congr hLL'
  -- (3) Lévy's upward theorem
  have hlevy := Integrable.tendsto_ae_condExp (ℱ := gsFiltration hh) hL'int hL'sm
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => (wickMass α n (h ω) F).toReal) atTop
      (𝓝 (∫ x, F x ∂(wickGMC α (h ω)))) := by
    filter_upwards [hh.ae_isVagueLimitSeq_gsWick hd α] with ω hω
    refine (hω.2 F hFc hFcs).congr fun n => ?_
    exact integral_gsWick_eq_toReal_wickMass α n (h ω) hFc.measurable hF0
  have hcond' : ∀ᵐ ω ∂P, ∀ n, P[L' | gsSigma d h n] ω = (wickMass α n (h ω) F).toReal :=
    ae_all_iff.2 fun n => (condExp_congr_ae hLL'.symm).trans (hcond n)
  have hYL : (fun ω => ∫ x, F x ∂(wickGMC α (h ω))) =ᵐ[P] L := by
    filter_upwards [hlevy, hY, hcond', hLL'] with ω h1 h2 h3 h4
    rw [h4]
    refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
    exact h3 n
  refine hL'.congr fun δ => lintegral_congr_ae ?_
  filter_upwards [hYL] with ω hω
  simp only [hFdef] at hω
  rw [hω]

end Field

end LBMHigherDim
