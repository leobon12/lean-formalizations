import LBMHigherDim.GMC.Ident.CondMoll

/-!
# Identification of the Gram–Schmidt limit with the mollifier limit, `L²` phase (blueprint L1, Prop L1.10's proof)

For `β² < d`, `d ≥ 2`, `f ≥ 0` in `C_c` and every field with the covariance of the normalized LGF:
`µ^δ(f) → ∫ f w_β d𝔐_β(h)` in `L²(P)` as `δ ↓ 0` through all reals (`IsCovField.tendsto_eLpNorm_gmcInt_sub_wickGMC`).

Proof (the blueprint's route): along a sequence `δ_k ↓ 0` the masses converge in `L²` to some `L` (`Cauchy.lean`);
`E[µ^{δ_k}(f) | ℱ_n] = W_{Π_n ρ_{δ_k}}(f n_{δ_k}) → M_{(n)}(f w_β)` (`CondMoll.lean`, `ProjMass.lean`) and the conditional
expectation is an `L¹` contraction, so `E[L | ℱ_n] = M_{(n)}(f w_β)`; `L` is a.e. `ℱ_∞`-measurable (`Sigma.lean`), so Lévy's
upward theorem gives `M_{(n)}(f w_β) → L` a.s.; and `M_{(n)}(f w_β) → ∫ f w_β d𝔐_β(h)` a.s. (GMC2's a.s. vague convergence).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The core identification along a sequence of scales. -/
theorem _root_.GMCTilings.IsCovField.tendsto_eLpNorm_gmcInt_sub_wickGMC_seq (hd : 2 ≤ d) (hh : IsCovField h P)
    {β : ℝ} (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {δ : ℕ → ℝ} (hδ : ∀ k, δ k ∈ Ioc (0 : ℝ) 1) (hδ0 : Tendsto δ atTop (𝓝[>] 0)) :
    Tendsto (fun k => eLpNorm (fun ω => gmcInt β (h ω) (δ k) f -
      ∫ x, f x * gmcWeight d β x ∂(wickGMC β (h ω))) 2 P) atTop (𝓝 0) := by
  set F : Rd d → ℝ := fun x => f x * gmcWeight d β x with hFdef
  have hFc : Continuous F := hf.mul (continuous_gmcWeight hd β)
  have hFcs : HasCompactSupport F := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d β x).le
  set X : ℕ → Ω → ℝ := fun k ω => gmcInt β (h ω) (δ k) f with hXdef
  have hXmem : ∀ k, MemLp (X k) 2 P := fun k => hh.memLp_gmcInt hd β (hδ k).1 (hδ k).2 hf hfc
  have hXint : ∀ k, Integrable (X k) P := fun k => (hXmem k).integrable one_le_two
  obtain ⟨L, hLmem, hL⟩ := hh.exists_tendsto_eLpNorm_gmcInt hd hβ hf hfc hδ hδ0
  have hLint : Integrable L P := hLmem.integrable one_le_two
  -- (1) `E[L | ℱ_n] = M_{(n)}(F)`
  have hcond : ∀ n, P[L | gsSigma d h n] =ᵐ[P] fun ω => (wickMass β n (h ω) F).toReal := by
    intro n
    have h1 : Tendsto (fun k => eLpNorm (P[X k | gsSigma d h n] - P[L | gsSigma d h n]) 1 P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ => bot_le) fun k => ?_
      have e := (condExp_sub (m := gsSigma d h n) (hXint k) hLint).symm
      rw [eLpNorm_congr_ae e]
      refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two (((hXmem k).sub hLmem).aestronglyMeasurable)
    have h2 : TendstoInMeasure P (fun k => P[X k | gsSigma d h n]) atTop P[L | gsSigma d h n] :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun k => integrable_condExp.1) integrable_condExp.1 h1
    obtain ⟨ns, hns, hae⟩ := h2.exists_seq_tendsto_ae
    have h3 : ∀ᵐ ω ∂P, ∀ k, P[X k | gsSigma d h n] ω = (projMass β n (δ k) f (h ω)).toReal :=
      ae_all_iff.2 fun k => hh.condExp_gmcInt hd β n (hδ k).1 (hδ k).2 hf hfc hf0
    filter_upwards [hae, h3] with ω hω1 hω2
    have h4 : Tendsto (fun k => (projMass β n (δ k) f (h ω)).toReal) atTop (𝓝 ((wickMass β n (h ω) F).toReal)) :=
      (ENNReal.tendsto_toReal (wickMass_lt_top hFc hFcs β n (h ω)).ne).comp
        ((tendsto_projMass hd β n hf hfc hf0 (h ω)).comp hδ0)
    exact tendsto_nhds_unique hω1 ((h4.comp hns.tendsto_atTop).congr fun i => (hω2 (ns i)).symm)
  -- (2) `L` is a.e. `ℱ_∞`-measurable
  have hLae : AEStronglyMeasurable[⨆ n, gsSigma d h n] L P := by
    have h2 : TendstoInMeasure P X atTop L :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (hXmem k).aestronglyMeasurable)
        hLmem.aestronglyMeasurable hL
    obtain ⟨ns, -, hae⟩ := h2.exists_seq_tendsto_ae
    exact aestronglyMeasurable_of_tendsto_ae_sub (fun i => hh.aestronglyMeasurable_iSup_gsSigma hd
      (measurable_gmcInt β (hδ (ns i)).1 f hf.measurable)) hae
  obtain ⟨L', hL'sm, hLL'⟩ := hLae
  have hL'int : Integrable L' P := hLint.congr hLL'
  -- (3) Lévy's upward theorem
  have hlevy := Integrable.tendsto_ae_condExp (ℱ := gsFiltration hh) hL'int hL'sm
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => (wickMass β n (h ω) F).toReal) atTop
      (𝓝 (∫ x, F x ∂(wickGMC β (h ω)))) := by
    filter_upwards [hh.ae_isVagueLimitSeq_gsWick hd β] with ω hω
    refine (hω.2 F hFc hFcs).congr fun n => ?_
    exact integral_gsWick_eq_toReal_wickMass β n (h ω) hFc.measurable hF0
  have hcond' : ∀ᵐ ω ∂P, ∀ n, P[L' | gsSigma d h n] ω = (wickMass β n (h ω) F).toReal :=
    ae_all_iff.2 fun n => (condExp_congr_ae hLL'.symm).trans (hcond n)
  have hYL : (fun ω => ∫ x, F x ∂(wickGMC β (h ω))) =ᵐ[P] L := by
    filter_upwards [hlevy, hY, hcond', hLL'] with ω h1 h2 h3 h4
    rw [h4]
    refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
    exact h3 n
  refine hL.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [hYL] with ω hω
  simp only [hω]

/-- **Identification, `L²` phase**: `µ^δ(f) → ∫ f w_β d𝔐_β(h)` in `L²(P)` as `δ ↓ 0` through all reals (`f ≥ 0`). -/
theorem _root_.GMCTilings.IsCovField.tendsto_eLpNorm_gmcInt_sub_wickGMC (hd : 2 ≤ d) (hh : IsCovField h P)
    {β : ℝ} (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun δ => eLpNorm (fun ω => gmcInt β (h ω) δ f -
      ∫ x, f x * gmcWeight d β x ∂(wickGMC β (h ω))) 2 P) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hev : ∀ᶠ k in atTop, u k ∈ Ioc (0 : ℝ) 1 := hu.eventually (Ioc_mem_nhdsGT one_pos)
  set v : ℕ → ℝ := fun k => if u k ∈ Ioc (0 : ℝ) 1 then u k else 1 with hv
  have hvI : ∀ k, v k ∈ Ioc (0 : ℝ) 1 := fun k => by
    simp only [hv]
    split_ifs with h1
    · exact h1
    · exact ⟨one_pos, le_rfl⟩
  have huv : v =ᶠ[atTop] u := hev.mono fun k hk => by simp only [hv, if_pos hk]
  have hv0 : Tendsto v atTop (𝓝[>] 0) := hu.congr' huv.symm
  have := hh.tendsto_eLpNorm_gmcInt_sub_wickGMC_seq hd hβ hf hfc hf0 hvI hv0
  refine this.congr' ?_
  filter_upwards [huv] with k hk
  simp only [Function.comp, hk]

end Field

end LBMHigherDim
