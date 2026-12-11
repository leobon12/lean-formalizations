import LBMHigherDim.ConeLBM.Coupling.Field
import LBMHigherDim.GMC.L1Phase.Inputs
import LBMHigherDim.GMC.L1Phase.IsGMCOf

/-!
# The GMC of the coupled cone (blueprint L6, Lemma L6.6 (c); Lemma L6.6 last paragraph)

* `cplGMC α β ω = e^{αφ} 1_{·≠0} µ_{h,α}` (`φ = −β log|·| + f`, `cplPhi`), the measure `µ⋆` of Lemma L6.6 (c).
* **`isGMCOf_cplGMC`**: it is the `α`-GMC (Definition L0.5) of the coupled cone `h⋆` on `ℝ^d ∖ {0}`: for a test function
  `ψ ∈ C_c(ℝ^d ∖ {0})`, near `supp ψ` the sphere averages of `h⋆` are those of `h + Φ_δ` (`sphereAvg_cplField`), and
  `e^{αΦ_δ} µ_{h,α}` is the GMC of `h + Φ_δ` (class `𝔉₁`, `isGMCOf_gmcAddFun`).
* **`ae_version_eq_cplGMC`**: every Borel version `m` of the GMC of the canonical cone satisfies `m(h⋆) = µ⋆` a.s.
  (`ae_eq_of_isGMCOf`: `µ⋆` is finite on the compacts of `ℝ^d ∖ {0}` and charges its nonempty open subsets, by the full
  support of `µ_{h,α}`, Proposition L1.19).
* **`ae_coneLaw_of_cplGMC`**: a measurable property of `µ⋆` that holds a.s. holds `coneLaw`-a.s. for `m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The density `1_{x ≠ 0} e^{α φ(x)}` of `µ⋆` with respect to `µ_{h,α}`. -/
def cplDens (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) (x : Rd d) : ℝ≥0∞ :=
  ({0}ᶜ : Set (Rd d)).indicator (fun x => ENNReal.ofReal (Real.exp (α * cplPhi β ω x))) x

/-- **`µ⋆ = e^{αf} 1_{·≠0} |·|^{−αβ} µ_{h,α}`** (Lemma L6.6 (c)). -/
def cplGMC (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) : Measure (Rd d) := (canonGMC α ω.1).withDensity (cplDens α β ω)

theorem measurable_cplDens_uncurry (α β : ℝ) :
    Measurable fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => cplDens α β p.1 p.2 := by
  unfold cplDens
  have h : Measurable fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => ENNReal.ofReal (Real.exp (α * cplPhi β p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_cplPhi β).const_mul α))
  have e : (fun p : (DistRd d × C(ℝ, ℝ)) × Rd d =>
      ({0}ᶜ : Set (Rd d)).indicator (fun x => ENNReal.ofReal (Real.exp (α * cplPhi β p.1 x))) p.2) =
      ({p : (DistRd d × C(ℝ, ℝ)) × Rd d | p.2 ≠ 0}).indicator
        fun p => ENNReal.ofReal (Real.exp (α * cplPhi β p.1 p.2)) := by
    funext p
    by_cases hp : p.2 = 0 <;> simp [hp]
  rw [e]
  exact h.indicator (measurable_snd (measurableSet_singleton 0).compl)

theorem measurable_cplDens (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) : Measurable (cplDens α β ω) :=
  Measurable.comp (g := fun p : (DistRd d × C(ℝ, ℝ)) × Rd d => cplDens α β p.1 p.2)
    (f := fun x : Rd d => (ω, x)) (measurable_cplDens_uncurry α β) measurable_prodMk_left

theorem cplDens_lt_top (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) (x : Rd d) : cplDens α β ω x < ⊤ := by
  rw [cplDens, Set.indicator_apply]; split_ifs <;> simp

theorem cplDens_of_ne {α β : ℝ} (ω : DistRd d × C(ℝ, ℝ)) {x : Rd d} (hx : x ≠ 0) :
    cplDens α β ω x = ENNReal.ofReal (Real.exp (α * cplPhi β ω x)) := by
  rw [cplDens, Set.indicator_of_mem (show x ∈ ({0}ᶜ : Set (Rd d)) from hx)]

theorem cplGMC_zero (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) : cplGMC α β ω {0} = 0 := by
  rw [cplGMC, withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_cplDens α β ω), cplDens, Set.indicator_of_notMem (by simp), smul_zero]

/-- A compact subset of `ℝ^d ∖ {0}` stays at norms `≥ 3δ` for some `δ > 0`. -/
theorem exists_pos_three_mul_le_norm {K : Set (Rd d)} (hK : IsCompact K) (hK0 : K ⊆ {0}ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, 3 * δ ≤ ‖x‖ := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    have hpos : 0 < ‖x₀‖ := norm_pos_iff.2 (hK0 hx₀)
    refine ⟨‖x₀‖ / 3, by positivity, fun x hx => ?_⟩
    have : ‖x₀‖ ≤ ‖x‖ := hmin hx
    linarith

/-- **Lemma L6.6 (c)**: `µ⋆` is the `α`-GMC of the coupled cone `h⋆` on `ℝ^d ∖ {0}` (Definition L0.5). -/
theorem isGMCOf_cplGMC (hd : 2 ≤ d) {α β κ : ℝ} (hκ : 0 < κ) (hin : CanonIsGMCOfInput.{0} d α) :
    IsGMCOf (cplLaw d κ) α (cplField β) {0}ᶜ (cplGMC α β) := by
  intro ψ hψ hψc hψU
  have := isProbabilityMeasure_cplLaw hd hκ
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_three_mul_le_norm hψc.isCompact hψU
  have hT := isGMCOf_gmcAddFun hd hin (isNormalizedLGF_cplLaw hd hκ) (f := cplCut β hδ)
    (measurable_cplCut_uncurry β hδ) ψ hψ hψc (subset_univ _)
  refine TendstoInMeasure.congr' ?_ (Eventually.of_forall fun ω => ?_) hT
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    filter_upwards [ae_cplGood hd hκ] with ω hω
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · have hsph : ∀ u : Rd d, ‖u‖ = 1 → 2 * δ ≤ ‖x + ε • u‖ := by
        intro u hu
        have h1 : ‖x‖ ≤ ‖x + ε • u‖ + ‖ε • u‖ := by
          calc ‖x‖ = ‖(x + ε • u) - ε • u‖ := by rw [add_sub_cancel_right]
            _ ≤ _ := norm_sub_le _ _
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hε.1.le] at h1
        have := hδK x hx
        linarith [hε.2]
      simp only
      rw [sphereAvg_cplField (by omega) β hω hδ hsph]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · show ∫ x, ψ x ∂(gmcAddFun α ω.1 (cplCut β hδ ω)) = ∫ x, ψ x ∂(cplGMC α β ω)
    have hm1 : Measurable fun x : Rd d => ENNReal.ofReal (Real.exp (α * cplCut β hδ ω x)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((cplCut β hδ ω).continuous.measurable.const_mul α))
    rw [gmcAddFun, cplGMC, integral_withDensity_eq_integral_toReal_smul hm1
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (measurable_cplDens α β ω)
      (Eventually.of_forall fun x => cplDens_lt_top α β ω x)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · have hx3 := hδK x hx
      have hx0 : x ≠ 0 := hψU hx
      simp only
      rw [cplDens_of_ne ω hx0, cplCut_of_le β hδ ω (by linarith)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, smul_zero]

/-! ### Every version of the cone's GMC is `µ⋆` on the coupled space -/

/-- `µ⋆` is finite on the compact subsets of `ℝ^d ∖ {0}` (every `ω`). -/
theorem cplGMC_lt_top (hd : 2 ≤ d) (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) {K : Set (Rd d)} (hK : IsCompact K)
    (hK0 : K ⊆ {0}ᶜ) : cplGMC α β ω K < ⊤ := by
  have := isLocallyFiniteMeasure_canonGMC hd α ω.1
  have hc : ContinuousOn (fun x => Real.exp (α * cplPhi β ω x)) K :=
    Real.continuous_exp.comp_continuousOn (((continuousOn_cplPhi β ω).mono hK0).const_smul α)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  rw [cplGMC, withDensity_apply _ hK.measurableSet]
  calc ∫⁻ x in K, cplDens α β ω x ∂(canonGMC α ω.1) ≤ ∫⁻ _x in K, ENNReal.ofReal C ∂(canonGMC α ω.1) := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [cplDens_of_ne ω (hK0 hx)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hC x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
        exact this
    _ = ENNReal.ofReal C * canonGMC α ω.1 K := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- `µ⋆` charges every nonempty open subset of `ℝ^d ∖ {0}` when `µ_{h,α}` charges every nonempty open set. -/
theorem cplGMC_pos {α β : ℝ} {ω : DistRd d × C(ℝ, ℝ)}
    (hω : ∀ U : Set (Rd d), IsOpen U → U.Nonempty → 0 < canonGMC α ω.1 U) {O : Set (Rd d)} (hO : IsOpen O)
    (hne : O.Nonempty) (hO0 : O ⊆ {0}ᶜ) : 0 < cplGMC α β ω O := by
  rw [pos_iff_ne_zero, cplGMC, Ne, withDensity_apply_eq_zero' (measurable_cplDens α β ω).aemeasurable]
  have e : {x | cplDens α β ω x ≠ 0} ∩ O = O := by
    refine inter_eq_right.2 fun x hx => ?_
    rw [mem_ofPred_eq, cplDens_of_ne ω (hO0 hx)]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [e]
  exact (hω O hO hne).ne'

/-- **Lemma L6.6, last paragraph (bridge (B1) on the coupled space)**: for every Borel version `m` of the `α`-GMC of the
canonical `β`-cone on `ℝ^d ∖ {0}`, a.s. `m(h⋆) = µ⋆`. -/
theorem ae_version_eq_cplGMC (hd : 2 ≤ d) {α β κ : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) (hκ : 0 < κ)
    {m : DistRd d → Measure (Rd d)} (hm : IsConeVersion d α β κ m) :
    ∀ᵐ ω ∂(cplLaw d κ), m (cplField β ω) = cplGMC α β ω := by
  have := isProbabilityMeasure_cplLaw hd hκ
  have hin : CanonIsGMCOfInput.{0} d α := canonIsGMCOfInput_of_sq_lt_two_mul hd hα hα2
  have hM : IsGMCOf (cplLaw d κ) α (cplField β) {0}ᶜ fun ω => m (cplField β ω) :=
    isGMCOf_comp_of_map_eq (measurable_cplField β).aemeasurable (map_cplField hd hκ) hm.2.2
  have hsupp := canonFullSupportInput_of_sq_lt_two_mul.{0} hd hα2 (isNormalizedLGF_cplLaw hd hκ)
  refine ae_eq_of_isGMCOf hM (isGMCOf_cplGMC hd hκ hin) (Eventually.of_forall fun ω => hm.2.1 _)
    (Eventually.of_forall fun ω => cplGMC_zero α β ω)
    (Eventually.of_forall fun ω K hK hK0 => cplGMC_lt_top hd α β ω hK hK0) ?_
  filter_upwards [hsupp] with ω hω
  exact fun O hO hne hO0 => cplGMC_pos hω hO hne hO0

/-- **Transfer to the canonical cone**: a measurable property of `µ⋆` that holds a.s. on the coupled space holds
`coneLaw`-a.s. for every Borel version `m`. -/
theorem ae_coneLaw_of_cplGMC (hd : 2 ≤ d) {α β κ : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) (hκ : 0 < κ)
    {m : DistRd d → Measure (Rd d)} (hm : IsConeVersion d α β κ m) {E : Set (Measure (Rd d))} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂(cplLaw d κ), cplGMC α β ω ∈ E) : ∀ᵐ g ∂(coneLaw d β κ), m g ∈ E := by
  rw [← map_cplField hd hκ, ae_map_iff (measurable_cplField β).aemeasurable (hm.1 hE)]
  filter_upwards [h, ae_version_eq_cplGMC hd hα hα2 hκ hm] with ω h1 h2
  rw [h2]
  exact h1

end LBMHigherDim
