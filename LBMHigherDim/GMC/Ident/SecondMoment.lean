import LBMHigherDim.GMC.Ident.Support

/-!
# Second moments of the canonical GMC, `L²` phase (blueprint L1, Theorem L1.7 (v); proof of "no atoms")

`E (∫ f dΨ_β(h))² ≤ C_R ∬ f(x) f(y) |x − y|^{−β²} dx dy` for `0 ≤ f ∈ C_c` supported in `B̄(0,R)`, `β² < d`
(`IsNormalizedLGF.lintegral_sq_canonGMC_le`): Fatou along GST's mollifier, whose second moments are
`∬ f f e^{aK(δ,δ)}` with `e^{aK(δ,δ)} ≤ cAK |x − y|^{−β²}` (GST `exp_aK_self_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `e^{aK(δ,δ,x,y)} = n_δ(x) n_δ(y) e^{β² B(ρ_{δ,x}, ρ_{δ,y})}`. -/
theorem exp_aK_eq_nnK_mul (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (x y : Rd d) :
    Real.exp (aK β δ δ x y) = nnK β δ x * nnK β δ y *
      Real.exp (β ^ 2 * Copy.covBil (mollTest δ x) (mollTest δ y)) := by
  rw [Copy.covBil_eq, covBil_mollTest hδ hδ]
  unfold nnK aK
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Second moment bound for the canonical GMC** (`L²` phase). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.lintegral_sq_canonGMC_le (hH : IsNormalizedLGF h P)
    (hd : 2 ≤ d) {β : ℝ} (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC β (h ω))) ^ 2 ∂P ≤
      ENNReal.ofReal (cAK d β R) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (f y) *
        ENNReal.ofReal (rz (β ^ 2) (x - y)) := by
  have hd1 : 1 ≤ d := by omega
  have hC := IsNormalizedLGF.isCovField hd hH
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC β (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd β (h ω)
  set δs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδsdef
  have hδpos : ∀ j, 0 < δs j := fun j => by simp only [hδsdef]; positivity
  have hδ1 : ∀ j, δs j ≤ 1 := fun j => by
    simp only [hδsdef]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hδs : Tendsto δs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun j => hδpos j⟩
  have hL2 := hH.tendsto_eLpNorm_gmcInt_sub_canonGMC_of_nonneg hd hβ hf hfc hf0
  have hΨm : Measurable fun ω => canonGMC β (h ω) := (measurable_canonGMC' β).comp hC.measurable
  have hTM : TendstoInMeasure P (fun j ω => gmcInt β (h ω) (δs j) f) atTop
      (fun ω => ∫ x, f x ∂(canonGMC β (h ω))) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun j => ((measurable_gmcInt β (hδpos j) f hf.measurable).comp hC.measurable).aestronglyMeasurable)
      (measurable_integral_of_measurable hΨm hlf hf hfc).aestronglyMeasurable (hL2.comp hδs)
  obtain ⟨ns, -, hae⟩ := hTM.exists_seq_tendsto_ae
  set W : ℕ → Ω → ℝ≥0∞ := fun i ω => famMass β (fun x => mollTest (δs (ns i)) x)
    (fun x => f x * nnK β (δs (ns i)) x) (h ω) with hW
  have hWm : ∀ i, Measurable (W i) := fun i =>
    hC.measurable_famMass_mollTest hd β (hδpos _) (hf.mul (continuous_nnK hd β (hδpos _))).measurable
  have hWeq : ∀ i ω, W i ω = ENNReal.ofReal (gmcInt β (h ω) (δs (ns i)) f) := by
    intro i ω
    rw [gmcInt_eq_famMass hd β (h ω) (hδpos _) hf hf0, ENNReal.ofReal_toReal]
    have hlt : ∫⁻ x, ENNReal.ofReal (f x * nnK β (δs (ns i)) x) *
        ENNReal.ofReal (Real.exp (β * h ω (mollTest (δs (ns i)) x) - β ^ 2 / 2 *
          Copy.covBil (mollTest (δs (ns i)) x) (mollTest (δs (ns i)) x))) < ⊤ := by
      have e : ∀ x, ENNReal.ofReal (f x * nnK β (δs (ns i)) x) *
          ENNReal.ofReal (Real.exp (β * h ω (mollTest (δs (ns i)) x) - β ^ 2 / 2 *
            Copy.covBil (mollTest (δs (ns i)) x) (mollTest (δs (ns i)) x))) =
          ENNReal.ofReal (f x * gmcDens β (h ω) (δs (ns i)) x) := fun x => by
        rw [gmcDens_eq_nnK_mul hd1 β (h ω) (hδpos _) x, ← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg (hf0 x) (nnK_pos β _ x).le)]
      simp_rw [e]
      exact ((hf.mul (continuous_gmcDens β (h ω) (hδpos _))).integrable_of_hasCompactSupport
        hfc.mul_right).lintegral_lt_top
    exact hlt.ne
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => W i ω ^ 2) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC β (h ω))) ^ 2)) := by
    filter_upwards [hae] with ω hω
    haveI := hlf ω
    have e : ∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC β (h ω)) = ENNReal.ofReal (∫ x, f x ∂(canonGMC β (h ω))) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_of_cc hf hfc) (ae_of_all _ hf0)).symm
    rw [e]
    simp_rw [hWeq]
    exact (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (ENNReal.tendsto_ofReal hω)
  have hfatou : ∫⁻ ω, liminf (fun i => W i ω ^ 2) atTop ∂P ≤ liminf (fun i => ∫⁻ ω, W i ω ^ 2 ∂P) atTop :=
    lintegral_liminf_le (f := fun i ω => W i ω ^ 2) fun i => (hWm i).pow_const 2
  calc ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC β (h ω))) ^ 2 ∂P
      = ∫⁻ ω, liminf (fun i => W i ω ^ 2) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact hω.liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ ω, W i ω ^ 2 ∂P) atTop := hfatou
    _ ≤ ENNReal.ofReal (cAK d β R) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (f y) *
          ENNReal.ofReal (rz (β ^ 2) (x - y)) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun i => ?_)
        set δ := δs (ns i)
        have hδ := hδpos (ns i)
        have hδ1' := hδ1 (ns i)
        have e1 : ∫⁻ ω, W i ω ^ 2 ∂P = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * nnK β δ x) *
            ENNReal.ofReal (f y * nnK β δ y) *
            ENNReal.ofReal (Real.exp (β ^ 2 * Copy.covBil (mollTest δ x) (mollTest δ y))) := by
          have esq : ∀ ω, W i ω ^ 2 = W i ω * W i ω := fun ω => sq _
          simp_rw [esq]
          exact hC.lintegral_famMass_mul β (fun x => mollTest δ x) (fun x => mollTest δ x)
            (f := fun x => f x * nnK β δ x) (hf.mul (continuous_nnK hd β hδ)).measurable
            (fun x => mul_nonneg (hf0 x) (nnK_pos β δ x).le) (hC.measurable_eval_mollTest hδ)
            (hC.measurable_eval_mollTest hδ) (continuous_covBil_mollTest_diag hd hδ).measurable
            (continuous_covBil_mollTest_diag hd hδ).measurable
        rw [e1, ← lintegral_const_mul _ ?_]
        · refine lintegral_mono fun x => ?_
          rw [← lintegral_const_mul _ ?_]
          · refine lintegral_mono_ae ?_
            filter_upwards [ae_ne_point hd1 x] with y hy
            by_cases hfx : f x = 0
            · simp [hfx]
            by_cases hfy : f y = 0
            · simp [hfy]
            have hx := hR x hfx
            have hy' := hR y hfy
            rw [← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (nnK_pos β δ x).le),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hf0 x) (nnK_pos β δ x).le)
                (mul_nonneg (hf0 y) (nnK_pos β δ y).le)),
              ← ENNReal.ofReal_mul (hf0 x), ← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (hf0 y)),
              ← ENNReal.ofReal_mul (cAK_pos d β R).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hb := exp_aK_self_le hd β hδ hδ1' hx hy' (Ne.symm hy)
            rw [exp_aK_eq_nnK_mul β hδ x y] at hb
            have hfxy : 0 ≤ f x * f y := mul_nonneg (hf0 x) (hf0 y)
            calc f x * nnK β δ x * (f y * nnK β δ y) * Real.exp (β ^ 2 * Copy.covBil (mollTest δ x) (mollTest δ y))
                = f x * f y * (nnK β δ x * nnK β δ y *
                    Real.exp (β ^ 2 * Copy.covBil (mollTest δ x) (mollTest δ y))) := by ring
              _ ≤ f x * f y * (cAK d β R * rz (β ^ 2) (x - y)) := mul_le_mul_of_nonneg_left hb hfxy
              _ = cAK d β R * (f x * f y * rz (β ^ 2) (x - y)) := by ring
          · exact ((hf.measurable.ennreal_ofReal.const_mul _).mul ((measurable_rz _).comp
              (measurable_const.sub measurable_id)).ennreal_ofReal)
        · exact Measurable.lintegral_prod_right' (((hf.measurable.comp measurable_fst).ennreal_ofReal.mul
            (hf.measurable.comp measurable_snd).ennreal_ofReal).mul
            ((measurable_rz _).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)

end Normalized

end LBMHigherDim
