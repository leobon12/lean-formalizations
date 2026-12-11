import LBMHigherDim.GMC.Ident.Indep

/-!
# The `L²` Cauchy property of GST's mollified masses (blueprint L1, Theorem L1.7, proof in the `L²` phase)

For `β² < d`, `d ≥ 2` and `f ∈ C_c`: `E(µ^s(f) − µ^t(f))² → 0` as `(s,t) → (0,0)` (`IsCovField.tendsto_integral_sq_gmcInt_sub`),
because `E[µ^s(f) µ^t(f)] = ∬ f f e^{aK(s,t)}` and the kernels converge to `q2K` with a uniform `|x−y|^{−β²}` domination.
Hence along every sequence `δ_k → 0` the masses converge in `L²` (`IsCovField.exists_tendsto_eLpNorm_gmcInt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `‖f‖₂ = (∫ f²)^{1/2}` for `f ∈ L²`. -/
theorem eLpNorm_two_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]

/-- The kernel limits along the product filter, for any two scale maps tending to `0`. -/
theorem tendsto_integral_aK_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (hd : 2 ≤ d) {β : ℝ}
    (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {σ τ : ι → ℝ}
    (hσ : Tendsto σ l (𝓝[>] 0)) (hτ : Tendsto τ l (𝓝[>] 0)) :
    (∀ᶠ r in l, Integrable fun q : Rd d × Rd d => f q.1 * f q.2 * Real.exp (aK β (σ r) (τ r) q.1 q.2)) ∧
      Tendsto (fun r => ∫ q : Rd d × Rd d, f q.1 * f q.2 * Real.exp (aK β (σ r) (τ r) q.1 q.2)) l
        (𝓝 (∫ q : Rd d × Rd d, f q.1 * f q.2 * q2K β q.1 q.2)) := by
  have hd1 : 1 ≤ d := by omega
  have hI : ∀ᶠ r in l, σ r ∈ Ioc (0 : ℝ) 1 ∧ τ r ∈ Ioc (0 : ℝ) 1 :=
    (hσ.eventually (Ioc_mem_nhdsGT one_pos)).and (hτ.eventually (Ioc_mem_nhdsGT one_pos))
  refine tendsto_integral_kernel_filter (K := fun r q => Real.exp (aK β (σ r) (τ r) q.1 q.2))
    (K₀ := fun q => q2K β q.1 q.2) hd1 (sq_nonneg β) hβ hf hfc hf hfc
    (hI.mono fun r hr => measurable_exp_aK_two hd β hr.1.1 hr.2.1) (Eventually.of_forall fun r p => (Real.exp_pos _).le)
    (fun R => ⟨cAK2 d β R, hI.mono fun r hr p h1 h2 h3 => exp_aK_le_two hd β hr.1.1 hr.1.2 hr.2.1 hr.2.2 h1 h2 h3⟩) ?_
  filter_upwards [ae_fst_ne_snd hd1] with q hq
  have h1 := (tendsto_exp_aK_two hd β hq).comp (hσ.prodMk hτ)
  exact h1

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **`L²` Cauchy property of GST's mollified masses** (Theorem L1.7 in the `L²` phase, regularization `ρ`). -/
theorem _root_.GMCTilings.IsCovField.tendsto_integral_sq_gmcInt_sub (hd : 2 ≤ d) (hh : IsCovField h P) {β : ℝ}
    (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun p : ℝ × ℝ => ∫ ω, (gmcInt β (h ω) p.1 f - gmcInt β (h ω) p.2 f) ^ 2 ∂P)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  set l : Filter (ℝ × ℝ) := 𝓝[>] 0 ×ˢ 𝓝[>] 0 with hl
  have hI : ∀ᶠ p in l, p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 :=
    (tendsto_fst.eventually (Ioc_mem_nhdsGT one_pos)).and (tendsto_snd.eventually (Ioc_mem_nhdsGT one_pos))
  obtain ⟨-, l11⟩ := tendsto_integral_aK_filter hd hβ hf hfc (l := l) tendsto_fst tendsto_fst
  obtain ⟨-, l12⟩ := tendsto_integral_aK_filter hd hβ hf hfc (l := l) tendsto_fst tendsto_snd
  obtain ⟨-, l22⟩ := tendsto_integral_aK_filter hd hβ hf hfc (l := l) tendsto_snd tendsto_snd
  have hlim := (l11.sub (l12.const_mul 2)).add l22
  have e0 : (∫ q : Rd d × Rd d, f q.1 * f q.2 * q2K β q.1 q.2) - 2 * (∫ q : Rd d × Rd d, f q.1 * f q.2 * q2K β q.1 q.2) +
      ∫ q : Rd d × Rd d, f q.1 * f q.2 * q2K β q.1 q.2 = 0 := by ring
  rw [e0] at hlim
  refine hlim.congr' ?_
  filter_upwards [hI] with p hp
  obtain ⟨⟨hs, hs1⟩, ⟨ht, ht1⟩⟩ := hp
  obtain ⟨i1, -, e1⟩ := hh.integral_gmcInt_mul hd β hs hs1 hs hs1 hf hfc hf hfc
  obtain ⟨i2, -, e2⟩ := hh.integral_gmcInt_mul hd β hs hs1 ht ht1 hf hfc hf hfc
  obtain ⟨i3, -, e3⟩ := hh.integral_gmcInt_mul hd β ht ht1 ht ht1 hf hfc hf hfc
  have ex : ∀ ω, (gmcInt β (h ω) p.1 f - gmcInt β (h ω) p.2 f) ^ 2 =
      gmcInt β (h ω) p.1 f * gmcInt β (h ω) p.1 f - 2 * (gmcInt β (h ω) p.1 f * gmcInt β (h ω) p.2 f) +
        gmcInt β (h ω) p.2 f * gmcInt β (h ω) p.2 f := fun ω => by ring
  simp_rw [ex]
  have i2' : Integrable (fun ω => 2 * (gmcInt β (h ω) p.1 f * gmcInt β (h ω) p.2 f)) P := i2.const_mul 2
  have i12 : Integrable (fun ω => gmcInt β (h ω) p.1 f * gmcInt β (h ω) p.1 f -
      2 * (gmcInt β (h ω) p.1 f * gmcInt β (h ω) p.2 f)) P := i1.sub i2'
  rw [integral_add i12 i3, integral_sub i1 i2', integral_const_mul, e1, e2, e3]

/-- Along every sequence of scales `δ_k ↓ 0`, the mollified masses converge in `L²`. -/
theorem _root_.GMCTilings.IsCovField.exists_tendsto_eLpNorm_gmcInt [IsProbabilityMeasure P] (hd : 2 ≤ d) (hh : IsCovField h P) {β : ℝ}
    (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {δ : ℕ → ℝ}
    (hδ : ∀ k, δ k ∈ Ioc (0 : ℝ) 1) (hδ0 : Tendsto δ atTop (𝓝[>] 0)) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧
      Tendsto (fun k => eLpNorm (fun ω => gmcInt β (h ω) (δ k) f - L ω) 2 P) atTop (𝓝 0) := by
  have hmem : ∀ k, MemLp (fun ω => gmcInt β (h ω) (δ k) f) 2 P := fun k =>
    hh.memLp_gmcInt hd β (hδ k).1 (hδ k).2 hf hfc
  set F : ℕ → Lp ℝ 2 P := fun k => (hmem k).toLp _ with hF
  have hcs : CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hC := hh.tendsto_integral_sq_gmcInt_sub hd hβ hf hfc
    have hpair : Tendsto (fun n : ℕ × ℕ => (δ n.1, δ n.2)) atTop (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
      rw [← prod_atTop_atTop_eq]
      exact (hδ0.comp tendsto_fst).prodMk (hδ0.comp tendsto_snd)
    have h2 := (hC.comp hpair).rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, hF, dist_eq_norm]
    rw [← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_two_eq_ofReal ((hmem n.1).sub (hmem n.2)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun ω => sq_nonneg _) _)]
    rfl
  obtain ⟨Lim, hLim⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Lim, Lp.memLp Lim, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hLim
  refine hLim.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [(hmem k).coeFn_toLp] with ω hω
  simp only [Pi.sub_apply, hF, hω]

end Field

end LBMHigherDim
