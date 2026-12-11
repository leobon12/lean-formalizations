import LBMHigherDim.GMC.Ident.Cauchy

/-!
# The projected mollified mass and its limit as `δ → 0` (blueprint L1, proof of Prop L1.10)

`µ^δ(f) = W_{ρ_δ}(f n_δ)` (Wick form, `gmcInt_eq_famMass`), and its conditional expectation given `ℱ_n` is the Wick mass of
the projected family, `projMass β n δ f h = W_{Π_n ρ_δ}(f n_δ)` (file `CondMoll.lean`). For fixed `n` and every distribution
`g`, `projMass β n δ f g → M_{(n)}[g](f w_β)` as `δ → 0` (`tendsto_projMass`): `B(ρ_{δ,x}, ψ_i) → u_i(x)`, `n_δ → w_β`, with
the domination `e^{β g^{(n)} − β² v/2} ≤ e^{Σ_{i<n} (g,ψ_i)²/2}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The density of `µ^δ` in Wick form: `D_δ(x) = n_δ(x) e^{β h(ρ_{δ,x}) − β² B(ρ_{δ,x},ρ_{δ,x})/2}`. -/
theorem gmcDens_eq_nnK_mul (hd : 1 ≤ d) (β : ℝ) (g : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    gmcDens β g δ x = nnK β δ x *
      Real.exp (β * g (mollTest δ x) - β ^ 2 / 2 * Copy.covBil (mollTest δ x) (mollTest δ x)) := by
  unfold gmcDens gmcConst nnK mollField
  rw [Copy.covBil_eq, covBil_mollTest_self hd hδ, Real.rpow_def_of_pos hδ]
  simp only [← Real.exp_add]
  congr 1
  ring

/-- `q_β = w_β` (GST's mean density limit is the GMC weight of Definition L1.8). -/
theorem qK_eq_gmcWeight (β : ℝ) (x : Rd d) : qK β x = gmcWeight d β x := by
  unfold qK gmcWeight
  rw [sphLog_eq_neg_sphPot]
  congr 1
  ring

theorem nnK_pos (β δ : ℝ) (x : Rd d) : 0 < nnK β δ x := Real.exp_pos _

theorem continuous_nnK (hd : 2 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) : Continuous (nnK (d := d) β δ) := by
  unfold nnK
  exact (continuous_const.sub ((continuous_sphA_mollTest hd hδ).const_mul _)).rexp

/-- `µ^δ(f) = W_{ρ_δ}(f n_δ)` for `f ≥ 0`. -/
theorem gmcInt_eq_famMass (hd : 2 ≤ d) (β : ℝ) (g : DistRd d) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    gmcInt β g δ f = (famMass β (fun x => mollTest δ x) (fun x => f x * nnK β δ x) g).toReal := by
  have hd1 : 1 ≤ d := by omega
  unfold gmcInt famMass
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (hf0 x) (gmcDens_pos β g hδ x).le)
    (hf.mul (continuous_gmcDens β g hδ)).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [gmcDens_eq_nnK_mul hd1 β g hδ x, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg (hf0 x) (nnK_pos β δ x).le)]

/-- `E[µ^δ(f) | ℱ_n]` as a function of the field: the Wick mass `W_{Π_n ρ_δ}(f n_δ)`. -/
noncomputable def projMass (β : ℝ) (n : ℕ) (δ : ℝ) (f : Rd d → ℝ) (g : DistRd d) : ℝ≥0∞ :=
  famMass β (fun x => gsProj d n (mollTest δ x)) (fun x => f x * nnK β δ x) g

theorem eval_gsProj (n : ℕ) (g : DistRd d) (φ : TestRd d) :
    g (gsProj d n φ) = ∑ i ∈ Finset.range n, Copy.covBil φ (gsTest d i) * g (gsTest d i) := by
  simp only [gsProj, map_sum, map_smul, smul_eq_mul]

theorem eval_gsProjPt (n : ℕ) (g : DistRd d) (x : Rd d) :
    g (gsProjPt d n x) = ∑ i ∈ Finset.range n, kernelPot (gsTest d i) x * g (gsTest d i) := by
  simp only [gsProjPt, map_sum, map_smul, smul_eq_mul]

/-- The Wick exponent of a projected family is at most `Σ_{i<n} (g,ψ_i)²/2`. -/
theorem wick_gsProj_le (hd : 2 ≤ d) (β : ℝ) (n : ℕ) (g : DistRd d) (φ : TestRd d) :
    β * g (gsProj d n φ) - β ^ 2 / 2 * Copy.covBil (gsProj d n φ) (gsProj d n φ) ≤
      ∑ i ∈ Finset.range n, g (gsTest d i) ^ 2 / 2 := by
  rw [eval_gsProj, covBil_gsProj hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (g (gsTest d i) - β * Copy.covBil φ (gsTest d i))]

theorem measurable_projMass_integrand (hd : 2 ≤ d) (β : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ}
    (hf : Continuous f) (g : DistRd d) :
    Measurable fun x => ENNReal.ofReal (f x * nnK β δ x) * ENNReal.ofReal (Real.exp (β * g (gsProj d n (mollTest δ x)) -
      β ^ 2 / 2 * Copy.covBil (gsProj d n (mollTest δ x)) (gsProj d n (mollTest δ x)))) := by
  have h1 : Measurable fun x => g (gsProj d n (mollTest δ x)) := by
    simp_rw [eval_gsProj]
    exact Finset.measurable_sum _ fun i _ => (continuous_covBil_mollTest_left hd _ hδ).measurable.mul_const _
  have h2 : Measurable fun x => Copy.covBil (gsProj d n (mollTest δ x)) (gsProj d n (mollTest δ x)) := by
    simp_rw [covBil_gsProj hd]
    exact Finset.measurable_sum _ fun i _ => (continuous_covBil_mollTest_left hd _ hδ).measurable.mul
      (continuous_covBil_mollTest_left hd _ hδ).measurable
  have h3 : Measurable fun x => ENNReal.ofReal (f x * nnK β δ x) :=
    (hf.mul (continuous_nnK hd β hδ)).measurable.ennreal_ofReal
  have h4 : Measurable fun x => ENNReal.ofReal (Real.exp (β * g (gsProj d n (mollTest δ x)) -
      β ^ 2 / 2 * Copy.covBil (gsProj d n (mollTest δ x)) (gsProj d n (mollTest δ x)))) :=
    ((h1.const_mul β).sub (h2.const_mul _)).exp.ennreal_ofReal
  exact h3.mul h4

/-- **For fixed `n`, `W_{Π_n ρ_δ}(f n_δ)[g] → M_{(n)}[g](f w_β)` as `δ → 0`**, for every distribution `g`. -/
theorem tendsto_projMass (hd : 2 ≤ d) (β : ℝ) (n : ℕ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) (g : DistRd d) :
    Tendsto (fun δ => projMass β n δ f g) (𝓝[>] 0) (𝓝 (wickMass β n g fun x => f x * gmcWeight d β x)) := by
  rw [wickMass_eq_famMass hd β n g fun x => mul_nonneg (hf0 x) (gmcWeight_pos d β x).le]
  unfold projMass famMass
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfc
  have hA' : ∀ x, f x ≤ A := fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hA x)
  have hfR : ∀ x, ¬ ‖x‖ ≤ R → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx (by simpa using hR hm)
  set C : ℝ := Real.exp (∑ i ∈ Finset.range n, g (gsTest d i) ^ 2 / 2) with hC
  set N : ℝ := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) with hN
  set bound : Rd d → ℝ≥0∞ := (Metric.closedBall (0 : Rd d) R).indicator fun _ => ENNReal.ofReal (A * N) * ENNReal.ofReal C
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine tendsto_lintegral_filter_of_dominated_convergence bound
    (hI.mono fun δ hδ => measurable_projMass_integrand hd β n hδ.1 hf g) ?_ ?_ (ae_of_all _ fun x => ?_)
  · filter_upwards [hI] with δ hδ
    refine ae_of_all _ fun x => ?_
    by_cases hx : ‖x‖ ≤ R
    · have hxb : x ∈ Metric.closedBall (0 : Rd d) R := by simpa using hx
      simp only [bound, indicator_of_mem hxb]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      · exact mul_le_mul (hA' x) (nnK_le hd β hδ.1 hδ.2 hx) (Real.exp_pos _).le
          ((hf0 x).trans (hA' x))
      · exact wick_gsProj_le hd β n g _
    · simp [hfR x hx]
  · simp only [bound]
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_closedBall_lt_top).ne
  · have hc : ∀ i, Tendsto (fun δ => Copy.covBil (mollTest δ x) (gsTest d i)) (𝓝[>] 0)
        (𝓝 (kernelPot (gsTest d i) x)) := fun i => tendsto_covBil_mollTest_kernelPot hd _ x
    have h1 : Tendsto (fun δ => g (gsProj d n (mollTest δ x))) (𝓝[>] 0) (𝓝 (g (gsProjPt d n x))) := by
      simp_rw [eval_gsProj, eval_gsProjPt]
      exact tendsto_finsetSum _ fun i _ => (hc i).mul_const _
    have h2 : Tendsto (fun δ => Copy.covBil (gsProj d n (mollTest δ x)) (gsProj d n (mollTest δ x))) (𝓝[>] 0)
        (𝓝 (Copy.covBil (gsProjPt d n x) (gsProjPt d n x))) := by
      simp_rw [covBil_gsProj hd, covBil_gsProjPt hd]
      exact tendsto_finsetSum _ fun i _ => (hc i).mul (hc i)
    have h3 : Tendsto (fun δ => nnK β δ x) (𝓝[>] 0) (𝓝 (gmcWeight d β x)) := by
      rw [← qK_eq_gmcWeight]
      exact tendsto_nnK hd β x
    exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul h3)) (Or.inr ENNReal.ofReal_ne_top)
      (ENNReal.tendsto_ofReal ((h1.const_mul β).sub (h2.const_mul _)).rexp) (Or.inr ENNReal.ofReal_ne_top)

end LBMHigherDim
