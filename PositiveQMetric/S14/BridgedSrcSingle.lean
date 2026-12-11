import PositiveQMetric.S14.BridgedSrcMeshA

/-!
# Single-sample inputs of SV-14.11–14 on a source-model coupling, from landed results

* `src_nonsingular`: Corollary 12.12 at a fixed point for the coupling's limit metric. The coupled
  limit is a lower limit of the prelimit LFPP distances (epi-convergence), so by Fatou and
  Theorem 11.1(3) (`pointMoment_of_internal XferS11Inputs.I3`) the distance from a fixed point to
  a nearby fixed point is almost surely finite.
* `srcGm`: the mesh coarse fields, continuous versions of the coordinate white noise `srcWc`
  (`exists_full_coarse_version`), defined at every positive scale.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The coupled limit carried by the coupling has the coupling's Borel limit metric, a.s. -/
theorem src_assembly_metric_ae (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) :
    ∃ k₀ : ℕ, IsCoupledLimit p (ε ∘ C.φ) (C.toPairing.assemblyCoupling k₀) ∧
      ∀ᵐ x ∂C.P, (C.toPairing.assemblyCoupling k₀).metric x = i09CloseCode C x := by
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_cubeGood H.hQ hε H.I1 H.I2c H.I3
  have hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x := hk₀.mono fun _ h => h.1
  refine ⟨k₀, C.toPairing.isCoupledLimit hε k₀ hgood, ?_⟩
  filter_upwards [C.toPairing.base.ae_mem_goodSet hgood] with x hx
  change C.toPairing.base.limitMetric k₀ x = C.toPairing.base.lfppBorelMetric x
  rw [C.toPairing.base.limitMetric_of_mem hx,
    C.toPairing.base.lfppBorelMetric_eq (C.toPairing.base.good_of_mem_goodSet hx)]

/-- **Corollary 12.12 at a fixed point for the limit metric of a source-model coupling.** -/
theorem src_nonsingular (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) (q : Fin p.d → ℝ) :
    ∀ᵐ s ∂C.P, (LSCMetric.toFin (i09CloseCode C s)).toExtMetric.Nonsingular q := by
  have hd : 0 < p.d := parameters_dim_pos p
  obtain ⟨k₀, hCraw, heq⟩ := src_assembly_metric_ae H hε C
  set x0 : Space p.d := coordEquiv p.d q with hx0
  obtain ⟨qm, β, Cm, δ₀, ε₀, hqm, hβ, hCm, hδ₀, hε₀, hmomb⟩ :=
    (pointMoment_of_internal H.I3) (‖x0‖ + 1)
  set δ₁ : ℝ := min δ₀ (1 / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  set y0 : Space p.d := x0 + EuclideanSpace.single (⟨0, hd⟩ : Fin p.d) δ₁ with hy0
  have hdist : dist x0 y0 = δ₁ := by
    rw [dist_comm, dist_eq_norm, hy0, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos hδ₁0]
  have hx0R : ‖x0‖ ≤ ‖x0‖ + 1 := by linarith
  have hy0R : ‖y0‖ ≤ ‖x0‖ + 1 := by
    calc ‖y0‖ ≤ ‖x0‖ + ‖EuclideanSpace.single (⟨0, hd⟩ : Fin p.d) δ₁‖ := norm_add_le _ _
      _ = ‖x0‖ + δ₁ := by rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hδ₁0]
      _ ≤ ‖x0‖ + 1 := by have := min_le_right δ₀ (1 / 2 : ℝ); linarith
  have hdδ : dist x0 y0 ≤ δ₀ := hdist ▸ min_le_left _ _
  -- the prelimit moments, eventually in the coupling's cutoffs
  set B : ℝ≥0∞ := ENNReal.ofReal (Cm * dist x0 y0 ^ β) with hB
  have hεc : Tendsto (fun n => (ε (C.φ n)).1) atTop (𝓝 0) :=
    tendsto_comap_iff.mp hCraw.1
  have hev : ∀ᶠ n in atTop, (ε (C.φ n)).1 < dist x0 y0 ∧ (ε (C.φ n)).1 ≤ ε₀ :=
    (hεc.eventually (gt_mem_nhds (hdist ▸ hδ₁0))).and (hεc.eventually (ge_mem_nhds hε₀))
  let F : ℕ → S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun n ω =>
    normalizedLFPP p (ε (C.φ n)) (C.toPairing.base.hk n ω) (x0, y0) ^ qm
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((measurable_normalizedLFPP_field p _ (x0, y0)).comp
      (C.toPairing.base.measurable_hk n)).pow_const qm
  have hFint : ∀ᶠ n in atTop, ∫⁻ ω, F n ω ∂C.P ≤ B := by
    filter_upwards [hev] with n hn
    have h1 := hmomb x0 y0 hx0R hy0R (hdist ▸ hδ₁0) hdδ (ε (C.φ n)) hn.1 hn.2
    calc ∫⁻ ω, F n ω ∂C.P
        = ∫⁻ h, normalizedLFPP p (ε (C.φ n)) h (x0, y0) ^ qm
            ∂(C.toPairing.base.P.map (C.toPairing.base.hk n)) := by
          rw [lintegral_map ((measurable_normalizedLFPP_field p _ _).pow_const qm)
            (C.toPairing.base.measurable_hk n)]
          rfl
      _ = ∫⁻ h, normalizedLFPP p (ε (C.φ n)) h (x0, y0) ^ qm ∂fieldLaw p := by
          rw [C.toPairing.base.hk_law n]
      _ ≤ B := h1
  have hliminf : ∫⁻ ω, liminf (fun n => F n ω) atTop ∂C.P ≤ B :=
    (lintegral_liminf_le' fun n => (hFm n).aemeasurable).trans
      (liminf_le_of_frequently_le' hFint.frequently)
  have hfin : ∀ᵐ ω ∂C.P, liminf (fun n => F n ω) atTop < ⊤ :=
    ae_lt_top' (Measurable.liminf hFm).aemeasurable (hliminf.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hfin, hCraw.2.2.2.2.2.2, heq] with ω hω hconv hωe
  have hle : (C.toPairing.assemblyCoupling k₀).metric ω (x0, y0) ≤
      liminf (fun n => normalizedLFPP p (ε (C.φ n)) (C.toPairing.base.hk n ω) (x0, y0)) atTop :=
    hconv.2.1 (fun _ => (x0, y0)) (x0, y0) tendsto_const_nhds
  have hpow : (liminf (fun n => normalizedLFPP p (ε (C.φ n)) (C.toPairing.base.hk n ω)
      (x0, y0)) atTop) ^ qm = liminf (fun n => F n ω) atTop :=
    (ENNReal.monotone_rpow_of_nonneg hqm.le).map_liminf_of_continuousAt _
      (ENNReal.continuous_rpow_const.continuousAt)
  have hlt : liminf (fun n => normalizedLFPP p (ε (C.φ n)) (C.toPairing.base.hk n ω)
      (x0, y0)) atTop < ⊤ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hqm] at hpow
    rw [← hpow] at hω
    exact lt_irrefl _ hω
  have hD : (i09CloseCode C ω).toExtMetric (x0, y0) < ⊤ := by
    rw [← hωe]
    exact lt_of_le_of_lt hle hlt
  refine ⟨(coordEquiv p.d).symm y0, ?_, ?_⟩
  · intro hq
    have h2 : y0 = x0 := by
      rw [hx0, ← hq, Equiv.apply_symm_apply]
    have : dist x0 y0 = 0 := by rw [h2, dist_self]
    rw [hdist] at this
    exact hδ₁0.ne' this
  · change (i09CloseCode C ω).toExtMetric
      (coordEquiv p.d q, coordEquiv p.d ((coordEquiv p.d).symm y0)) < ⊤
    rw [Equiv.apply_symm_apply]
    exact hD

/-- **The mesh coarse fields**: at a positive scale, a continuous version of the coordinate
white noise `srcWc` of the point vector `wnsPt K (r 2^{-n}) x` under the law of the retained
coordinates (`0` at nonpositive scales, where SV-14.11–13 never evaluate them). -/
def srcGm (d : ℕ) [NeZero d] (K : NoiseKernel d) (_z : Fin d → ℝ) (r : ℝ) (n : ℕ) :
    Space d → (ℕ → ℝ) → ℝ :=
  if h : 0 < r * rscale n then
    (exists_full_coarse_version (isWhiteNoise_srcWc d) K ⟨r * rscale n, h⟩).choose
  else fun _ _ => 0

theorem srcGm_spec (d : ℕ) [NeZero d] (K : NoiseKernel d) (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (n : ℕ) :
    (∀ w, Continuous fun x => srcGm d K z r n x w) ∧ (∀ x, Measurable (srcGm d K z r n x)) ∧
      ∀ x, srcGm d K z r n x =ᵐ[srcNoiseLaw d] srcWc d (KernelBand.wnsPt K (r * rscale n) x) := by
  have h : 0 < r * rscale n := mul_pos hr (rscale_pos n)
  simp only [srcGm, h, ↓reduceDIte]
  exact (exists_full_coarse_version (isWhiteNoise_srcWc d) K ⟨r * rscale n, h⟩).choose_spec

theorem ratDyadic_pos {d : ℕ} {z : Fin d → ℝ} {r : ℝ} (h : RatDyadic z r) : 0 < r := by
  obtain ⟨-, n, rfl⟩ := h
  positivity

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.src_nonsingular
#print axioms PositiveQMetric.S14.srcGm_spec
