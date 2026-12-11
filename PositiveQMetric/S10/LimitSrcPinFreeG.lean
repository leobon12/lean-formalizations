import PositiveQMetric.S10.LimitFineMoment
import PositiveQMetric.S14.BridgedSrcPinFreeG
import PositiveQMetric.Bridges.IndepPinFreeLabels

/-!
# PR-SV-10 round 5 (ruling Q28): the guarded bundle `SrcMeshPinFreeG C` for every source coupling

PR-SV-14's round 8 routes ASM-5's field 3 through `SrcMeshPinFreeG C`
(`asm5_srcReplicaMixedBound_of_pinFreeG`). Its analytic fields, with the tight profile
`c = s10lProfile p (ε ∘ C.φ)`:

* `c`, `hc`, `hprof` (13.2): `s10l_srcProfile_fields`;
* `hYm` (every fine-edge label measurable): `s10l_srcFineEdgeMeas`;
* `pm`, `Cm`, `hmomY` (fine-edge moments at `r > 0`): `s10l_srcFineMoment`, the source-coupling
  form of round 4's `s10l_ruleFineMoment`: Theorem 11.1(3) on the coupled limit at the edge
  geometry (`s10l_edge_limit_moment`, from `s10l_raw_upper_moment`) transferred to `i09P1 C`
  (`s10l_srcUpperMomentC`), then Gaussian control of the coarse field and layering;
* `hY` (shell crossings a.e. measurable): `s10l_srcShellMeas`; `hmom`: `s10l_srcHmom`;
* `hinv`: `s10l_srcHinv`;
* `hind`: INDEP-1's `srcMeshPinFree_hind` (`R = sepR d`).

Results: `s10l_srcMeshPinFreeG` and ASM-5's field 3 from `XferS11Inputs p` and
`UniformEstimates p` only (`s10l_asm5_srcReplicaMixedBoundG_full`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP HigherDimLFPP.Perc

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ## Theorem 11.1(3) for coupled limits at the fine-edge geometry -/

/-- **The unweighted fine-edge distance of a coupled limit**, constrained to the edge buffer and
normalized by the tight profile and the sphere average, has a bounded `q`-th moment, uniformly in
the edge, the coupled limit and its cutoff sequence. -/
theorem s10l_edge_limit_moment (est : UniformEstimates p) :
    ∃ q : ℝ, 0 < q ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (ε : ℕ → Scale) (C : Coupling p),
      IsCoupledLimit p ε C → ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r →
      ∀ (m : ℕ) (b : Zd p.d) (i : Fin p.d) (neg : Bool),
      ∫⁻ ω, ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1)
          {x | ‖(coordEquiv p.d).symm x - latNode z r m b‖ < 2 * r * rscale m}
          (coordEquiv p.d (latNode z r m b),
            coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg))) /
        ENNReal.ofReal (s10lProfile p ε (r * rscale m) * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (r * rscale m)
            (coordEquiv p.d (latNode z r m b))))) ^ q ∂C.P ≤ M := by
  obtain ⟨q, hq, hU1⟩ := s10l_raw_upper_moment est
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  set Vs : Set (Space p.d) := coordEquiv p.d '' Metric.ball (0 : Fin p.d → ℝ) (3 / 2) with hVs
  have hVo : IsOpen Vs := by
    rw [hVs, Equiv.image_eq_preimage_symm]
    exact Metric.isOpen_ball.preimage hsymm
  let V : TopologicalSpace.Opens (Space p.d) := ⟨Vs, hVo⟩
  have hVc : IsConnected (V : Set (Space p.d)) :=
    ((convex_ball (0 : Fin p.d → ℝ) (3 / 2)).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))).image _ (continuous_coordEquiv p.d).continuousOn
  set Kc : Set (Space p.d) := coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) (3 / 2)
    with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hVK : (V : Set (Space p.d)) ⊆ Kc := image_mono Metric.ball_subset_closedBall
  have h0V : coordEquiv p.d 0 ∈ (V : Set (Space p.d)) :=
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
  have hyV : ∀ (i : Fin p.d) (neg : Bool),
      coordEquiv p.d (s10lEdgeVec i neg) ∈ (V : Set (Space p.d)) := fun i neg =>
    ⟨_, by
      rw [Metric.mem_ball, dist_zero_right]
      exact (s10l_edgeVec_norm i neg).trans_lt (by norm_num), rfl⟩
  have hex := fun (i : Fin p.d) (neg : Bool) => hU1 V hVc _ _ h0V (hyV i neg) Kc hKcc hVK
  choose Mf hMf hmom using hex
  refine ⟨q, hq, ∑ i, ∑ neg, Mf i neg,
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun neg _ => hMf i neg,
    fun ε C hC z r hr m b i neg => ?_⟩
  have hle : Mf i neg ≤ ∑ i, ∑ neg, Mf i neg :=
    (Finset.single_le_sum (f := fun neg => Mf i neg) (fun _ _ => zero_le)
      (Finset.mem_univ neg)).trans
      (Finset.single_le_sum (f := fun i => ∑ neg, Mf i neg) (fun _ _ => zero_le)
        (Finset.mem_univ i))
  refine le_trans ?_ hle
  have hρ : 0 < r * rscale m := mul_pos hr (rscale_pos m)
  set n0 := latNode z r m b with hn0
  set U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - n0‖ < 2 * r * rscale m}
    with hU'def
  set x0 : Space p.d := coordEquiv p.d n0 with hx0
  set y0 : Space p.d := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg)) with hy0
  have hsy : ∀ u : Fin p.d → ℝ,
      (coordEquiv p.d).symm (x0 + (r * rscale m) • coordEquiv p.d u) = n0 + (r * rscale m) • u :=
    fun u => rfl
  have h0 : x0 + (r * rscale m) • coordEquiv p.d 0 = x0 := by
    apply (coordEquiv p.d).symm.injective
    rw [hsy, smul_zero, add_zero]
    rfl
  have h1 : x0 + (r * rscale m) • coordEquiv p.d (s10lEdgeVec i neg) = y0 := by
    apply (coordEquiv p.d).symm.injective
    rw [hsy, hy0, s10l_latNode_edge]
    rfl
  have himg : (fun u => x0 + (⟨r * rscale m, hρ⟩ : Scale).1 • u) '' Kc ⊆ U' := by
    rintro _ ⟨u, ⟨u', hu', rfl⟩, rfl⟩
    show ‖(coordEquiv p.d).symm (x0 + (r * rscale m) • coordEquiv p.d u') - n0‖ <
      2 * r * rscale m
    rw [hsy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have hu : ‖u'‖ ≤ 3 / 2 := mem_closedBall_zero_iff.mp hu'
    nlinarith
  have hM := hmom i neg ε C hC ⟨r * rscale m, hρ⟩ x0 U' himg
  simp only [h0, h1] at hM
  exact hM

/-! ## Source couplings -/

variable {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

theorem s10l_srcGm_reg (d : ℕ) [NeZero d] (K : NoiseKernel d) (z : Fin d → ℝ) (r : ℝ) (n : ℕ) :
    (∀ w, Continuous fun x => srcGm d K z r n x w) ∧ ∀ x, Measurable (srcGm d K z r n x) := by
  by_cases h : 0 < r * rscale n
  · simp only [srcGm, h, ↓reduceDIte]
    exact ⟨(exists_full_coarse_version (isWhiteNoise_srcWc d) K ⟨r * rscale n, h⟩).choose_spec.1,
      (exists_full_coarse_version (isWhiteNoise_srcWc d) K ⟨r * rscale n, h⟩).choose_spec.2.1⟩
  · simp only [srcGm, h, ↓reduceDIte]
    exact ⟨fun _ => continuous_const, fun _ => measurable_const⟩

theorem s10l_measurable_pinScale [NeZero p.d] :
    Measurable fun ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J => pinScale p ws.1 := by
  unfold pinScale
  exact Real.measurable_exp.comp (measurable_const.mul ((measurable_srcPinN p.d).comp measurable_fst))

/-- **The field `hY` of `SrcMeshPinFreeG`**: the shell crossings of the pin-free metric with the
random coarse weights are a.e. measurable. -/
theorem s10l_srcShellMeas [NeZero p.d] (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (C : SrcCoupling p ε I2 I8) : S10lSrcShellMeasInput C := by
  intro z r ℓ v
  obtain ⟨hgc, hgm⟩ := s10l_srcGm_reg p.d (srcKernel p.d) z r (ℓ + 1)
  let F : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (pinScale p ws.1) *
      s10lShellCore (i09CloseCode C ws.2).toExtMetric
        (fun x => Real.exp (-(p.ξ.1 * srcGm p.d (srcKernel p.d) z r (ℓ + 1) x ws.1)))
        (r * rscale ℓ) ((coordEquiv p.d).symm v)
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp s10l_measurable_pinScale).mul
      (s10l_measurable_shellCore ((i09_close_measurable_epi C).comp measurable_snd)
        (g := fun x ws => srcGm p.d (srcKernel p.d) z r (ℓ + 1) x ws.1)
        (fun ws => hgc ws.1) (fun x => (hgm x).comp measurable_fst) p.ξ.1 _ _)
  refine hFm.aemeasurable.congr ?_
  filter_upwards [i09P1_ae_of_ae C (i09_close_facts H hε C)] with ws hws
  have hval : Continuous (LSCMetric.toFin (i09CloseCode C ws.2)).toExtMetric.val :=
    continuous_val_toFin _ hws.2.2.1
  exact (s10l_shellCrossOpt_eq (i09CloseCode C ws.2) (pinScale_pos p ws.1) hval p.ξ.1
    (hgc ws.1) r ℓ v).symm

/-- **The field `hYm` of `SrcMeshPinFreeG`**: every fine-edge label of a source coupling's
pin-free metric is measurable, for every profile. -/
theorem s10l_srcFineEdgeMeas [NeZero p.d] (C : SrcCoupling p ε I2 I8) (cE : ℝ → ℝ) :
    ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) cE z r m b i neg) := by
  intro z r m b i neg
  obtain ⟨hgc, hgm⟩ := s10l_srcGm_reg p.d (srcKernel p.d) z r m
  set R := 2 * r * rscale m
  set c := latNode z r m b
  let U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - c‖ < R}
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x := PiLp.continuous_ofLp 2 _
  have hU' : IsOpen U' := isOpen_lt ((hsymm.sub continuous_const).norm) continuous_const
  have hK : IsCompact (coordEquiv p.d '' Metric.closedBall c R) :=
    (isCompact_closedBall c R).image (continuous_coordEquiv p.d)
  have hsub : U' ⊆ coordEquiv p.d '' Metric.closedBall c R := fun x hx =>
    ⟨(coordEquiv p.d).symm x, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (show _ < R from hx).le,
      (coordEquiv p.d).apply_symm_apply x⟩
  have hcl : IsCompact (closure U') :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  let x0 := coordEquiv p.d c
  let y0 := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg))
  have hN : Measurable fun ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J =>
      epi (i09CloseCode C ws.2) := (i09_close_measurable_epi C).comp measurable_snd
  have hpt : ∀ ws, fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) cE z r m b i neg ws =
      ENNReal.ofReal (pinScale p ws.1) * (i09CloseCode C ws.2).toExtMetric.weightedDistOn
        (fun x => Real.exp (-p.ξ.1 * srcGm p.d (srcKernel p.d) z r m x ws.1)) U' (x0, y0) /
        ENNReal.ofReal (cE (r * rscale m)) := by
    intro ws
    unfold fineEdgeNorm i09E1pf i09E1
    rw [LSCMetric.toExtMetric_scaleR, Bridges.weightedDistOn_scaleR]
    rw [← Bridges.weightedDistOn_toFin]
    rfl
  rw [show fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) cE z r m b i neg = _ from funext hpt]
  refine Measurable.div_const (Measurable.mul ?_ ?_) _
  · exact ENNReal.measurable_ofReal.comp s10l_measurable_pinScale
  · exact s10l_measurable_of_approx (Ω := (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J)
      (fun ws w => (i09CloseCode C ws.2).toExtMetric.weightedDistOn w U' (x0, y0))
      p.ξ.1 hcl (fun ws f g δ h => s10l_weighted_sand (i09CloseCode C ws.2).toExtMetric
        (V := U') subset_closure p.ξ.1 δ f g h (x0, y0))
      (fun f => s10l_measurable_weightedOpen hN (by fun_prop) (fun _ => Real.exp_pos _) hU' hcl
        x0 y0)
      (g := fun x ws => srcGm p.d (srcKernel p.d) z r m x ws.1)
      (fun ws => hgc ws.1) (fun x => (hgm x).comp measurable_fst)

/-- **Theorem 11.1(3) on `i09P1 C` for the fine edges**: the unweighted constrained fine-edge
distance of a source coupling's limit metric, normalized by the tight profile and the pinned sphere
average `H_ρ(x₀) − π`, has a bounded `q`-th moment, uniformly in the edge. -/
theorem s10l_srcUpperMomentC [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) :
    ∃ q : ℝ, 0 < q ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r →
      ∀ (m : ℕ) (b : Zd p.d) (i : Fin p.d) (neg : Bool),
      ∫⁻ ws, ((i09CloseCode C ws.2).toExtMetric.weightedDistOn (fun _ => 1)
          {x | ‖(coordEquiv p.d).symm x - latNode z r m b‖ < 2 * r * rscale m}
          (coordEquiv p.d (latNode z r m b),
            coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg))) /
        ENNReal.ofReal (s10lProfile p (ε ∘ C.φ) (r * rscale m) * Real.exp (p.ξ.1 *
          (HigherDimLQGMetric.sphereAvg (srcHc p.d ws.1) (r * rscale m)
            (coordEquiv p.d (latNode z r m b)) - srcPinN p.d ws.1)))) ^ q ∂i09P1 C ≤ M := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q, hq, M, hM, hmom⟩ := s10l_edge_limit_moment est
  obtain ⟨k₀, hCraw, heq⟩ := src_assembly_metric_ae H hε C
  have hμW : C.P.map C.noiseLim = srcNoiseLaw p.d := C.noiseLim_law
  have hpin : ∀ᵐ s ∂C.P, C.toPairing.base.hlim s = S13.srcField (srcHc p.d) (C.noiseLim s) :=
    ae_of_ae_map (C.measurable_noiseLim.prodMk measurable_id).aemeasurable
      (i09h1_eq_srcField_ae C)
  refine ⟨q, hq, M, hM, fun z r hr m b i neg => ?_⟩
  have hρ : 0 < r * rscale m := mul_pos hr (rscale_pos m)
  have hMz := hmom (ε ∘ C.φ) _ hCraw z r hr m b i neg
  set n0 := latNode z r m b with hn0
  set U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - n0‖ < 2 * r * rscale m}
    with hU'def
  set x0 : Space p.d := coordEquiv p.d n0 with hx0
  set y0 : Space p.d := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg)) with hy0
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  have hU' : IsOpen U' := isOpen_lt ((hsymm.sub continuous_const).norm) continuous_const
  have hK : IsCompact (coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m)) :=
    (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hsub : U' ⊆ coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m) := fun x hx =>
    ⟨(coordEquiv p.d).symm x, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (show _ < _ from hx).le,
      (coordEquiv p.d).apply_symm_apply x⟩
  have hcl : IsCompact (closure U') :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  let F : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    (i09CloseCode C ws.2).toExtMetric.weightedDistOn (fun _ => 1) U' (x0, y0) /
      ENNReal.ofReal (s10lProfile p (ε ∘ C.φ) (r * rscale m) * Real.exp (p.ξ.1 *
        (HigherDimLQGMetric.sphereAvg (srcHc p.d ws.1) (r * rscale m) x0 - srcPinN p.d ws.1)))
  have hFm : Measurable F := by
    refine Measurable.div (s10l_measurable_weightedOpen
      ((i09_close_measurable_epi C).comp measurable_snd) continuous_const
      (fun _ => one_pos) hU' hcl x0 y0) ?_
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((((HigherDimLQGMetric.measurable_sphereAvg_left _ x0).comp
        ((measurable_srcHc p.d).comp measurable_fst))).sub
        ((measurable_srcPinN p.d).comp measurable_fst)))))
  change ∫⁻ ws, F ws ^ q ∂(C.P.map fun s => (C.noiseLim s, s)) ≤ M
  rw [lintegral_map (hFm.pow_const q) (C.measurable_noiseLim.prodMk measurable_id :
    Measurable fun s => (C.noiseLim s, s))]
  have hconv0 := (s10l_srcHc_isWholeSpaceLGF p.d).ae_exists_tendsto_sphereAvgSeq hd hρ x0
  rw [← hμW] at hconv0
  have hconv := ae_of_ae_map C.measurable_noiseLim.aemeasurable hconv0
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hMz
  filter_upwards [hconv, hpin, s10l_hlim_eq_limitField_ae C, heq] with s hs1 hs2 hs3 hs4
  obtain ⟨a, ha⟩ := hs1
  have hf : (C.toPairing.assemblyCoupling k₀).field s = C.toPairing.limitField s := rfl
  have hsa : HigherDimLQGMetric.sphereAvg (S13.srcField (srcHc p.d) (C.noiseLim s))
      (r * rscale m) x0 = HigherDimLQGMetric.sphereAvg (srcHc p.d (C.noiseLim s)) (r * rscale m) x0 -
        srcPinN p.d (C.noiseLim s) := by
    simp only [S13.srcField,
      HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ p.d) ha]
    rw [← sub_eq_add_neg]
    rfl
  rw [hs4, hf, ← hs3, hs2, hsa]

/-- **The fields `pm`, `Cm`, `hmomY` of `SrcMeshPinFreeG`** (fine-edge moments at `r > 0`) for a
source coupling's pin-free metric with the tight profile. -/
theorem s10l_srcFineMoment [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) :
    ∃ pm : ℝ, 0 < pm ∧ ∃ Cm : ℝ≥0∞, Cm ≠ ⊤ ∧ ∀ z r, 0 < r → ∀ m b i neg,
      (∫⁻ ws, fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) (s10lProfile p (ε ∘ C.φ))
        z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm := by
  classical
  have := s10l_i09P1_prob C
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  set ξ := p.ξ.1 with hξdef
  have hξ : 0 < ξ := p.ξ.2
  set c := s10lProfile p (ε ∘ C.φ) with hcdef
  obtain ⟨hcpos, -, -, -⟩ := s10l_srcProfile_fields est hε C.φ C.mono
  obtain ⟨q, hq, M, hM, hmomU⟩ := s10l_srcUpperMomentC H est hε C
  set pm : ℝ := q / 4 with hpm
  have hpm0 : 0 < pm := by positivity
  have e4 : 4 * pm = q := by rw [hpm]; ring
  obtain ⟨Cc, hCc, hinc⟩ := Bridges.s10l_incr_neg hd (isWhiteNoise_srcWc p.d) (srcKernel p.d)
    (measurable_srcHc p.d) (srcHc_pairing p.d)
  set M2 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Cc * (4 * pm * ξ) ^ 2 * (1 + Real.log 1)))
    with hM2
  obtain ⟨L, hL, htail⟩ := full_coarse_above_cutoff_oscillation_tail (isWhiteNoise_srcWc p.d)
    (srcKernel p.d)
  set R : ℝ := 2 * Real.sqrt p.d with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := HigherDimLFPP.Osc.blockConst p.d L R with hB
  set s2 : ℝ := 2 * (R ^ 2 * L) with hs2
  have hd0 : (0 : ℝ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  have hs2pos : 0 < s2 := by
    have : 0 < R := by positivity
    positivity
  set A' : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (1 * Real.exp (ξ * t)) ^ pm with hA'
  set Cm : ℝ≥0∞ := (A' B + ∑' k : ℕ, A' (B + ((k : ℝ) + 1)) *
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) ^ (1 / 2 : ℝ)) *
    (M2 ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) with hCm
  refine ⟨pm, hpm0, Cm, ?_, fun z r hr m b i neg => ?_⟩
  · have h1 : A' B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpm0.le ENNReal.ofReal_ne_top
    have h2 := (s10l_tsum_gauss_lt_top 1 ξ pm B s2 zero_le_one hpm0 hs2pos).ne
    have h3 : M2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have h4 : M ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top h3 h4))
  have hmomz := hmomU z r hr m b i neg
  set ρ : ℝ := r * rscale m with hρdef
  have hρ : 0 < ρ := mul_pos hr (rscale_pos m)
  have h2ρ : 2 * r * rscale m = 2 * ρ := by rw [hρdef]; ring
  set n0 := latNode z r m b with hn0
  set x0 : Space p.d := coordEquiv p.d n0 with hx0
  set y0 : Space p.d := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg)) with hy0
  set U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - n0‖ < 2 * r * rscale m}
    with hU'def
  set G : Space p.d → (ℕ → ℝ) → ℝ := srcGm p.d (srcKernel p.d) z r m with hGdef
  obtain ⟨hGc, hGm, hGW⟩ := srcGm_spec p.d (srcKernel p.d) z hr m
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  have hU'o : IsOpen U' := isOpen_lt ((hsymm.sub continuous_const).norm) continuous_const
  have hK : IsCompact (coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m)) :=
    (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hsub : U' ⊆ coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m) := fun x hx =>
    ⟨(coordEquiv p.d).symm x, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (show _ < _ from hx).le,
      (coordEquiv p.d).apply_symm_apply x⟩
  have hcl : IsCompact (closure U') :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  -- the edge buffer lies in the oscillation ball
  have hUball : ∀ x ∈ U', x ∈ Metric.closedBall x0 (R * ρ) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e1 : x - x0 = coordEquiv p.d ((coordEquiv p.d).symm x - n0) := rfl
    rw [e1]
    refine (norm_coordEquiv_le _).trans ?_
    have h3 : ‖(coordEquiv p.d).symm x - n0‖ ≤ 2 * ρ := by
      have := (show _ < 2 * r * rscale m from hx)
      rw [h2ρ] at this
      exact this.le
    calc Real.sqrt p.d * ‖(coordEquiv p.d).symm x - n0‖ ≤ Real.sqrt p.d * (2 * ρ) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = R * ρ := by rw [hR]; ring
  -- the random variables
  set pin : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ := fun ws =>
    srcPinN p.d ws.1 with hpin
  set S : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ := fun ws =>
    HigherDimLQGMetric.sphereAvg (srcHc p.d ws.1) ρ x0 with hS
  set W1 : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    (i09CloseCode C ws.2).toExtMetric.weightedDistOn (fun _ => 1) U' (x0, y0) with hW1
  set Zr : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    W1 ws / ENNReal.ofReal (c ρ * Real.exp (ξ * (S ws - pin ws))) with hZr
  set U : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (Real.exp (ξ * (S ws - G x0 ws.1))) with hU
  set Z := fun ws => (U ws * Zr ws) ^ pm with hZ
  set X := fun ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J =>
    (ENNReal.ofReal (Real.exp (ξ * pin ws)) *
      (i09CloseCode C ws.2).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * G x ws.1)) U'
        (x0, y0) / ENNReal.ofReal (c ρ)) ^ pm with hX
  set Bad : ℕ → Set ((ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J) := fun k =>
    {ws | ∃ x ∈ Metric.closedBall x0 (R * ρ), B + k < |G x ws.1 - G x0 ws.1|} with hBad
  -- measurability
  have hpinm : Measurable pin := (measurable_srcPinN p.d).comp measurable_fst
  have hSm : Measurable S :=
    (HigherDimLQGMetric.measurable_sphereAvg_left ρ x0).comp
      ((measurable_srcHc p.d).comp measurable_fst)
  have hW1m : Measurable W1 :=
    s10l_measurable_weightedOpen ((i09_close_measurable_epi C).comp measurable_snd)
      continuous_const (fun _ => one_pos) hU'o hcl x0 y0
  have hZrm : Measurable Zr :=
    hW1m.div (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (hSm.sub hpinm)))))
  have hUm : Measurable U :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (hSm.sub ((hGm x0).comp measurable_fst))))
  have hZm : AEMeasurable Z (i09P1 C) := (hUm.mul hZrm).aemeasurable.pow_const pm
  -- the label is `X`
  have hXeq : ∀ ws,
      fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z r m b i neg ws ^ pm = X ws := by
    intro ws
    simp only [hX]
    congr 1
    unfold fineEdgeNorm i09E1pf i09E1
    rw [LSCMetric.toExtMetric_scaleR, Bridges.weightedDistOn_scaleR,
      ← Bridges.weightedDistOn_toFin]
    rfl
  -- pointwise domination at oscillation level `t`
  have hbound : ∀ ws (t : ℝ),
      (∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ws.1 - G x0 ws.1| ≤ t) → X ws ≤ A' t * Z ws := by
    intro ws t ht
    have hw : ∀ x ∈ U', Real.exp (-ξ * G x ws.1) ≤ Real.exp (ξ * t - ξ * G x0 ws.1) * 1 := by
      intro x hx
      have h := ht x (hUball x hx)
      rw [mul_one]
      apply Real.exp_le_exp.mpr
      have h' := neg_abs_le (G x ws.1 - G x0 ws.1)
      nlinarith
    have hmono := ExtMetric.weightedDistOn_mono_weight (i09CloseCode C ws.2).toExtMetric U' hw
      (x0, y0)
    rw [ExtMetric.weightedDistOn_const_mul _ (fun _ => (1 : ℝ)) U' (x0, y0)
      (Real.exp_pos _)] at hmono
    have hc0 := hcpos ρ hρ
    have hrhs : A' t * Z ws = (ENNReal.ofReal (1 * Real.exp (ξ * t)) *
        (U ws * Zr ws)) ^ pm := by
      simp only [hA', hZ, ENNReal.mul_rpow_of_nonneg _ _ hpm0.le]
    rw [hrhs]
    simp only [hX]
    refine ENNReal.rpow_le_rpow ?_ hpm0.le
    refine (ENNReal.div_le_div_right (mul_le_mul' le_rfl hmono) _).trans (le_of_eq ?_)
    simp only [hU, hZr]
    refine s10l_ennreal_rearr _ (Real.exp_pos _).le hc0 (by positivity)
      (mul_pos hc0 (Real.exp_pos _)) ?_
    have hc0' : c ρ ≠ 0 := hc0.ne'
    have hE0 : Real.exp (ξ * (S ws - pin ws)) ≠ 0 := (Real.exp_pos _).ne'
    rw [div_eq_div_iff hc0' (mul_ne_zero hc0' hE0)]
    have key : Real.exp (ξ * pin ws) * Real.exp (ξ * t - ξ * G x0 ws.1) *
        Real.exp (ξ * (S ws - pin ws)) =
          Real.exp (ξ * t) * Real.exp (ξ * (S ws - G x0 ws.1)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination (c ρ) * key
  -- domination by layers
  have hdom : ∀ ws, X ws ≤ A' B * Z ws ∨
      ∃ k, ws ∈ Bad k ∧ X ws ≤ A' (B + ((k : ℝ) + 1)) * Z ws := by
    intro ws
    obtain ⟨T0, hT0⟩ := (isCompact_closedBall x0 (R * ρ)).exists_bound_of_continuousOn
      (((hGc ws.1).sub continuous_const).continuousOn :
        ContinuousOn (fun x => G x ws.1 - G x0 ws.1) (Metric.closedBall x0 (R * ρ)))
    have hex : ∃ k : ℕ, ∀ x ∈ Metric.closedBall x0 (R * ρ),
        |G x ws.1 - G x0 ws.1| ≤ B + k := by
      refine ⟨⌈T0 - B⌉₊, fun x hx => ?_⟩
      have h1 : |G x ws.1 - G x0 ws.1| ≤ T0 := by simpa [Real.norm_eq_abs] using hT0 x hx
      have h2 := Nat.le_ceil (T0 - B)
      linarith
    by_cases h0 : ∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ws.1 - G x0 ws.1| ≤ B
    · exact Or.inl (hbound ws B h0)
    · right
      have hnspec := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h
        apply h0
        intro x hx
        have := hnspec x hx
        rw [h] at this
        simpa using this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hkmin : ¬ ∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ws.1 - G x0 ws.1| ≤ B + k :=
        Nat.find_min hex (by omega)
      refine ⟨k, ?_, ?_⟩
      · push Not at hkmin
        obtain ⟨x, hx, hlt⟩ := hkmin
        exact ⟨x, hx, hlt⟩
      · refine hbound ws _ fun x hx => ?_
        have := hnspec x hx
        rw [hk] at this
        push_cast at this
        linarith
  have hlayer := s10l_layer_bound (i09P1 C) X Z hZm (A' B) (fun k => A' (B + ((k : ℝ) + 1)))
    Bad hdom
  -- the bad events
  have hbad : ∀ k : ℕ, (i09P1 C) (Bad k) ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) := by
    intro k
    have h1 := Measure.le_map_apply (μ := i09P1 C) measurable_fst.aemeasurable
      {w : ℕ → ℝ | ∃ x ∈ Metric.closedBall x0 (R * ρ), B + k < |G x w - G x0 w|}
    have hBk : Bad k = Prod.fst ⁻¹'
        {w : ℕ → ℝ | ∃ x ∈ Metric.closedBall x0 (R * ρ), B + k < |G x w - G x0 w|} := rfl
    rw [hBk]
    rw [s10l_i09P1_fst] at h1
    exact h1.trans (htail ⟨ρ, hρ⟩ G hGc hGW x0 R (k : ℝ) hR0 (Nat.cast_nonneg k))
  -- the Gaussian factor
  have hU4 : ∫⁻ ws, U ws ^ (4 * pm) ∂i09P1 C ≤ M2 := by
    set φ : (ℕ → ℝ) → ℝ := fun w => Real.exp (4 * pm * ξ *
      (HigherDimLQGMetric.sphereAvg (srcHc p.d w) ρ x0 - G x0 w)) with hφ
    have hφm : Measurable φ := Real.measurable_exp.comp (measurable_const.mul
      (((HigherDimLQGMetric.measurable_sphereAvg_left ρ x0).comp (measurable_srcHc p.d)).sub
        (hGm x0)))
    have e : ∀ ws, U ws ^ (4 * pm) = ENNReal.ofReal (φ ws.1) := fun ws => by
      simp only [hU, hφ, hS]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 2
      ring
    simp only [e]
    rw [← lintegral_map (f := fun w => ENNReal.ofReal (φ w)) (ENNReal.measurable_ofReal.comp hφm)
      measurable_fst, s10l_i09P1_fst]
    obtain ⟨hint, hle⟩ := hinc ⟨ρ, hρ⟩ ⟨ρ, hρ⟩ le_rfl x0 G hGc hGm hGW (4 * pm * ξ)
      (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hr2 : (⟨ρ, hρ⟩ : Scale).1 / (⟨ρ, hρ⟩ : Scale).1 = 1 := div_self hρ.ne'
    rw [hr2] at hle
    exact hle
  -- the metric factor (Theorem 11.1(3) on `i09P1 C`)
  have hZr4 : ∫⁻ ws, Zr ws ^ (4 * pm) ∂i09P1 C ≤ M := by
    rw [e4]
    exact hmomz
  have hZ2 : ∫⁻ ws, Z ws ^ (2 : ℝ) ∂i09P1 C ≤ M2 ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    have e : ∀ ws, Z ws ^ (2 : ℝ) =
        (fun ws => U ws ^ (2 * pm)) ws * (fun ws => Zr ws ^ (2 * pm)) ws := by
      intro ws
      simp only [hZ]
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm pm 2]
    simp only [e]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (i09P1 C) Real.HolderConjugate.two_two
      (hUm.aemeasurable.pow_const (2 * pm)) (hZrm.aemeasurable.pow_const (2 * pm))
    have eU : ∀ ws, (U ws ^ (2 * pm)) ^ (2 : ℝ) = U ws ^ (4 * pm) := fun ws => by
      rw [← ENNReal.rpow_mul]; ring_nf
    have eY : ∀ ws, (Zr ws ^ (2 * pm)) ^ (2 : ℝ) = Zr ws ^ (4 * pm) := fun ws => by
      rw [← ENNReal.rpow_mul]; ring_nf
    simp only [eU, eY] at hcs
    refine hcs.trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow hU4 (by norm_num))
      (ENNReal.rpow_le_rpow hZr4 (by norm_num))
  rw [lintegral_congr hXeq]
  refine hlayer.trans ?_
  rw [hCm]
  refine mul_le_mul' (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
    (ENNReal.rpow_le_rpow hZ2 (by norm_num))
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbad k) (by norm_num))

/-- **`SrcMeshPinFreeG C` for every source coupling**, with the tight profile, from the transfer
bundle and `UniformEstimates` only. -/
theorem s10l_srcMeshPinFreeG [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) :
    Nonempty (SrcMeshPinFreeG C) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨hτ, hτ5, ha, hdecay⟩ := s10l_constants p.d
  obtain ⟨hc, C₀, hC₀, hprof⟩ := s10l_srcProfile_fields est hε C.φ C.mono
  obtain ⟨pm, hpm, Cm, hCm, hmomY⟩ := s10l_srcFineMoment H est hε C
  obtain ⟨Cinv, hCinv, hmom⟩ := s10l_srcHmom hd H est hε C ha
  exact ⟨{ Q := Q p, τ := 1 / 10, a := 10 * ((p.d : ℝ) + 1), C₀ := C₀, Cprof := 1
           hQ := H.hQ, hτ := hτ, hτ5 := hτ5, ha := ha, hdecay := hdecay, hC₀ := hC₀
           hCprof := le_rfl, c := s10lProfile p (ε ∘ C.φ), hc := hc, hprof := hprof
           pm := pm, hpm := hpm, Cm := Cm, hCm := hCm
           hYm := s10l_srcFineEdgeMeas C _, hmomY := hmomY
           R := sepR p.d, hind := srcMeshPinFree_hind C H hε _
           Cinv := Cinv, hCinv := hCinv, Lm := 0
           hY := fun z r ℓ v => (((aemeasurable_const (b := (ENNReal.ofReal _))).div
             (s10l_srcShellMeas H hε C z r ℓ v)).pow_const _)
           hmom := fun z r hr ℓ _ v => hmom z r hr ℓ v
           hinv := s10l_srcHinv hd H est hε C }⟩

/-- **The guarded pin-free bundle on every source coupling**, in exactly the form
`asm5_srcReplicaMixedBound_of_pinFreeG` consumes. -/
theorem s10l_srcMeshPinFreeG_all (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) :
    ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
      (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      Nonempty (SrcMeshPinFreeG C) :=
  fun _ hε _ _ C => s10l_srcMeshPinFreeG H est hε C

/-- **ASM-5's field 3 (`srcReplicaMixedBound`)** in exactly its form, from the transfer bundle and
`UniformEstimates` only. -/
theorem s10l_asm5_srcReplicaMixedBoundG_full (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) :
    ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
      (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
      FullMixedEventBoundOn RatDyadic
        (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) :=
  asm5_srcReplicaMixedBound_of_pinFreeG p H (s10l_srcMeshPinFreeG_all p H est)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_edge_limit_moment
#print axioms PositiveQMetric.S14.s10l_srcShellMeas
#print axioms PositiveQMetric.S14.s10l_srcFineEdgeMeas
#print axioms PositiveQMetric.S14.s10l_srcUpperMomentC
#print axioms PositiveQMetric.S14.s10l_srcFineMoment
#print axioms PositiveQMetric.S14.s10l_srcMeshPinFreeG
#print axioms PositiveQMetric.S14.s10l_srcMeshPinFreeG_all
#print axioms PositiveQMetric.S14.s10l_asm5_srcReplicaMixedBoundG_full
