import LocalMeasureNonexistence.Shell.Defs
import MinkowskiContent.Field.Scaling
import HigherDimLQGMetric.Field.Affine

/-!
# SH-COC, white-noise side: the scaling identity (5) for `H_W` (packet P-LM-SH-COC)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, (5) l. 125–127 (Lemma 2.1(iv)), l. 210–211 ("reindexing
(8) gives (5); the unmatched term is `F_0(0)`"). Blueprint `LM-A` A11 (white-noise side); plan `planning/PACKETS-LM.md`
card SH-COC.

`H_W = fieldHW P W = lgfReal P W − c₁(0)` (DEF-SHELL), with `c₁ = coarsePt P W 1` the coarse field (scales `≥ 1`).
Write `r = e^{-1}`, `V = simL2 id 0 r` (`(V f)(t, y) = r^{-(d+1)/2} f(t/r, y/r)`) and `W' = W ∘ V = wnScale W r 0`.
Then, as in LM-A §4.7 A11:
* the fine part: `lgfReal = X + c₁ = X^{<r} + X_1 + c₁` for every `ω` (MINK `fieldX`, `fieldX_eq_addFun`), and
  `X^{<r}(r ·) = X[W']` a.s. (MINK `ae_fineShift_eq`, `t = 1`, `z = 0`);
* the coarse part (`ae_coarse_dilate`): a.s., for every `x`,
  `X_1(r x) + c₁(r x) − c₁(0) = c₁[W'](x) − c₁[W'](0) + W(shellVec 0 0)`. For a fixed `x` this is the white-noise
  identity of the vectors `k_{r,1,rx} + wnsPt 1 (rx) − wnsPt 1 0 = V(wnsPt 1 x) − V(wnsPt 1 0) + k_{r,1,0}`
  (`coarseVec_dilate`), which follows from the similarity identity `V(wnsPt b x − wnsPt b x') = wnsPt (rb) (rx) −
  wnsPt (rb) (rx')` (`simL2_wnsPt_sub`, a computation on the explicit representatives `wnsPtRep`, whose
  `θ`-normalizations cancel in the difference) and MINK `wnsPt_exp_sub_wnsPt`. Both sides are continuous in `x`, so the
  identity holds a.s. simultaneously for all `x` (countable dense set).

Headline `ae_fieldHW_dilate` (probe `planning/drafts/PLAN-LM/Probe.lean` l. 325–329).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace LocalMeasureNonexistence.Shell

variable {d : ℕ}

/-! ## The coarse point vectors under the similarity `V` -/

/-- The `θ`-normalizations of `wnsPtRep` cancel in differences:
`wnsPtRep b x − wnsPtRep b x' = 1_{t ≥ b} (K_t(x − y) − K_t(x' − y))`. -/
theorem wnsPtRep_sub_eq_indicator (b : ℝ) (x x' : Rd d) (p : ℝ × Rd d) :
    wnsPtRep b x p - wnsPtRep b x' p =
      (Ici b).indicator (fun t => HigherDimLFPP.scaleKernel (kappa0 d) t (x - p.2)) p.1 -
        (Ici b).indicator (fun t => HigherDimLFPP.scaleKernel (kappa0 d) t (x' - p.2)) p.1 := by
  simp only [wnsPtRep]
  ring

/-- Pointwise similarity identity of the representatives (`r, b > 0`). -/
theorem simFun_wnsPtRep_sub {r : ℝ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (x x' : Rd d) (p : ℝ × Rd d) :
    HigherDimLFPP.simFun (LinearIsometryEquiv.refl ℝ (Rd d)) 0 r (fun q => wnsPtRep b x q - wnsPtRep b x' q) p =
      wnsPtRep (r * b) (r • x) p - wnsPtRep (r * b) (r • x') p := by
  obtain ⟨t, y⟩ := p
  have hO : ∀ v : Rd d, (LinearIsometryEquiv.refl ℝ (Rd d)).symm v = v := fun v => rfl
  simp only [HigherDimLFPP.simFun, HigherDimLFPP.simST, hO, sub_zero]
  rw [wnsPtRep_sub_eq_indicator, wnsPtRep_sub_eq_indicator]
  have hmem : r⁻¹ * t ∈ Ici b ↔ t ∈ Ici (r * b) := by
    simp only [mem_Ici]
    rw [le_inv_mul_iff₀ hr]
  by_cases ht : t ∈ Ici (r * b)
  · have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hr hb) ht
    rw [indicator_of_mem (hmem.2 ht), indicator_of_mem (hmem.2 ht), indicator_of_mem ht, indicator_of_mem ht]
    have e : ∀ z : Rd d, r • z - y = r • (z - r⁻¹ • y) := fun z => by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    simp only
    rw [e x, e x', MinkowskiContent.Field.scaleKernel_smul hr ht0, MinkowskiContent.Field.scaleKernel_smul hr ht0]
    ring
  · rw [indicator_of_notMem (fun h => ht (hmem.1 h)), indicator_of_notMem (fun h => ht (hmem.1 h)),
      indicator_of_notMem ht, indicator_of_notMem ht]
    ring

/-- **Coarse point vectors under similarities**: `V_r(wnsPt b x − wnsPt b x') = wnsPt (r b) (r x) − wnsPt (r b) (r x')`
for `V_r = simL2 id 0 r` (`r, b > 0`). -/
theorem simL2_wnsPt_sub [NeZero d] {r : ℝ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (x x' : Rd d) :
    HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 hr (wnsPt b x - wnsPt b x') =
      wnsPt (r * b) (r • x) - wnsPt (r * b) (r • x') := by
  have hu : ((wnsPt b x - wnsPt b x' : WN d) : ℝ × Rd d → ℝ) =ᵐ[volume]
      fun q => wnsPtRep b x q - wnsPtRep b x' q := by
    filter_upwards [Lp.coeFn_sub (wnsPt b x) (wnsPt b x'), coeFn_wnsPt hb x, coeFn_wnsPt hb x'] with q h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine Lp.ext ?_
  filter_upwards [HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 hr (wnsPt b x - wnsPt b x'),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Rd d)) 0 hr hu,
    Lp.coeFn_sub (wnsPt (r * b) (r • x)) (wnsPt (r * b) (r • x')),
    coeFn_wnsPt (mul_pos hr hb) (r • x), coeFn_wnsPt (mul_pos hr hb) (r • x')] with p h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.sub_apply, h4, h5, simFun_wnsPtRep_sub hr hb]

/-- The shell `F_0` is the band `(e^{-1}, 1)`: `shellVec d 0 x = bandT 1 x`. -/
theorem shellVec_zero_eq_bandT (x : Rd d) : shellVec d 0 x = ConformalDimension.Chaos.bandT 1 x := by
  simp only [shellVec, ConformalDimension.Chaos.bandT, Int.cast_zero, neg_zero, zero_sub, Real.exp_zero, one_smul]

/-- **The coarse vector identity** (`r = e^{-1}`):
`V(wnsPt 1 x) − V(wnsPt 1 0) + shellVec 0 0 = bandT 1 (r x) + wnsPt 1 (r x) − wnsPt 1 0`. -/
theorem coarseVec_dilate [NeZero d] (x : Rd d) :
    HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-1)) (wnsPt 1 x) -
        HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-1)) (wnsPt 1 0) +
          shellVec d 0 0 =
      ConformalDimension.Chaos.bandT 1 (Real.exp (-1) • x) + wnsPt 1 (Real.exp (-1) • x) - wnsPt 1 0 := by
  have h1 := simL2_wnsPt_sub (Real.exp_pos (-1)) one_pos x (0 : Rd d)
  rw [map_sub, mul_one, smul_zero] at h1
  rw [h1, shellVec_zero_eq_bandT,
    ← MinkowskiContent.Field.wnsPt_exp_sub_wnsPt (d := d) zero_le_one (Real.exp (-1) • x),
    ← MinkowskiContent.Field.wnsPt_exp_sub_wnsPt (d := d) zero_le_one 0]
  abel

/-! ## The coarse fields under the dilation -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The coarse part of (5)**: a.s., for every `x` (`r = e^{-1}`, `W' = W ∘ V`),
`X_1(r x) + c₁(r x) − c₁(0) = c₁[W'](x) − c₁[W'](0) + W(shellVec 0 0)`. -/
theorem ae_coarse_dilate [NeZero d] (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ x : Rd d,
      ConformalDimension.Chaos.bandField P W 1 (Real.exp (-1) • x) ω +
          MinkowskiContent.Field.coarsePt P W 1 (Real.exp (-1) • x) ω - MinkowskiContent.Field.coarsePt P W 1 0 ω =
        MinkowskiContent.Field.coarsePt P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-1)) 0) 1 x ω -
          MinkowskiContent.Field.coarsePt P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-1)) 0) 1 0 ω +
            W (shellVec d 0 0) ω := by
  set r : ℝ := Real.exp (-1) with hr_def
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-1)) (0 : Rd d)
  set W' := MinkowskiContent.Field.wnScale W (Real.exp_pos (-1)) (0 : Rd d) with hW'_def
  set V := HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-1)) with hV_def
  have hpt : ∀ x : Rd d, ∀ᵐ ω ∂P,
      ConformalDimension.Chaos.bandField P W 1 (r • x) ω + MinkowskiContent.Field.coarsePt P W 1 (r • x) ω -
          MinkowskiContent.Field.coarsePt P W 1 0 ω =
        MinkowskiContent.Field.coarsePt P W' 1 x ω - MinkowskiContent.Field.coarsePt P W' 1 0 ω +
          W (shellVec d 0 0) ω := fun x => by
    have hW'x : ∀ f : WN d, W' f = W (V f) := fun f => rfl
    filter_upwards [(ConformalDimension.Chaos.isBandField_bandField hW).ae_eq 1 (r • x),
      MinkowskiContent.Field.coarsePt_ae hW one_pos (r • x), MinkowskiContent.Field.coarsePt_ae hW one_pos 0,
      MinkowskiContent.Field.coarsePt_ae hW' one_pos x, MinkowskiContent.Field.coarsePt_ae hW' one_pos 0,
      hW.add_ae (V (wnsPt 1 x) - V (wnsPt 1 0)) (shellVec d 0 0), hW.sub_ae (V (wnsPt 1 x)) (V (wnsPt 1 0)),
      hW.sub_ae (ConformalDimension.Chaos.bandT 1 (r • x) + wnsPt 1 (r • x)) (wnsPt 1 0),
      hW.add_ae (ConformalDimension.Chaos.bandT 1 (r • x)) (wnsPt 1 (r • x))]
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, h3, h4, h5, hW'x, hW'x, ← h9, ← h8, ← coarseVec_dilate x, h6, h7]
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Rd d)
  have hs : ∀ᵐ ω ∂P, ∀ x ∈ s,
      ConformalDimension.Chaos.bandField P W 1 (r • x) ω + MinkowskiContent.Field.coarsePt P W 1 (r • x) ω -
          MinkowskiContent.Field.coarsePt P W 1 0 ω =
        MinkowskiContent.Field.coarsePt P W' 1 x ω - MinkowskiContent.Field.coarsePt P W' 1 0 ω +
          W (shellVec d 0 0) ω :=
    (ae_ball_iff hsc).2 fun x _ => hpt x
  filter_upwards [hs] with ω hω
  have hf : Continuous fun x : Rd d =>
      ConformalDimension.Chaos.bandField P W 1 (r • x) ω + MinkowskiContent.Field.coarsePt P W 1 (r • x) ω -
        MinkowskiContent.Field.coarsePt P W 1 0 ω :=
    (((MinkowskiContent.Field.continuous_bandField ω).comp
        (continuous_const.prodMk (continuous_const_smul r))).add
      ((MinkowskiContent.Field.continuous_coarsePt 1 ω).comp (continuous_const_smul r))).sub continuous_const
  have hg : Continuous fun x : Rd d =>
      MinkowskiContent.Field.coarsePt P W' 1 x ω - MinkowskiContent.Field.coarsePt P W' 1 0 ω +
        W (shellVec d 0 0) ω :=
    ((MinkowskiContent.Field.continuous_coarsePt 1 ω).sub continuous_const).add continuous_const
  exact fun x => congr_fun (Continuous.ext_on hsd hf hg hω) x

/-! ## The headline -/

/-- **SH-COC headline, white-noise side of (5)** (A11; LM (5) l. 125–127, l. 210–211; probe
`planning/drafts/PLAN-LM/Probe.lean` l. 325–329): `H_W(e^{-1}·) = H_{W∘V}(·) + F_0(0)` a.s., where `W ∘ V` is the white
noise rescaled by `e^{-1}` (whose shells are the shifted shells `F_{n+1}`) and `F_0(0) = W(shellVec d 0 0)`. -/
theorem ae_fieldHW_dilate (hd : 2 ≤ d) [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, affineComp (Real.exp (-1)) 0 (fieldHW P W ω) =
      addConst (fieldHW P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-1)) 0) ω) (W (shellVec d 0 0) ω) := by
  have _ := hd
  have hr : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  set W' := MinkowskiContent.Field.wnScale W (Real.exp_pos (-1)) (0 : Rd d) with hW'_def
  filter_upwards [MinkowskiContent.Field.ae_fineShift_eq hW zero_le_one (0 : Rd d), ae_coarse_dilate hW]
    with ω h1 h2
  have eW : ConformalDimension.Field.lgfReal P W ω =
      addFun (addFun (MinkowskiContent.Field.fineX P W 1 ω) (MinkowskiContent.Field.coarseC P W 1 ω))
        (MinkowskiContent.Field.coarsePtC P W 1 ω) := by
    rw [← MinkowskiContent.Field.fieldX_eq_addFun, addFun, MinkowskiContent.Field.fieldX, sub_add_cancel]
  have eW' : ConformalDimension.Field.lgfReal P W' ω =
      addFun (MinkowskiContent.Field.fieldX P W' ω) (MinkowskiContent.Field.coarsePtC P W' 1 ω) := by
    rw [addFun, MinkowskiContent.Field.fieldX, sub_add_cancel]
  have h1' : affineComp (Real.exp (-1)) 0 (MinkowskiContent.Field.fineX P W 1 ω) =
      MinkowskiContent.Field.fieldX P W' ω := h1
  rw [fieldHW, fieldHW, eW, eW', affineComp_addConst hr, affineComp_addFun hr, affineComp_addFun hr, h1',
    addFun_addFun, addConst_addConst, addConst_addFun, addConst_addFun]
  congr 1
  ext x
  have h2x := h2 x
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, affinePt_apply, add_zero, ContinuousMap.const_apply,
    MinkowskiContent.Field.coarseC_apply, MinkowskiContent.Field.coarsePtC_apply]
  linarith

end LocalMeasureNonexistence.Shell
