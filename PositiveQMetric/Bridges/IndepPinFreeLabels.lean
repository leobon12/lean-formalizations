import PositiveQMetric.Bridges.IndepSiteLabels
import PositiveQMetric.S14.BridgedSrcPinId
import PositiveQMetric.S17.Comparison
import PositiveQMetric.S17.ProfileBounds

/-!
# INDEP-1 round 5: `SrcMeshPinFree.hind` from the pinned labels

PR-SV-14's `SrcMeshPinFree C` (round 6) asks for separated independence of the **pin-free**
labels `fineEdgeNorm (i09E1pf C) ξ (srcGm1 C) c` under `i09P1 C`: the metric is rescaled by
`e^{ξπ}` (`π = srcPinN (noise)`), the coarse fields are the pre-pinned `srcGm1 C`. Round 4 proved
the same independence for the **pinned** labels `fineEdgeNorm (i09E1 C) ξ (pinGm1 C) c`
(`srcMesh_hind_pinned`). The two label families coincide almost surely:

* `srcGm1 C z r m x = pinGm1 C z r m x + π` for every `x`, a.s. (`ae_srcGm1_eq_pinGm1_add`): on
  the source model the pre-pinned coarse point noise is `srcY`, the pinned coarse correction is
  `srcY − H₁(0)` (`S13.srcCorr`), and `H₁(0)` of `srcH` is `π` of the noise coordinates;
* scaling the metric by `e^{ξπ}` and the weight by `e^{-ξπ}` cancel (`weightedDistOn_scaleR`,
  `fineEdgeNorm_scaleR_shift`).

Hence `srcMeshPinFree_hind` gives `SrcMeshPinFree.hind` verbatim with `R = sepR d`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP.Perc (Zd WithinInf)

namespace PositiveQMetric.Bridges

open Assembly S11 S14 Interfaces

/-! ### Scaling the metric of a weighted distance -/

/-- `(l·D).weightedDistOn w U = l · D.weightedDistOn w U` (both comparisons of S17). -/
theorem weightedDistOn_scaleR {X : Type*} (D : ExtMetric X) {l : ℝ} (hl : 0 < l) (w : X → ℝ)
    (U : Set X) (x y : X) :
    (D.scaleR hl).weightedDistOn w U (x, y) = ENNReal.ofReal l * D.weightedDistOn w U (x, y) := by
  have hk : Real.toNNReal l ≠ 0 := (Real.toNNReal_pos.mpr hl).ne'
  have hk' : Real.toNNReal l⁻¹ ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hl)).ne'
  apply le_antisymm
  · exact ExtMetric.weightedDistOn_le_mul_of_dist_le (D := D) (E := D.scaleR hl) hk
      (fun a b => le_of_eq rfl) w U x y
  · have h2 := ExtMetric.weightedDistOn_le_mul_of_dist_le (D := D.scaleR hl) (E := D) hk'
      (fun a b => by
        change D (a, b) ≤ ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l * D (a, b))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hl.le), inv_mul_cancel₀ hl.ne',
          ENNReal.ofReal_one, one_mul]) w U x y
    change D.weightedDistOn w U (x, y) ≤
      ENNReal.ofReal l⁻¹ * (D.scaleR hl).weightedDistOn w U (x, y) at h2
    calc ENNReal.ofReal l * D.weightedDistOn w U (x, y)
        ≤ ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * (D.scaleR hl).weightedDistOn w U (x, y)) := by
          gcongr
      _ = (D.scaleR hl).weightedDistOn w U (x, y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne',
            ENNReal.ofReal_one, one_mul]

/-- **Pin-free labels are pinned labels.** If the coarse field `G` is `G' + π` near the site and the
metric is rescaled by `e^{ξπ}`, the normalized fine edge value is unchanged. -/
theorem fineEdgeNorm_scaleR_shift {d : ℕ} {Ω : Type*} (E : Ω → LSCMetric (Fin d → ℝ))
    (κ : Ω → ℝ) (hκ : ∀ ω, 0 < κ ω) (ξ : ℝ) (G G' : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (π : Ω → ℝ) (c : ℝ → ℝ) (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) (i : Fin d) (neg : Bool)
    (ω : Ω) (hG : ∀ x, G z r m x ω = G' z r m x ω + π ω) (hκπ : κ ω = Real.exp (ξ * π ω)) :
    fineEdgeNorm (fun ω => (E ω).scaleR (hκ ω)) ξ G c z r m a i neg ω =
      fineEdgeNorm E ξ G' c z r m a i neg ω := by
  unfold fineEdgeNorm
  congr 1
  rw [LSCMetric.toExtMetric_scaleR, weightedDistOn_scaleR]
  have hw : (fun y : Fin d → ℝ => Real.exp (-ξ * G z r m (coordEquiv d y) ω)) =
      fun y => Real.exp (-ξ * π ω) * Real.exp (-ξ * G' z r m (coordEquiv d y) ω) := by
    funext y
    rw [hG, ← Real.exp_add]
    ring_nf
  rw [hw, ExtMetric.weightedDistOn_const_mul _ _ _ _ (Real.exp_pos _), ← mul_assoc,
    ← ENNReal.ofReal_mul (hκ ω).le, hκπ, ← Real.exp_add,
    show ξ * π ω + -ξ * π ω = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-! ### The pre-pinned coarse field is the pinned one plus the pin -/

section Source

variable (d : ℕ) [NeZero d]

/-- On the source model, the pre-pinned field is the one realized from the noise coordinates. -/
theorem srcH_eq_srcHc_ae :
    srcH d =ᵐ[srcP] fun ω => srcHc d (fun n => srcNoise d n ω) := by
  refine distribution_ae_eq_of_pairings fun φ => ?_
  have h2 : ∀ᵐ ω ∂srcP, srcHc d (fun n => srcNoise d n ω) φ =
      srcWc d (testNoiseVector (srcKernel d) (smoothPinnedTest φ)) (fun n => srcNoise d n ω) :=
    ae_of_ae_map (measurable_srcNoiseVec d).aemeasurable (srcHc_pairing d φ)
  filter_upwards [srcH_pairing d φ, h2,
    srcWc_ae d (testNoiseVector (srcKernel d) (smoothPinnedTest φ))] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem measurable_coarseDec_eval (s : ℕ) (x : Space d) :
    Measurable fun w : ℕ → ℝ => coarseDec d (encPart d s w) x :=
  (continuous_eval_const x).measurable.comp
    (measurable_coarseDec.comp (continuous_encPart d s).measurable)

/-- **The coarse field identity under the law of the noise coordinates**: the pre-pinned mesh
coarse field at scale `2^{-n} 2^{-m}` is the pinned coarse correction at stage `n + m` plus the pin
`π = srcPinN`, at every point, almost surely. -/
theorem srcNoiseLaw_ae_srcGm (z : Fin d → ℝ) (n m : ℕ) :
    ∀ᵐ w ∂srcNoiseLaw d, ∀ x, srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x w =
      coarseDec d (encPart d (n + m) w) x + srcPinN d w := by
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hspec := srcGm_spec d (srcKernel d) z hr m
  have hb : (1 / 2 : ℝ) ^ n * rscale m = (dyScale (n + m)).1 := by
    simp only [dyScale, rscale, pow_add, one_div]
  -- pointwise identity on the source model
  have hpt : ∀ x, ∀ᵐ ω ∂srcP, srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x
      (fun k => srcNoise d k ω) = coarseDec d (encPart d (n + m) (fun k => srcNoise d k ω)) x +
        srcPinN d (fun k => srcNoise d k ω) := by
    intro x
    have h1 : ∀ᵐ ω ∂srcP, srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x (fun k => srcNoise d k ω) =
        srcWc d (KernelBand.wnsPt (srcKernel d) ((1 / 2 : ℝ) ^ n * rscale m) x)
          (fun k => srcNoise d k ω) :=
      ae_of_ae_map (measurable_srcNoiseVec d).aemeasurable (hspec.2.2 x)
    filter_upwards [h1, srcWc_ae d (KernelBand.wnsPt (srcKernel d) ((1 / 2 : ℝ) ^ n * rscale m) x),
      srcY_ae d (dyScale (n + m)) x, srcH_eq_srcHc_ae d] with ω e1 e2 e3 e4
    have e5 : encPart d (n + m) (fun k => srcNoise d k ω) = coarseEnc (srcCoarse d (n + m) ω) := by
      funext k
      simp only [encPart, srcNoise_encode, srcNoiseVal]
    rw [e1, e2, hb, ← e3, e5, coarseDec_enc]
    show srcY d (dyScale (n + m)) x ω =
      (srcY d (dyScale (n + m)) x ω - S13.srcPin (srcH d) ω) + srcPinN d (fun k => srcNoise d k ω)
    simp only [srcPinN, S13.srcPin, ← e4]
    ring
  -- push to the law of the coordinates, point by point
  have hlaw : ∀ x, ∀ᵐ w ∂srcNoiseLaw d, srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x w =
      coarseDec d (encPart d (n + m) w) x + srcPinN d w := by
    intro x
    have hS : MeasurableSet {w : ℕ → ℝ | srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x w =
        coarseDec d (encPart d (n + m) w) x + srcPinN d w} :=
      measurableSet_eq_fun (hspec.2.1 x)
        ((measurable_coarseDec_eval d (n + m) x).add (measurable_srcPinN d))
    exact (ae_map_iff (measurable_srcNoiseVec d).aemeasurable hS).mpr (hpt x)
  -- every point, by continuity on a countable dense set
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  have hT : ∀ᵐ w ∂srcNoiseLaw d, ∀ x ∈ T, srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x w =
      coarseDec d (encPart d (n + m) w) x + srcPinN d w :=
    (ae_ball_iff hTc).mpr fun x _ => hlaw x
  filter_upwards [hT] with w hw
  have hc1 : Continuous fun x => srcGm d (srcKernel d) z ((1 / 2 : ℝ) ^ n) m x w := hspec.1 w
  have hc2 : Continuous fun x => coarseDec d (encPart d (n + m) w) x + srcPinN d w :=
    (ContinuousMap.continuous _).add continuous_const
  intro x
  exact congrFun (Continuous.ext_on hTd hc1 hc2 fun y hy => hw y hy) x

end Source

/-! ### Transfer to the single-replica law of a source coupling -/

section Coupling

variable {p : Parameters} [NeZero p.d] {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
variable (C : SrcCoupling p ε I2 I8)

/-- The noise coordinate of the single-replica law has the law of the source coordinates. -/
theorem i09P1_map_fst : (i09P1 C).map Prod.fst = srcNoiseLaw p.d := by
  have h := congrArg (Measure.map Prod.fst) C.noiseLim_field_law
  rw [Measure.map_map measurable_fst (C.measurable_noiseLim.prodMk
      C.toPairing.base.measurable_hlim),
    Measure.map_map measurable_fst ((measurable_pi_iff.mpr (srcModel p ε).measurable_noise).prodMk
      (srcModel p ε).measurable_field)] at h
  unfold i09P1
  rw [Measure.map_map (f := fun s => (C.noiseLim s, s)) measurable_fst
    (C.measurable_noiseLim.prodMk measurable_id)]
  exact h

/-- **`srcGm1 = pinGm1 + π`** at every point and level, almost surely under `i09P1 C`. -/
theorem ae_srcGm1_eq_pinGm1_add (z : Fin p.d → ℝ) (n : ℕ) :
    ∀ᵐ ws ∂i09P1 C, ∀ m x, srcGm1 C z ((1 / 2 : ℝ) ^ n) m x ws =
      pinGm1 C z ((1 / 2 : ℝ) ^ n) m x ws + srcPinN p.d ws.1 := by
  have h : ∀ᵐ w ∂srcNoiseLaw p.d, ∀ m x, srcGm p.d (srcKernel p.d) z ((1 / 2 : ℝ) ^ n) m x w =
      coarseDec p.d (encPart p.d (n + m) w) x + srcPinN p.d w :=
    ae_all_iff.mpr fun m => srcNoiseLaw_ae_srcGm p.d z n m
  rw [← i09P1_map_fst C] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with ws hws m x
  simp only [srcGm1, pinGm1, radIdx_pow]
  exact hws m x

/-- **The pin-free labels are the pinned labels**, almost surely, at every site and level. -/
theorem ae_pinFree_label (z : Fin p.d → ℝ) (n : ℕ) (c : ℝ → ℝ) :
    ∀ᵐ ws ∂i09P1 C, ∀ m b i neg,
      fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z ((1 / 2 : ℝ) ^ n) m b i neg ws =
        fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c z ((1 / 2 : ℝ) ^ n) m b i neg ws := by
  filter_upwards [ae_srcGm1_eq_pinGm1_add C z n] with ws hws m b i neg
  exact fineEdgeNorm_scaleR_shift (i09E1 C) (fun ws => pinScale p ws.1)
    (fun ws => pinScale_pos p ws.1) p.ξ.1 (srcGm1 C) (pinGm1 C) (fun ws => srcPinN p.d ws.1) c z
    _ m b i neg ws (hws m) rfl

/-- **`SrcMeshPinFree.hind`, verbatim, with `R = sepR d`.** For every source coupling and every
profile `c`, the bad good-label and bad nice-label events of the pin-free labels at pairwise
`R`-separated sites are mutually independent under `i09P1 C`, on rational annuli. Inputs:
`XferS11Inputs p` (through the coupling's good event, as in `srcMesh_hind_pinned`) and the
cutoff sequence. -/
theorem srcMeshPinFree_hind (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (c : ℝ → ℝ) :
    ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence (i09P1 C)
        (fun b => (literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z r m b)ᶜ)
        (sepR p.d) ∧
      SeparatedLabelIndependence (i09P1 C)
        (fun b => (niceEvent (literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z r)
          m b)ᶜ) (sepR p.d) := by
  intro T z r hA m
  obtain ⟨h1, h2⟩ := srcMesh_hind_pinned C H hε c T z r hA m
  obtain ⟨-, n, rfl⟩ := hA
  have hlab := ae_pinFree_label C z n c
  have hY : ∀ᵐ ws ∂i09P1 C,
      (fun z' r' m' b i neg => fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c z' r' m' b i neg ws)
        z ((1 / 2 : ℝ) ^ n) =
      (fun z' r' m' b i neg => fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c z' r' m' b i neg ws)
        z ((1 / 2 : ℝ) ^ n) := by
    filter_upwards [hlab] with ws hws
    funext m' b i neg
    exact hws m' b i neg
  have hgood : ∀ᵐ ws ∂i09P1 C, ∀ m' w,
      (ws ∈ literalGood (fineEdgeNorm (i09E1pf C) p.ξ.1 (srcGm1 C) c) T z ((1 / 2 : ℝ) ^ n) m' w ↔
        ws ∈ literalGood (fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c) T z ((1 / 2 : ℝ) ^ n) m' w) := by
    filter_upwards [hlab] with ws hws m' w
    simp only [literalGood, mem_ofPred_eq, hws]
  constructor
  · intro S hS
    refine iIndepSet_of_ae_eq (h1 S hS) fun b => ?_
    filter_upwards [hgood] with ws hws
    exact propext (not_congr (hws m b.1))
  · intro S hS
    refine iIndepSet_of_ae_eq (h2 S hS) fun b => ?_
    filter_upwards [hgood] with ws hws
    refine propext (not_congr ?_)
    rw [niceEvent_eq', niceEvent_eq']
    simp only [mem_inter_iff, mem_iInter, mem_union, hws]

end Coupling

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.weightedDistOn_scaleR
#print axioms PositiveQMetric.Bridges.srcNoiseLaw_ae_srcGm
#print axioms PositiveQMetric.Bridges.ae_pinFree_label
#print axioms PositiveQMetric.Bridges.srcMeshPinFree_hind
