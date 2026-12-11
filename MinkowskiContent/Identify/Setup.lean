import MinkowskiContent.Field.Coupling
import GMCTilings.GMC.Det

/-!
# Identification of the chaos with LBM's canonical GMC: the pathwise set-up (packet MC-7)

Blueprint A §A14.3 (= blueprint C §C.10.ID). White noise `W` on `(Ω, P)`, `h = lgfReal P W`, `h̄ = hbar P W`,
`X = fieldX P W` (scales `(0,1)`), `X_t = coarseC P W t` (the band `(e^{-t}, 1)`), `X^{<e^{-t}} = fineX P W t`,
`c₁ = coarsePtC P W 1`, `F = couplingF P W` (MA-1: `h̄ = X + F` for every `ω`).

The normalization `h₁(0)` of `h̄` mixes all scales; its only fine-scale part is the random constant
`X₁(0) = xAvg P W` (the unit-sphere average of `X` at `0`). Writing `D = c₁ − c₁(0)` (`cDiff`, scales `≥ 1`) and
`G = D − D₁(0)` (`gShift`), on the a.s. event `goodSet` where `h₁(0)` is a genuine limit:

* `F = G − X₁(0)` (`couplingF_eq`), with `G` measurable for every `𝓕_t`, `t ≥ 0`;
* `⟨h̄, φ⟩ = ⟨X^{<e^{-t}}, φ⟩ + ∫ φ (X_t + G) − X₁(0) ∫ φ` for every test function (`hbar_apply_eq`);
* for the mollifier `ρ_{δ,x}` of GMCTilings: `gmcDens γ h̄ δ x = e^{γ ⟨X^{<e^{-t}}, ρ_{δ,x}⟩} · gmcDens γ (X_t + G) δ x
  · e^{−γ X₁(0)}` (`gmcDens_hbar_eq`);
* `X₁(0) = (X^{<e^{-t}})₁(0) + (X_t)₁(0)` (`tendsto_sphereAvgSeq_fineX`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp sphereAvg sphereAvgSeq unitSphereProb)
open ConformalDimension.Field (lgfReal)
open ConformalDimension.Chaos (hbar)
open MinkowskiContent.Field
open GMCTilings (mollField mollTest gmcDens gmcInt gmcConst)

namespace MinkowskiContent.Identify

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Definitions -/

/-- **`X₁(0)`**: the unit-sphere average of the fine field `X` at `0`. -/
def xAvg [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : ℝ := sphereAvg (fieldX P W ω) 1 0

/-- `D = c₁ − c₁(0)`: the coarse point field pinned at `0` (noise of scales `≥ 1` only). -/
def cDiff (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  coarsePtC P W 1 ω - ContinuousMap.const (Rd d) (coarsePt P W 1 0 ω)

/-- `G = D − D₁(0) = c₁ − (c₁)₁(0)`. -/
def gShift (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  cDiff P W ω - ContinuousMap.const (Rd d) (sphereAvg (ofCont (cDiff P W ω)) 1 0)

/-- `X_t + G`: the `𝓕_t`-measurable part of `h̄` up to the constant `X₁(0)`. -/
def cShift (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  coarseC P W t ω + gShift P W ω

/-- The event where the unit-sphere average `h₁(0)` of `h = lgfReal P W` is a genuine limit. -/
def goodSet [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) : Set Ω :=
  {ω | ∃ a, Tendsto (sphereAvgSeq (lgfReal P W ω) 1 0) atTop (𝓝 a)}

/-! ## Elementary identities -/

theorem sphereAvg_ofCont_one_zero (g : C(Rd d, ℝ)) :
    sphereAvg (ofCont g) 1 0 = ∫ u, g u ∂(unitSphereProb d) := by
  rw [HigherDimLQGMetric.sphereAvg_ofCont]
  simp only [zero_add, one_smul]

theorem tendsto_sphereAvgSeq_ofCont_one_zero (g : C(Rd d, ℝ)) :
    Tendsto (sphereAvgSeq (ofCont g) 1 0) atTop (𝓝 (∫ u, g u ∂(unitSphereProb d))) := by
  have h := HigherDimLQGMetric.tendsto_sphereAvgSeq_ofCont g 1 (0 : Rd d)
  simpa only [zero_add, one_smul] using h

theorem gShift_apply (hd : 1 ≤ d) (ω : Ω) (x : Rd d) :
    gShift P W ω x = coarsePt P W 1 x ω - ∫ u, coarsePt P W 1 u ω ∂(unitSphereProb d) := by
  have := HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (d := d) hd
  have hc : Continuous fun u => coarsePt P W 1 u ω := continuous_coarsePt 1 ω
  rw [gShift, ContinuousMap.sub_apply, ContinuousMap.const_apply, sphereAvg_ofCont_one_zero]
  simp only [cDiff, ContinuousMap.sub_apply, ContinuousMap.const_apply, coarsePtC_apply]
  rw [integral_sub (HigherDimLQGMetric.integrable_unitSphereProb_of_continuous hc) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  ring

theorem cShift_apply (ω : Ω) (t : ℝ) (x : Rd d) :
    cShift P W t ω x = ConformalDimension.Chaos.bandField P W t x ω + gShift P W ω x := rfl

/-! ## The good event -/

theorem ae_mem_goodSet [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) : ∀ᵐ ω ∂P, ω ∈ goodSet P W :=
  (ConformalDimension.Field.isWholeSpaceLGF_lgfReal hW).ae_exists_tendsto_sphereAvgSeq hd one_pos 0

theorem measurableSet_goodSet [NeZero d] (hW : IsWhiteNoise P W) : MeasurableSet (goodSet P W) :=
  (ConformalDimension.Field.measurable_lgfReal hW)
    (HigherDimLQGMetric.measurableSet_exists_tendsto_sphereAvgSeq 1 0)

theorem tendsto_sphereAvgSeq_fieldX [NeZero d] {ω : Ω} (hω : ω ∈ goodSet P W) :
    Tendsto (sphereAvgSeq (fieldX P W ω) 1 0) atTop
      (𝓝 (sphereAvg (lgfReal P W ω) 1 0 - ∫ u, coarsePt P W 1 u ω ∂(unitSphereProb d))) := by
  have h1 := HigherDimLQGMetric.tendsto_sphereAvgSeq_sphereAvg hω
  have h2 := tendsto_sphereAvgSeq_ofCont_one_zero (coarsePtC P W 1 ω)
  refine (h1.sub h2).congr fun n => ?_
  rw [fieldX, HigherDimLQGMetric.sphereAvgSeq_sub]

/-- On the good event, `X₁(0) = h₁(0) − (c₁)₁(0)`. -/
theorem xAvg_eq [NeZero d] {ω : Ω} (hω : ω ∈ goodSet P W) :
    xAvg P W ω = sphereAvg (lgfReal P W ω) 1 0 - ∫ u, coarsePt P W 1 u ω ∂(unitSphereProb d) :=
  HigherDimLQGMetric.sphereAvg_eq_of_tendsto (tendsto_sphereAvgSeq_fieldX hω)

/-- **`F = G − X₁(0)`** on the good event. -/
theorem couplingF_eq [NeZero d] (hd : 1 ≤ d) {ω : Ω} (hω : ω ∈ goodSet P W) :
    couplingF P W ω = gShift P W ω - ContinuousMap.const (Rd d) (xAvg P W ω) := by
  ext x
  rw [couplingF_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, gShift_apply hd, xAvg_eq hω]
  ring

/-- `X₁(0) = (X^{<e^{-t}})₁(0) + (X_t)₁(0)` on the good event, with convergence of the defining sequence. -/
theorem tendsto_sphereAvgSeq_fineX [NeZero d] {ω : Ω} (hω : ω ∈ goodSet P W) (t : ℝ) :
    Tendsto (sphereAvgSeq (fineX P W t ω) 1 0) atTop
      (𝓝 (xAvg P W ω - ∫ u, coarseC P W t ω u ∂(unitSphereProb d))) := by
  have h1 := tendsto_sphereAvgSeq_fieldX hω
  rw [← xAvg_eq hω] at h1
  have h2 := tendsto_sphereAvgSeq_ofCont_one_zero (coarseC P W t ω)
  refine (h1.sub h2).congr fun n => ?_
  rw [fineX, HigherDimLQGMetric.sphereAvgSeq_sub]

/-- **The pairing decomposition** on the good event: `⟨h̄, φ⟩ = ⟨X^{<e^{-t}}, φ⟩ + ⟨X_t + G, φ⟩ − X₁(0) ∫ φ`. -/
theorem hbar_apply_eq [NeZero d] (hd : 1 ≤ d) {ω : Ω} (hω : ω ∈ goodSet P W) (t : ℝ) (φ : TestRd d) :
    hbar P W ω φ = fineX P W t ω φ + ofCont (cShift P W t ω) φ - xAvg P W ω * ∫ x, φ x := by
  rw [hbar_eq_addFun, couplingF_eq hd hω, addFun, fieldX_eq_addFun t, addFun, cShift,
    HigherDimLQGMetric.ofCont_sub, HigherDimLQGMetric.ofCont_add]
  simp only [add_apply, sub_apply, HigherDimLQGMetric.ofCont_const_apply]
  ring

/-- The mollified field on the good event: `h̄^{(δ)}(x) = (X^{<e^{-t}})^{(δ)}(x) + (X_t + G)^{(δ)}(x) − X₁(0)`. -/
theorem mollField_hbar_eq [NeZero d] (hd : 1 ≤ d) {ω : Ω} (hω : ω ∈ goodSet P W) (t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (x : Rd d) :
    mollField (hbar P W ω) δ x =
      mollField (fineX P W t ω) δ x + mollField (ofCont (cShift P W t ω)) δ x - xAvg P W ω := by
  unfold mollField
  rw [hbar_apply_eq hd hω t, GMCTilings.integral_mollTest hδ, mul_one]

/-- **The density factorization** on the good event. -/
theorem gmcDens_hbar_eq [NeZero d] (hd : 1 ≤ d) {ω : Ω} (hω : ω ∈ goodSet P W) (t γ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (x : Rd d) :
    gmcDens γ (hbar P W ω) δ x = Real.exp (γ * mollField (fineX P W t ω) δ x) *
      gmcDens γ (ofCont (cShift P W t ω)) δ x * Real.exp (-(γ * xAvg P W ω)) := by
  unfold gmcDens
  rw [mollField_hbar_eq hd hω t hδ x]
  have e : γ * (mollField (fineX P W t ω) δ x + mollField (ofCont (cShift P W t ω)) δ x - xAvg P W ω) =
      γ * mollField (fineX P W t ω) δ x + γ * mollField (ofCont (cShift P W t ω)) δ x +
        -(γ * xAvg P W ω) := by ring
  rw [e, Real.exp_add, Real.exp_add]
  ring

/-- `X_t + G − X₁(0) = X_t + F` on the good event. -/
theorem cShift_sub_xAvg [NeZero d] (hd : 1 ≤ d) {ω : Ω} (hω : ω ∈ goodSet P W) (t : ℝ) (x : Rd d) :
    cShift P W t ω x - xAvg P W ω = ConformalDimension.Chaos.bandField P W t x ω + couplingF P W ω x := by
  rw [couplingF_eq hd hω, cShift_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-! ## Measurability -/

theorem measurable_xAvg [NeZero d] (hW : IsWhiteNoise P W) : Measurable (xAvg P W) :=
  HigherDimLQGMetric.Measurable.sphereAvg (measurable_fieldX hW) 1 0

theorem measurable_cDiff : Measurable (cDiff P W) :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    (measurable_coarsePt 1 x).sub (measurable_coarsePt 1 0)

theorem measurable_gShift : Measurable (gShift P W) :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 measurable_cDiff) x).sub
      (HigherDimLQGMetric.Measurable.sphereAvg (HigherDimLQGMetric.Measurable.ofCont measurable_cDiff) 1 0)

theorem measurable_cShift (t : ℝ) : Measurable (cShift P W t) :=
  (measurable_coarseC t).add measurable_gShift

/-- `D = c₁ − c₁(0)` is `𝓕_t`-measurable (`t ≥ 0`). -/
theorem measurable_cDiff_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[filt P W t] (cDiff P W) :=
  (@ContinuousMap.measurable_iff_eval (Rd d) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t) (cDiff P W)).2
    fun x => measurable_coarsePt_sub_filt hW ht x

/-- `G` is `𝓕_t`-measurable (`t ≥ 0`). -/
theorem measurable_gShift_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[filt P W t] (gShift P W) := by
  have hD := measurable_cDiff_filt hW ht
  have hS : Measurable[filt P W t] fun ω => sphereAvg (ofCont (cDiff P W ω)) 1 0 :=
    @HigherDimLQGMetric.Measurable.sphereAvg d Ω (filt P W t) _
      (@HigherDimLQGMetric.Measurable.ofCont d Ω (filt P W t) _ hD) 1 0
  refine (@ContinuousMap.measurable_iff_eval (Rd d) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t) (gShift P W)).2
    fun x => ?_
  have hDx := (@ContinuousMap.measurable_iff_eval (Rd d) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t) (cDiff P W)).1 hD x
  exact hDx.sub hS

/-- **`X_t + G` is `𝓕_t`-measurable** (`t ≥ 0`). -/
theorem measurable_cShift_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[filt P W t] (cShift P W t) :=
  (measurable_coarseC_filt hW le_rfl).add (measurable_gShift_filt hW ht)

end MinkowskiContent.Identify
