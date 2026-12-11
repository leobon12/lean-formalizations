import MinkowskiContent.Transfer.Good
import MinkowskiContent.Endgame.Gmc
import LBMHigherDim.GMC.FirstMoment
import HigherDimLQGMetric.WNSplit.LawUnique
import HigherDimLQGMetric.Field.LGFPlusCont

/-!
# Law transfer (packet MA-8): from one probability space to every probability space

Blueprint A §A14.5 steps (3)–(4).

* `ae_normalize_mem_of_ae` (step (3)): a Borel property of the normalized field `h − h₁(0)` that holds almost surely
  for ONE whole-space LGF holds almost surely for EVERY whole-space LGF on every probability space (`Ω : Type`), because
  the laws of the normalized fields coincide (HigherDimLQGMetric's `normalizedLawUnique`).
* `ae_content_of_ae_normalize_mem` (step (4)): if `h − h₁(0)` lies a.s. in the good set `goodFieldSet D γ ξ c`, then
  a.s., for every continuous `f` and every bounded `A` with `µ_{h+f}(∂A) = 0`, the closed- and open-ball contents of `A`
  for `D_{h+f}` are `c µ_{h+f}(A)`, `µ_{h+f} = gmcAddFun γ h f`. Proof: `h = h̄ + a` with `h̄ = h − h₁(0)` and the random
  constant `a = h₁(0)`; `canonGMC γ h = e^{γa} canonGMC γ h̄` (LBM `canonGMC_addConst'`, the sphere averages of `h̄`
  converge a.s.), hence `gmcAddFun γ h f = gmcAddFun γ h̄ (a + f)`; `h + f = h̄ + (a + f)`; the Weyl axiom for the LGF
  `h̄` (one event for all continuous perturbations) gives `D_{h + f} = e^{ξ(a + f)} · D_{h̄}`; and MA-5's
  `det14_gmcAddFun` with `D₀ = D_{h̄}` (a length metric a.s.) and `µ₀ = canonGMC γ h̄` (locally finite for every input).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Transfer

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (HasContent HasOpenContent IsDyadicUnion dyPlane det14_gmcAddFun)

variable {d : ℕ}

/-- The normalization `g ↦ g − g₁(0)` is Borel. -/
theorem measurable_normalize : Measurable fun g : DistRd d => addConst g (-sphereAvg g 1 0) :=
  Measurable.comp (g := fun p : DistRd d × ℝ => addConst p.1 p.2)
    (f := fun g : DistRd d => (g, -sphereAvg g 1 0)) measurable_addConst
    (measurable_id.prodMk (measurable_sphereAvg_left 1 0).neg)

/-- **Law transfer** (blueprint A14.5 (3)): a Borel property of the normalized field `h − h₁(0)` holding almost surely
for one whole-space LGF holds almost surely for every whole-space LGF on every probability space. -/
theorem ae_normalize_mem_of_ae (hd : 2 ≤ d) {G : Set (DistRd d)} (hG : MeasurableSet G)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {h₀ : Ω₀ → DistRd d}
    (hh₀ : IsWholeSpaceLGF h₀ P₀) (h₀G : ∀ᵐ ω ∂P₀, addConst (h₀ ω) (-sphereAvg (h₀ ω) 1 0) ∈ G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) : ∀ᵐ ω ∂P, addConst (h ω) (-sphereAvg (h ω) 1 0) ∈ G := by
  have hlaw := normalizedLawUnique hd P P₀ h h₀ hh hh₀
  have hm : Measurable fun ω => addConst (h ω) (-sphereAvg (h ω) 1 0) :=
    measurable_normalize.comp hh.measurable
  have hm₀ : Measurable fun ω => addConst (h₀ ω) (-sphereAvg (h₀ ω) 1 0) :=
    measurable_normalize.comp hh₀.measurable
  rw [← ae_map_iff hm.aemeasurable (p := (· ∈ G)) hG, hlaw, ae_map_iff hm₀.aemeasurable (p := (· ∈ G)) hG]
  exact h₀G

/-- `gmcAddFun` absorbs additive constants of the field into the perturbation:
`µ_{(g + a) + f} = µ_{g + (a + f)}` whenever the unit-sphere averages of `g` converge. -/
theorem gmcAddFun_addConst (hd : 1 ≤ d) (γ : ℝ) {g : DistRd d} (hg : g ∈ convSet d) (a : ℝ)
    (f : C(Rd d, ℝ)) :
    LBMHigherDim.gmcAddFun γ (addConst g a) f =
      LBMHigherDim.gmcAddFun γ g (ContinuousMap.const (Rd d) a + f) := by
  unfold LBMHigherDim.gmcAddFun
  rw [LBMHigherDim.canonGMC_addConst' γ g (sphereAvg_addConst_of_mem_convSet hd hg) a,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  show ENNReal.ofReal (Real.exp (γ * a)) * ENNReal.ofReal (Real.exp (γ * f x)) =
    ENNReal.ofReal (Real.exp (γ * (a + f x)))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-- **Every probability space, every field, every perturbation** (blueprint A14.5 (4)): if the normalized field lies
almost surely in the good set, then almost surely, for every continuous `f` and every bounded `A` with
`µ_{h+f}(∂A) = 0`, the closed- and open-ball contents of `A` for `D_{h+f}` equal `c µ_{h+f}(A)`. -/
theorem ae_content_of_ae_normalize_mem (hd : 2 ≤ d) {γ ξ Q c : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P)
    (hG : ∀ᵐ ω ∂P, addConst (h ω) (-sphereAvg (h ω) 1 0) ∈ goodFieldSet D γ ξ c) :
    ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A →
      LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
      HasContent (D (addFun (h ω) f)) (γ / ξ) c (LBMHigherDim.gmcAddFun γ (h ω) f) A ∧
        HasOpenContent (D (addFun (h ω) f)) (γ / ξ) c (LBMHigherDim.gmcAddFun γ (h ω) f) A := by
  obtain ⟨hn, hconv⟩ := hh.wns_normalize hd
  have hnL : IsLGFPlusCont (fun ω => addConst (h ω) (-sphereAvg (h ω) 1 0)) P := hn.1.isLGFPlusCont
  filter_upwards [hG, hconv, hD.weyl P _ hnL, hD.length P _ hnL] with ω hωG hωc hωW hωL f A hA hfr
  -- `h ω = g + a` with `g = h ω − (h ω)₁(0)` and `a = (h ω)₁(0)`
  have hhg : h ω = addConst (addConst (h ω) (-sphereAvg (h ω) 1 0)) (sphereAvg (h ω) 1 0) := by
    rw [addConst_addConst, neg_add_cancel, addConst_zero]
  have hfun : addFun (h ω) f = addFun (addConst (h ω) (-sphereAvg (h ω) 1 0))
      (ContinuousMap.const (Rd d) (sphereAvg (h ω) 1 0) + f) := by
    conv_lhs => rw [hhg]
    rw [← addFun_const, addFun_addFun]
  have hmeas : LBMHigherDim.gmcAddFun γ (h ω) f = LBMHigherDim.gmcAddFun γ
      (addConst (h ω) (-sphereAvg (h ω) 1 0)) (ContinuousMap.const (Rd d) (sphereAvg (h ω) 1 0) + f) := by
    conv_lhs => rw [hhg]
    exact gmcAddFun_addConst (by omega) γ hωc _ f
  have := LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ (addConst (h ω) (-sphereAvg (h ω) 1 0))
  rw [hmeas] at hfr ⊢
  rw [hfun]
  exact det14_gmcAddFun hξ hγ hωL hωG.2 hωG.1 _ (hωW _) hA hfr

end MinkowskiContent.Transfer
