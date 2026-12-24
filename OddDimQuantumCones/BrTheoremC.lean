import OddDimQuantumCones.BrCone
import OddDimQuantumCones.Frozen.IsQuantumCone
import GMCTilings.Cone.Spherical
import GMCTilings.Cone.LevelAverage
import GMCTilings.Frozen.ConeRadialLawIsProbability
import GMCTilings.Frozen.EqConeRadialLawOfIsFirstPassageLimit
import LBMHigherDim.Cone.TheoremD
import LBMHigherDim.Cone.RadialTwo
import LBMHigherDim.Frozen.CopyMeasurableConeMap
import LBMHigherDim.Frozen.IsAlphaQuantumConeOfMapEq
import HigherDimLQGMetric.Frozen.NormLGFLawSpec

/-!
# Proof of Theorem C

The local limit of the field at the first passage is the β-quantum cone. The convergence is `LBMHigherDim.tendsto_tvDist_zoom`,
transferred to Definition 2.1 by `isAlphaQuantumCone_of_isQuantumCone`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace OddDimQuantumCones.Br

open HigherDimLQGMetric

/-- The convergence in total variation on the ball `B(0, R)`. -/
theorem theoremC_tendsto_part (d : ℕ) (hodd : Odd d) (hd : 2 < d) {γ : ℝ} (hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) (z : HigherDimLFPP.Rd d) (R : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {hs : Ω' → DistRd d} (hcone : IsQuantumCone hodd hd hγ hβ hs P') :
    Tendsto (fun b : ℝ => LBMHigherDim.tvDist
      (P.map fun ω => restrictTo (LBMHigherDim.ballOpens d R)
        (LBMHigherDim.zoomField (GMCTilings.coupling d γ) β z
          (LBMHigherDim.zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω)))
      (P'.map fun ω => restrictTo (LBMHigherDim.ballOpens d R) (hs ω))) atTop (𝓝 0) :=
  LBMHigherDim.tendsto_tvDist_zoom (by omega) (sub_pos.2 hβ) z R hh (isAlphaQuantumCone_of_isQuantumCone hcone)

section ZoomMeasurable

open LBMHigherDim GMCTilings GMCTilings.Cone

/-- The field seen from the first passage, restricted to `B(0, R)`, is a measurable function of `ω` up to a null set. -/
theorem aemeasurable_zoom {d : ℕ} (hd2 : 2 ≤ d) {Q β : ℝ} (hκ : 0 < Q - β) (z : HigherDimLFPP.Rd d) (R : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) (b : ℝ) :
    AEMeasurable (fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω))) P := by
  have hd1 : 1 ≤ d := by omega
  have hW : IsWholeSpaceLGF h P := hh.1
  have hn := hW.isNormalizedLGF_normAt hd2 z
  have hglaw : P.map (fun ω => normAt z (h ω)) = normLGFLaw d := hn.map_eq_normLGFLaw hd2
  have hgm : Measurable fun ω => normAt z (h ω) := hn.1.measurable
  have hgood : ∀ᵐ ω ∂P, IsRegularField (normAt z (h ω)) ∧ sphereAvg (normAt z (h ω)) 1 0 = 0 ∧
      IsSublinear (radialPath (normAt z (h ω))) := by
    have := ae_good_two_le (d := d) hd2
    rw [← hglaw] at this
    exact ae_of_ae_map hgm.aemeasurable this
  have hconv := hW.ae_continuousOn_sphereAvg hd2
  let Φ : C(ℝ, ℝ) × DistRd d → DistOn (ballOpens d R) := fun p => restrictTo (ballOpens d R) (coneMap β p)
  have hΦm : Measurable Φ := (measurable_restrictTo _).comp (measurable_coneMap β)
  have hpm : AEMeasurable (fun f : DistRd d => (radialPath f, sphericalPart f)) (P.map fun ω => normAt z (h ω)) := by
    rw [hglaw]; exact (aemeasurable_radialPath hd2).prodMk measurable_sphericalPart.aemeasurable
  have hpairm : AEMeasurable (fun ω => (radialPath (normAt z (h ω)), sphericalPart (normAt z (h ω)))) P :=
    hpm.comp_aemeasurable hgm.aemeasurable
  have hmove := measurable_moveMap (d := d) hκ b
  have hae : (fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω))) =ᵐ[P]
      (Φ ∘ moveMap (Q - β) b) ∘ fun ω => (radialPath (normAt z (h ω)), sphericalPart (normAt z (h ω))) := by
    filter_upwards [hgood, hconv] with ω hg hc
    have := (zoomField_zoomPassage_eq hd1 hκ z (h ω) (fun r hr => ⟨_, hc.1 r hr z⟩) hg.1 hg.2.2 b).2
    simp only [Function.comp_apply, Φ]
    rw [this]
  exact ((hΦm.comp hmove).comp_aemeasurable hpairm).congr hae.symm

end ZoomMeasurable

/-- **Theorem C**: a β-quantum cone exists, and the field at the first passage converges to it in total variation on every
ball. -/
theorem theoremC (d : ℕ) (hodd : Odd d) (hd : 2 < d) {γ : ℝ} (hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (hs : Ω' → DistRd d),
      IsQuantumCone hodd hd hγ hβ hs P') ∧
    ∀ (z : HigherDimLFPP.Rd d) (R : ℝ), 0 < R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
        IsNormalizedLGF h P →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {hs : Ω' → DistRd d},
        IsQuantumCone hodd hd hγ hβ hs P' →
        (∀ b : ℝ, AEMeasurable (fun ω => restrictTo (LBMHigherDim.ballOpens d R)
          (LBMHigherDim.zoomField (GMCTilings.coupling d γ) β z
            (LBMHigherDim.zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω))) P) ∧
        Tendsto (fun b : ℝ => LBMHigherDim.tvDist
          (P.map fun ω => restrictTo (LBMHigherDim.ballOpens d R)
            (LBMHigherDim.zoomField (GMCTilings.coupling d γ) β z
              (LBMHigherDim.zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω)))
          (P'.map fun ω => restrictTo (LBMHigherDim.ballOpens d R) (hs ω))) atTop (𝓝 0) :=
  ⟨exists_isQuantumCone d hodd hd hγ hβ, fun z R _ _ _ _ _ _ hh _ _ _ _ _ hcone =>
    ⟨fun b => aemeasurable_zoom (by omega) (sub_pos.2 hβ) z R hh b,
      theoremC_tendsto_part d hodd hd hγ hβ z R hh hcone⟩⟩

end OddDimQuantumCones.Br
