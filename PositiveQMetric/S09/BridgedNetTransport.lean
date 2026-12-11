import PositiveQMetric.S09.BridgedNetCurve
import PositiveQMetric.S09.BridgedConvKernel
import PositiveQMetric.S09.BridgedCellCrossing
import PositiveQMetric.S09.BridgedConvCanonical

/-!
# Transport of Proposition 8.2 from the reference space (bridged)

§8's `proposition_8_2_net_actual` holds on every probability space, but its constants are chosen after
the space. To use it at every cell with the **same** constants, it is applied once on the reference space
`(Coord, stdP)` with the canonical white noise, and pulled back along the coordinate map of any white
noise `W` on any space:

* `wnCoordMap W ω = (W(e_i)(ω))_i` (`e = coordBasis d`), measure preserving onto `stdP`
  (`measurePreserving_wnCoordMap`, by HigherDimLFPP's law transfer `IsWhiteNoise.map_eq`), and
  `coordLim e g ∘ wnCoordMap W = W g` a.s. (`ae_coordLim_wnCoordMap`);
* `refFine`: a fine version of the canonical white noise; its convolution field read at
  `wnCoordMap W ω` is a version of `W ∘ qₙ` (`ae_refX_wnCoordMap`), and a.s. equal, as a continuous
  field, to any continuous version of `W ∘ qₙ` (`ae_refX_wnCoordMap_eq`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The coordinate map of a white noise in the reference basis. -/
def wnCoordMap {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ) (ω : Ω) : Coord :=
  fun i => W (coordBasis d i) ω

theorem measurable_wnCoordMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) : Measurable (wnCoordMap W) :=
  measurable_pi_iff.2 fun i => hW.measurable _

/-- **The coordinate map of a white noise is measure preserving onto `stdP`.** -/
theorem measurePreserving_wnCoordMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    MeasurePreserving (wnCoordMap W) P stdP := by
  refine ⟨measurable_wnCoordMap hW, ?_⟩
  have h := hW.map_eq (isWhiteNoise_canonical (d := d)) (coordBasis d)
  have hid : (fun (y : Coord) (i : ℕ) => coordLim (coordBasis d) (coordBasis d i) y) = id := by
    funext y j
    exact coordLim_basis orthonormal_coordBasis j y
  rw [hid, Measure.map_id] at h
  exact h

/-- The canonical white noise read at the coordinate map is the white noise itself, a.s. -/
theorem ae_coordLim_wnCoordMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (g : WhiteNoiseIndex d) :
    (fun ω => coordLim (coordBasis d) g (wnCoordMap W ω)) =ᵐ[P] W g :=
  ae_coordLim_eq hW hasCoordExpansion_coordBasis g

/-- A fine version of the canonical white noise (cutoff `1`). -/
def refFine [NeZero d] (Kn : NoiseKernel d) : Coord → Distribution d :=
  Classical.choose (S01.exists_fineVersion (isWhiteNoise_canonical (d := d)) Kn ⟨1, zero_lt_one⟩)

theorem refFine_spec [NeZero d] (Kn : NoiseKernel d) :
    IsFineVersion stdP (coordLim (coordBasis d)) Kn ⟨1, zero_lt_one⟩ (refFine Kn) :=
  Classical.choose_spec
    (S01.exists_fineVersion (isWhiteNoise_canonical (d := d)) Kn ⟨1, zero_lt_one⟩)

/-- **The reference convolution field, pulled back, is a version of `W ∘ qₙ`.** -/
theorem ae_refX_wnCoordMap [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    (ρ : Mollifier d) (n : ℕ) (x : Space d) :
    (fun ω => srcX ρ (refFine Kn) n (wnCoordMap W ω) x) =ᵐ[P] W (convKernelMap Kn ρ n x) := by
  have href := convKernel_version Kn (refFine_spec Kn) ρ n x
  have hcomp := (measurePreserving_wnCoordMap hW).quasiMeasurePreserving.ae_eq_comp href
  exact hcomp.trans (ae_coordLim_wnCoordMap hW _)

/-- **Pathwise identification.** Any field continuous in space whose values are versions of
`W ∘ qₙ` is a.s. equal, at every point, to the pulled-back reference convolution field. -/
theorem ae_refX_wnCoordMap_eq [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    (ρ : Mollifier d) (n : ℕ) {Xf : Ω → Space d → ℝ} (hXc : ∀ ω, Continuous (Xf ω))
    (hXv : ∀ x, (fun ω => Xf ω x) =ᵐ[P] W (convKernelMap Kn ρ n x)) :
    ∀ᵐ ω ∂P, ∀ x, srcX ρ (refFine Kn) n (wnCoordMap W ω) x = Xf ω x := by
  have hall : ∀ᵐ ω ∂P, ∀ x ∈ coordDense d,
      srcX ρ (refFine Kn) n (wnCoordMap W ω) x = Xf ω x := by
    rw [ae_ball_iff (coordDense_countable (d := d))]
    intro x _
    filter_upwards [ae_refX_wnCoordMap hW Kn ρ n x, hXv x] with ω h1 h2
    rw [h1, h2]
  filter_upwards [hall] with ω hω
  have heq : EqOn (srcX ρ (refFine Kn) n (wnCoordMap W ω) : Space d → ℝ) (Xf ω) (coordDense d) :=
    fun x hx => hω x hx
  intro x
  exact congrFun ((srcX ρ (refFine Kn) n (wnCoordMap W ω)).continuous.ext_on
    (coordDense_dense (d := d)) (hXc ω) heq) x

end PositiveQMetric

#print axioms PositiveQMetric.measurePreserving_wnCoordMap
#print axioms PositiveQMetric.ae_refX_wnCoordMap
#print axioms PositiveQMetric.ae_refX_wnCoordMap_eq
