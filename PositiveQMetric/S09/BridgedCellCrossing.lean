import PositiveQMetric.S09.BridgedCellScaling
import PositiveQMetric.S05.B_SharpAssembly

/-!
# Lemma 5.2 at the scale of a cell: block-uniform inverse-crossing moments (bridged, SV-09.13/17)

The scaling/stationarity adapter for §5. Fix a reference model: the canonical white noise
`coordLim (coordBasis d)` on `(Coord, stdP)` with a full family of sharp versions `refSharp`
(`exists_sharpVersion`), and its low crossing quantiles `refQuantile`. §5's
`crossing_inverse_moment_sharp` bounds the inverse-crossing moments of the reference model at every
depth. The rescaled fine field around any point of the split coordinates is a sharp field at depth
`n − K` of a white noise (`cellFineField_isSharpVersion`), hence has the law of the reference field at
depth `n − K` (HigherDimLFPP's `IsBandVersion.identDistrib_comp`). So
`cell_inverse_crossing_moment`: one constant `Mmom`, chosen before the split basis, the cell point and
all depths, bounds `E[(C_{n−K}/across(rescaled fine field))^s]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLQGMetric.DGZ (acrossDist measurable_acrossDist)
open scoped NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The reference sharp family. -/
def refSharp (Kn : NoiseKernel d) (k : ℝ≥0) : Space d → Coord → ℝ :=
  Classical.choose (exists_sharpVersion (isWhiteNoise_canonical (d := d)) Kn k)

theorem refSharp_spec (Kn : NoiseKernel d) (k : ℝ≥0) :
    IsSharpVersion stdP (coordLim (coordBasis d)) Kn k (refSharp Kn k) :=
  Classical.choose_spec (exists_sharpVersion (isWhiteNoise_canonical (d := d)) Kn k)

/-- The reference low crossing quantiles (§5), defining the crossing envelope. -/
def refQuantile (Kn : NoiseKernel d) (xi p₀ : ℝ) (R : ℕ) : ℕ → ℝ :=
  lowCrossingQuantile stdP (sharpX (refSharp_spec Kn)) xi p₀ R

/-- The rescaled fine field around `x₀` at a split configuration, as a continuous map. -/
def cellFineMap (w : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d) (n K : ℕ) (x₀ : Space d)
    (p : Coord × Coord) : C(Space d, ℝ) :=
  ⟨fun y => splitFineField w Kn n K (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y) p,
    ((coordField w (sharpKernelMap Kn n) (splitEquiv.symm p)).continuous.sub
      (coordField w (sharpKernelMap Kn K) (splitEquiv.symm p)).continuous).comp
      (continuous_const.add (continuous_const_smul _))⟩

/-- **Lemma 5.2 at cell scale.** -/
theorem cell_inverse_crossing_moment [NeZero d] (Kn : NoiseKernel d) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0) {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {theta : ℝ≥0∞} (htheta : theta ≤ 1)
    (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : HigherDimLFPP.DGZ.cbox z ρo ⊆ HigherDimLFPP.DGZ.obox (0 : Space d) M) (chiA eta : ℝ)
    {s : ℝ} (hs : 0 < s) :
    ∃ Mmom : ℝ, 0 < Mmom ∧ ∀ {w : ℕ → WhiteNoiseIndex d} (_ : Orthonormal ℝ w)
      (_ : HasCoordExpansion w) {n K : ℕ} (_ : K ≤ n) (x₀ : Space d),
      Integrable (fun p => (crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) /
        acrossDist xi (cellFineMap w Kn n K x₀ p) z ρo ρi) ^ s) (stdP.prod stdP) ∧
      (∫ p, (crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) /
        acrossDist xi (cellFineMap w Kn n K x₀ p) z ρo ρi) ^ s ∂(stdP.prod stdP)) ≤ Mmom := by
  obtain ⟨Mmom, hMpos, hmom⟩ := crossing_inverse_moment_sharp stdP isWhiteNoise_canonical Kn
    (refSharp_spec Kn) hK hxi hR hp₀ hp₁ htheta hcount hsmall hM z hρi hρ hA chiA eta hs
  refine ⟨Mmom, hMpos, fun {w} hw hws {n K} hKn x₀ => ?_⟩
  set c : ℝ := crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) with hc
  let Gf : (Space d → ℝ) → ℝ := fun φ => (c / acrossDist xi φ z ρo ρi) ^ s
  have hGm : Measurable fun f : C(Space d, ℝ) => Gf f := by
    have hm : Measurable (fun φ : C(Space d, ℝ) => acrossDist xi φ z ρo ρi) :=
      measurable_acrossDist (fun φ => φ.continuous) (fun y => ContinuousMap.measurable_eval y)
        xi z _ _
    exact (measurable_const.div hm).pow_const s
  have hours := cellFineField_isSharpVersion hw hws Kn hKn x₀
  have href := refSharp_spec Kn ((n - K : ℕ) : ℝ≥0)
  have hid := HigherDimLFPP.IsBandVersion.identDistrib_comp hours href
    (isWhiteNoise_comp (isWhiteNoise_splitNoise hw hws) (MeasurePreserving.id _) |>.comp_simL2
      (LinearIsometryEquiv.refl ℝ (Space d)) x₀ (Real.rpow_pos_of_pos two_pos (-(K : ℝ))))
    isWhiteNoise_canonical hGm
  obtain ⟨hint, hbd⟩ := hmom (n - K)
  have e1 : (fun p : Coord × Coord => Gf fun y =>
      splitFineField w Kn n K (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y) p) =
      fun p => (c / acrossDist xi (cellFineMap w Kn n K x₀ p) z ρo ρi) ^ s := rfl
  have e2 : (fun ω : Coord => Gf fun y => refSharp Kn ((n - K : ℕ) : ℝ≥0) y ω) =
      fun ω => (crossingEnvelope (lowCrossingQuantile stdP (sharpX (refSharp_spec Kn)) xi p₀ R)
        (chiA - eta) (n - K) / acrossDist xi (sharpX (refSharp_spec Kn) (n - K) ω) z ρo ρi) ^ s :=
    rfl
  rw [e1, e2] at hid
  exact ⟨hid.integrable_iff.2 hint, (hid.integral_eq).trans_le hbd⟩

end PositiveQMetric

#print axioms PositiveQMetric.cell_inverse_crossing_moment
