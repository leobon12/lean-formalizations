import PositiveQMetric.S08.RefCrossOrthActual
import PositiveQMetric.S09.BridgedOrthCells

/-!
# The prescribed-crossing input in a clipped orthant, proved (PR-SV-08, round 4)

PR-SV-09 (round 6b, `S09/BridgedOrth*.lean`) transports §8's orthant Proposition 8.2 to the cells near
faces (`s08_reference_net_orth` → `s08_cell_nets_orth` → `mark_surgery_push`, `conv_active_increment_box`)
and pushes the closed-orthant net off the face (`push_net`). At a TARGET face the mark's surgery
needs, as in item 1(b), a core crossing the full coordinate window. The window direction
`j = T.coordinate i` is unclipped there, and the push keeps the `j`-projection (`coord_image_push`,
`orthDir_apply_of_notMem`). So the input is `s08_reference_net_orth` with one core per direction `j`,
the same orthant net (`NetAttachesIn (s08Orthant clipped sg)`, SV-08.11's orthant net in the form
`mark_surgery_push` consumes with `Ocl = s08Orthant clipped sg`), and the crossing
`Ioo (−r₁, r₁) ⊆ (· j) '' core.trace` for every unclipped `j`:

* `S08RefCrossOrthNetInput`: the statement;
* `s08RefCrossOrthNetInput_holds`: its proof for the actual fields on the reference space, with no
  named input, from `proposition_8_2_orthant_borel_window_actual` (S08/RefCrossOrthActual) and §9's
  adapter `netAttachesIn_of_s08`. The hypotheses are those of `s08_reference_net_orth`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **Proposition 8.2 in a clipped orthant with a prescribed coordinate crossing, reference space**
(the orthant analogue of `S08RefCrossNetInput`). It is `s08_reference_net_orth` with one core per
coordinate direction `j`, each containing, when `j` is unclipped, a path whose `j`-th coordinate covers
`(−r₁, r₁)`. -/
def S08RefCrossOrthNetInput (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p : ℝ) (R : ℕ)
    (η₇ p₀ r₀ r₁ η : ℝ) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) : Prop :=
  ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
  ∃ (core : Fin d → ℕ → ℕ → Coord → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Coord → ℝ≥0∞),
    (∀ N L, Measurable (Y N L)) ∧
    (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
      ∫⁻ y, Y N L y ^ q ∂stdP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
    ∀ (j : Fin d) (N L : ℕ) (y : Coord), L₀ ≤ L →
      (core j N L y).mass (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x))) ≤
        ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y ∧
      NetAttachesIn (s08Orthant clipped sg)
        (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x)))
        (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg) (core j N L y)
        (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ N * Real.exp (-(c * Real.log 2) * L)))
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y) ∧
      (j ∉ clipped → Ioo (-r₁) r₁ ⊆ (fun x : Space d => x j) '' (core j N L y).trace)

/-- **`S08RefCrossOrthNetInput` holds** for every signed orthant code, with no named input. The
hypotheses are those of §9's `s08_reference_net_orth`. -/
theorem s08RefCrossOrthNetInput_holds (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    S08RefCrossOrthNetInput Kn ρ ξ p R η₇ p₀ r₀ r₁ η clipped sg := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, _, core, Y, _, _, _, _, hYm, hmom, hω⟩ :=
    proposition_8_2_orthant_borel_window_actual hd stdP isWhiteNoise_canonical Kn (refFine_spec Kn)
      ρ (refSharp_spec Kn) hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall hr₀ hr
      hη hηr hsg
  refine ⟨L₀, C, c, hL₀, hC, hc, fun _ => core, Y, hYm, hmom, fun j N L y hL => ?_⟩
  obtain ⟨hcc, hcband, hcm, _, hwin, hnet, _⟩ := hω N L y hL
  exact ⟨hcm, netAttachesIn_of_s08 (s08PrelimitMetric ξ ρ (refFine Kn) N y)
    (sourceStationary ρ (refFine Kn) (N : ℝ≥0) y).continuous
    (s08PrelimitMetric_le_lfppDistOn ξ ρ (refFine Kn) N y) hcc hcband hnet, hwin j⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08RefCrossOrthNetInput_holds
