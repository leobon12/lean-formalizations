import PositiveQMetric.S06.BridgedArms
import PositiveQMetric.S05.TameAttachment
import PositiveQMetric.S05.FieldLaws

/-!
# Attachment to deterministic centers (Lemma 5.5, §5 landed)

Bridge of the §6 input `S05AttachmentInput` (`S06/Inputs.lean`) to PR-SV-05's landed
`tame_points_attach_deterministic_center` (SV-05.15, Lemma 5.5, (5.12)), for the sharp field.
The Gaussian point and band laws (`CenterPointLawInput`, `CenterBandLawInput`) are discharged by
PR-SV-05's `centerPointLaw_sharp`, `centerBandLaw_sharp`; the raw chain (4.12)
(`RawChainInput`, owner §4 / PR-SV-04) and the polynomial-tube oscillation (2.14)
(`TubeOscillationInput`, owner E-21 via PR-SV-05-B) are carried, for the literal distance
`Dₙ(x,z;U)` and the neighbourhood `‖x - z‖ ≤ C 2⁻ᵐ`. The event is chosen for each
deterministic center separately; it is applied to the two menu centers only.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The neighbourhood relation of Lemma 5.5 used in §6: `‖x - z‖ ≤ C 2⁻ᵐ`. -/
def s06Near {d : ℕ} (Catt : ℝ) (m : ℕ) (x z : Space d) : Prop :=
  x ∈ Metric.closedBall z (Catt * (2 : ℝ) ^ (-(m : ℝ)))

/-- **`S05AttachmentInput` from Lemma 5.5 (sharp field).** -/
theorem s06_attachment_of_S05 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {Bn : ℝ → ℕ → ℝ} (hBn : ∀ e n, 0 ≤ Bn e n) {S : ℕ → Ω → Space d → Space d → ℝ}
    {xi Qp alpha eps1 Catt : ℝ} (hxi : 0 < xi) (halpha : 0 < alpha) (halphaQ : alpha < Qp)
    (heps1 : 0 < eps1) (U Kwork : Set (Space d)) (hUconv : Convex ℝ U)
    (hKU : ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ z ∈ Kwork,
      Metric.closedBall z (Catt * (2 : ℝ) ^ (-(m : ℝ))) ⊆ U)
    (hchain : RawChainInput P (fun n ω x y => (weightedDistanceIn xi (H n ω) U x y).toReal) Bn S
      (s06Near Catt) xi Qp)
    (htube : TubeOscillationInput P (fun k x ω => H k ω x) S (s06Near Catt)) :
    ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP, 0 < etaP → etaP ≤ etaP0 →
      S05AttachmentInput P xi alpha Qp eps1 Catt H H U Kwork (Bn etaP) := by
  obtain ⟨etaP0, hetaP0, h⟩ := tame_points_attach_deterministic_center
    (centerPointLaw_sharp hW K (fun k x ω => H k ω x) hsharp)
    (centerBandLaw_sharp hW K (fun k x ω => H k ω x) hsharp) hBn hxi halpha halphaQ heps1
    hchain htube
  obtain ⟨m₁, hm₁⟩ := hKU
  refine ⟨etaP0, hetaP0, fun etaP he1 he2 a ha => ?_⟩
  obtain ⟨M, hM⟩ := h etaP he1 he2 a ha
  refine ⟨max M m₁, fun m n hm hmn z hz => ?_⟩
  obtain ⟨E, hEm, hEp, hE⟩ := hM m ((le_max_left _ _).trans hm) n hmn z
  refine ⟨E, hEm, hEp, fun ω hω x hx u hu hZ => ?_⟩
  have hZ' : barrier alpha m n (fun k y => H k ω y) z x ≤ u := by
    rw [s06_barrier_eq_S05]; exact hZ
  have hD := hE ω hω x hx u hu hZ'
  have hball := hm₁ m ((le_max_right _ _).trans hm) z hz
  have hxU : x ∈ U := hball hx
  have hzU : z ∈ U := hball (Metric.mem_closedBall_self (by
    have := Metric.nonempty_closedBall.mp ⟨x, hx⟩
    exact this))
  have hfin : weightedDistanceIn xi (H n ω) U x z ≠ ⊤ := by
    rw [weightedDistanceIn_eq_ofReal xi (H n ω).continuous
      (HigherDimLFPP.PcwJoined.of_convex hUconv hxU hzU)]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hD

end PositiveQMetric

#print axioms PositiveQMetric.s06_attachment_of_S05
