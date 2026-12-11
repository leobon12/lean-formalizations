import PositiveQMetric.S07.BridgedConvolution
import PositiveQMetric.S07.BridgedSharp
import PositiveQMetric.S05.CenterBarrierSharp

/-!
# §7: the §5 center-barrier input discharged for the actual sharp field

`S05CenterBarrierInput` (SV-05.14, `S07/Inputs.lean`) is used by SV-07.8 (tame attachment) for
the sharp field `H_n = srcH Hs`, in both the convolution and the sharp wrappers. §5 proved
SV-05.14 for continuous sharp versions with no input (`center_value_tail_sharp`,
`center_barrier_tail_sharp` in `S05/CenterBarrierSharp.lean`, from the Gaussian point and band
laws `centerPointLaw_sharp`, `centerBandLaw_sharp`). This file converts those bounds (stated with
`P.real`, all depths `j`) into the input's form (`P` in `ℝ≥0∞`, depths `j ≤ n - m`) and restates
the two SV-07.8 wrappers without the input:

* `s05CenterBarrierInput_source`: the input for `srcH Hs`, every `α > 0` and every set of centers,
  with `C_α = centerBarrierConst α`;
* `bridged_conv_tame_attachment_center`: SV-07.8 for the actual convolution field;
* `bridged_sharp_tame_attachment_center`: SV-07.8 for the actual sharp field.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- From a `P.real` bound to the `ℝ≥0∞` form, through a smaller set. -/
theorem measure_le_ofReal_of_subset_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (hst : s ⊆ t) {b : ℝ} (hb : P.real t ≤ b) :
    P s ≤ ENNReal.ofReal b :=
  (measure_mono hst).trans <| by
    rw [← ofReal_measureReal (measure_ne_top P t)]
    exact ENNReal.ofReal_le_ofReal hb

/-- **SV-05.14 for the actual sharp field** (`S05CenterBarrierInput`), from §5's input-free
`center_value_tail_sharp` and `center_barrier_tail_sharp`, for every `α > 0` and every set of
centers `Kc`. -/
theorem s05CenterBarrierInput_source {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {α : ℝ} (hα : 0 < α) (Kc : Set (Space d)) :
    S05CenterBarrierInput P (srcH Hs (fun k => (hH k).continuous)) α Kc := by
  refine ⟨centerBarrierConst α, centerBarrierConst_pos hα, ?_⟩
  intro a ha z _ m hm n _
  have hHn : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hs k) := fun k => hH k
  constructor
  · exact measure_le_ofReal_of_subset_real (subset_refl _)
      (center_value_tail_sharp hW K (fun k : ℕ => Hs k) hHn z hm ha)
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hb := center_barrier_tail_sharp hW K (fun k : ℕ => Hs k) hHn z m hα (mul_pos ha hm0)
    rw [show -α * (a * (m : ℝ)) = -α * a * m by ring] at hb
    refine measure_le_ofReal_of_subset_real ?_ hb
    rintro ω ⟨j, -, hj⟩
    exact ⟨j, hj⟩

section BridgedWrappers

/-- **SV-07.8, actual convolution field, without the §5 input**: `bridged_conv_tame_attachment`
with `S05CenterBarrierInput` discharged by `s05CenterBarrierInput_source`. -/
theorem bridged_conv_tame_attachment_center
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    {α : ℝ} (hα : 0 < α) (hαQ : α < Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (z₀ : Space d) (R₀ : ℝ)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ cbox z₀ R₀ ∧ y ∈ cbox (0 : Space d) Rb)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ 1 * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcX ρ Fd n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) :=
  bridged_conv_tame_attachment hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hR hη hp hp0 hp1 hθ1
    hpSmall hθ hRate hα hαQ hMoment z₀ R₀ Kwork U hU hRb hρb hbuf
    (s05CenterBarrierInput_source hW K hH hα Kwork) hε1

/-- **SV-07.8, actual sharp field, without the §5 input**: `bridged_sharp_tame_attachment`
with `S05CenterBarrierInput` discharged; Proposition 3.3 for the sharp field (`hraw`) stays. -/
theorem bridged_sharp_tame_attachment_center
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η α : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p)
    (hα : 0 < α) (hαQ : α < Q)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (Wk : Set (Space d)) (C₀ : ℝ)
    (hraw : SV03RawSuccessiveMeshInput P ξ (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) Wk C₀)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ Wk ∧ y ∈ cbox (0 : Space d) Rb)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ C₀ * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcH Hs (fun k => (hH k).continuous) n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) :=
  bridged_sharp_tame_attachment hd hW K hH hK hErase hξ hR hη hp hα hαQ hp0 hp1 hθ1 hpSmall hθ
    hRate hMoment Wk C₀ hraw Kwork U hU hRb hρb hbuf
    (s05CenterBarrierInput_source hW K hH hα Kwork) hε1

end BridgedWrappers

end PositiveQMetric

#print axioms PositiveQMetric.s05CenterBarrierInput_source
#print axioms PositiveQMetric.bridged_conv_tame_attachment_center
#print axioms PositiveQMetric.bridged_sharp_tame_attachment_center
