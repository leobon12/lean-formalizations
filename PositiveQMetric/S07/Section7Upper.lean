import PositiveQMetric.S07.UpperMoment
import PositiveQMetric.S07.EdgeMoments
import PositiveQMetric.S07.Records
import PositiveQMetric.S07.PositiveMoments

/-!
# SV-07.11 and SV-07.13 for the combined envelope `B = R C`

Paper Lemma 7.3 / (7.5) and Proposition 7.4 / (7.6), text lines
1564–1624 (PDF pp. 29–30). Here `B` is the literal combined envelope
(7.1) of the actual reference moment `A` and the crossing envelope
`C = crossingEnvelope c (χ-η)`. The uniform normalized moments of the fine
edge templates (orders `2p, 4p`) and of the reference geometry (order `2p`)
are discharged by SV-07.7 (`normalized_point_moment_of_ratio`) on the unit
buffered family and transported by the exact split law
(`fine_edge_moment_of_template`). The only property of `C` used is the
upper B ratio (7.3) of SV-07.5, supplied by
`sharp_reference_envelope_ratios` / `convolution_reference_envelope_ratios`.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox)
open scoped ENNReal

namespace PositiveQMetric

/-- SV-07.7 on the unit template family, at any order `u ∈ {p,2p,4p}`. -/
theorem unit_template_moment
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    {ξ Q p δ K : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 0 ≤ K)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (j : ℕ) (v : Space d), ‖v‖ = 1 →
      Integrable (fun ω => (lfppDistOn ξ (X j ω) (obox (0 : Space d) 2) 0 v /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C j) ^ u) P ∧
      (∫ ω, (lfppDistOn ξ (X j ω) (obox (0 : Space d) 2) 0 v /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C j) ^ u ∂P)
          ≤ M := by
  obtain ⟨Γ, hΓ⟩ := unit_buffered_pair_family d
  obtain ⟨M, hM, hmom⟩ := normalized_point_moment_of_ratio hd Γ H X hHm hXm hξ hQ hp hp8
    hδ hK hLocalSup hSup hRaw hMoment C hC hratio u hu
  refine ⟨M, hM, fun j v hv => ?_⟩
  have h := hmom j ⟨v, hv⟩
  obtain ⟨h1, h2, h3⟩ := hΓ ⟨v, hv⟩
  rw [h1, h2, h3] at h
  exact h

/-- **SV-07.11, Lemma 7.3 / (7.5), for the combined envelope.** -/
theorem combinedEnvelope_upper_comparison
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X H : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (hHm : ∀ n, Measurable (H n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFR : S02FineFiniteRangeInput P F)
    (hOsc : E21PolynomialOscillationInput P (fun k x ω => H k ω x))
    (hDev : S02CoarseSharpDeviationInput P G H)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hGrowth : S02CoarseSupGrowthInput P G)
    (hBounded : S02BoundedCoarseSupInput P G)
    (hSup : S02GlobalSupMomentInput P H X)
    {ξ Q p δ K : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hpQ : 8 * p * ξ < Q) (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 0 ≤ K)
    (hSharp : S06PointMomentRateInput P H ξ p Q (obox (0 : Space d) (3/2)) 0
      (HigherDimLFPP.e₁ d))
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => X n ω x) (j+m) ≤
        Kε * combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C j *
          pow2 (-((1 - ξ * Q) - ε) * m) := by
  set B := combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C with hBdef
  have hB : ∀ n, 0 < B n := combinedEnvelope_pos hC
  obtain ⟨M2, hM2, h2⟩ := unit_template_moment hd H X hHm hXm hξ hQ hp hp8 hδ hK hLocalSup hSup
    hRaw hMoment C hC hratio (2*p) (Or.inr (Or.inl rfl))
  obtain ⟨M4, hM4, h4⟩ := unit_template_moment hd H X hHm hXm hξ hQ hp hp8 hδ hK hLocalSup hSup
    hRaw hMoment C hC hratio (2*(2*p)) (Or.inr (Or.inr (by ring)))
  have hEdge2 := fine_edge_moment_of_template X G F hSplit (by positivity : (0:ℝ) < 2*p) B hB h2
  have hEdge4 := fine_edge_moment_of_template X G F hSplit (by positivity : (0:ℝ) < 2*(2*p))
    B hB h4
  have hd0 : 0 < d := by omega
  have hRef2 : ∀ j : ℕ,
      Integrable (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p)) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) ∂P) ≤
        M2 * B j ^ (2 * p) := by
    intro j
    obtain ⟨hint, hbd⟩ := h2 j (HigherDimLFPP.e₁ d) (by rw [← edgeVec_zero_false hd0]; exact norm_edgeVec _ _)
    have hBj := hB j
    have heq : ∀ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) =
        B j ^ (2 * p) * (lfppDistOn ξ (X j ω) (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d) /
          B j) ^ (2 * p) := by
      intro ω
      rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn, ← obox_two_eq_cube,
        Real.div_rpow (lfppDistOn_nonneg _ _ _ _ _) hBj.le]
      have : 0 < B j ^ (2 * p) := Real.rpow_pos_of_pos hBj _
      field_simp
    simp_rw [heq]
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hBj.le _)
  exact coarse_upper_moment_comparison hd X H hXm hHm G F hSplit hFR hOsc hDev hLocalSup hGrowth
    hBounded hξ hp hp8 hpQ hSharp hMoment B hB (pointMoment_le_combinedEnvelope hC)
    hM2.le hM4.le hM2.le hEdge2 hEdge4 hRef2 hε

/-- **SV-07.13, Proposition 7.4 / (7.6).** If the record ratio `R` is
unbounded, there are `c* > 0` and strictly increasing indices along which
`C = c`, `R → ∞` and `c* ≤ A/B ≤ 1`. The comparison inputs are SV-07.11
(`combinedEnvelope_upper_comparison` with `ε = η/2`) and SV-07.12
(`pointMoment_bounded_gap`). -/
theorem simultaneous_records
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X H : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (hHm : ∀ n, Measurable (H n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFR : S02FineFiniteRangeInput P F)
    (hOsc : E21PolynomialOscillationInput P (fun k x ω => H k ω x))
    (hDev : S02CoarseSharpDeviationInput P G H)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hGrowth : S02CoarseSupGrowthInput P G)
    (hBounded : S02BoundedCoarseSupInput P G)
    (hSup : S02GlobalSupMomentInput P H X)
    {ξ Q p δ K η : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hp : 0 < p) (hp8 : p < 1/8)
    (hpQ : 8 * p * ξ < Q) (hδ : δ < ξ*Q - 2*p*ξ^2) (hK : 0 ≤ K) (hη : 0 < η)
    (hSharp : S06PointMomentRateInput P H ξ p Q (obox (0 : Space d) (3/2)) 0
      (HigherDimLFPP.e₁ d))
    (hRaw : S04RawCoreConstructionInput P H X ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hratio : ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x))
          (crossingEnvelope c (1 - ξ*Q - η)) t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x))
          (crossingEnvelope c (1 - ξ*Q - η)) (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k))
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun n x ω => X n ω x)) (crossingEnvelope c (1 - ξ*Q - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio (referencePointMoment P ξ p (fun n x ω => X n ω x))
        (crossingEnvelope c (1 - ξ*Q - η)) (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope c (1 - ξ*Q - η) (ns i) = c (ns i) ∧
        cstar ≤ referencePointMoment P ξ p (fun n x ω => X n ω x) (ns i) /
          combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x))
            (crossingEnvelope c (1 - ξ*Q - η)) (ns i) ∧
        referencePointMoment P ξ p (fun n x ω => X n ω x) (ns i) /
          combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x))
            (crossingEnvelope c (1 - ξ*Q - η)) (ns i) ≤ 1 := by
  set A := referencePointMoment P ξ p (fun n x ω => X n ω x) with hAdef
  have hA : ∀ n, 0 < A n := fun n =>
    reference_point_moment_root_pos hd ξ p (fun x ω => X n ω x)
      (fun ω => (X n ω).continuous) (hMoment.1 n)
  obtain ⟨Kε, hKε, hupper⟩ := combinedEnvelope_upper_comparison hd X H hXm hHm G F hSplit hFR
    hOsc hDev hLocalSup hGrowth hBounded hSup hξ hQ hp hp8 hpQ hδ hK hSharp hRaw hMoment
    (crossingEnvelope c (1 - ξ*Q - η)) (crossingEnvelope_pos hc _) hratio
    (show 0 < η / 2 by positivity)
  have hbounded : ∀ M : ℕ, ∃ H' : ℝ, 1 ≤ H' ∧ ∀ j m : ℕ, m ≤ M → A (j + m) ≤ H' * A j :=
    fun M => pointMoment_bounded_gap hξ hp (by linarith) (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F hSplit hBounded hMoment M
  refine simultaneous_records_of_comparisons hA hc (a := 1 - ξ*Q - η) (γ := η / 2)
    (by positivity) hKε (fun j m => ?_) hbounded hunbdd
  have h := hupper j m
  have he : -((1 - ξ * Q) - η / 2) * (m : ℝ) = -((1 - ξ*Q - η) + η / 2) * m := by ring
  rw [he] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.unit_template_moment
#print axioms PositiveQMetric.combinedEnvelope_upper_comparison
#print axioms PositiveQMetric.simultaneous_records
