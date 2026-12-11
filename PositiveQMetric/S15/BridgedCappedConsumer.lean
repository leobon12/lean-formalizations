import PositiveQMetric.S15.BridgedCappedTransport
import PositiveQMetric.S18.CappedToBuffered

/-!
# SV-18.6 (Lemma 13.29, last assertion) with the capped occupation

S18's `capped_to_buffered` consumes Lemma 13.13 through `S18ParentOccupationInput`, which is
uncapped. Its deterministic part `buffered_of_capped` applies the occupation bound only to the
parent of a `CappedWitness`, and that parent has length at most `AH * s`
(`CappedWitness`, clause `b - a ≤ AH * s`). So the paper's capped occupation is enough:

* `buffered_of_capped_of_cappedOccupation`, `capped_to_buffered_of_cappedOccupation`: S18's
  proofs with the cap threaded through (copied, with the cap added to the two occupation calls).
* `i11_cappedToBuffered`: IF-11's `S18CappedToBufferedInput` for a canonical rule from XFER-1,
  SV-13.3's middle-crossing quantile and `I11UniformShellDensityInput`, through the capped
  occupation at every radius (`i11_cappedParentOccupation`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open S15

/-- SV-18.6, deterministic part, with the capped occupation bound (S18's `buffered_of_capped`
with `ParentOccupation` replaced by `CappedParentOccupation` at the witness cap `AH * s`). -/
theorem buffered_of_capped_of_cappedOccupation {d : ℕ} (A B : ExtMetric (Space d)) {R c s AH aH η : ℝ}
    (hR : 0 < R) (hAH : 0 < AH) (haH : 0 < aH) (hη : 0 < η)
    (hcap : CappedWitness A B 0 R c s AH)
    (hcross : MiddleShellLowerCrossing A 0 R (aH * s))
    (hocc : CappedParentOccupation A R η (aH / 4 * s) (AH * s)) :
    BufferedWitness A B (cappedConstraint (0 : Space d) R) c s aH AH (3 / 4 * R) (η * R) := by
  obtain ⟨a, b, P, u, v, hab, hgeo, hunit, hcont, hlen, hPa, hPb, hau, huv, hvb, hPu, hPv,
    hmid, hratio⟩ := hcap
  have huvI : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hlenuv : A.len (fun t => (P t : Space d)) u v = ENNReal.ofReal (v - u) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩
      huv.le
  have hspos : 0 < s := by
    have : 0 < AH * s := by linarith
    exact pos_of_mul_pos_right this hAH.le
  have hlo : aH * s ≤ v - u := by
    have h1 := hcross (P u : Space d) (P v : Space d) hPu hPv
    have h2 : A ((P u : Space d), (P v : Space d)) ≤ ENNReal.ofReal (v - u) :=
      hlenuv ▸ A.le_len (fun t => (P t : Space d)) huv.le
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (h1.trans h2)
  have hfin : A.internal (cappedConstraint (0 : Space d) R) (P a, P b) ≠ ∞ := by
    rw [← hgeo.2, ExtMetric.len,
      curveLength_of_hasUnitSpeedOn_Icc hunit (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) P u v :=
    constrained_geodesic_subconstraint A (subset_refl _) P hgeo hfin hau huv.le hvb
  have hshift := constrainedGeodesic_shift A _ hsub
  have hmaps : ∀ t ∈ Icc 0 (v - u), t + u ∈ Icc u v :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨by positivity, by positivity, v - u, fun t => P (t + u), by positivity, hlo,
    by linarith, hshift, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc (0 + u) (v - u + u)) := by
      rw [zero_add, sub_add_cancel]
      exact hasUnitSpeedOn_restrict hunit huvI (fun _ _ => rfl)
    exact hasUnitSpeedOn_comp_add hu
  · exact (hcont.mono huvI).comp (continuous_id.add continuous_const).continuousOn hmaps
  · simp only [zero_add, sub_add_cancel]
    rw [← hlenuv]
    exact hratio
  · intro t ht y hy
    obtain ⟨h1, h2⟩ := hmid (t + u) (hmaps t ht)
    have hyK : ¬ (R / 4 ≤ cubicalRadius (y - 0) ∧ cubicalRadius (y - 0) ≤ 4 * R) := hy
    have hd : cubicalRadius ((P (t + u) : Space d) - y) ≤ dist (P (t + u) : Space d) y := by
      rw [dist_eq_norm]; exact cubicalRadius_le_norm _
    have t1 := cubicalRadius_sub_le (P (t + u) : Space d) y 0
    have t2 := cubicalRadius_sub_le y (P (t + u) : Space d) 0
    have hsym := cubicalRadius_sub_comm (P (t + u) : Space d) y
    by_cases hlow : cubicalRadius (y - 0) < R / 4
    · linarith
    · have hhigh : 4 * R < cubicalRadius (y - 0) := by
        by_contra hc
        exact hyK ⟨not_lt.mp hlow, not_lt.mp hc⟩
      linarith
  · intro t ht
    have htI : t ∈ Icc 0 (v - u) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htu : t + u ∈ Icc a b := huvI (hmaps t htI)
    have huI : u ∈ Icc a b := ⟨hau, huv.le.trans hvb⟩
    have hvI : v ∈ Icc a b := ⟨hau.trans huv.le, hvb⟩
    constructor
    · by_contra hlt
      push Not at hlt
      simp only [zero_add] at hlt
      have hspan := hocc a b P hgeo hunit hlen hPa hPb u huI (le_of_eq hPu.symm)
        (by rw [hPu]; linarith) u huI (t + u) htu
        (by rw [dist_self]; positivity) hlt
      linarith [ht.1]
    · by_contra hlt
      push Not at hlt
      simp only [sub_add_cancel] at hlt
      have hspan := hocc a b P hgeo hunit hlen hPa hPb v hvI (by rw [hPv]; linarith)
        (le_of_eq hPv) (t + u) htu v hvI hlt (by rw [dist_self]; positivity)
      linarith [ht.2]

/-- SV-18.6 (Lemma 13.29, last assertion), conditional on the lower crossing
quantile (§13 consequence 4) and the occupation bound (Lemma 13.13): the
backward prover's `S18CappedToBufferedInput`, uniformly in `c` and `R`. -/
theorem capped_to_buffered_of_cappedOccupation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ AH qCap : ℝ} (hAH : 0 < AH) (hq : 0 < qCap)
    (hcrossI : S18MiddleCrossingQuantileInput P A s)
    (hoccI : ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ CappedParentOccupation (A ω) R η (κ * s R 0 ω) (AH * s R 0 ω)} ≤
        ENNReal.ofReal (q / 8)) :
    S18CappedToBufferedInput P A B (fun R ω => s R 0 ω) C₀ AH qCap := by
  obtain ⟨aH, haH, hX⟩ := hcrossI qCap hq
  obtain ⟨η, hη, hY⟩ := hoccI qCap (aH / 4) hq (by positivity)
  refine ⟨aH, AH, 3 / 4, η, haH, hAH, by norm_num, hη, ?_⟩
  intro c _ _ R hR hcap
  have hincl : {ω | CappedWitness (A ω) (B ω) 0 R c (s R 0 ω) AH} ⊆
      {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} ∪
      {ω | ¬ MiddleShellLowerCrossing (A ω) 0 R (aH * s R 0 ω)} ∪
      {ω | ¬ CappedParentOccupation (A ω) R η (aH / 4 * s R 0 ω) (AH * s R 0 ω)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact hnot.1.1 (buffered_of_capped_of_cappedOccupation (A ω) (B ω) hR hAH haH hη hω hnot.1.2
      hnot.2)
  have hbound := (hcap.trans (measure_mono (μ := P) hincl)).trans
    ((measure_union_le (μ := P) _ _).trans (add_le_add (measure_union_le (μ := P) _ _) le_rfl))
  have hX' := hX R hR
  have hY' := hY R hR
  have h2 : ENNReal.ofReal qCap ≤
      P {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} + ENNReal.ofReal (qCap / 4) := by
    calc ENNReal.ofReal qCap ≤ _ := hbound
      _ ≤ P {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
            aH AH (3 / 4 * R) (η * R)} + ENNReal.ofReal (qCap / 8) +
            ENNReal.ofReal (qCap / 8) := add_le_add (add_le_add le_rfl hX') hY'
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  have h3 : ENNReal.ofReal qCap - ENNReal.ofReal (qCap / 4) ≤
      P {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} := tsub_le_iff_right.mpr h2
  rw [← ENNReal.ofReal_sub _ (by positivity)] at h3
  change ENNReal.ofReal (qCap / 2) ≤ P {ω | BufferedWitness (A ω) (B ω)
    (cappedConstraint (0 : Space d) R) c (s R 0 ω) aH AH (3 / 4 * R) (η * R)}
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h3

end PositiveQMetric

namespace PositiveQMetric.S15

open Assembly Interfaces

/-- **SV-18.6 for a canonical rule with the paper's capped occupation.** IF-11's
`S18CappedToBufferedInput` from XFER-1, SV-13.3's middle-crossing quantile in the raw unit of a
rescaling profile, and the shell-density input. -/
theorem i11_cappedToBuffered {p : Parameters} (H : XferS11Inputs p)
    (hS : I11UniformShellDensityInput p) {E D : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {C₀ AH qCap : ℝ} (hAH : 0 < AH) (hq : 0 < qCap)
    (hcross : I11MiddleCrossingQuantileInput p E c) :
    S18CappedToBufferedInput (i11Law p) (i11Metric E) (i11Metric D)
      (fun R ω => i11RawUnit p c R 0 ω) C₀ AH qCap :=
  capped_to_buffered_of_cappedOccupation (i11Law p) (i11Metric E) (i11Metric D) (i11RawUnit p c)
    hAH hq hcross (i11_cappedParentOccupation H hS hc hAH.le)

/-- **SV-18.6 for a canonical rule from XFER-1 and the shell-density input only.** The
middle-crossing quantile is IF-11's `i11_middleCrossing_of_profile`. -/
theorem i11_cappedToBuffered_of_xfer {p : Parameters} (H : XferS11Inputs p)
    (hS : I11UniformShellDensityInput p) {E D : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {C₀ AH qCap : ℝ} (hAH : 0 < AH) (hq : 0 < qCap) :
    S18CappedToBufferedInput (i11Law p) (i11Metric E) (i11Metric D)
      (fun R ω => i11RawUnit p c R 0 ω) C₀ AH qCap :=
  i11_cappedToBuffered H hS hc hAH hq (i11_middleCrossing_of_profile H hc)

end PositiveQMetric.S15

#print axioms PositiveQMetric.buffered_of_capped_of_cappedOccupation
#print axioms PositiveQMetric.capped_to_buffered_of_cappedOccupation
#print axioms PositiveQMetric.S15.i11_cappedToBuffered
#print axioms PositiveQMetric.S15.i11_cappedToBuffered_of_xfer
