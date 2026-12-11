import PositiveQMetric.S18.CappedDensity

/-!
# SV-18.6: capped-to-buffered uniformity (Lemma 13.29, last assertion)

Paper text lines 4224–4233 (PDF p. 80): "For the last assertion, the capped
middle length lies in `[aH s_r, AH s_r]`. Occupation bounds around its
endpoints, applied to the full parent whose endpoints are separated from them,
keep the central half away from small endpoint balls. … This gives fixed
positive buffer and probability parameters."

The buffered witness is the capped middle crossing `[u,v]`, reparametrized to
`[0, v-u]`, in the same closed constraint `K_{0,R}` and with the same unit
(the blueprint's optional new unit is not needed, so no Gaussian unit
quantile is used). Its margins are deterministic: length in
`[aH s, AH s]` (`aH` the lower crossing quantile at failure `q/8`), clearance
`3R/4` (the middle shell `{R ≤ ρ ≤ 2R}` is cubically `3R/4` inside `K`),
endpoint separation `ηR` (occupation at failure `q/8`, target span `aH s/4`).
On the capped event minus the two failures, of probability `≥ q - q/4`, the
buffered witness holds. The conclusion is literally the backward prover's
`S18CappedToBufferedInput`, uniform in `c` and `R`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- Time shift of a curve length. -/
theorem len_comp_add {X : Type*} (D : ExtMetric X) (P : ℝ → X) (u a b : ℝ) :
    D.len (fun t => P (t + u)) a b = D.len P (a + u) (b + u) := by
  unfold ExtMetric.len curveLength
  have h := eVariationOn.comp_eq_of_monotoneOn (D.pt ∘ P) (t := Icc a b)
    (fun x : ℝ => x + u) (fun x _ y _ hxy => by linarith)
  rw [image_add_const_Icc] at h
  exact h

/-- Time shift of a unit-speed curve. -/
theorem hasUnitSpeedOn_comp_add {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {u a b : ℝ}
    (hf : HasUnitSpeedOn f (Icc (a + u) (b + u))) :
    HasUnitSpeedOn (fun t => f (t + u)) (Icc a b) := by
  intro x hx y hy
  have hmono : MonotoneOn (fun t : ℝ => t + u) (Icc a b ∩ Icc x y) :=
    fun p _ q _ hpq => by linarith
  have h := eVariationOn.comp_eq_of_monotoneOn f (fun t : ℝ => t + u) hmono
  have himage : (fun t : ℝ => t + u) '' (Icc a b ∩ Icc x y) =
      Icc (a + u) (b + u) ∩ Icc (x + u) (y + u) := by
    rw [Set.image_inter (add_left_injective u), image_add_const_Icc, image_add_const_Icc]
  change eVariationOn (f ∘ fun t => t + u) (Icc a b ∩ Icc x y) = _
  rw [h, himage, hf ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  congr 1
  ring

/-- Time shift of a constrained geodesic onto `[0, v-u]`. -/
theorem constrainedGeodesic_shift {X : Type*} (D : ExtMetric X) (K : Set X)
    {P : ℝ → K} {u v : ℝ} (hP : ConstrainedGeodesic D K P u v) :
    ConstrainedGeodesic D K (fun t => P (t + u)) 0 (v - u) := by
  have huv : u ≤ v := hP.1.1
  have hmaps : MapsTo (fun t : ℝ => t + u) (Icc 0 (v - u)) (Icc u v) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨⟨by linarith, ?_⟩, ?_⟩
  · exact hP.1.2.comp (continuous_id.add continuous_const).continuousOn hmaps
  · have hlen := len_comp_add D (fun t => (P t : X)) u 0 (v - u)
    rw [zero_add, sub_add_cancel] at hlen
    rw [hlen, hP.2]
    simp only [zero_add, sub_add_cancel]

/-- Arclength of a unit-speed curve on an arbitrary parameter interval. -/
theorem curveLength_of_hasUnitSpeedOn_Icc {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    {a b x y : ℝ} (hf : HasUnitSpeedOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) : curveLength f x y = ENNReal.ofReal (y - x) := by
  have h := hf hx hy
  have hset : Icc a b ∩ Icc x y = Icc x y :=
    inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.2)
  rw [hset] at h
  rw [curveLength, h]
  simp

/-- The cubical radius is bounded by the Euclidean norm. -/
theorem cubicalRadius_le_norm {d : ℕ} (v : Space d) : cubicalRadius v ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => PiLp.norm_apply_le v i

/-- SV-18.6, deterministic part: a capped witness together with the lower
crossing and parent occupation events yields a buffered witness with
deterministic margins in the same constraint and unit. -/
theorem buffered_of_capped {d : ℕ} (A B : ExtMetric (Space d)) {R c s AH aH η : ℝ}
    (hR : 0 < R) (hAH : 0 < AH) (haH : 0 < aH) (hη : 0 < η)
    (hcap : CappedWitness A B 0 R c s AH)
    (hcross : MiddleShellLowerCrossing A 0 R (aH * s))
    (hocc : ParentOccupation A R η (aH / 4 * s)) :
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
      have hspan := hocc a b P hgeo hunit hPa hPb u huI (le_of_eq hPu.symm)
        (by rw [hPu]; linarith) u huI (t + u) htu
        (by rw [dist_self]; positivity) hlt
      linarith [ht.1]
    · by_contra hlt
      push Not at hlt
      simp only [sub_add_cancel] at hlt
      have hspan := hocc a b P hgeo hunit hPa hPb v hvI (by rw [hPv]; linarith)
        (le_of_eq hPv) (t + u) htu v hvI hlt (by rw [dist_self]; positivity)
      linarith [ht.2]

/-- SV-18.6 (Lemma 13.29, last assertion), conditional on the lower crossing
quantile (§13 consequence 4) and the occupation bound (Lemma 13.13): the
backward prover's `S18CappedToBufferedInput`, uniformly in `c` and `R`. -/
theorem capped_to_buffered {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ AH qCap : ℝ} (hAH : 0 < AH) (hq : 0 < qCap)
    (hcrossI : S18MiddleCrossingQuantileInput P A s)
    (hoccI : S18ParentOccupationInput P A s) :
    S18CappedToBufferedInput P A B (fun R ω => s R 0 ω) C₀ AH qCap := by
  obtain ⟨aH, haH, hX⟩ := hcrossI qCap hq
  obtain ⟨η, hη, hY⟩ := hoccI qCap (aH / 4) hq (by positivity)
  refine ⟨aH, AH, 3 / 4, η, haH, hAH, by norm_num, hη, ?_⟩
  intro c _ _ R hR hcap
  have hincl : {ω | CappedWitness (A ω) (B ω) 0 R c (s R 0 ω) AH} ⊆
      {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} ∪
      {ω | ¬ MiddleShellLowerCrossing (A ω) 0 R (aH * s R 0 ω)} ∪
      {ω | ¬ ParentOccupation (A ω) R η (aH / 4 * s R 0 ω)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact hnot.1.1 (buffered_of_capped (A ω) (B ω) hR hAH haH hη hω hnot.1.2 hnot.2)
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

#print axioms PositiveQMetric.len_comp_add
#print axioms PositiveQMetric.constrainedGeodesic_shift
#print axioms PositiveQMetric.buffered_of_capped
#print axioms PositiveQMetric.capped_to_buffered
