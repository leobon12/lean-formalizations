import PositiveQMetric.S18.AssemblyActivityEvent

/-!
# The common path at unit speed, and the ledger's shortcut intervals on it

The A.8 selector returns a constrained geodesic on `[0,1]` with a constant speed bound
(`S18ConstrainedGeodesicRel`); the ledger scene (`S18LedgerSceneSw`) works with a unit-speed
path on `[0, L]`. This file connects the two.

* `s18_len_le_of_speedBound`: a speed-`L'` curve has length `≤ L'(t − s)` on `[s,t] ⊆ [0,1]`;
* `s18_len_eq_of_geodesic`: if moreover its endpoints are at internal distance `L'` in a set
  `K` containing the curve, the length on every `[s,t]` is exactly `L'(t − s)`;
* `s18_unitPath_of_geodesic`: then `P τ = γ (τ / L)` is a curve in `K` from `x` to `y` with
  unit speed on `[0, L]`;
* `s18_speedBound_of_scale`: a speed bound for `D.scale λ` is a speed bound `/λ` for `D`
  (the pinned base field's metric is a constant multiple of the field's metric);
* `s18_ledgerShortcuts_unit`: the active intervals of `ledgerShortcuts_of_rationalActive`
  rescaled to `[0, L]`: on the unit path they are pairwise disjoint, of length `> thr`, and
  their weighted `E`-cost is at most `c₁ ×` their length for every weight `≤ 1` on the
  activity region — the fields `sa, sb, hsab, hsdisj, hshortlen, hshort` of the ledger scene.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- A speed-`L'` curve has length at most `L'(t − s)` on `[s, t] ⊆ [0, 1]`. -/
theorem s18_len_le_of_speedBound {X : Type*} (D : ExtMetric X) (γ : ℝ → X) {L' : ℝ≥0}
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    D.len γ s t ≤ ENNReal.ofReal (L' * (t - s)) := by
  have hlip : LipschitzOnWith L' (D.pt ∘ γ) (Icc 0 1) := by
    intro a ha b hb
    change D (γ a, γ b) ≤ (L' : ℝ≥0∞) * edist a b
    calc D (γ a, γ b) ≤ ENNReal.ofReal (L' * dist a b) := hspeed a ha b hb
      _ = (L' : ℝ≥0∞) * edist a b := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg L'), edist_dist, ENNReal.ofReal_coe_nnreal]
  have h1 := hlip.comp_eVariationOn_le (g := (id : ℝ → ℝ)) (s := Icc s t)
    (fun u hu => ⟨hs.trans hu.1, hu.2.trans ht⟩)
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc s t) = ENNReal.ofReal (t - s) := by
    have := (monotoneOn_id (s := Icc s t)).eVariationOn_eq (left_mem_Icc.mpr hst)
      (right_mem_Icc.mpr hst)
    rwa [inter_self] at this
  change eVariationOn (D.pt ∘ γ) (Icc s t) ≤ _
  calc eVariationOn (D.pt ∘ γ) (Icc s t) = eVariationOn ((D.pt ∘ γ) ∘ id) (Icc s t) := rfl
    _ ≤ (L' : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) (Icc s t) := h1
    _ = ENNReal.ofReal (L' * (t - s)) := by
        rw [h2, ENNReal.ofReal_mul (NNReal.coe_nonneg L'), ENNReal.ofReal_coe_nnreal]

/-- **Geodesic at constant speed**: a speed-`L'` curve in `K` whose endpoints are at internal
distance `L'` in `K` has length exactly `L'(t − s)` on every `[s, t] ⊆ [0, 1]`. -/
theorem s18_len_eq_of_geodesic {X : Type*} (D : ExtMetric X) {K : Set X} (x y : K) (γ : ℝ → X)
    (hγc : D.IsCurve γ 0 1) (hγK : MapsTo γ (Icc 0 1) K) (hγ0 : γ 0 = x) (hγ1 : γ 1 = y)
    {L' : ℝ≥0} (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1)
    (hint : D.internal K (x, y) = (L' : ℝ≥0∞)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    D.len γ s t = ENNReal.ofReal (L' * (t - s)) := by
  refine le_antisymm (s18_len_le_of_speedBound D γ hspeed hs hst ht) ?_
  have hlow : (L' : ℝ≥0∞) ≤ D.len γ 0 1 := by
    rw [← hint, D.internal_eq_iInf_len]
    exact iInf_le_of_le γ <| iInf_le_of_le 0 <| iInf_le_of_le 1 <| iInf_le_of_le hγc <|
      iInf_le_of_le hγK <| iInf_le_of_le hγ0 <| iInf_le_of_le hγ1 le_rfl
  have hsplit : D.len γ 0 1 = D.len γ 0 s + D.len γ s t + D.len γ t 1 := by
    rw [D.len_add γ hs hst, D.len_add γ (hs.trans hst) ht]
  have hA := s18_len_le_of_speedBound D γ hspeed le_rfl hs (hst.trans ht)
  have hC := s18_len_le_of_speedBound D γ hspeed (hs.trans hst) ht le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have hAne : D.len γ 0 s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hlt2 : D.len γ 0 s + D.len γ s t + D.len γ t 1 <
      ENNReal.ofReal (L' * (s - 0)) + ENNReal.ofReal (L' * (t - s)) +
        ENNReal.ofReal (L' * (1 - t)) := by
    have h12 : D.len γ 0 s + D.len γ s t <
        ENNReal.ofReal (L' * (s - 0)) + ENNReal.ofReal (L' * (t - s)) :=
      ENNReal.add_lt_add_of_le_of_lt hAne hA hlt
    exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC) h12 hC
  have hsum : ENNReal.ofReal (L' * (s - 0)) + ENNReal.ofReal (L' * (t - s)) +
      ENNReal.ofReal (L' * (1 - t)) = (L' : ℝ≥0∞) := by
    have h0 : (0 : ℝ) ≤ L' := L'.2
    rw [← ENNReal.ofReal_add (mul_nonneg h0 (by linarith)) (mul_nonneg h0 (by linarith)),
      ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg h0 (by linarith)),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1; ring
  rw [hsum, ← hsplit] at hlt2
  exact absurd hlow (not_le.mpr hlt2)

/-- **The common path at unit speed**: `P τ = γ (τ / L)` for a constant-speed geodesic `γ`
of speed `L > 0` on `[0, 1]`. -/
theorem s18_unitPath_of_geodesic {X : Type*} (D : ExtMetric X) {K : Set X} (x y : K)
    (γ : ℝ → X) (hγc : D.IsCurve γ 0 1) (hγK : MapsTo γ (Icc 0 1) K) (hγ0 : γ 0 = x)
    (hγ1 : γ 1 = y) {L' : ℝ≥0} {L : ℝ} (hL' : (L' : ℝ) = L) (hL : 0 < L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1)
    (hint : D.internal K (x, y) = (L' : ℝ≥0∞)) (P : ℝ → X) (hPdef : ∀ τ, P τ = γ (τ / L)) :
    D.IsCurve P 0 L ∧ MapsTo P (Icc 0 L) K ∧ HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L) ∧
      P 0 = x ∧ P L = y := by
  have hφ : MapsTo (fun τ : ℝ => τ / L) (Icc 0 L) (Icc 0 1) := by
    intro τ hτ
    exact ⟨div_nonneg hτ.1 hL.le, (div_le_one hL).mpr hτ.2⟩
  have hPeq : P = γ ∘ fun τ => τ / L := funext hPdef
  have hφc : ContinuousOn (fun τ : ℝ => τ / L) (Icc 0 L) :=
    (continuous_id.div_const L).continuousOn
  refine ⟨⟨hL.le, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hPeq]
    exact hγc.2.comp hφc hφ
  · intro τ hτ
    rw [hPdef]
    exact hγK (hφ hτ)
  · intro σ hσ τ hτ
    rcases le_or_gt σ τ with hστ | hστ
    · have hI : Icc 0 L ∩ Icc σ τ = Icc σ τ :=
        inter_eq_right.mpr (Icc_subset_Icc hσ.1 hτ.2)
      rw [hI]
      have hmono : MonotoneOn (fun τ : ℝ => τ / L) (Icc σ τ) :=
        fun a _ b _ hab => div_le_div_of_nonneg_right hab hL.le
      have hcomp := LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn
        (D.pt ∘ γ) (φ := fun τ : ℝ => τ / L) hστ (continuous_id.div_const L).continuousOn hmono
      change LQGMetric.MetricGeometry.curveLength (D.pt ∘ P) σ τ = _
      rw [hPeq]
      change LQGMetric.MetricGeometry.curveLength ((D.pt ∘ γ) ∘ fun τ => τ / L) σ τ = _
      rw [hcomp]
      change D.len γ (σ / L) (τ / L) = _
      rw [s18_len_eq_of_geodesic D x y γ hγc hγK hγ0 hγ1 hspeed hint (hφ hσ).1
        (div_le_div_of_nonneg_right hστ hL.le) (hφ hτ).2, hL']
      rw [NNReal.coe_one, one_mul]
      congr 1
      field_simp
    · have hE : Icc 0 L ∩ Icc σ τ = ∅ := by
        rw [Icc_eq_empty (not_le.mpr hστ), inter_empty]
      rw [hE, eVariationOn.subsingleton _ subsingleton_empty, ENNReal.ofReal_of_nonpos]
      rw [NNReal.coe_one, one_mul]
      linarith
  · rw [hPdef, zero_div, hγ0]
  · rw [hPdef, div_self hL.ne', hγ1]

/-- A speed bound for `D.scale λ` is a speed bound `/λ` for `D`. -/
theorem s18_speedBound_of_scale {X : Type*} (D : ExtMetric X) {lam : ℝ} (hlam : 0 < lam)
    (γ : ℝ → X) {L'' : ℝ≥0}
    (hspeed : Appendix.MetricSpeedBound (fun a b => (D.scale lam hlam) (a, b)) γ L'' 0 1) :
    Appendix.MetricSpeedBound (fun a b => D (a, b)) γ ⟨L'' / lam, div_nonneg L''.2 hlam.le⟩
      0 1 := by
  intro s hs t ht
  have h := hspeed s hs t ht
  simp only [ExtMetric.scale_apply] at h
  have h0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hT : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsplit : ENNReal.ofReal (L'' * dist s t) =
      ENNReal.ofReal lam * ENNReal.ofReal (L'' / lam * dist s t) := by
    rw [← ENNReal.ofReal_mul hlam.le]
    congr 1
    field_simp
  rw [hsplit] at h
  exact (ENNReal.mul_le_mul_iff_right h0 hT).mp h

/-- **The ledger's shortcut intervals on the unit path**: the active intervals of
`ledgerShortcuts_of_rationalActive` on `[0, 1]`, rescaled to `[0, L]` for the unit path
`P τ = γ (τ / L)`. -/
theorem s18_ledgerShortcuts_unit {X α : Type*} (D E : ExtMetric X) {K : Set X}
    (Act : Finset α) (U : α → Set X) (hUK : ∀ j ∈ Act, U j ⊆ K)
    (hUdisj : ∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (U j) (U j')) (γ : ℝ → X)
    {L c1 : ℝ} (hc1 : 0 ≤ c1) {L' : ℝ≥0} (hL' : (L' : ℝ) = L) (hL : 0 < L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1) (thr : α → ℝ)
    (hact : ∀ j ∈ Act, S17.RationalActiveInterval D E (fun _ => 1) (U j) (thr j) c1 γ)
    (P : ℝ → X) (hPdef : ∀ τ, P τ = γ (τ / L)) :
    ∃ sa sb : α → ℝ, (∀ j ∈ Act, 0 ≤ sa j ∧ sa j ≤ sb j ∧ sb j ≤ L ∧ thr j < sb j - sa j) ∧
      (∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) ∧
      ∀ j ∈ Act, ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ 1) →
        E.weightedDistOn wZ K (P (sa j), P (sb j)) ≤ ENNReal.ofReal (c1 * (sb j - sa j)) := by
  obtain ⟨sa, sb, hbd, hdisj, hcost⟩ :=
    ledgerShortcuts_of_rationalActive D E Act U hUK hUdisj γ hc1 hL' hspeed thr hact
  have hPs : ∀ u, P (L * u) = γ u := fun u => by
    rw [hPdef]; congr 1; field_simp
  refine ⟨fun j => L * sa j, fun j => L * sb j, fun j hj => ?_, fun j hj j' hj' hjj' => ?_,
    fun j hj wZ hw => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hbd j hj
    refine ⟨mul_nonneg hL.le h0, mul_le_mul_of_nonneg_left h1.le hL.le, ?_, ?_⟩
    · calc L * sb j ≤ L * 1 := mul_le_mul_of_nonneg_left h2 hL.le
        _ = L := mul_one L
    · calc thr j < L * (sb j - sa j) := h3
        _ = L * sb j - L * sa j := by ring
  · refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
    have hm : ∀ {a b : ℝ}, τ ∈ Icc (L * a) (L * b) → τ / L ∈ Icc a b := by
      intro a b hab
      refine ⟨(le_div_iff₀ hL).mpr ?_, (div_le_iff₀ hL).mpr ?_⟩
      · linarith [hab.1]
      · linarith [hab.2]
    exact Set.disjoint_left.mp (hdisj j hj j' hj' hjj') (hm hτ) (hm hτ')
  · rw [hPs, hPs]
    calc E.weightedDistOn wZ K (γ (sa j), γ (sb j))
        ≤ ENNReal.ofReal (c1 * (L * (sb j - sa j))) := hcost j hj wZ hw
      _ = ENNReal.ofReal (c1 * (L * sb j - L * sa j)) := by congr 1; ring

end PositiveQMetric

#print axioms PositiveQMetric.s18_len_le_of_speedBound
#print axioms PositiveQMetric.s18_len_eq_of_geodesic
#print axioms PositiveQMetric.s18_unitPath_of_geodesic
#print axioms PositiveQMetric.s18_speedBound_of_scale
#print axioms PositiveQMetric.s18_ledgerShortcuts_unit
