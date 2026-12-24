import ChargeContinuity.A6Min
import ChargeContinuity.SkelB2

/-!
# `StP7`, part 1: attaching an end point (deterministic) (paper, page 27)

`E` is one locally regular metric, `U` a set, `w ≥ 1` a continuous weight on `U`.
* `wdist_le_mul`: on a set `V ⊆ U` with `w ≤ c`: `(w·E)(x,y;U) ≤ c E(x,y;V)`.
* `cheap_arm`: a path which crosses `n` disjoint bands `6r_j, 7r_j` has in one of them an arm of `w`-length `≤ L/n`.
* `attach`: if moreover `x` has a short exit across all these bands, and in each band two `E`-arms are joined at cost `≤ C(ℓ+ℓ')`, then `x` is joined to a point of the path at the cost `W₀(ζ + C(ζ + L/n))`.
* `both_ends`: the path with both ends attached.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (Sh gau cband oband IsPath IsArm Join wlen wdist)
open scoped ENNReal

namespace ChargeContinuity.P7
variable {d : ℕ} {E : ExtMetric (Space d)} {U V : Set (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {u v : ℝ} {x y : Space d}

theorem wdist_le_mul {c : ℝ} (hc : 0 < c) (hVU : V ⊆ U) (hw : ∀ p ∈ V, w p ≤ c) (x y : Space d) : wdist E w U x y ≤ ENNReal.ofReal c * intDist E V x y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [← ENNReal.div_le_iff' hc0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt fun b hb => ?_
  obtain ⟨Q, L, hQ, h0, h1, hL⟩ := Tkt.exists_arc_lt hb
  have hp := A7.isPath_of_arc hQ
  have h2 := A6.wdist_le (w := w) hp (hQ.mapsTo.mono_right hVU)
  rw [h0, h1] at h2
  have h3 := h2.trans (A6.wlen_le hp fun t ht => hw _ (hQ.mapsTo ht))
  rw [hQ.len] at h3
  refine lt_of_le_of_lt ?_ hL
  rw [ENNReal.div_le_iff' hc0 ENNReal.ofReal_ne_top]
  exact h3

/-- **the cheapest of `n` disjoint crossings costs at most `L/n`** -/
theorem cheap_arm (hE : Reg E) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsPath E P u v) (hPU : MapsTo P (Icc u v) U) {J : Finset ℤ} (hJ : J.Nonempty) {z : ℤ → Space d} {r : ℤ → ℝ} (hr : ∀ j ∈ J, 0 < r j)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (cband .round (z i) (r i) 6 7) (cband .round (z j) (r j) 6 7))
    (h : (∀ j ∈ J, ‖P u - z j‖ ≤ r j * 6 ∧ r j * 7 ≤ ‖P v - z j‖) ∨ ∀ j ∈ J, r j * 7 ≤ ‖P u - z j‖ ∧ ‖P v - z j‖ ≤ r j * 6) :
    ∃ j ∈ J, ∃ s t, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ IsArm .round E (z j) (r j) 6 7 P s t ∧ wlen E w P s t ≤ wlen E w P u v / J.card := by
  classical
  have key : ∀ j : ℤ, ∃ s t : ℝ, j ∈ J → u ≤ s ∧ s < t ∧ t ≤ v ∧ IsArm .round E (z j) (r j) 6 7 P s t := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨s, t, h1⟩ := A7.exists_isArm (σ := .round) (z := z j) hE hP (show r j * 6 < r j * 7 by linarith [hr j hj]) (h.imp (fun h => h j hj) fun h => h j hj)
      exact ⟨s, t, fun _ => h1⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose s t hst using key
  obtain ⟨w', c1, c2, c3⟩ := A6.exists_ext_path hE hw hpos hP hPU
  have hcurve := ((Tkt.weylMet_curve hE c1 c2).2 ⟨hP.curve, hP.finite⟩).1
  have hsum := A7.sum_len_le hcurve J (s := s) (t := t) (fun j hj => ⟨(hst j hj).1, (hst j hj).2.1.le, (hst j hj).2.2.1⟩) fun i hi j hj hij => by
    refine disjoint_left.2 fun q hq hq' => ?_
    exact disjoint_left.1 (hdis i hi j hj hij) ((hst i hi).2.2.2.mapsTo ⟨hq.1.le, hq.2.le⟩) ((hst j hj).2.2.2.mapsTo ⟨hq'.1.le, hq'.2.le⟩)
  rw [← A6.wlen_eq_len hE c1 c2 hP c3 le_rfl hP.curve.1 le_rfl] at hsum
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image (fun j => (weylMet E w').len P (s j) (t j)) hJ
  obtain ⟨h1, h2, h3, h4⟩ := hst j hj
  refine ⟨j, hj, s j, t j, h1, h2.le, h3, h4, ?_⟩
  have hn : (J.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hJ).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm, A6.wlen_eq_len hE c1 c2 hP c3 h1 h2.le h3, ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum J _ _ hmin).trans hsum

/-- **One end point is attached to the path.** -/
theorem attach (hE : Reg E) (hw : ContinuousOn w U) (h1w : ∀ x ∈ U, 1 ≤ w x) (hP : IsPath E P u v) (hPU : MapsTo P (Icc u v) U) {J : Finset ℤ} (hJ : J.Nonempty) {z : ℤ → Space d} {r : ℤ → ℝ} (hr : ∀ j ∈ J, 0 < r j)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (cband .round (z i) (r i) 6 7) (cband .round (z j) (r j) 6 7))
    (h : (∀ j ∈ J, ‖P u - z j‖ ≤ r j * 6 ∧ r j * 7 ≤ ‖P v - z j‖) ∨ ∀ j ∈ J, r j * 7 ≤ ‖P u - z j‖ ∧ ‖P v - z j‖ ≤ r j * 6)
    {W₀ : ℝ} (hW : 0 < W₀) (hVU : V ⊆ U) (hwV : ∀ p ∈ V, w p ≤ W₀) {ζ C : ℝ≥0∞} {y₀ : Space d} (hx : ∀ j ∈ J, ‖x - z j‖ ≤ r j * 6 ∧ r j * 7 ≤ ‖y₀ - z j‖) (hexit : intDist E V x y₀ < ζ)
    (hband : ∀ j ∈ J, oband .round (z j) (r j) (11 / 2) 8 ⊆ V)
    (hjoin : ∀ j ∈ J, ∀ (Q : ℝ → Space d) (a b : ℝ) (Q' : ℝ → Space d) (a' b' : ℝ), IsArm .round E (z j) (r j) 6 7 Q a b → IsArm .round E (z j) (r j) 6 7 Q' a' b' →
      Join E (oband .round (z j) (r j) (11 / 2) 8) Q a b Q' a' b' (C * (E.len Q a b + E.len Q' a' b'))) :
    ∃ q ∈ Icc u v, wdist E w U x (P q) ≤ ENNReal.ofReal W₀ * (ζ + C * (ζ + wlen E w P u v / J.card)) := by
  obtain ⟨j, hj, s, t, hs, hst, ht, harm, hle⟩ := cheap_arm hE hw (fun x hx => one_pos.trans_le (h1w x hx)) hP hPU hJ hr hdis h
  obtain ⟨Q, L, hQ, h0, h1, hL⟩ := Tkt.exists_arc_lt hexit
  have hQp := A7.isPath_of_arc hQ
  obtain ⟨a, b, ha, hab, hb, harm'⟩ := A7.exists_isArm (σ := .round) (z := z j) hE hQp (show r j * 6 < r j * 7 by linarith [hr j hj]) (Or.inl (by rw [h0, h1]; exact hx j hj))
  obtain ⟨q, hq, q', hq', hc⟩ := hjoin j hj _ _ _ _ _ _ harm' harm
  refine ⟨q', ⟨hs.trans hq'.1, hq'.2.trans ht⟩, (wdist_le_mul hW hVU hwV _ _).trans ?_⟩
  gcongr
  refine (Tkt.intDist_triangle x (Q q) _).trans (add_le_add ?_ ((Tkt.intDist_anti (hband j hj) _ _).trans (hc.trans ?_)))
  · rw [← h0]
    refine (Tkt.intDist_le_len' hQ.isCurve hQ.mapsTo le_rfl (ha.trans hq.1) (hq.2.trans hb)).trans (le_trans ?_ hL.le)
    rw [← hQ.len]; exact eVariationOn.mono _ (Icc_subset_Icc le_rfl (hq.2.trans hb))
  · gcongr
    · refine le_trans ?_ hL.le
      rw [← hQ.len]; exact eVariationOn.mono _ (Icc_subset_Icc ha hb)
    · refine le_trans ?_ hle
      have h2 := A6.le_wlen (w := w) (c := 1) harm.toIsPath fun q hq => h1w _ (hPU ⟨hs.trans hq.1, hq.2.trans ht⟩)
      simpa using h2

/-- both ends attached to one path -/
theorem both_ends (hE : Reg E) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsPath E P u v) (hPU : MapsTo P (Icc u v) U) {α β : ℝ≥0∞} (hx : ∃ q ∈ Icc u v, wdist E w U x (P q) ≤ α) (hy : ∃ q ∈ Icc u v, wdist E w U y (P q) ≤ β) :
    wdist E w U x y ≤ α + wlen E w P u v + β := by
  obtain ⟨q, hq, h1⟩ := hx
  obtain ⟨q', hq', h2⟩ := hy
  have key : ∀ {s t : ℝ}, u ≤ s → s ≤ t → t ≤ v → wdist E w U (P s) (P t) ≤ wlen E w P u v := fun hs hst ht =>
    (A6.wdist_le (A7.isPath_sub hP hs hst ht) (hPU.mono_left (Icc_subset_Icc hs ht))).trans (A6.wlen_sub_le hE hw hpos hP hPU hs hst ht)
  have h3 : wdist E w U (P q) (P q') ≤ wlen E w P u v := by
    rcases le_total q q' with h | h
    · exact key hq.1 h hq'.2
    · rw [A6.wdist_comm hE hw hpos]; exact key hq'.1 h hq.2
  rw [A6.wdist_comm hE hw hpos] at h2
  exact (A6.wdist_triangle hE hw hpos _ (P q') _).trans (add_le_add ((A6.wdist_triangle hE hw hpos _ (P q) _).trans (add_le_add h1 h3)) h2)

end ChargeContinuity.P7
