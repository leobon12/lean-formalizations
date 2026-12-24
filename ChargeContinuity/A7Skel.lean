import ChargeContinuity.SkelDef
import ChargeContinuity.A7Main

/-!
# `StA7` in the words of `SkelDef`: `IsPath`, `IsArm`, `armCost`, `spn`, `wlen`

* `exists_isArm`: every path which traverses a band has an arm of the band as a subpath (either direction, round or cubic).
* `armCost_pos`: the arms of a band have a positive minimal cost; `finite_arms`: a path has only finitely many non-overlapping arms.
* `spn_eq`: `spn` is the length between the first and the last hit.
* `wlen_concat`: weighted lengths add up over an infinite concatenation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (Sh gau cband IsPath IsArm armCost spn visits wlen)
open scoped ENNReal

namespace ChargeContinuity.A7
variable {d : ℕ} {D : ExtMetric (Space d)} {S F : Set (Space d)} {P : ℝ → Space d} {u v L r a b : ℝ} {z : Space d} {σ : Sh}

theorem isPath_of_arc (h : IsArc D S P L) : IsPath D P 0 L := ⟨h.isCurve, by rw [h.len]; exact ENNReal.ofReal_ne_top⟩

theorem isPath_sub (h : IsPath D P u v) {s t : ℝ} (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : IsPath D P s t :=
  ⟨⟨hst, h.curve.2.mono (Icc_subset_Icc hs ht)⟩, ne_top_of_le_ne_top h.finite (eVariationOn.mono _ (Icc_subset_Icc hs ht))⟩

theorem continuous_gau (σ : Sh) (z : Space d) : Continuous fun x => gau σ (x - z) := by
  cases σ
  · exact continuous_norm.comp (continuous_id.sub continuous_const)
  · exact continuous_norm.comp ((PiLp.continuous_ofLp 2 _).comp (continuous_id.sub continuous_const))

/-- **A path which traverses a band has an arm of it as a subpath**, in either direction. -/
theorem exists_isArm (hD : Reg D) (hP : IsPath D P u v) (hab : r * a < r * b)
    (h : (gau σ (P u - z) ≤ r * a ∧ r * b ≤ gau σ (P v - z)) ∨ (r * b ≤ gau σ (P u - z) ∧ gau σ (P v - z) ≤ r * a)) :
    ∃ s t, u ≤ s ∧ s < t ∧ t ≤ v ∧ IsArm σ D z r a b P s t := by
  have hc := isCurve_continuousOn hD hP.curve
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨s, t, hs, hst, ht, h2, h3, h4, -⟩ := exists_arm (continuous_gau σ z) hc hP.curve.1 hab h0 h1
    refine ⟨s, t, hs, hst, ht, isPath_sub hP hs hst.le ht, fun x hx => ?_, Or.inl ⟨h2, h3⟩⟩
    change r * a ≤ gau σ (P x - z) ∧ gau σ (P x - z) ≤ r * b
    rcases hx.1.eq_or_lt with rfl | hx1
    · exact ⟨h2.ge, h2.le.trans hab.le⟩
    rcases hx.2.eq_or_lt with rfl | hx2
    · exact ⟨hab.le.trans h3.ge, h3.le⟩
    · exact ⟨(h4 x ⟨hx1, hx2⟩).1.le, (h4 x ⟨hx1, hx2⟩).2.le⟩
  · obtain ⟨s, t, hs, hst, ht, h2, h3, h4, -⟩ := exists_arm' (continuous_gau σ z) hc hP.curve.1 hab h0 h1
    refine ⟨s, t, hs, hst, ht, isPath_sub hP hs hst.le ht, fun x hx => ?_, Or.inr ⟨h2, h3⟩⟩
    change r * a ≤ gau σ (P x - z) ∧ gau σ (P x - z) ≤ r * b
    rcases hx.1.eq_or_lt with rfl | hx1
    · exact ⟨hab.le.trans h2.ge, h2.le⟩
    rcases hx.2.eq_or_lt with rfl | hx2
    · exact ⟨h3.ge, h3.le.trans hab.le⟩
    · exact ⟨(h4 x ⟨hx1, hx2⟩).1.le, (h4 x ⟨hx1, hx2⟩).2.le⟩

theorem isCompact_level (σ : Sh) (z : Space d) (c : ℝ) : IsCompact {x | gau σ (x - z) = c} := by
  have hcl : IsClosed {x | gau σ (x - z) = c} := isClosed_eq (continuous_gau σ z) continuous_const
  cases σ
  · refine (isCompact_closedBall z c).of_isClosed_subset hcl fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_eq hx
  · have h1 : IsCompact ((WithLp.toLp 2 : (Fin d → ℝ) → Space d) '' Metric.closedBall (WithLp.ofLp z) c) := (isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
    refine h1.of_isClosed_subset hcl fun x hx => ⟨WithLp.ofLp x, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_eq hx

theorem disjoint_level (h : r * a < r * b) : Disjoint {x : Space d | gau σ (x - z) = r * a} {x | gau σ (x - z) = r * b} :=
  disjoint_left.2 fun _ hx hx' => h.ne ((show _ = _ from hx).symm.trans hx')

/-- **The crossing cost of a band is positive.** -/
theorem armCost_pos (hD : Reg D) (σ : Sh) (z : Space d) (h : r * a < r * b) : 0 < armCost σ D z r a b := by
  have key : ∀ x y : Space d, gau σ (x - z) = r * a → gau σ (y - z) = r * b → setDist D {x | gau σ (x - z) = r * a} {x | gau σ (x - z) = r * b} ≤ D (x, y) := fun x y hx hy =>
    (iInf₂_le x hx).trans (iInf₂_le y hy)
  refine (Tkt.setDist_pos hD (isCompact_level σ z _) (isCompact_level σ z _).isClosed (disjoint_level h)).trans_le ?_
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => ?_
  refine le_trans ?_ (D.le_len P hP.curve.1)
  rcases hP.ends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact key _ _ h0 h1
  · rw [D.comm]; exact key _ _ h1 h0

/-- A path has only finitely many non-overlapping arms of a band. -/
theorem finite_arms (hD : Reg D) (hP : IsPath D P u v) (h : r * a < r * b) {ι : Type*} {s t : ι → ℝ} (hs : ∀ i, u ≤ s i ∧ t i ≤ v) (hA : ∀ i, IsArm σ D z r a b P (s i) (t i))
    (hd : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) : Finite ι :=
  finite_pieces hP.curve hP.finite (fun i => ⟨(hs i).1, (hA i).curve.1, (hs i).2⟩) hd (armCost_pos hD σ z h).ne' fun i => iInf₂_le_of_le P (s i) (iInf₂_le_of_le (t i) (hA i) le_rfl)

/-- `spn` is the length between the first and the last hit. -/
theorem spn_eq {s t : ℝ} (h : IsFirstHit P u v F s) (h' : IsLastHit P u v F t) : spn D P u v F = D.len P s t := by
  have hne : (visits P u v F).Nonempty := ⟨s, h.mem, h.hit⟩
  rw [spn, ite_eq_left hne, h.eq_sInf, h'.eq_sSup]; rfl

/-- `∫_P w ds_D` is the length for `w·D`. -/
theorem wlen_eq (hD : Reg D) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hP : IsPath D P u v) : wlen D w P u v = (weylMet D w).len P u v := by
  rw [wlen, dite_eq_left hP, Tkt.len_weylMet hD hw hpos hP.curve hP.finite]

/-- Weighted lengths add up over an infinite concatenation (`R`, `Q`, `l` as in `exists_concat`). -/
theorem wlen_concat (hD : Reg D) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {R : ℝ → Space d} {Q : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hQ : ∀ n, IsArc D S (Q n) (l n)) (hs : Summable l)
    (hR : ∀ n, ∀ r ∈ Icc 0 (l n), R (clock l n + r) = Q n r) (hRa : IsArc D S R (∑' n, l n)) : wlen D w R 0 (∑' n, l n) = ∑' n, wlen D w (Q n) 0 (l n) := by
  rw [wlen_eq hD hw hpos (isPath_of_arc hRa), len_weylMet_concat hD hw hpos (fun n => (hQ n).1) hs hR hRa]
  exact tsum_congr fun n => (wlen_eq hD hw hpos (isPath_of_arc (hQ n))).symm

end ChargeContinuity.A7
