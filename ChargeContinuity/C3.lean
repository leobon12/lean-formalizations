import ChargeContinuity.C3Core

/-!
# Cutting a graph in a ball (Lemma 3.3 of the paper, page 14)

* `cut_graph`: round or cubic bands; the joining paths are attained; no error term.
* `cut_graph_inf`: the same if only the infimum of the joining costs is bounded; an error `δ > 0`, as small as one likes.
* `c3`: the statement `StC3` (`SkelC.lean`), word by word.

In all of them the whole open ball `{gau < ra}` is removed (the ball of half the radius would be enough), everything outside the open ball `{gau < rb}` stays (outside twice this ball would be enough), and `G' ⊆ G ∪ B`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs (isCurve_continuousOn)
open ChargeContinuity.Skel (Sh gau cband IsPath IsArm wlen wdist)
open ChargeContinuity.Skel.Sec3 (pathMeas Gr IsGr)
open scoped ENNReal

namespace ChargeContinuity.C3
variable {d : ℕ} {D : ExtMetric (Space d)} {w : Space d → ℝ} {V B : Set (Space d)} {G : Gr d} {z : Space d} {r a b : ℝ} {σ : Sh}

theorem isArm_iff {P : ℝ → Space d} {u v : ℝ} : FArm D (fun x => gau σ (x - z)) (r * a) (r * b) P u v ↔ IsArm σ D z r a b P u v :=
  ⟨fun h => ⟨h.toIsPath, fun _ hs => h.mapsTo _ hs, h.ends⟩, fun h => ⟨h.toIsPath, fun _ hs => h.mapsTo hs, h.ends⟩⟩

/-- a path on which the weight is continuous has finite weighted length -/
theorem wlen_ne_top (hD : Reg D) {S : Set (Space d)} (hw : ContinuousOn w S) {P : ℝ → Space d} {u v : ℝ} (h : IsPath D P u v) (hS : MapsTo P (Icc u v) S) : wlen D w P u v ≠ ∞ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hw.comp (isCurve_continuousOn hD h.curve) hS)
  rw [wlen, dite_eq_left h]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite) (NonposCharge.Proofs.Bind.arcIntegral_le h.curve h.finite (c := C) fun t ht => hC (mem_image_of_mem _ ht))

/-- below any bound larger than the weighted distance there is a path -/
theorem exists_path_lt {x y : Space d} {c : ℝ≥0∞} (h : wdist D w B x y < c) : ∃ (E : ℝ → Space d) (e e' : ℝ), IsPath D E e e' ∧ MapsTo E (Icc e e') B ∧ E e = x ∧ E e' = y ∧ wlen D w E e e' < c := by
  unfold wdist at h
  simp only [iInf_lt_iff] at h
  obtain ⟨E, e, e', h1, h2, h3, h4, h5⟩ := h
  exact ⟨E, e, e', h1, h2, h3, h4, h5⟩

/-- **`StC3` with attained joining paths**, for round and cubic bands. `Q` may be any number in `[0,∞]`; `w` is any function. -/
theorem cut_graph (hD : Reg D) (w : Space d → ℝ) (hG : IsGr D V G) (σ : Sh) (hab : r * a < r * b) (h0 : ∃ x ∈ G.im, gau σ (x - z) < r * a) (h1 : ∃ x ∈ G.im, r * b ≤ gau σ (x - z)) {Q : ℝ≥0∞}
    (hJ : ∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), IsArm σ D z r a b P u v → IsArm σ D z r a b P' u' v' → MapsTo P (Icc u v) G.im → MapsTo P' (Icc u' v') G.im →
      ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', ∃ (E : ℝ → Space d) (e e' : ℝ), IsPath D E e e' ∧ MapsTo E (Icc e e') B ∧ E e = P s ∧ E e' = P' s' ∧ wlen D w E e e' ≤ Q * (wlen D w P u v + wlen D w P' u' v')) :
    ∃ G' : Gr d, IsGr D (G.im ∪ B) G' ∧ G.im ∩ {x | r * b ≤ gau σ (x - z)} ⊆ G'.im ∧ G'.im ⊆ (G.im ∩ {x | r * a ≤ gau σ (x - z)}) ∪ B ∧
      G'.mass D w univ + G.mass D w {x | gau σ (x - z) < r * a} ≤ G.mass D w univ + 2 * Q * G.mass D w (cband σ z r a b) := by
  obtain ⟨N, hN⟩ := core hD w hG (A7.continuous_gau σ z) hab h0 h1
  obtain ⟨G', h2, h3, h4, h5⟩ := hN B Q 0 fun P u v P' u' v' hP hP' hS hS' => by
    simp only [add_zero]; exact hJ P u v P' u' v' (isArm_iff.1 hP) (isArm_iff.1 hP') hS hS'
  exact ⟨G', h2, h3, h4, by rw [mul_zero, add_zero] at h5; exact h5⟩

/-- **`StC3` with a bound of the infimum of the joining costs**, for round and cubic bands, with an error `δ`. -/
theorem cut_graph_inf (hD : Reg D) (hw : ContinuousOn w G.im) (hG : IsGr D V G) (σ : Sh) (hab : r * a < r * b) (h0 : ∃ x ∈ G.im, gau σ (x - z) < r * a) (h1 : ∃ x ∈ G.im, r * b ≤ gau σ (x - z))
    {Q : ℝ≥0∞} (hQ : Q ≠ ∞)
    (hJ : ∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), IsArm σ D z r a b P u v → IsArm σ D z r a b P' u' v' → MapsTo P (Icc u v) G.im → MapsTo P' (Icc u' v') G.im →
      ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', wdist D w B (P s) (P' s') ≤ Q * (wlen D w P u v + wlen D w P' u' v')) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ G' : Gr d, IsGr D (G.im ∪ B) G' ∧ G.im ∩ {x | r * b ≤ gau σ (x - z)} ⊆ G'.im ∧ G'.im ⊆ (G.im ∩ {x | r * a ≤ gau σ (x - z)}) ∪ B ∧
      G'.mass D w univ + G.mass D w {x | gau σ (x - z) < r * a} ≤ G.mass D w univ + 2 * Q * G.mass D w (cband σ z r a b) + δ := by
  obtain ⟨N, hN⟩ := core hD w hG (A7.continuous_gau σ z) hab h0 h1
  have hδ' : δ / N ≠ 0 := ENNReal.div_ne_zero.2 ⟨hδ, ENNReal.natCast_ne_top N⟩
  obtain ⟨G', h2, h3, h4, h5⟩ := hN B Q (δ / N) fun P u v P' u' v' hP hP' hS hS' => by
    obtain ⟨s, hs, s', hs', h⟩ := hJ P u v P' u' v' (isArm_iff.1 hP) (isArm_iff.1 hP') hS hS'
    have hfin : Q * (wlen D w P u v + wlen D w P' u' v') ≠ ∞ := ENNReal.mul_ne_top hQ (ENNReal.add_ne_top.2 ⟨wlen_ne_top hD hw hP.toIsPath hS, wlen_ne_top hD hw hP'.toIsPath hS'⟩)
    obtain ⟨E, e, e', k1, k2, k3, k4, k5⟩ := exists_path_lt (h.trans_lt (ENNReal.lt_add_right hfin hδ'))
    exact ⟨s, hs, s', hs', E, e, e', k1, k2, k3, k4, k5.le⟩
  exact ⟨G', h2, h3, h4, h5.trans (add_le_add le_rfl ENNReal.mul_div_le)⟩

/-- **`StC3`, cutting a graph in a ball**: the statement `StC3` in `SkelC.lean`. -/
theorem c3 (D : ExtMetric (Space d)) (hD : Reg D) (w : Space d → ℝ) (V B' : Set (Space d)) (x : Space d) (ρ₁ ρ₂ q : ℝ) (hw : ContinuousOn w V) (_hpos : ∀ y ∈ V, 0 < w y) (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    (_hq : 0 ≤ q) (hB : B' ⊆ V) (hdis : Disjoint B' (Metric.ball x (ρ₁ / 2)))
    (hJ : ∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), IsArm .round D x 1 ρ₁ ρ₂ P u v → IsArm .round D x 1 ρ₁ ρ₂ P' u' v' → MapsTo P (Icc u v) V → MapsTo P' (Icc u' v') V →
      ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', wdist D w B' (P s) (P' s') ≤ ENNReal.ofReal q * (wlen D w P u v + wlen D w P' u' v'))
    (G : Gr d) (hG : IsGr D V G) (h0 : (G.im ∩ Metric.ball x ρ₁).Nonempty) (hout : ¬ G.im ⊆ Metric.ball x ρ₂) (ε : ℝ) (hε : 0 < ε) :
    ∃ G' : Gr d, IsGr D V G' ∧ G.im \ Metric.ball x ρ₂ ⊆ G'.im ∧ Disjoint G'.im (Metric.ball x (ρ₁ / 2)) ∧
      G'.mass D w univ + G.mass D w (Metric.ball x (ρ₁ / 2)) ≤ G.mass D w univ + ENNReal.ofReal (2 * q) * G.mass D w (cband .round x 1 ρ₁ ρ₂) + ENNReal.ofReal ε := by
  have hball : ∀ (ρ : ℝ) (y : Space d), y ∈ Metric.ball x ρ ↔ gau .round (y - x) < 1 * ρ := fun ρ y => by rw [Metric.mem_ball, dist_eq_norm, one_mul]; exact Iff.rfl
  obtain ⟨y, hy, hy'⟩ := h0
  obtain ⟨y₂, hy₂, hy₂'⟩ := not_subset.1 hout
  obtain ⟨G', k1, k2, k3, k4⟩ := cut_graph_inf (B := B') (z := x) (r := 1) (a := ρ₁) (b := ρ₂) hD (hw.mono hG.sub) hG .round (by linarith) ⟨y, hy, (hball _ _).1 hy'⟩
    ⟨y₂, hy₂, not_lt.1 fun h => hy₂' ((hball _ _).2 h)⟩ ENNReal.ofReal_ne_top (fun P u v P' u' v' hP hP' hS hS' => hJ P u v P' u' v' hP hP' (hS.mono_right hG.sub) (hS'.mono_right hG.sub)) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨G', ⟨k1.path, k1.cont, k1.sub.trans (union_subset hG.sub hB), k1.conn⟩, fun y hy => k2 ⟨hy.1, not_lt.1 fun h => hy.2 ((hball _ _).2 h)⟩, disjoint_left.2 fun y hy hy' => ?_, ?_⟩
  · rcases k3 hy with h | h
    · have h3 := (hball _ _).1 hy'
      exact absurd (show 1 * ρ₁ ≤ gau .round (y - x) from h.2) (not_le.2 (h3.trans (by linarith)))
    · exact disjoint_left.1 hdis h hy'
  · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact (add_le_add le_rfl (measure_mono fun y hy => ((hball _ _).1 hy).trans (by linarith : (1 : ℝ) * (ρ₁ / 2) < 1 * ρ₁))).trans k4

/-- "leaves `B(x,ρ₂)`" cannot be left out. If the region is inside the removed ball, there is no `G'` at all. -/
example {x : Space d} {ρ : ℝ} (hV : V ⊆ Metric.ball x ρ) : ¬ ∃ G' : Gr d, IsGr D V G' ∧ Disjoint G'.im (Metric.ball x ρ) := fun ⟨_, h, h'⟩ => by
  obtain ⟨y, hy⟩ := h.conn.nonempty
  exact disjoint_left.1 h' hy (hV (h.sub hy))

/-- buffer empty and one path through the band only: the hypothesis on the arms fails then, since an arm is also joined to itself inside the buffer. -/
example {Q δ : ℝ≥0∞} {f : Space d → ℝ} {p q : ℝ} {P : ℝ → Space d} {u v : ℝ} (h : FArm D f p q P u v) : ¬ Joins D w f p q univ ∅ Q δ := fun hJ => by
  obtain ⟨_, _, _, _, E, e, e', h1, h2, -⟩ := hJ P u v P u v h h (mapsTo_univ _ _) (mapsTo_univ _ _)
  exact h2 (left_mem_Icc.2 h1.curve.1)

end ChargeContinuity.C3
