import PositiveQMetric.S16.Inputs
import HigherDimLQGMetric.Routing.Lemma41Arc
import LQGMetric.Metric.InternalOps
import Mathlib.Topology.Connected.Clopen

/-!
# Rational rectifiable connectivity and shortening (SV-16.2)

Paper Lemma 13.17, lines 3564–3574, uses rational finite paths in connected
random open complements. The proof below propagates the one simultaneous
countable rational-buffered-box event to every Euclidean open connected set.
Simple-subarc and first-contact arguments retain the metric of `E` by working
on its finite component, as required by SV-16.2 and survey R3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

private theorem s16_exists_rational_buffer {d : ℕ}
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G)
    {x : HigherDimLFPP.Rd d} (hx : x ∈ G) :
    ∃ (c : Fin d → ℚ) (r : ℚ), 0 < r ∧
      x ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c) r ∧
      HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt c) (2 * r) ⊆ G := by
  let φ : (Fin d → ℝ) → HigherDimLFPP.Rd d := WithLp.toLp 2
  have hφ : Continuous φ := PiLp.continuous_toLp 2 _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hG.preimage hφ)
    (WithLp.ofLp x) hx
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
  have hrR : (0 : ℝ) < r := hr
  obtain ⟨c, hc⟩ := HigherDimLFPP.denseRange_ratPt.exists_mem_open
    (Metric.isOpen_ball : IsOpen (Metric.ball x (r : ℝ)))
    ⟨x, Metric.mem_ball_self hrR⟩
  have hcR : ‖HigherDimLFPP.ratPt c - x‖ < (r : ℝ) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hc
  refine ⟨c, r, by exact_mod_cast hrR, ?_, ?_⟩
  · intro i
    have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (HigherDimLFPP.ratPt c - x) i
    simpa only [PiLp.sub_apply, abs_sub_comm] using hi.trans_lt hcR
  · intro z hz
    apply hball
    change ‖WithLp.ofLp z - WithLp.ofLp x‖ < ε
    apply (pi_norm_lt_iff hε).mpr
    intro i
    have hci := (HigherDimLFPP.DGZ.abs_apply_le_norm
      (HigherDimLFPP.ratPt c - x) i).trans_lt hcR
    have hzi := hz i
    change |z i - HigherDimLFPP.ratPt c i| ≤ 2 * (r : ℝ) at hzi
    change |HigherDimLFPP.ratPt c i - x i| < (r : ℝ) at hci
    change |z i - x i| < ε
    calc
      |z i - x i| ≤ |z i - HigherDimLFPP.ratPt c i| +
          |HigherDimLFPP.ratPt c i - x i| := abs_sub_le _ _ _
      _ < 2 * (r : ℝ) + r := add_lt_add_of_le_of_lt hzi hci
      _ < ε := by linarith

/-- SV-16.2: a transitive relation on rational-coordinate points propagates from
rational buffered boxes to every connected open Euclidean set. The proof uses
open neighborhoods in the ambient connected set, rather than connectedness of
the rational subset. -/
theorem s16_rational_relation_connected {d : ℕ}
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G) (hGc : IsPreconnected G)
    (R : (Fin d → ℚ) → (Fin d → ℚ) → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hbox : ∀ (c : Fin d → ℚ) (r : ℚ), 0 < r →
      HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt c) (2 * r) ⊆ G →
      ∀ p q, HigherDimLFPP.ratPt p ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c) r →
        HigherDimLFPP.ratPt q ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c) r → R p q)
    {p q : Fin d → ℚ} (hp : HigherDimLFPP.ratPt p ∈ G)
    (hq : HigherDimLFPP.ratPt q ∈ G) : R p q := by
  let S : HigherDimLFPP.Rd d → HigherDimLFPP.Rd d → Prop := fun x y =>
    ∃ A B : Set (HigherDimLFPP.Rd d), IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ a b, HigherDimLFPP.ratPt a ∈ A → HigherDimLFPP.ratPt b ∈ B → R a b
  have hlocal : ∀ x ∈ G, ∀ᶠ y in 𝓝[G] x, S x y ∧ S y x := by
    intro x hx
    obtain ⟨c, r, hr, hxc, hbuf⟩ := s16_exists_rational_buffer hG hx
    let B := HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c) r
    have hBo : IsOpen B := HigherDimLFPP.DGZ.isOpen_obox _ _
    filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds hxc)] with y hy
    exact ⟨⟨B, B, hBo, hBo, hxc, hy, hbox c r hr hbuf⟩,
      ⟨B, B, hBo, hBo, hy, hxc, hbox c r hr hbuf⟩⟩
  have hStrans : ∀ x y z, x ∈ G → y ∈ G → z ∈ G → S x y → S y z → S x z := by
    intro x y z _ _ _ ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩
      ⟨C, F, hCo, hFo, hyC, hzF, hCF⟩
    obtain ⟨b, hb⟩ := HigherDimLFPP.denseRange_ratPt.exists_mem_open
      (hBo.inter hCo) ⟨y, hyB, hyC⟩
    refine ⟨A, F, hAo, hFo, hxA, hzF, ?_⟩
    intro a c ha hc
    exact htrans a b c (hAB a b ha hb.1) (hCF b c hb.2 hc)
  obtain ⟨A, B, _, _, hpA, hqB, hAB⟩ := hGc.induction₂' S hlocal hStrans hp hq
  exact hAB p q hpA hqB

/-- SV-16.2, rational finite-path connectivity, conditional only on the upstream
simultaneous rational buffered-box event (SV-12.2). `G` may be chosen after `E`. -/
theorem s16_rational_rectifiable_connected {d : ℕ}
    (E : ExtMetric (HigherDimLFPP.Rd d)) (hE : S16RationalBufferedBoxInput E)
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G) (hGc : IsConnected G)
    {p q : Fin d → ℚ} (hp : HigherDimLFPP.ratPt p ∈ G)
    (hq : HigherDimLFPP.ratPt q ∈ G) :
    ∃ P : Path (E.pt (HigherDimLFPP.ratPt p)) (E.pt (HigherDimLFPP.ratPt q)),
      (∀ t, E.val (P t) ∈ G) ∧ pathLength P ≠ ∞ := by
  apply s16_rational_relation_connected hG hGc.isPreconnected
    (fun a b => ∃ P : Path (E.pt (HigherDimLFPP.ratPt a)) (E.pt (HigherDimLFPP.ratPt b)),
      (∀ t, E.val (P t) ∈ G) ∧ pathLength P ≠ ∞) ?_ ?_ hp hq
  · intro a b c ⟨P, hP, hPf⟩ ⟨Q, hQ, hQf⟩
    refine ⟨P.trans Q, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hP _
      · exact hQ _
    · rw [pathLength_trans]
      exact ENNReal.add_ne_top.mpr ⟨hPf, hQf⟩
  · intro c r hr hbuf a b ha hb
    obtain ⟨P, hP, hPf⟩ := hE c r hr a b ha hb
    exact ⟨P, fun t => hbuf (hP t), hPf⟩

/-- SV-16.2, compact containment: with the metric-to-Euclidean continuity
bridge, the rational connector has compact Euclidean image contained in `G`.
This is a deterministic assertion on the same event, simultaneously for all `G`. -/
theorem s16_rational_rectifiable_compactly_connected {d : ℕ}
    (E : ExtMetric (HigherDimLFPP.Rd d)) (hE : S16RationalBufferedBoxInput E)
    (hEuclidean : Continuous E.val)
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G) (hGc : IsConnected G)
    {p q : Fin d → ℚ} (hp : HigherDimLFPP.ratPt p ∈ G)
    (hq : HigherDimLFPP.ratPt q ∈ G) :
    ∃ P : Path (E.pt (HigherDimLFPP.ratPt p)) (E.pt (HigherDimLFPP.ratPt q)),
      IsCompact (E.val '' range P) ∧ (E.val '' range P) ⊆ G ∧ pathLength P ≠ ∞ := by
  obtain ⟨P, hPG, hPf⟩ := s16_rational_rectifiable_connected E hE hG hGc hp hq
  refine ⟨P, ?_, ?_, hPf⟩
  · exact (isCompact_range P.continuous).image hEuclidean
  · rintro z ⟨w, ⟨t, rfl⟩, rfl⟩
    exact hPG t

namespace ExtMetric

private theorem s16_path_point_finite {α : Type*} (E : ExtMetric α)
    {x y : α} (P : Path (E.pt x) (E.pt y)) (hP : pathLength P ≠ ∞)
    (t : unitInterval) : E.FiniteDist x (E.val (P t)) := by
  have h := (edist_le_curveLength P.extend t.property.1).trans
    (curveLength_mono P.extend (le_refl (0 : ℝ)) t.property.2)
  rw [Path.extend_zero, Path.extend_apply P t.property] at h
  exact h.trans_lt (lt_top_iff_ne_top.mpr hP)

private def s16_liftPath {α : Type*} (E : ExtMetric α)
    {x y : α} (P : Path (E.pt x) (E.pt y)) (hP : pathLength P ≠ ∞) :
    Path (⟨E.pt x, E.finiteDist_equivalence.refl x⟩ : E.Component x)
      ⟨E.pt y, by simpa only [Path.target, E.val_pt] using E.s16_path_point_finite P hP 1⟩ where
  toFun t := ⟨P t, E.s16_path_point_finite P hP t⟩
  continuous_toFun := P.continuous.subtype_mk _
  source' := Subtype.ext P.source
  target' := Subtype.ext P.target

private theorem s16_liftPath_length {α : Type*} (E : ExtMetric α)
    {x y : α} (P : Path (E.pt x) (E.pt y)) (hP : pathLength P ≠ ∞) :
    pathLength (E.s16_liftPath P hP) = pathLength P := by
  let L := E.s16_liftPath P hP
  have hmap : L.map continuous_subtype_val = P := by ext t; rfl
  have h := pathLength_map_of_edist_eq (c := 1)
    (f := (Subtype.val : E.Component x → E.Space))
    (by intro a b; simp only [one_mul]; rfl) continuous_subtype_val L
  rw [hmap, one_mul] at h
  exact h.symm

/-- SV-16.2, simple-subarc clause: every finite `E` path with distinct endpoints
contains a simple metric-continuous subarc of no greater `E` length. Loop erasure
is performed in the genuine metric on the finite `E` component, never in the
Euclidean metric. The displayed interval is parametrized by its intrinsic length. -/
theorem s16_exists_simple_connector {α : Type*} (E : ExtMetric α)
    {x y : α} (hxy : x ≠ y) (P : Path (E.pt x) (E.pt y))
    (hP : pathLength P ≠ ∞) :
    ∃ (ℓ : ℝ) (Q : ℝ → α), 0 < ℓ ∧ E.IsCurve Q 0 ℓ ∧
      MapsTo Q (Icc 0 ℓ) (E.val '' range P) ∧ Q 0 = x ∧ Q ℓ = y ∧
      InjOn Q (Icc 0 ℓ) ∧ E.len Q 0 ℓ ≤ pathLength P := by
  let : MetricSpace (E.Component x) := E.componentMetricSpace x
  let L := E.s16_liftPath P hP
  have hLf : pathLength L ≠ ∞ := by rw [E.s16_liftPath_length]; exact hP
  obtain ⟨R, hRc, hRK, hR0, hR1, hRdist, hRinj⟩ :=
    HigherDimLQGMetric.lemma41_exists_simple_connector L hLf
  let a : E.Component x := ⟨E.pt x, E.finiteDist_equivalence.refl x⟩
  let b : E.Component x := ⟨E.pt y, by
    simpa only [Path.target, E.val_pt] using E.s16_path_point_finite P hP 1⟩
  let ℓ := (internalEDist (range L) a b).toReal
  let Q : ℝ → α := fun t => E.val (R t).val
  have hℓnonneg : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hQ0 : Q 0 = x := congrArg (fun z => E.val z.val) hR0
  have hQ1 : Q ℓ = y := congrArg (fun z => E.val z.val) hR1
  have hℓ : 0 < ℓ := by
    by_contra h
    have hzero : ℓ = 0 := le_antisymm (not_lt.mp h) hℓnonneg
    exact hxy (hQ0.symm.trans (hzero ▸ hQ1))
  have hlen : E.len Q 0 ℓ = curveLength R 0 ℓ := by
    change curveLength ((Subtype.val : E.Component x → E.Space) ∘ R) 0 ℓ = _
    simpa only [one_mul] using curveLength_comp_of_edist_eq (c := 1)
      (f := (Subtype.val : E.Component x → E.Space))
      (by intro a b; simp only [one_mul]; rfl) R 0 ℓ
  refine ⟨ℓ, Q, hℓ, ⟨hℓ.le, continuous_subtype_val.comp_continuousOn hRc⟩,
    ?_, hQ0, hQ1, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu⟩ := hRK ht
    exact ⟨P u, mem_range_self u, congrArg (fun z => E.val z.val) hu⟩
  · intro s hs t ht heq
    apply hRinj hs ht
    exact Subtype.ext heq
  · rw [hlen]
    apply (HigherDimLQGMetric.lemma41_intrinsic_arc_length hRdist).trans
    have hfin := HigherDimLQGMetric.lemma41_pathImage_internal_finite L hLf
      (show a ∈ range L from ⟨0, L.source⟩)
      (show b ∈ range L from ⟨1, L.target⟩)
    rw [ENNReal.ofReal_toReal hfin]
    exact (internalEDist_le_pathLength L (fun t => mem_range_self t)).trans_eq
      (E.s16_liftPath_length P hP)

/-- SV-16.2, closed-target version. Closedness is stated in the actual `E`
topology. An ambient-closed target satisfies it whenever the inverse-modulus
bridge makes `E.val` continuous. The returned first-contact subarc remains in
the original image and has no greater `E` length. -/
theorem s16_first_contact_arc {α : Type*} (E : ExtMetric α)
    {x y : α} (P : Path (E.pt x) (E.pt y)) (hP : pathLength P ≠ ∞)
    {C : Set α} (hC : IsClosed (E.val ⁻¹' C)) (hxC : x ∉ C) (hyC : y ∈ C) :
    ∃ z ∈ C ∩ (E.val '' range P), ∃ (ℓ : ℝ) (Q : ℝ → α),
      0 < ℓ ∧ E.IsCurve Q 0 ℓ ∧ MapsTo Q (Icc 0 ℓ) (E.val '' range P) ∧
      Q 0 = x ∧ Q ℓ = z ∧ InjOn Q (Icc 0 ℓ) ∧
      E.len Q 0 ℓ ≤ pathLength P ∧ ∀ t ∈ Icc 0 ℓ, t < ℓ → Q t ∉ C := by
  let : MetricSpace (E.Component x) := E.componentMetricSpace x
  let L := E.s16_liftPath P hP
  have hLf : pathLength L ≠ ∞ := by rw [E.s16_liftPath_length]; exact hP
  let a : E.Component x := ⟨E.pt x, E.finiteDist_equivalence.refl x⟩
  let T : Set (E.Component x) := {z | E.val z.val ∈ C}
  have hT : IsClosed T := hC.preimage continuous_subtype_val
  obtain ⟨z, hz, R, hℓ, hRc, hRK, hR0, hR1, hRinj, hRavoid, hRdist⟩ :=
    HigherDimLQGMetric.lemma41_first_contact_closed L hLf hT hxC hyC
  let ℓ := (internalEDist (range L) a z).toReal
  let Q : ℝ → α := fun t => E.val (R t).val
  have himage : ∀ w ∈ range L, E.val w.val ∈ E.val '' range P := by
    intro w ⟨u, hu⟩
    exact ⟨P u, mem_range_self u, congrArg (fun v => E.val v.val) hu⟩
  have hlen : E.len Q 0 ℓ = curveLength R 0 ℓ := by
    change curveLength ((Subtype.val : E.Component x → E.Space) ∘ R) 0 ℓ = _
    simpa only [one_mul] using curveLength_comp_of_edist_eq (c := 1)
      (f := (Subtype.val : E.Component x → E.Space))
      (by intro u v; simp only [one_mul]; rfl) R 0 ℓ
  refine ⟨E.val z.val, ⟨hz.1, himage z hz.2⟩, ℓ, Q, hℓ,
    ⟨hℓ.le, continuous_subtype_val.comp_continuousOn hRc⟩,
    (fun t ht => himage (R t) (hRK ht)),
    congrArg (fun v => E.val v.val) hR0,
    congrArg (fun v => E.val v.val) hR1, ?_, ?_, hRavoid⟩
  · intro s hs t ht heq
    exact hRinj hs ht (Subtype.ext heq)
  · rw [hlen]
    apply (HigherDimLQGMetric.lemma41_intrinsic_arc_length hRdist).trans
    have hfin := HigherDimLQGMetric.lemma41_pathImage_internal_finite L hLf
      (show a ∈ range L from ⟨0, L.source⟩) hz.2
    rw [ENNReal.ofReal_toReal hfin]
    obtain ⟨t, rfl⟩ := hz.2
    have hmaps : MapsTo L.extend (Icc 0 (t : ℝ)) (range L) := by
      intro s hs
      rw [Path.extend_apply L ⟨hs.1, hs.2.trans t.property.2⟩]
      exact mem_range_self _
    have hdist := internalEDist_le_curveLength t.property.1
      L.continuous_extend.continuousOn hmaps
    rw [Path.extend_zero, Path.extend_apply L t.property] at hdist
    exact (hdist.trans (curveLength_mono L.extend (le_refl (0 : ℝ)) t.property.2)).trans_eq
      (E.s16_liftPath_length P hP)

/-- SV-16.2, Euclidean/topological embedding adapter. The only compatibility
property used is continuity from the metric topology to the ambient topology;
compact-to-Hausdorff then turns an injective metric-continuous arc into an
ambient closed embedding. -/
theorem s16_arc_isClosedEmbedding {α : Type*} [TopologicalSpace α] [T2Space α]
    (E : ExtMetric α) (hEuclidean : Continuous E.val) {Q : ℝ → α} {a b : ℝ}
    (hQ : E.IsCurve Q a b) (hinj : InjOn Q (Icc a b)) :
    IsClosedEmbedding (fun t : Icc a b => Q t) := by
  apply Continuous.isClosedEmbedding
  · exact continuousOn_iff_continuous_domRestrict.mp (hEuclidean.comp_continuousOn hQ.2)
  · intro s t hst
    exact Subtype.ext (hinj s.property t.property hst)

end ExtMetric

#print axioms s16_rational_rectifiable_connected
#print axioms s16_rational_rectifiable_compactly_connected
#print axioms ExtMetric.s16_exists_simple_connector
#print axioms ExtMetric.s16_first_contact_arc
#print axioms ExtMetric.s16_arc_isClosedEmbedding

end PositiveQMetric
