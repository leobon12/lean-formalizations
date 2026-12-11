import PositiveQMetric.S08.AnnularGrid
import PositiveQMetric.S08.FallbackArithmetic
import PositiveQMetric.S06.Network
import HigherDimLFPP.Perc.Lattice
import HigherDimLQGMetric.DGZ.CompareDisc

/-!
# SV-08.9: the deterministic smooth fallback lattice

Proposition 8.2, proof, the terminal-failure fallback and (8.4), paper text lines 1720–1735
(PDF p. 32), with the boundary details of lines 1736–1754 (inward lattices, held-coordinate
connectivity).

The fallback core is the *entire* axis-aligned lattice annulus of mesh `h`: its vertices are
`c + h z` for `z` in the rectangular annular grid `armAnnularGrid lower upper inner` (a lattice box
`lower ≤ z ≤ upper` — which encodes inward clipping in an orthant — with the open inner cube
`‖z‖_∞ < inner` removed), and its edges are all nearest-neighbour segments between grid vertices.
It is a `PolygonalTrace` in the exact §6 sense, so its mass is the literal Hausdorff union mass.

Proved here, deterministically and for an arbitrary density `w`:
* the trace lies in the physical annular box band and is connected (held-coordinate routing,
  `armAnnularGrid_connected`), and contains every grid vertex;
* the edge count is at most `2d · #grid ≤ 2d (2R+1)^d`, each edge has length at most `h`,
  so the mass is at most `2d (2R+1)^d · h · M` when `w ≤ M` on the trace — the bound (8.4)
  `C h^{1-d} e^{ξ S}` once `R ≤ C/h` and `M = e^{ξ S}`;
* every point `p` of the middle band (scaled coordinates inside the box up to a margin `K`, and
  sup-coordinate at least `inner + K + 1/2`) is joined to a grid vertex by a straight segment
  inside the closed cube `cbox p ((K+1/2)h)` (so of Euclidean length at most `√d (K+1/2) h`),
  staying in every open half-space `s_i q_i > 0` containing `p` whose clipped bound is positive.

The relative cost `C 2^{-bL}` then follows from `fallback_attachment_le` (FallbackArithmetic).
No field input or probability is used.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-! ### Polygonal traces from finite edge sets -/

namespace PolygonalTrace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite set of abstract edges realized by straight segments between their endpoint images. -/
def ofFinset (S : Finset (X × X)) (f : X → E) (hne : ∀ p ∈ S, f p.1 ≠ f p.2) :
    PolygonalTrace E where
  edgeCount := S.card
  start := fun i => f (S.equivFin.symm i).1.1
  finish := fun i => f (S.equivFin.symm i).1.2
  nondegenerate := fun i => hne _ (S.equivFin.symm i).2

theorem trace_ofFinset (S : Finset (X × X)) (f : X → E) (hne : ∀ p ∈ S, f p.1 ≠ f p.2) :
    (ofFinset S f hne).trace = ⋃ p ∈ S, segment ℝ (f p.1) (f p.2) := by
  ext y
  simp only [trace, ofFinset, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, (S.equivFin.symm i).2, hi⟩
  · rintro ⟨p, hp, hy⟩
    refine ⟨S.equivFin ⟨p, hp⟩, ?_⟩
    simpa using hy

end PolygonalTrace

/-! ### The fallback lattice -/

variable {d : ℕ}

instance instDecidableRelLAdj : DecidableRel (LAdj (d := d)) := fun x y =>
  inferInstanceAs (Decidable (∑ i, |x i - y i| = 1))

/-- Straight segments are compact. -/
theorem segment_isCompact' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- The physical vertex `c + h z`. -/
def fbPt (c : Space d) (h : ℝ) (z : Zd d) : Space d := c + latPt h z

theorem fbPt_apply (c : Space d) (h : ℝ) (z : Zd d) (i : Fin d) :
    fbPt c h z i = c i + h * (z i : ℝ) := rfl

theorem fbPt_injective (c : Space d) {h : ℝ} (hh : 0 < h) : Function.Injective (fbPt c h) := by
  intro z w hzw
  funext i
  have := congrArg (fun p : Space d => p i) hzw
  simp only [fbPt_apply, add_right_inj] at this
  exact_mod_cast mul_left_cancel₀ hh.ne' this

/-- The grid as a finset. -/
def fbGrid (lower upper : Zd d) (inner : ℤ) : Finset (Zd d) :=
  (armAnnularGrid_finite lower upper inner).toFinset

theorem mem_fbGrid {lower upper : Zd d} {inner : ℤ} {z : Zd d} :
    z ∈ fbGrid lower upper inner ↔ z ∈ armAnnularGrid lower upper inner :=
  (armAnnularGrid_finite lower upper inner).mem_toFinset

/-- All nearest-neighbour edges of the grid (each unordered edge appears in both orientations;
this only doubles the edge-sum upper bound and does not change the union trace). -/
def fbEdges (lower upper : Zd d) (inner : ℤ) : Finset (Zd d × Zd d) :=
  (fbGrid lower upper inner ×ˢ fbGrid lower upper inner).filter (fun p => LAdj p.1 p.2)

theorem mem_fbEdges {lower upper : Zd d} {inner : ℤ} {p : Zd d × Zd d} :
    p ∈ fbEdges lower upper inner ↔
      p.1 ∈ armAnnularGrid lower upper inner ∧ p.2 ∈ armAnnularGrid lower upper inner ∧
        LAdj p.1 p.2 := by
  simp only [fbEdges, Finset.mem_filter, Finset.mem_product, mem_fbGrid, and_assoc]

/-- The fallback lattice as an exact §6 polygonal trace. -/
def fbLattice (c : Space d) {h : ℝ} (hh : 0 < h) (lower upper : Zd d) (inner : ℤ) :
    PolygonalTrace (Space d) :=
  PolygonalTrace.ofFinset (fbEdges lower upper inner) (fbPt c h)
    (fun p hp => fun heq => (mem_fbEdges.mp hp).2.2.ne (fbPt_injective c hh heq))

theorem fbLattice_trace (c : Space d) {h : ℝ} (hh : 0 < h) (lower upper : Zd d) (inner : ℤ) :
    (fbLattice c hh lower upper inner).trace =
      ⋃ p ∈ fbEdges lower upper inner, segment ℝ (fbPt c h p.1) (fbPt c h p.2) :=
  PolygonalTrace.trace_ofFinset _ _ _

theorem fbLattice_edgeCount (c : Space d) {h : ℝ} (hh : 0 < h) (lower upper : Zd d)
    (inner : ℤ) : (fbLattice c hh lower upper inner).edgeCount =
      (fbEdges lower upper inner).card := rfl

/-- Edge count: each grid vertex has at most `2d` lattice neighbours. -/
theorem card_fbEdges_le (lower upper : Zd d) (inner : ℤ) :
    (fbEdges lower upper inner).card ≤ 2 * d * (fbGrid lower upper inner).card := by
  classical
  let g : Zd d × (Fin d × Bool) → Zd d × Zd d := fun q =>
    (q.1, if q.2.2 then q.1 + Pi.single q.2.1 1 else q.1 - Pi.single q.2.1 1)
  have hsub : fbEdges lower upper inner ⊆
      (fbGrid lower upper inner ×ˢ (Finset.univ : Finset (Fin d × Bool))).image g := by
    intro p hp
    obtain ⟨h1, -, hadj⟩ := mem_fbEdges.mp hp
    obtain ⟨i, hi | hi⟩ := hadj.exists_eq_add_single
    · refine Finset.mem_image.mpr ⟨(p.1, (i, true)), ?_, ?_⟩
      · simp [mem_fbGrid.mpr h1]
      · simp only [g, if_true]
        rw [← hi]
    · refine Finset.mem_image.mpr ⟨(p.1, (i, false)), ?_, ?_⟩
      · simp [mem_fbGrid.mpr h1]
      · simp only [g, Bool.false_eq_true, if_false]
        rw [hi, add_sub_cancel_right]
        exact Prod.ext hi.symm rfl
  calc (fbEdges lower upper inner).card
      ≤ ((fbGrid lower upper inner ×ˢ (Finset.univ : Finset (Fin d × Bool))).image g).card :=
        Finset.card_le_card hsub
    _ ≤ (fbGrid lower upper inner ×ˢ (Finset.univ : Finset (Fin d × Bool))).card :=
        Finset.card_image_le
    _ = 2 * d * (fbGrid lower upper inner).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]
        ring

/-- The grid count in a symmetric containing box. -/
theorem card_fbGrid_le (lower upper : Zd d) (inner : ℤ) (R : ℕ)
    (hbound : ∀ i, -(R : ℤ) ≤ lower i ∧ upper i ≤ R) :
    (fbGrid lower upper inner).card ≤ (2 * R + 1) ^ d :=
  armAnnularGrid_card_le lower upper inner R hbound

/-- A nearest-neighbour lattice edge of mesh `h` has Euclidean length at most `h`. -/
theorem dist_fbPt_le_of_lAdj (c : Space d) {h : ℝ} (hh : 0 ≤ h) {z w : Zd d}
    (hzw : LAdj z w) : dist (fbPt c h z) (fbPt c h w) ≤ h := by
  rw [EuclideanSpace.dist_eq]
  have hw := hzw.withinInf
  have hsum : ∑ i, dist (fbPt c h z i) (fbPt c h w i) ^ 2 ≤ h ^ 2 := by
    have hterm : ∀ i, dist (fbPt c h z i) (fbPt c h w i) ^ 2 ≤ h ^ 2 * (|z i - w i| : ℝ) := by
      intro i
      rw [Real.dist_eq, fbPt_apply, fbPt_apply]
      have heq : c i + h * (z i : ℝ) - (c i + h * (w i : ℝ)) = h * ((z i - w i : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg hh, mul_pow, sq_abs]
      have h1 : |((z i - w i : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hw i
      have h0 : 0 ≤ |((z i - w i : ℤ) : ℝ)| := abs_nonneg _
      have : ((z i - w i : ℤ) : ℝ) ^ 2 ≤ |((z i - w i : ℤ) : ℝ)| := by
        rw [← sq_abs]; nlinarith
      have hc : (|z i - w i| : ℝ) = |((z i - w i : ℤ) : ℝ)| := by push_cast; rfl
      rw [hc]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg h)
    calc ∑ i, dist (fbPt c h z i) (fbPt c h w i) ^ 2
        ≤ ∑ i, h ^ 2 * (|z i - w i| : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = h ^ 2 * ((∑ i, |z i - w i| : ℤ) : ℝ) := by push_cast; rw [Finset.mul_sum]
      _ = h ^ 2 := by rw [show (∑ i, |z i - w i|) = 1 from hzw]; simp
  calc Real.sqrt (∑ i, dist (fbPt c h z i) (fbPt c h w i) ^ 2)
      ≤ Real.sqrt (h ^ 2) := Real.sqrt_le_sqrt hsum
    _ = h := Real.sqrt_sq hh

/-- **(8.4), mass part.** If the density is at most `M` on the lattice trace, the literal
union mass is at most `#edges · h · M ≤ 2d · #grid · h · M`. -/
theorem fbLattice_mass_le (c : Space d) {h : ℝ} (hh : 0 < h) (lower upper : Zd d) (inner : ℤ)
    (w : Space d → ℝ≥0∞) (M : ℝ≥0∞)
    (hw : ∀ x ∈ (fbLattice c hh lower upper inner).trace, w x ≤ M) :
    (fbLattice c hh lower upper inner).mass w ≤
      ((2 * d * (fbGrid lower upper inner).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * M := by
  classical
  let A := fbLattice c hh lower upper inner
  have hseg : ∀ i : Fin A.edgeCount,
      (∫⁻ x in segment ℝ (A.start i) (A.finish i), w x ∂(Measure.hausdorffMeasure 1)) ≤
        ENNReal.ofReal h * M := by
    intro i
    have hsubtr : segment ℝ (A.start i) (A.finish i) ⊆ A.trace :=
      fun x hx => mem_iUnion.mpr ⟨i, hx⟩
    have hmeas : MeasurableSet (segment ℝ (A.start i) (A.finish i)) :=
      (segment_isCompact' _ _).isClosed.measurableSet
    calc (∫⁻ x in segment ℝ (A.start i) (A.finish i), w x ∂(Measure.hausdorffMeasure 1))
        ≤ ∫⁻ _x in segment ℝ (A.start i) (A.finish i), M ∂(Measure.hausdorffMeasure 1) :=
          setLIntegral_mono' hmeas fun x hx => hw x (hsubtr hx)
      _ = M * edist (A.start i) (A.finish i) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hausdorffMeasure_segment]
      _ ≤ M * ENNReal.ofReal h := by
          apply mul_le_mul' le_rfl
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          have hp := ((fbEdges lower upper inner).equivFin.symm i).2
          exact dist_fbPt_le_of_lAdj c hh.le (mem_fbEdges.mp hp).2.2
      _ = ENNReal.ofReal h * M := mul_comm _ _
  calc A.mass w ≤ ∑ i, ∫⁻ x in segment ℝ (A.start i) (A.finish i),
        w x ∂(Measure.hausdorffMeasure 1) := A.mass_le_sum w
    _ ≤ ∑ _i : Fin A.edgeCount, ENNReal.ofReal h * M := Finset.sum_le_sum fun i _ => hseg i
    _ = (A.edgeCount : ℝ≥0∞) * (ENNReal.ofReal h * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((2 * d * (fbGrid lower upper inner).card : ℕ) : ℝ≥0∞) * (ENNReal.ofReal h * M) := by
        apply mul_le_mul' _ le_rfl
        exact_mod_cast card_fbEdges_le lower upper inner
    _ = _ := by ring

/-- Lattice edges stay in the physical annular box band (with `inner ≥ 1`): every point of an
edge segment has scaled coordinates in the box and sup-coordinate at least `inner`. -/
theorem fbEdge_segment_band (c : Space d) {h : ℝ} (hh : 0 < h) {lower upper : Zd d}
    {inner : ℤ} (hinner : 1 ≤ inner) {z w : Zd d} (hz : z ∈ armAnnularGrid lower upper inner)
    (hw : w ∈ armAnnularGrid lower upper inner) (hzw : LAdj z w) {q : Space d}
    (hq : q ∈ segment ℝ (fbPt c h z) (fbPt c h w)) :
    (∀ i, h * lower i ≤ q i - c i ∧ q i - c i ≤ h * upper i) ∧
      ∃ i, h * inner ≤ |q i - c i| := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have hcoord : ∀ i, (s • fbPt c h z + t • fbPt c h w) i - c i =
      h * (s * (z i : ℝ) + t * (w i : ℝ)) := by
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fbPt_apply]
    have : t = 1 - s := by linarith
    subst this
    ring
  refine ⟨fun i => ?_, ?_⟩
  · rw [hcoord]
    have hz1 := (hz.1 i).1
    have hz2 := (hz.1 i).2
    have hw1 := (hw.1 i).1
    have hw2 := (hw.1 i).2
    have hz1' : (lower i : ℝ) ≤ z i := by exact_mod_cast hz1
    have hz2' : (z i : ℝ) ≤ upper i := by exact_mod_cast hz2
    have hw1' : (lower i : ℝ) ≤ w i := by exact_mod_cast hw1
    have hw2' : (w i : ℝ) ≤ upper i := by exact_mod_cast hw2
    have hlo : (lower i : ℝ) ≤ s * (z i : ℝ) + t * (w i : ℝ) :=
      calc (lower i : ℝ) = s * lower i + t * lower i := by rw [← add_mul, hst, one_mul]
        _ ≤ s * (z i : ℝ) + t * (w i : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hz1' hs) (mul_le_mul_of_nonneg_left hw1' ht)
    have hhi : s * (z i : ℝ) + t * (w i : ℝ) ≤ upper i :=
      calc s * (z i : ℝ) + t * (w i : ℝ) ≤ s * upper i + t * upper i :=
          add_le_add (mul_le_mul_of_nonneg_left hz2' hs) (mul_le_mul_of_nonneg_left hw2' ht)
        _ = upper i := by rw [← add_mul, hst, one_mul]
    exact ⟨mul_le_mul_of_nonneg_left hlo hh.le, mul_le_mul_of_nonneg_left hhi hh.le⟩
  · obtain ⟨k, hk | hk⟩ := hzw.exists_eq_add_single
    all_goals
      by_cases hex : ∃ i, i ≠ k ∧ inner ≤ |z i|
      · obtain ⟨i, hik, hi⟩ := hex
        refine ⟨i, ?_⟩
        rw [hcoord]
        have hwi : w i = z i := by
          first
          | (rw [hk]; simp [Pi.single_apply, hik])
          | (have := congrFun hk i; simp [Pi.single_apply, hik] at this; exact this.symm)
        rw [hwi, ← add_mul, show s + t = 1 from hst, one_mul, abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hh.le
      · push Not at hex
        obtain ⟨i, hi⟩ := hz.2
        obtain ⟨j, hj⟩ := hw.2
        have hik : i = k := by
          by_contra hne; exact absurd hi (not_le.mpr (hex i hne))
        have hjk : j = k := by
          by_contra hne
          have hwj : w j = z j := by
            first
            | (rw [hk]; simp [Pi.single_apply, hne])
            | (have := congrFun hk j; simp [Pi.single_apply, hne] at this; exact this.symm)
          rw [hwj] at hj
          exact absurd hj (not_le.mpr (hex j hne))
        subst hik
        rw [hjk] at hj
        refine ⟨i, ?_⟩
        rw [hcoord, abs_mul, abs_of_pos hh]
        apply mul_le_mul_of_nonneg_left _ hh.le
        have hzi : (inner : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast hi
        have hwi : (inner : ℝ) ≤ |(w i : ℝ)| := by exact_mod_cast hj
        have hin1 : (1 : ℝ) ≤ inner := by exact_mod_cast hinner
        have hdiff : |(z i : ℝ) - (w i : ℝ)| ≤ 1 := by
          have := hzw.withinInf i
          exact_mod_cast this
        -- both have the same sign since they are adjacent and of absolute value at least one
        rcases le_or_gt 0 (z i : ℝ) with hz0 | hz0
        · have hzpos : (inner : ℝ) ≤ (z i : ℝ) := by rwa [abs_of_nonneg hz0] at hzi
          have hw0 : 0 ≤ (w i : ℝ) := by
            rw [abs_le] at hdiff; linarith
          have hwpos : (inner : ℝ) ≤ (w i : ℝ) := by rwa [abs_of_nonneg hw0] at hwi
          have hcomb : (inner : ℝ) ≤ s * (z i : ℝ) + t * (w i : ℝ) :=
            calc (inner : ℝ) = s * inner + t * inner := by rw [← add_mul, hst, one_mul]
              _ ≤ s * (z i : ℝ) + t * (w i : ℝ) := add_le_add
                (mul_le_mul_of_nonneg_left hzpos hs) (mul_le_mul_of_nonneg_left hwpos ht)
          rw [abs_of_nonneg (by linarith)]
          exact hcomb
        · have hzneg : (inner : ℝ) ≤ -(z i : ℝ) := by rwa [abs_of_neg hz0] at hzi
          have hw0 : (w i : ℝ) < 0 := by
            by_contra hcon
            push Not at hcon
            rw [abs_of_nonneg hcon] at hwi
            rw [abs_le] at hdiff
            linarith
          have hwneg : (inner : ℝ) ≤ -(w i : ℝ) := by rwa [abs_of_neg hw0] at hwi
          have hcomb : (inner : ℝ) ≤ s * (-(z i : ℝ)) + t * (-(w i : ℝ)) :=
            calc (inner : ℝ) = s * inner + t * inner := by rw [← add_mul, hst, one_mul]
              _ ≤ s * (-(z i : ℝ)) + t * (-(w i : ℝ)) := add_le_add
                (mul_le_mul_of_nonneg_left hzneg hs) (mul_le_mul_of_nonneg_left hwneg ht)
          rw [abs_of_nonpos (by linarith)]
          linarith

/-- Segments of the lattice joining the vertices along a grid path give a connected subset of
the trace containing both ends. -/
theorem fbLattice_chain (c : Space d) {h : ℝ} (hh : 0 < h) (lower upper : Zd d) (inner : ℤ)
    {z w : Zd d}
    (hzw : Relation.ReflTransGen (StepIn (armAnnularGrid lower upper inner) LAdj) z w) :
    ∃ t ⊆ (fbLattice c hh lower upper inner).trace ∪ {fbPt c h z},
      fbPt c h z ∈ t ∧ fbPt c h w ∈ t ∧ IsConnected t := by
  induction hzw with
  | refl => exact ⟨{fbPt c h z}, subset_union_right, rfl, rfl, isConnected_singleton⟩
  | @tail b e _ hstep ih =>
    obtain ⟨t, ht, hzt, hbt, htc⟩ := ih
    obtain ⟨hb, he, hbe⟩ := hstep
    refine ⟨t ∪ segment ℝ (fbPt c h b) (fbPt c h e), ?_, Or.inl hzt,
      Or.inr (right_mem_segment ℝ _ _), ?_⟩
    · apply union_subset ht
      intro x hx
      left
      rw [fbLattice_trace]
      exact mem_iUnion₂.mpr ⟨(b, e), mem_fbEdges.mpr ⟨hb, he, hbe⟩, hx⟩
    · exact IsConnected.union ⟨fbPt c h b, hbt, left_mem_segment ℝ _ _⟩ htc
        ((convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩)

/-- **Connectivity.** If the grid has two distinct vertices and contains an anchor all of whose
coordinates are outside the inner cube (`d ≥ 2`), then every grid vertex lies on the trace and
the trace is connected. -/
theorem fbLattice_connected (c : Space d) {h : ℝ} (hh : 0 < h) (hd : 2 ≤ d)
    (lower upper anchor : Zd d) (inner : ℤ)
    (hanchor : ∀ i, lower i ≤ anchor i ∧ anchor i ≤ upper i)
    (houter : ∀ i, inner ≤ |anchor i|) {z₀ : Zd d}
    (hz₀ : z₀ ∈ armAnnularGrid lower upper inner) (hne : z₀ ≠ anchor) :
    (∀ z ∈ armAnnularGrid lower upper inner,
        fbPt c h z ∈ (fbLattice c hh lower upper inner).trace) ∧
      IsConnected (fbLattice c hh lower upper inner).trace := by
  have hconn := armAnnularGrid_connected hd lower upper anchor inner hanchor houter
  have hanchorG : anchor ∈ armAnnularGrid lower upper inner :=
    ⟨hanchor, ⟨⟨0, by omega⟩, houter _⟩⟩
  -- every vertex distinct from another vertex has an incident edge
  have hvert : ∀ z ∈ armAnnularGrid lower upper inner,
      fbPt c h z ∈ (fbLattice c hh lower upper inner).trace := by
    intro z hz
    -- pick a different vertex `y` and use the first step of a grid path from `z` to `y`
    obtain ⟨y, hy, hyz⟩ : ∃ y ∈ armAnnularGrid lower upper inner, y ≠ z := by
      by_cases h1 : z = anchor
      · exact ⟨z₀, hz₀, by rw [h1]; exact hne⟩
      · exact ⟨anchor, hanchorG, fun h2 => h1 h2.symm⟩
    have hp := hconn z hz y hy
    rcases Relation.ReflTransGen.cases_head hp with h0 | ⟨u, ⟨hz', hu, hzu⟩, -⟩
    · exact absurd h0.symm hyz
    · rw [fbLattice_trace]
      exact mem_iUnion₂.mpr ⟨(z, u), mem_fbEdges.mpr ⟨hz', hu, hzu⟩,
        left_mem_segment ℝ _ _⟩
  refine ⟨hvert, ⟨fbPt c h anchor, hvert anchor hanchorG⟩, ?_⟩
  apply isPreconnected_of_forall (fbPt c h anchor)
  intro y hy
  rw [fbLattice_trace] at hy
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy
  obtain ⟨h1, h2, h12⟩ := mem_fbEdges.mp hp
  obtain ⟨t, ht, hat, hpt, htc⟩ := fbLattice_chain c hh lower upper inner
    (hconn anchor hanchorG p.1 h1)
  have hanchorTr := hvert anchor hanchorG
  refine ⟨t ∪ segment ℝ (fbPt c h p.1) (fbPt c h p.2), ?_, Or.inl hat, Or.inr hyp,
    (IsConnected.union ⟨fbPt c h p.1, hpt, left_mem_segment ℝ _ _⟩ htc
      ((convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩)).isPreconnected⟩
  apply union_subset
  · intro x hx
    rcases ht hx with hx | hx
    · exact hx
    · rw [mem_singleton_iff.mp hx]; exact hanchorTr
  · intro x hx
    rw [fbLattice_trace]
    exact mem_iUnion₂.mpr ⟨p, hp, hx⟩

/-- Clamp an integer to `[lo, hi]`. -/
def clampInt (lo hi k : ℤ) : ℤ := max lo (min hi k)

/-- The rounded grid vertex of a point: nearest integer coordinates, clamped to the box. -/
def fbRound (c : Space d) (h : ℝ) (lower upper : Zd d) (p : Space d) : Zd d :=
  fun i => clampInt (lower i) (upper i) (round ((p i - c i) / h))

/-- **Attachment.** A point of the middle band — scaled coordinates `y = (p-c)/h` inside the box
up to a margin `K ≥ 0`, with some `|y_j| ≥ inner + K + 1/2` — rounds to a grid vertex within
sup-distance `(K+1/2)h`; the straight attachment segment stays in `cbox p ((K+1/2)h)`, and in
every coordinate half-space `0 < q_i` (resp. `q_i < 0`) containing both `p` and the vertex. -/
theorem fbRound_mem_and_near (c : Space d) {h : ℝ} (hh : 0 < h) {lower upper : Zd d}
    {inner : ℤ} {K : ℝ} (hK : 0 ≤ K) (hlu : ∀ i, lower i ≤ upper i) {p : Space d}
    (hbox : ∀ i, (lower i : ℝ) - K ≤ (p i - c i) / h ∧ (p i - c i) / h ≤ (upper i : ℝ) + K)
    (hfar : ∃ j, (inner : ℝ) + K + 1 / 2 ≤ |(p j - c j) / h|) :
    fbRound c h lower upper p ∈ armAnnularGrid lower upper inner ∧
      fbPt c h (fbRound c h lower upper p) ∈ cbox p ((K + 1 / 2) * h) ∧
      segment ℝ p (fbPt c h (fbRound c h lower upper p)) ⊆ cbox p ((K + 1 / 2) * h) := by
  set z := fbRound c h lower upper p
  -- coordinatewise distance in scaled units
  have hclose : ∀ i, |(z i : ℝ) - (p i - c i) / h| ≤ K + 1 / 2 := by
    intro i
    set y := (p i - c i) / h
    have hr := abs_sub_round y
    have hb := hbox i
    have hl : (lower i : ℝ) ≤ upper i := by exact_mod_cast hlu i
    simp only [z, fbRound, clampInt]
    rw [abs_sub_comm] at hr
    rw [abs_le] at hr ⊢
    rcases le_total (lower i) (min (upper i) (round y)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (upper i) (round y) with h2 | h2
      · rw [min_eq_left h2]
        have h2' : (upper i : ℝ) ≤ (round y : ℝ) := by exact_mod_cast h2
        constructor <;> linarith [hb.1, hb.2]
      · rw [min_eq_right h2]
        constructor <;> linarith
    · rw [max_eq_left h1]
      have h1' : ((min (upper i) (round y) : ℤ) : ℝ) ≤ (lower i : ℝ) := by exact_mod_cast h1
      rcases le_total (upper i) (round y) with h2 | h2
      · rw [min_eq_left h2] at h1'
        constructor <;> linarith [hb.1, hb.2]
      · rw [min_eq_right h2] at h1'
        constructor <;> linarith [hb.1, hb.2]
  have hnear : fbPt c h z ∈ cbox p ((K + 1 / 2) * h) := by
    intro i
    rw [fbPt_apply]
    have := hclose i
    have heq : c i + h * (z i : ℝ) - p i = h * ((z i : ℝ) - (p i - c i) / h) := by
      field_simp; ring
    rw [heq, abs_mul, abs_of_pos hh, mul_comm]
    exact mul_le_mul_of_nonneg_right this hh.le
  refine ⟨⟨fun i => ?_, ?_⟩, hnear, ?_⟩
  · simp only [z, fbRound, clampInt]
    exact ⟨le_max_left _ _, max_le (hlu i) (min_le_left _ _)⟩
  · obtain ⟨j, hj⟩ := hfar
    refine ⟨j, ?_⟩
    have := hclose j
    have hzj : (inner : ℝ) ≤ |(z j : ℝ)| := by
      have h3 := abs_sub_abs_le_abs_sub ((p j - c j) / h) (z j : ℝ)
      rw [abs_sub_comm] at h3
      linarith
    exact_mod_cast hzj
  · apply (convex_cbox_of _ _).segment_subset _ hnear
    intro i
    simp only [sub_self, abs_zero]
    positivity
where
  convex_cbox_of (p : Space d) (r : ℝ) : Convex ℝ (cbox p r) :=
    HigherDimLQGMetric.DGZ.cmp_convex_cbox p r

end PositiveQMetric

#print axioms PositiveQMetric.fbLattice_mass_le
#print axioms PositiveQMetric.fbLattice_connected
#print axioms PositiveQMetric.fbEdge_segment_band
#print axioms PositiveQMetric.fbRound_mem_and_near
