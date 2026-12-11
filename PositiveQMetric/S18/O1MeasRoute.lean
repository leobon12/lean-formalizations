import PositiveQMetric.S18.O1MeasLower

/-!
# O1-Meas, part 3: the actual upper routes of a fixed certificate are universally measurable

Three clauses of the upper half of validity ask for **actual** paths with a non-strict length bound: the leaf
stubs (inside the compact `leafK`), the network (inside the buffer `buffers genIndex`) and the protected cut middles
(inside `upperTube ∩ U`). Quantified over all anchor pairs, an existential over paths is in general not a measurable
condition. Two facts reduce each clause to a Borel condition on (metric, anchors):

* **attainment on a compact constraint** (`o1meas_route_iff_csi`): an actual path in a compact `K` of length
  `≤ L` exists iff A.2's constrained speed infimum is `≤ L` (`o17loc_csi_attained`, `o17loc_curve_of_speed`,
  `exists_path_of_curve`); the infimum is lower semicontinuous, hence Borel;
* **compact exhaustion of an open constraint** (`o1meas_route_open_iff`): for an open `B` and a metric whose
  coordinate map is continuous, a path in `B` lies in one of the explicit compact sets
  `o1measExh B n = closedBall 0 n ∩ {x | ball x (1/(n+1)) ⊆ B}`.

So each route clause is co-analytic, hence universally measurable (`o1meas_routes_umeas`), for any Borel family of
metrics with continuous coordinate maps and regular data (`O1MeasRouteReg`: open network buffer, open
`upperTube ∩ U`, Borel cut anchors).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

local instance o1measRouteLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-! ## §1. Attainment: actual routes in a compact constraint -/

/-- **Actual routes in a compact constraint are read off the constrained speed infimum.** -/
theorem o1meas_route_iff_csi {X : Type*} [TopologicalSpace X] [T2Space X] (E : ExtMetric X)
    (hE : LowerSemicontinuous (fun q : X × X => E q)) {K : Set X} (hK : IsCompact K) (p q : X)
    (L : ℝ) :
    (∃ γ : Path (E.pt p) (E.pt q), (∀ t, γ t ∈ E.pt '' K) ∧ pathLength γ ≤ ENNReal.ofReal L) ↔
      o17locCSI E K p q ≤ ENNReal.ofReal L := by
  constructor
  · rintro ⟨γ, hγK, hγL⟩
    have hpK : p ∈ K := by
      obtain ⟨x, hx, hxp⟩ := hγK 0
      rw [Path.source] at hxp
      have hxp' : x = p := hxp
      exact hxp' ▸ hx
    have hqK : q ∈ K := by
      obtain ⟨x, hx, hxq⟩ := hγK 1
      rw [Path.target] at hxq
      have hxq' : x = q := hxq
      exact hxq' ▸ hx
    have hint : E.internal K (⟨p, hpK⟩, ⟨q, hqK⟩) ≤ pathLength γ := by
      change (⨅ γ' : {γ' : Path (E.pt p) (E.pt q) // ∀ t, γ' t ∈ E.pt '' K},
        pathLength γ'.1) ≤ _
      exact iInf_le_of_le ⟨γ, hγK⟩ le_rfl
    unfold o17locCSI
    rw [e24_csi_eq_internal E K ⟨p, hpK⟩ ⟨q, hqK⟩]
    exact hint.trans hγL
  · intro h
    have h' : Appendix.constrainedSpeedInf (fun x y => E (x, y)) K p q ≤ ((L.toNNReal : ℝ≥0) : ℝ≥0∞) :=
      h
    obtain ⟨P, hP0, hP1, hP⟩ := o17loc_csi_attained (δ := fun x y => E (x, y)) hE hK h'
    obtain ⟨hcurve, hmaps, hlen⟩ := o17loc_curve_of_speed (A := E) P hP
    set γ : ℝ → X := fun τ => (P (projIcc 0 1 zero_le_one τ) : X) with hγdef
    obtain ⟨γ', hγ'len, hγ'range⟩ :=
      exists_path_of_curve (X := E.Space) (P := E.pt ∘ γ) zero_le_one hcurve.2
    have h0 : (E.pt ∘ γ) 0 = E.pt p := by
      show (P (projIcc 0 1 zero_le_one 0) : X) = p
      rw [projIcc_left]
      exact hP0
    have h1 : (E.pt ∘ γ) 1 = E.pt q := by
      show (P (projIcc 0 1 zero_le_one 1) : X) = q
      rw [projIcc_right]
      exact hP1
    refine ⟨γ'.cast h0.symm h1.symm, fun t => ?_, ?_⟩
    · obtain ⟨τ, hτ, hτt⟩ := hγ'range ⟨t, rfl⟩
      exact ⟨γ τ, hmaps hτ, hτt⟩
    · have e : pathLength (γ'.cast h0.symm h1.symm) = pathLength γ' := rfl
      rw [e, hγ'len]
      exact hlen

/-! ## §2. Compact exhaustion of an open constraint -/

/-- The explicit compact exhaustion of a set `B`: points of norm `≤ n` whose `1/(n+1)`-ball lies in `B`. -/
def o1measExh {d : ℕ} (B : Set (Space d)) (n : ℕ) : Set (Space d) :=
  closedBall 0 n ∩ {x | ball x (1 / ((n : ℝ) + 1)) ⊆ B}

theorem o1meas_isClosed_ballSub {d : ℕ} (B : Set (Space d)) (r : ℝ) :
    IsClosed {x : Space d | ball x r ⊆ B} := by
  refine isClosed_iff_clusterPt.2 fun x hx => ?_
  intro y hy
  by_contra hyB
  have hpos : 0 < r - dist y x := sub_pos.2 hy
  have hnhds : ball x (r - dist y x) ∈ 𝓝 x := ball_mem_nhds x hpos
  obtain ⟨x', hx'1, hx'2⟩ := (clusterPt_principal_iff.1 hx) _ hnhds
  have : y ∈ ball x' r := by
    rw [mem_ball] at hx'1 ⊢
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
      _ < dist y x + (r - dist y x) := by have := dist_comm x x'; linarith
      _ = r := by ring
  exact hyB (hx'2 this)

theorem o1meas_isCompact_exh {d : ℕ} (B : Set (Space d)) (n : ℕ) : IsCompact (o1measExh B n) :=
  (isCompact_closedBall 0 (n : ℝ)).inter_right (o1meas_isClosed_ballSub B _)

theorem o1meas_exh_subset {d : ℕ} (B : Set (Space d)) (n : ℕ) : o1measExh B n ⊆ B := fun x hx =>
  hx.2 (mem_ball_self (by positivity))

/-- Every compact subset of an open `B` lies in one member of the exhaustion. -/
theorem o1meas_exists_exh {d : ℕ} {B C : Set (Space d)} (hB : IsOpen B) (hC : IsCompact C)
    (hCB : C ⊆ B) : ∃ n, C ⊆ o1measExh B n := by
  obtain ⟨δ, hδ, hδB⟩ := hC.exists_thickening_subset_open hB hCB
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : Space d)).1 hC.isBounded
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge R
  refine ⟨max n₁ n₂, fun x hx => ⟨?_, ?_⟩⟩
  · refine closedBall_subset_closedBall ?_ (hR hx)
    exact hn₂.trans (by exact_mod_cast le_max_right n₁ n₂)
  · refine (ball_subset_ball ?_).trans ((ball_subset_thickening hx δ).trans hδB)
    refine le_trans ?_ hn₁.le
    have h1 : (n₁ : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1
    exact one_div_le_one_div_of_le (by positivity) h1

/-- **Actual routes in an open constraint** (continuous coordinate map): a path of length `≤ L` in `B` exists iff
the constrained speed infimum in some member of the exhaustion is `≤ L`. -/
theorem o1meas_route_open_iff {d : ℕ} (E : ExtMetric (Space d))
    (hE : LowerSemicontinuous (fun q : Space d × Space d => E q)) (hval : Continuous E.val)
    {B : Set (Space d)} (hB : IsOpen B) (p q : Space d) (L : ℝ) :
    (∃ γ : Path (E.pt p) (E.pt q), (∀ t, γ t ∈ E.pt '' B) ∧ pathLength γ ≤ ENNReal.ofReal L) ↔
      ∃ n : ℕ, o17locCSI E (o1measExh B n) p q ≤ ENNReal.ofReal L := by
  constructor
  · rintro ⟨γ, hγB, hγL⟩
    have hC : IsCompact (range (fun t => E.val (γ t))) :=
      isCompact_range (hval.comp γ.continuous)
    have hCB : range (fun t => E.val (γ t)) ⊆ B := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx, hxt⟩ := hγB t
      show E.val (γ t) ∈ B
      rw [← hxt]
      exact hx
    obtain ⟨n, hn⟩ := o1meas_exists_exh hB hC hCB
    refine ⟨n, (o1meas_route_iff_csi E hE (o1meas_isCompact_exh B n) p q L).1 ⟨γ, fun t => ?_, hγL⟩⟩
    exact ⟨E.val (γ t), hn ⟨t, rfl⟩, rfl⟩
  · rintro ⟨n, hn⟩
    obtain ⟨γ, hγK, hγL⟩ := (o1meas_route_iff_csi E hE (o1meas_isCompact_exh B n) p q L).2 hn
    exact ⟨γ, fun t => image_mono (o1meas_exh_subset B n) (hγK t), hγL⟩

/-- Confinement read through the coordinate map is confinement of the metric points (`pt = val = id`). -/
theorem o1meas_val_route_iff {X : Type*} (E : ExtMetric X) (B : Set X) (p q : X) (L : ℝ≥0∞) :
    (∃ γ : Path (E.pt p) (E.pt q), (∀ t, E.val (γ t) ∈ B) ∧ pathLength γ ≤ L) ↔
      ∃ γ : Path (E.pt p) (E.pt q), (∀ t, γ t ∈ E.pt '' B) ∧ pathLength γ ≤ L := by
  constructor
  · rintro ⟨γ, hγ, hL⟩
    exact ⟨γ, fun t => ⟨_, hγ t, rfl⟩, hL⟩
  · rintro ⟨γ, hγ, hL⟩
    refine ⟨γ, fun t => ?_, hL⟩
    obtain ⟨x, hx, hxt⟩ := hγ t
    rw [← hxt]
    exact hx

/-! ## §3. The route clauses are universally measurable -/

section Routes

variable {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- The deterministic regularity the route clauses need: the network buffer and `upperTube ∩ U` are open, and
the cut anchors are Borel. -/
structure O1MeasRouteReg (cert : WallCertificate (Space d)) : Prop where
  buffer_open : IsOpen (cert.buffers cert.genIndex)
  tube_open : IsOpen (cert.upperTube ∩ cert.U)
  cutH_meas : ∀ R s, MeasurableSet (cert.cutH R s)

/-- The three route clauses of the upper half of validity. -/
def O1MeasRoutes {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X) : Prop :=
  (∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, γ t ∈ E.toExtMetric.pt '' cert.leafK i) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.stub i)) ∧
  (∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, γ t ∈ E.toExtMetric.pt '' cert.buffers cert.genIndex) ∧
      pathLength γ ≤ ENNReal.ofReal cert.LT) ∧
  (∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, E.toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut))

/-- A Borel "for all anchor pairs, a csi bound" relation. -/
theorem o1meas_csiRel_meas (Em : S → LSCMetric (Space d)) (hE : Measurable Em)
    {A B K : Set (Space d)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hK : IsCompact K) (L : ℝ) :
    MeasurableSet {r : S × (Space d × Space d) | r.2.1 ∈ A → r.2.2 ∈ B →
      o17locCSI (Em r.1).toExtMetric K r.2.1 r.2.2 ≤ ENNReal.ofReal L} := by
  have hcsi := o1meas_csi_measurable Em hE hK
  have hle : MeasurableSet {r : S × (Space d × Space d) |
      o17locCSI (Em r.1).toExtMetric K r.2.1 r.2.2 ≤ ENNReal.ofReal L} :=
    measurableSet_le hcsi measurable_const
  have h1 : MeasurableSet {r : S × (Space d × Space d) | r.2.1 ∈ A} := hA.preimage measurable_snd.fst
  have h2 : MeasurableSet {r : S × (Space d × Space d) | r.2.2 ∈ B} := hB.preimage measurable_snd.snd
  have e : {r : S × (Space d × Space d) | r.2.1 ∈ A → r.2.2 ∈ B →
      o17locCSI (Em r.1).toExtMetric K r.2.1 r.2.2 ≤ ENNReal.ofReal L} =
      {r : S × (Space d × Space d) | r.2.1 ∈ A}ᶜ ∪ ({r : S × (Space d × Space d) | r.2.2 ∈ B}ᶜ ∪
        {r : S × (Space d × Space d) | o17locCSI (Em r.1).toExtMetric K r.2.1 r.2.2 ≤ ENNReal.ofReal L}) := by
    ext r
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  rw [e]
  exact h1.compl.union (h2.compl.union hle)

/-- The same relation with the exhaustion of an open constraint. -/
theorem o1meas_csiRelExh_meas (Em : S → LSCMetric (Space d)) (hE : Measurable Em)
    {A B' B : Set (Space d)} (hA : MeasurableSet A) (hB' : MeasurableSet B') (L : ℝ) :
    MeasurableSet {r : S × (Space d × Space d) | r.2.1 ∈ A → r.2.2 ∈ B' →
      ∃ n : ℕ, o17locCSI (Em r.1).toExtMetric (o1measExh B n) r.2.1 r.2.2 ≤ ENNReal.ofReal L} := by
  have hn : ∀ n : ℕ, MeasurableSet {r : S × (Space d × Space d) |
      o17locCSI (Em r.1).toExtMetric (o1measExh B n) r.2.1 r.2.2 ≤ ENNReal.ofReal L} := fun n =>
    measurableSet_le (o1meas_csi_measurable Em hE (o1meas_isCompact_exh B n)) measurable_const
  have h1 : MeasurableSet {r : S × (Space d × Space d) | r.2.1 ∈ A} := hA.preimage measurable_snd.fst
  have h2 : MeasurableSet {r : S × (Space d × Space d) | r.2.2 ∈ B'} := hB'.preimage measurable_snd.snd
  have e : {r : S × (Space d × Space d) | r.2.1 ∈ A → r.2.2 ∈ B' →
      ∃ n : ℕ, o17locCSI (Em r.1).toExtMetric (o1measExh B n) r.2.1 r.2.2 ≤ ENNReal.ofReal L} =
      {r : S × (Space d × Space d) | r.2.1 ∈ A}ᶜ ∪ ({r : S × (Space d × Space d) | r.2.2 ∈ B'}ᶜ ∪
        ⋃ n : ℕ, {r : S × (Space d × Space d) |
          o17locCSI (Em r.1).toExtMetric (o1measExh B n) r.2.1 r.2.2 ≤ ENNReal.ofReal L}) := by
    ext r
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion]
    tauto
  rw [e]
  exact h1.compl.union (h2.compl.union (MeasurableSet.iUnion hn))

/-- **The route clauses of a fixed certificate are universally measurable** for any Borel family of metrics with
continuous coordinate maps (regular data). -/
theorem o1meas_routes_umeas (cert : WallCertificate (Space d)) (hreg : O1MeasRouteReg cert)
    (Em : S → LSCMetric (Space d)) (hE : Measurable Em) (hval : ∀ s, Continuous (Em s).toExtMetric.val) :
    LQGMetric.UMeasurableSet {s | O1MeasRoutes cert (Em s)} := by
  have hlsc : ∀ s, LowerSemicontinuous (fun q : Space d × Space d => (Em s).toExtMetric q) := fun s =>
    S17.lowerSemicontinuous_lscMetric_eval.comp (continuous_const.prodMk continuous_id)
  -- stubs
  have h1 : LQGMetric.UMeasurableSet {s | ∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
      ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
        (∀ t, γ t ∈ (Em s).toExtMetric.pt '' cert.leafK i) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.stub i)} := by
    have e : {s | ∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
        ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
          (∀ t, γ t ∈ (Em s).toExtMetric.pt '' cert.leafK i) ∧
          pathLength γ ≤ ENNReal.ofReal (cert.stub i)} =
        ⋂ i, {s | ∀ pq : Space d × Space d, (s, pq) ∈ {r : S × (Space d × Space d) |
          r.2.1 ∈ cert.leafH i → r.2.2 ∈ cert.leafH i →
          o17locCSI (Em r.1).toExtMetric (cert.leafK i) r.2.1 r.2.2 ≤ ENNReal.ofReal (cert.stub i)}} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro H i pq hp hq
        exact (o1meas_route_iff_csi _ (hlsc s) (cert.leafK_compact i) _ _ _).1 (H i pq.1 pq.2 hp hq)
      · intro H i p q hp hq
        exact (o1meas_route_iff_csi _ (hlsc s) (cert.leafK_compact i) _ _ _).2 (H i (p, q) hp hq)
    rw [e]
    exact LQGMetric.UMeasurableSet.iInter fun i => LQGMetric.UMeasurableSet.setOf_forall
      (o1meas_csiRel_meas Em hE (cert.leafH_compact i).isClosed.measurableSet
        (cert.leafH_compact i).isClosed.measurableSet (cert.leafK_compact i) _)
  -- network
  have h2 : LQGMetric.UMeasurableSet {s | ∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
      ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
        (∀ t, γ t ∈ (Em s).toExtMetric.pt '' cert.buffers cert.genIndex) ∧
        pathLength γ ≤ ENNReal.ofReal cert.LT} := by
    have e : {s | ∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
        ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
          (∀ t, γ t ∈ (Em s).toExtMetric.pt '' cert.buffers cert.genIndex) ∧
          pathLength γ ≤ ENNReal.ofReal cert.LT} =
        ⋂ i, ⋂ j, {s | ∀ pq : Space d × Space d, (s, pq) ∈ {r : S × (Space d × Space d) |
          r.2.1 ∈ cert.leafH i → r.2.2 ∈ cert.leafH j → ∃ n : ℕ,
          o17locCSI (Em r.1).toExtMetric (o1measExh (cert.buffers cert.genIndex) n) r.2.1 r.2.2 ≤
            ENNReal.ofReal cert.LT}} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro H i j pq hp hq
        exact (o1meas_route_open_iff _ (hlsc s) (hval s) hreg.buffer_open _ _ _).1
          (H i j pq.1 pq.2 hp hq)
      · intro H i j p q hp hq
        exact (o1meas_route_open_iff _ (hlsc s) (hval s) hreg.buffer_open _ _ _).2 (H i j (p, q) hp hq)
    rw [e]
    exact LQGMetric.UMeasurableSet.iInter fun i => LQGMetric.UMeasurableSet.iInter fun j =>
      LQGMetric.UMeasurableSet.setOf_forall
        (o1meas_csiRelExh_meas Em hE (cert.leafH_compact i).isClosed.measurableSet
          (cert.leafH_compact j).isClosed.measurableSet _)
  -- cut middles
  have h3 : LQGMetric.UMeasurableSet {s | ∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
      ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
        (∀ t, (Em s).toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)} := by
    have e : {s | ∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
        ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
          (∀ t, (Em s).toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
          pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)} =
        ⋂ R, {s | ∀ pq : Space d × Space d, (s, pq) ∈ {r : S × (Space d × Space d) |
          r.2.1 ∈ cert.cutH R false → r.2.2 ∈ cert.cutH R true → ∃ n : ℕ,
          o17locCSI (Em r.1).toExtMetric (o1measExh (cert.upperTube ∩ cert.U) n) r.2.1 r.2.2 ≤
            ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)}} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro H R pq hp hq
        exact (o1meas_route_open_iff _ (hlsc s) (hval s) hreg.tube_open _ _ _).1
          ((o1meas_val_route_iff _ _ _ _ _).1 (H R pq.1 pq.2 hp hq))
      · intro H R p q hp hq
        exact (o1meas_val_route_iff _ _ _ _ _).2
          ((o1meas_route_open_iff _ (hlsc s) (hval s) hreg.tube_open _ _ _).2 (H R (p, q) hp hq))
    rw [e]
    exact LQGMetric.UMeasurableSet.iInter fun R => LQGMetric.UMeasurableSet.setOf_forall
      (o1meas_csiRelExh_meas Em hE (hreg.cutH_meas R false) (hreg.cutH_meas R true) _)
  have e : {s | O1MeasRoutes cert (Em s)} = {s | ∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
      ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
        (∀ t, γ t ∈ (Em s).toExtMetric.pt '' cert.leafK i) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.stub i)} ∩
      ({s | ∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
        ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
          (∀ t, γ t ∈ (Em s).toExtMetric.pt '' cert.buffers cert.genIndex) ∧
          pathLength γ ≤ ENNReal.ofReal cert.LT} ∩
      {s | ∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
        ∃ γ : Path ((Em s).toExtMetric.pt p) ((Em s).toExtMetric.pt q),
          (∀ t, (Em s).toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
          pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)}) := by
    ext s
    rfl
  rw [e]
  exact h1.inter (h2.inter h3)

end Routes

end PositiveQMetric

#print axioms PositiveQMetric.o1meas_route_iff_csi
#print axioms PositiveQMetric.o1meas_route_open_iff
#print axioms PositiveQMetric.o1meas_routes_umeas
