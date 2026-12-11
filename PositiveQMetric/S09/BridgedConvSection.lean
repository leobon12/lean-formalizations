import PositiveQMetric.S09.BridgedConvPenalty

/-!
# Measurable minimizing sections of a polygonal mark (bridged)

For a polygonal trace `P`, a coordinate `j` and a function `f`, `minSection P j f t` is the point of the
first edge (in index order) that is transversal to `{x_j = t}`, meets it, and minimizes `f` there among
such edges. Edges lying in a hyperplane `{x_j = c}` only matter at the finitely many levels `flatLevels`.

* `edgePoint_coord`, `edgePoint_mem`, `eq_edgePoint`: the point of a transversal edge at level `t`;
* `minSection_spec`: if `P` covers `[a, b]` in coordinate `j`, then for every `t ∈ [a, b]` the section has
  coordinate `t`, and off `flatLevels` it lies on `P` and minimizes `f` over `P ∩ {x_j = t}`;
* `measurableSet_minSection`: for a measurable family `g : Ω → C(Space d, ℝ)`, the set
  `{(ω, t) | t ∉ flatLevels ∧ minSection P j (g ω) t ∈ U}` is measurable (`U` measurable);
* `measurable_volume_minSection`: hence `ω ↦ |{t ∈ I | minSection … ∈ U}|` is measurable.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

namespace PolygonalTrace

/-- Parameter of the point of edge `k` at level `t` in coordinate `j`. -/
def edgeParam (P : PolygonalTrace (Space d)) (j : Fin d) (k : Fin P.edgeCount) (t : ℝ) : ℝ :=
  (t - P.start k j) / (P.finish k j - P.start k j)

/-- The point of edge `k` at level `t`. -/
def edgePoint (P : PolygonalTrace (Space d)) (j : Fin d) (k : Fin P.edgeCount) (t : ℝ) : Space d :=
  AffineMap.lineMap (P.start k) (P.finish k) (P.edgeParam j k t)

/-- Edge `k` is transversal to `{x_j = t}` and meets it. -/
def EdgeHit (P : PolygonalTrace (Space d)) (j : Fin d) (k : Fin P.edgeCount) (t : ℝ) : Prop :=
  P.start k j ≠ P.finish k j ∧ P.edgeParam j k t ∈ Icc (0 : ℝ) 1

/-- Levels of the edges lying in a hyperplane `{x_j = c}`. -/
def flatLevels (P : PolygonalTrace (Space d)) (j : Fin d) : Set ℝ :=
  {t | ∃ k, P.start k j = P.finish k j ∧ P.start k j = t}

theorem flatLevels_finite (P : PolygonalTrace (Space d)) (j : Fin d) : (P.flatLevels j).Finite :=
  (Set.finite_range (fun k => P.start k j)).subset fun _ ⟨k, _, h⟩ => ⟨k, h⟩

theorem lineMap_coord (a b : Space d) (s : ℝ) (j : Fin d) :
    (AffineMap.lineMap a b s : Space d) j = a j + s * (b j - a j) := by
  rw [AffineMap.lineMap_apply_module]
  simp
  ring

theorem edgePoint_coord (P : PolygonalTrace (Space d)) (j : Fin d) (k : Fin P.edgeCount) (t : ℝ)
    (h : P.start k j ≠ P.finish k j) : P.edgePoint j k t j = t := by
  unfold edgePoint edgeParam
  rw [lineMap_coord]
  have : P.finish k j - P.start k j ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp
  ring

theorem edgePoint_mem (P : PolygonalTrace (Space d)) (j : Fin d) {k : Fin P.edgeCount} {t : ℝ}
    (h : P.EdgeHit j k t) : P.edgePoint j k t ∈ P.trace := by
  refine mem_iUnion.2 ⟨k, ?_⟩
  rw [segment_eq_image_lineMap]
  exact ⟨_, h.2, rfl⟩

theorem eq_edgePoint (P : PolygonalTrace (Space d)) (j : Fin d) {k : Fin P.edgeCount} {t : ℝ}
    {y : Space d} (hy : y ∈ segment ℝ (P.start k) (P.finish k)) (hyt : y j = t)
    (h : P.start k j ≠ P.finish k j) : P.EdgeHit j k t ∧ y = P.edgePoint j k t := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  have hne : P.finish k j - P.start k j ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hst : P.edgeParam j k t = s := by
    unfold edgeParam
    rw [← hyt, lineMap_coord]
    field_simp
    ring
  exact ⟨⟨h, hst ▸ hs⟩, by unfold edgePoint; rw [hst]⟩

theorem coord_of_flat (P : PolygonalTrace (Space d)) (j : Fin d) {k : Fin P.edgeCount} {y : Space d}
    (hy : y ∈ segment ℝ (P.start k) (P.finish k)) (h : P.start k j = P.finish k j) :
    y j = P.start k j := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, -, rfl⟩ := hy
  rw [lineMap_coord, h]
  ring

/-- `k` is a hit edge whose point minimizes `f` among the hit edges. -/
def IsMinEdge (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) (t : ℝ)
    (k : Fin P.edgeCount) : Prop :=
  P.EdgeHit j k t ∧ ∀ k', P.EdgeHit j k' t → f (P.edgePoint j k t) ≤ f (P.edgePoint j k' t)

open Classical in
/-- The minimizing section: first minimizing hit edge; otherwise the point `t e_j`. -/
def minSection (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) (t : ℝ) : Space d :=
  if h : ∃ k, P.IsMinEdge j f t k then P.edgePoint j (Fin.find _ h) t
  else EuclideanSpace.single j t

theorem exists_isMinEdge (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {t : ℝ}
    (h : ∃ k, P.EdgeHit j k t) : ∃ k, P.IsMinEdge j f t k := by
  classical
  have hne : (Finset.univ.filter fun k => P.EdgeHit j k t).Nonempty := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by simpa using hk⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun k => f (P.edgePoint j k t)) hne
  exact ⟨k, by simpa using hk, fun k' hk' => hmin k' (by simpa using hk')⟩

/-- Off the flat levels, a point of `P` at level `t` gives a hit edge. -/
theorem exists_hit_of_mem (P : PolygonalTrace (Space d)) (j : Fin d) {t : ℝ}
    (ht : t ∉ P.flatLevels j) {y : Space d} (hy : y ∈ P.trace) (hyt : y j = t) :
    ∃ k, P.EdgeHit j k t ∧ y = P.edgePoint j k t := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  by_cases hflat : P.start k j = P.finish k j
  · exact absurd ⟨k, hflat, (coord_of_flat P j hk hflat).symm.trans hyt⟩ ht
  · exact ⟨k, eq_edgePoint P j hk hyt hflat⟩

/-- **The section's properties.** -/
theorem minSection_spec (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {a b : ℝ}
    (hcov : Icc a b ⊆ (fun x : Space d => x j) '' P.trace) :
    (∀ t ∈ Icc a b, P.minSection j f t j = t) ∧
    ∀ t ∈ Icc a b, t ∉ P.flatLevels j → P.minSection j f t ∈ P.trace ∧
      ∀ y ∈ P.trace, y j = t → f (P.minSection j f t) ≤ f y := by
  classical
  constructor
  · intro t ht
    unfold minSection
    split_ifs with h
    · exact edgePoint_coord P j _ t (Fin.find_spec h).1.1
    · simp
  · intro t ht hflat
    obtain ⟨y₀, hy₀, hy₀t⟩ := hcov ht
    obtain ⟨k₀, hk₀, -⟩ := exists_hit_of_mem P j hflat hy₀ hy₀t
    have h : ∃ k, P.IsMinEdge j f t k := exists_isMinEdge P j f ⟨k₀, hk₀⟩
    have hsec : P.minSection j f t = P.edgePoint j (Fin.find _ h) t := by
      unfold minSection; rw [dite_eq_left h]
    have hmin := Fin.find_spec h
    refine ⟨hsec ▸ edgePoint_mem P j hmin.1, fun y hy hyt => ?_⟩
    obtain ⟨k, hk, rfl⟩ := exists_hit_of_mem P j hflat hy hyt
    rw [hsec]
    exact hmin.2 k hk

theorem continuous_edgeParam (P : PolygonalTrace (Space d)) (j : Fin d) (k : Fin P.edgeCount) :
    Continuous (P.edgeParam j k) := by
  unfold edgeParam
  exact (continuous_id.sub continuous_const).div_const _

theorem measurable_edgePoint (P : PolygonalTrace (Space d)) (j : Fin d) (k : Fin P.edgeCount) :
    Measurable (P.edgePoint j k) := by
  have h : P.edgePoint j k = fun t => (1 - P.edgeParam j k t) • P.start k + P.edgeParam j k t • P.finish k :=
    funext fun t => AffineMap.lineMap_apply_module _ _ _
  rw [h]
  have hc := P.continuous_edgeParam j k
  exact (((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_const)).measurable

/-- **Joint measurability of the section** for a jointly measurable random function. -/
theorem measurable_minSection {Ω : Type*} [MeasurableSpace Ω] (P : PolygonalTrace (Space d))
    (j : Fin d) {F : Ω → Space d → ℝ} (hF : Measurable (fun q : Ω × Space d => F q.1 q.2)) :
    Measurable (fun q : Ω × ℝ => P.minSection j (F q.1) q.2) := by
  classical
  have hE : ∀ k, Measurable (fun q : Ω × ℝ => P.EdgeHit j k q.2) := fun k =>
    measurable_const.and (measurableSet_Icc.mem.comp ((P.continuous_edgeParam j k).measurable.comp
      measurable_snd))
  have hFk : ∀ k, Measurable (fun q : Ω × ℝ => F q.1 (P.edgePoint j k q.2)) := fun k =>
    hF.comp (measurable_fst.prodMk ((P.measurable_edgePoint j k).comp measurable_snd))
  have hMin : ∀ k, Measurable (fun q : Ω × ℝ => P.IsMinEdge j (F q.1) q.2 k) := fun k =>
    (hE k).and (Measurable.forall fun k' => (hE k').imp (measurableSet_le (hFk k) (hFk k')).mem)
  have hA : ∀ k, Measurable (fun q : Ω × ℝ =>
      P.IsMinEdge j (F q.1) q.2 k ∧ ∀ k' < k, ¬ P.IsMinEdge j (F q.1) q.2 k') := fun k =>
    (hMin k).and (Measurable.forall fun k' => measurable_const.imp (hMin k').not)
  intro V hV
  have hset : (fun q : Ω × ℝ => P.minSection j (F q.1) q.2) ⁻¹' V =
      (⋃ k, {q : Ω × ℝ | P.IsMinEdge j (F q.1) q.2 k ∧ ∀ k' < k, ¬ P.IsMinEdge j (F q.1) q.2 k'} ∩
          (fun q : Ω × ℝ => P.edgePoint j k q.2) ⁻¹' V) ∪
        ({q : Ω × ℝ | ¬ ∃ k, P.IsMinEdge j (F q.1) q.2 k} ∩
          (fun q : Ω × ℝ => (EuclideanSpace.single j q.2 : Space d)) ⁻¹' V) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    unfold minSection
    by_cases h : ∃ k, P.IsMinEdge j (F q.1) q.2 k
    · rw [dite_eq_left h]
      constructor
      · intro hv
        exact Or.inl ⟨_, (Fin.find_eq_iff h).1 rfl, hv⟩
      · rintro (⟨k, hk, hv⟩ | ⟨hn, -⟩)
        · rwa [(Fin.find_eq_iff h).2 hk]
        · exact absurd h hn
    · rw [dite_eq_right h]
      constructor
      · intro hv
        exact Or.inr ⟨h, hv⟩
      · rintro (⟨k, hk, -⟩ | ⟨-, hv⟩)
        · exact absurd ⟨k, hk.1⟩ h
        · exact hv
  rw [hset]
  have hsingle : Measurable (fun q : Ω × ℝ => (EuclideanSpace.single j q.2 : Space d)) := by
    have h1 : (fun t : ℝ => (EuclideanSpace.single j t : Space d)) =
        fun t => t • (EuclideanSpace.single j (1 : ℝ) : Space d) := by
      funext t; ext i; by_cases hij : i = j <;> simp [hij]
    have h2 : Measurable (fun t : ℝ => (EuclideanSpace.single j t : Space d)) := by
      rw [h1]; exact (continuous_id.smul continuous_const).measurable
    exact h2.comp measurable_snd
  exact (MeasurableSet.iUnion fun k => (hA k).setOf.inter
      (((P.measurable_edgePoint j k).comp measurable_snd) hV)).union
    ((Measurable.exists hMin).not.setOf.inter (hsingle hV))

/-- The level sets `{t ∈ [a, b] | section ∈ U}` have measurable length. -/
theorem measurable_volume_minSection {Ω : Type*} [MeasurableSpace Ω] (P : PolygonalTrace (Space d))
    (j : Fin d) {F : Ω → Space d → ℝ} (hF : Measurable (fun q : Ω × Space d => F q.1 q.2))
    (a b : ℝ) {U : Set (Space d)} (hU : MeasurableSet U) :
    Measurable (fun ω => volume {t | t ∈ Icc a b ∧ P.minSection j (F ω) t ∈ U}) := by
  have hs : MeasurableSet {q : Ω × ℝ | q.2 ∈ Icc a b ∧ P.minSection j (F q.1) q.2 ∈ U} :=
    (measurable_snd measurableSet_Icc).inter (P.measurable_minSection j hF hU)
  exact measurable_measure_prodMk_left hs

/-- The level set for one fixed measurable function is measurable. -/
theorem measurableSet_minSection (P : PolygonalTrace (Space d)) (j : Fin d) {f : Space d → ℝ}
    (hf : Measurable f) (a b : ℝ) {U : Set (Space d)} (hU : MeasurableSet U) :
    MeasurableSet {t | t ∈ Icc a b ∧ P.minSection j f t ∈ U} := by
  have h := P.measurable_minSection (Ω := Unit) j (F := fun _ => f) (hf.comp measurable_snd)
  have h' : Measurable (fun t : ℝ => P.minSection j f t) :=
    h.comp (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ => ((), t)))
  exact measurableSet_Icc.inter (h' hU)

end PolygonalTrace

/-- Barrier evaluation is jointly measurable. -/
theorem measurable_barrier_eval {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → NetworkBarrier d}
    (hZ : Measurable Z) : Measurable (fun q : Ω × Space d => (Z q.1).val q.2) := by
  have heval : Measurable (fun p : C(Space d, ℝ) × Space d => p.1 p.2) :=
    continuous_eval.measurable
  exact heval.comp (((measurable_subtype_coe.comp hZ).comp measurable_fst).prodMk measurable_snd)

/-- **The section clauses of `conv_active_increment_sec`** for the minimizing sections of the marks:
null exceptional set (the flat levels), minimizing on the mark off it, coordinate `t` everywhere on the
interval, measurable level sets. -/
theorem mark_section_clauses (T : NetworkGeometry d) (G : MarkedPolygonalNetwork T)
    (f : Fin 2 → Space d → ℝ) (hf : ∀ i, Measurable (f i)) (c : Space d) (r : ℝ) :
    (∀ i, volume ((G.mark i).flatLevels (T.coordinate i)) = 0) ∧
    (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ (G.mark i).flatLevels (T.coordinate i) →
      (G.mark i).minSection (T.coordinate i) (f i) t ∈ (G.mark i).trace ∧
      T.coord i ((G.mark i).minSection (T.coordinate i) (f i) t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t →
        f i ((G.mark i).minSection (T.coordinate i) (f i) t) ≤ f i y) ∧
    (∀ i, ∀ t ∈ Icc (T.left i) (T.right i),
      T.coord i ((G.mark i).minSection (T.coordinate i) (f i) t) = t) ∧
    (∀ i, MeasurableSet {t | t ∈ Icc (T.left i) (T.right i) ∧
      (G.mark i).minSection (T.coordinate i) (f i) t ∈ HigherDimLFPP.DGZ.obox c r}) := by
  refine ⟨fun i => ((G.mark i).flatLevels_finite _).measure_zero _, fun i t ht hfl => ?_,
    fun i t ht => ((G.mark i).minSection_spec (T.coordinate i) (f i) (G.covers i)).1 t ht,
    fun i => (G.mark i).measurableSet_minSection _ (hf i) _ _
      (HigherDimLFPP.DGZ.isOpen_obox c r).measurableSet⟩
  have hs := (G.mark i).minSection_spec (T.coordinate i) (f i) (G.covers i)
  exact ⟨(hs.2 t ht hfl).1, hs.1 t ht, (hs.2 t ht hfl).2⟩

/-- **The affected fraction of a measurably selected network is measurable.** -/
theorem measurable_selected_fraction {Ω : Type*} [MeasurableSpace Ω] (T : NetworkGeometry d)
    (Gs : ℕ → MarkedPolygonalNetwork T) {idx : Ω → ℕ} (hidx : Measurable idx) (i : Fin 2)
    {F : Ω → Space d → ℝ} (hF : Measurable (fun q : Ω × Space d => F q.1 q.2))
    {U : Set (Space d)} (hU : MeasurableSet U) :
    Measurable (fun ω => volume.real {t | t ∈ Icc (T.left i) (T.right i) ∧
      ((Gs (idx ω)).mark i).minSection (T.coordinate i) (F ω) t ∈ U} / (T.right i - T.left i)) := by
  let g : Ω × ℕ → ℝ := fun q => volume.real {t | t ∈ Icc (T.left i) (T.right i) ∧
    ((Gs q.2).mark i).minSection (T.coordinate i) (F q.1) t ∈ U}
  have hg : Measurable g := measurable_from_prod_countable_left fun j =>
    (((Gs j).mark i).measurable_volume_minSection (T.coordinate i) hF _ _ hU).ennreal_toReal
  exact (hg.comp (measurable_id.prodMk hidx)).div_const _

/-- The entropy-form penalty majorant `Cent·x(P + log(D/x))` (`0` at `x = 0`). -/
def ddMaj (Cent D x P : ℝ) : ℝ := if 0 < x then Cent * x * (P + Real.log (D / x)) else 0

theorem measurable_ddMaj {Ω : Type*} [MeasurableSpace Ω] (Cent D : ℝ) {x P : Ω → ℝ}
    (hx : Measurable x) (hP : Measurable P) : Measurable (fun ω => ddMaj Cent D (x ω) (P ω)) := by
  unfold ddMaj
  exact Measurable.ite (measurableSet_lt measurable_const hx)
    ((measurable_const.mul hx).mul (hP.add (measurable_const.div hx).log)) measurable_const

/-- **The block-data clauses of the majorant.** -/
theorem ddMaj_clauses {Cent D x P : ℝ} (hC : 0 ≤ Cent) (hx0 : 0 ≤ x) (hxD : x ≤ D) (hP : 1 ≤ P) :
    0 ≤ ddMaj Cent D x P ∧ (x = 0 → ddMaj Cent D x P = 0) ∧
    (0 < x → ddMaj Cent D x P ≤ Cent * x * (P + Real.log (D / x))) ∧
    ddMaj Cent D x P ≤ Cent * D * (P + 1) := by
  unfold ddMaj
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hD : 0 < D := hx.trans_le hxD
    have hlog : 0 ≤ Real.log (D / x) := Real.log_nonneg ((one_le_div hx).2 hxD)
    have hxl : x * Real.log (D / x) ≤ D := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hD hx)
      have h2 : x * (D / x - 1) = D - x := by field_simp
      nlinarith
    refine ⟨by positivity, fun h => absurd h hx.ne', fun _ => le_rfl, ?_⟩
    have : x * (P + Real.log (D / x)) ≤ D * (P + 1) := by nlinarith
    calc Cent * x * (P + Real.log (D / x)) = Cent * (x * (P + Real.log (D / x))) := by ring
      _ ≤ Cent * (D * (P + 1)) := mul_le_mul_of_nonneg_left this hC
      _ = Cent * D * (P + 1) := by ring
  · rw [ite_eq_right hx]
    have hx' : x = 0 := le_antisymm (not_lt.1 hx) hx0
    refine ⟨le_rfl, fun _ => rfl, fun h => absurd h hx, ?_⟩
    have : 0 ≤ D := hx' ▸ hxD
    have : 0 ≤ P + 1 := by linarith
    positivity

/-- **The penalty bound of `conv_active_increment_sec` is dominated by the majorant**, once
`1 + M ≤ P`, `δ ≤ D` and `1 ≤ Cent`. -/
theorem dpen_le_ddMaj {Cent D x P δ M dpen : ℝ} (hC : 1 ≤ Cent) (hδD : δ ≤ D) (hMP : 1 + M ≤ P)
    (hx0 : 0 ≤ x) (hxδ : x ≤ δ) (hP : 1 ≤ P) (hd0 : 0 ≤ dpen) (hz : x = 0 → dpen = 0)
    (hb : 0 < x → dpen ≤ (1 : ℝ)⁻¹ * x * ((1 + Real.log (Real.exp M)) + Real.log (δ / x))) :
    dpen ≤ ddMaj Cent D x P := by
  unfold ddMaj
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hlogδ : Real.log (δ / x) ≤ Real.log (D / x) :=
      Real.log_le_log (div_pos (hx.trans_le hxδ) hx) (div_le_div_of_nonneg_right hδD hx.le)
    have hlog : 0 ≤ Real.log (D / x) := Real.log_nonneg ((one_le_div hx).2 (hxδ.trans hδD))
    have h1 := hb hx
    rw [Real.log_exp, inv_one, one_mul] at h1
    have h2 : x * ((1 + M) + Real.log (δ / x)) ≤ x * (P + Real.log (D / x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    have h3 : x * (P + Real.log (D / x)) ≤ Cent * x * (P + Real.log (D / x)) := by
      have : 0 ≤ x * (P + Real.log (D / x)) := by positivity
      nlinarith
    linarith
  · rw [ite_eq_right hx]
    exact le_of_eq (hz (le_antisymm (not_lt.1 hx) hx0))

/-- **Integrability of the majorant in the coarse variable**, given integrable coefficients. -/
theorem integrable_ddMaj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Cent D : ℝ} {x P : Ω → ℝ} (hC : 0 ≤ Cent) (hx : Measurable x) (hPm : Measurable P)
    (hx0 : ∀ ω, 0 ≤ x ω) (hxD : ∀ ω, x ω ≤ D) (hP : ∀ ω, 1 ≤ P ω) (hPi : Integrable P μ) :
    Integrable (fun ω => ddMaj Cent D (x ω) (P ω)) μ := by
  refine Integrable.mono' ((hPi.add (integrable_const 1)).const_mul (Cent * D))
    (measurable_ddMaj Cent D hx hPm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have h := ddMaj_clauses hC (hx0 ω) (hxD ω) (hP ω)
  rw [Real.norm_of_nonneg h.1]
  simpa using h.2.2.2

theorem dyadicScale_eq_rscale (K : ℕ) : (dyadicScale (K : ℝ≥0)).1 = rscale K := by
  rw [dyadicScale_natCast_val]
  unfold cutoffScale rscale
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

/-- **The cell sum of affected fractions** (the `Bx` clause): each level `t` is affected at no more than
`(⌈2r⌉₊ + 1)^d` cells. -/
theorem sum_cell_fraction_le (K Mb : ℕ) (r : ℝ) {a b : ℝ} (hab : a ≤ b) (xs : ℝ → Space d)
    (hE : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      MeasurableSet {t | t ∈ Icc a b ∧ xs t ∈ HigherDimLFPP.DGZ.obox (cellCenter K z.1)
        ((dyadicScale (K : ℝ≥0)).1 * r)}) :
    ∑ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      volume.real {t | t ∈ Icc a b ∧ xs t ∈ HigherDimLFPP.DGZ.obox (cellCenter K z.1)
        ((dyadicScale (K : ℝ≥0)).1 * r)} ≤ (((⌈2 * r⌉₊ + 1) ^ d : ℕ) : ℝ) * (b - a) := by
  classical
  set N : ℕ := (⌈2 * r⌉₊ + 1) ^ d with hN
  set E : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Set ℝ := fun z =>
    {t | t ∈ Icc a b ∧ xs t ∈ HigherDimLFPP.DGZ.obox (cellCenter K z.1)
      ((dyadicScale (K : ℝ≥0)).1 * r)} with hEdef
  have hfin : ∀ z, volume (E z) ≠ ⊤ := fun z =>
    ((measure_mono (fun t (ht : t ∈ E z) => ht.1)).trans_lt measure_Icc_lt_top).ne
  have hpt : ∀ t, ∑ z, (E z).indicator (1 : ℝ → ℝ≥0∞) t ≤
      (Icc a b).indicator (fun _ => (N : ℝ≥0∞)) t := by
    intro t
    by_cases ht : t ∈ Icc a b
    · rw [Set.indicator_of_mem ht]
      have h1 : ∑ z, (E z).indicator (1 : ℝ → ℝ≥0∞) t =
          ((Finset.univ.filter fun z => t ∈ E z).card : ℝ≥0∞) := by
        simp only [Set.indicator_apply, Pi.one_apply]
        rw [Finset.sum_boole]
      rw [h1]
      have hsub : (Finset.univ.filter fun z => t ∈ E z) ⊆
          Finset.univ.filter fun z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} =>
            xs t ∈ HigherDimLFPP.DGZ.cbox (cellCenter K z.1) (rscale K * r) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have h2 := hz.2
        rw [dyadicScale_eq_rscale] at h2
        exact HigherDimLFPP.DGZ.obox_subset_cbox _ _ h2
      exact_mod_cast (Finset.card_le_card hsub).trans (card_cells_near_le K Mb r (xs t))
    · rw [Set.indicator_of_notMem ht]
      have h0 : ∀ z, (E z).indicator (1 : ℝ → ℝ≥0∞) t = 0 := fun z =>
        Set.indicator_of_notMem (fun h => ht h.1) _
      simp [h0]
  have hsum : ∑ z, volume (E z) ≤ (N : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
    calc ∑ z, volume (E z) = ∑ z, ∫⁻ t, (E z).indicator 1 t := by
          refine Finset.sum_congr rfl fun z _ => (lintegral_indicator_one (hE z)).symm
      _ = ∫⁻ t, ∑ z, (E z).indicator 1 t :=
          (lintegral_finsetSum _ fun z _ => measurable_one.indicator (hE z)).symm
      _ ≤ ∫⁻ t, (Icc a b).indicator (fun _ => (N : ℝ≥0∞)) t := lintegral_mono hpt
      _ = (N : ℝ≥0∞) * volume (Icc a b) := lintegral_indicator_const measurableSet_Icc _
      _ = _ := by rw [Real.volume_Icc]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top)
    hsum
  rw [ENNReal.toReal_sum fun z _ => hfin z, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
    ENNReal.toReal_natCast] at h3
  exact h3

/-- Copies whose coarse slice of `f` has finite `L¹` norm. -/
def sliceGood {α β : Type*} [MeasurableSpace α] (μ : Measure α) (f : α × β → ℝ) : Set β :=
  {ω | ∫⁻ h, ‖f (h, ω)‖ₑ ∂μ < ⊤}

theorem measurableSet_sliceGood {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {f : α × β → ℝ} (hf : Measurable f) :
    MeasurableSet (sliceGood μ f) :=
  measurableSet_lt hf.enorm.lintegral_prod_left' measurable_const

theorem ae_sliceGood {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ℝ}
    (hf : Integrable f (μ.prod ν)) : ∀ᵐ ω ∂ν, ω ∈ sliceGood μ f := by
  filter_upwards [hf.prod_left_ae] with ω hω
  exact hω.2

/-- The product set off the good copies is null. -/
theorem prod_not_sliceGood_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ℝ}
    (hf : Integrable f (μ.prod ν)) : (μ.prod ν) {p | p.2 ∉ sliceGood μ f} = 0 := by
  have hset : {p : α × β | p.2 ∉ sliceGood μ f} = (univ : Set α) ×ˢ (sliceGood μ f)ᶜ := by
    ext p; simp
  rw [hset, Measure.prod_prod]
  have : ν (sliceGood μ f)ᶜ = 0 := ae_iff.1 (ae_sliceGood hf)
  rw [this, mul_zero]

open Classical in
/-- **Every coarse slice of the truncated majorant is integrable** (Sel's integrability clause). -/
theorem integrable_ddMaj_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {Cent D : ℝ} {x P M : α × β → ℝ} (hC : 0 ≤ Cent) (hx : Measurable x) (hPm : Measurable P)
    (hMm : Measurable M) (hx0 : ∀ p, 0 ≤ x p) (hxD : ∀ p, x p ≤ D) (hP : ∀ p, 1 ≤ P p)
    (hPM : ∀ p, P p ≤ M p) (ω : β) :
    Integrable (fun h => if ω ∈ sliceGood μ M then ddMaj Cent D (x (h, ω)) (P (h, ω)) else 0) μ := by
  by_cases hω : ω ∈ sliceGood μ M
  · simp only [hω, ite_true]
    have hMi : Integrable (fun h => M (h, ω)) μ :=
      ⟨(hMm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, hω⟩
    have hxm : Measurable (fun h => x (h, ω)) := hx.comp (measurable_id.prodMk measurable_const)
    have hPm' : Measurable (fun h => P (h, ω)) := hPm.comp (measurable_id.prodMk measurable_const)
    refine Integrable.mono' ((hMi.add (integrable_const 1)).const_mul (Cent * D))
      (measurable_ddMaj Cent D hxm hPm').aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
    have h1 := ddMaj_clauses hC (hx0 (h, ω)) (hxD (h, ω)) (hP (h, ω))
    have hD : 0 ≤ D := (hx0 (h, ω)).trans (hxD (h, ω))
    rw [Real.norm_of_nonneg h1.1]
    have h2 : Cent * D * (P (h, ω) + 1) ≤ Cent * D * (M (h, ω) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hPM (h, ω)]) (mul_nonneg hC hD)
    simpa using h1.2.2.2.trans h2
  · simp only [hω, ite_false]
    exact integrable_zero _ _ _

end PositiveQMetric

#print axioms PositiveQMetric.PolygonalTrace.minSection_spec
#print axioms PositiveQMetric.PolygonalTrace.measurable_volume_minSection
#print axioms PositiveQMetric.mark_section_clauses
#print axioms PositiveQMetric.measurable_selected_fraction
#print axioms PositiveQMetric.ddMaj_clauses
#print axioms PositiveQMetric.dpen_le_ddMaj
#print axioms PositiveQMetric.integrable_ddMaj
#print axioms PositiveQMetric.sum_cell_fraction_le
#print axioms PositiveQMetric.prod_not_sliceGood_null
#print axioms PositiveQMetric.integrable_ddMaj_slice
