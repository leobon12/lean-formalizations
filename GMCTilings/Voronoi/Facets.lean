import GMCTilings.Voronoi.Cells
import BouRabeeGwynne.FacetMeasure

/-!
# Facets, conductances and connectivity: T1 Lemma 3.C(c), (d), (e)

For a locally finite set `S` of nuclei:

* `finite_cells_meeting`: (c), a bounded set meets finitely many cells;
* `exists_mem_voronoiCell_of_notMem_interior`: (d), the boundary of a cell is covered by the other cells;
* `facet_measure_ne_top`: facets have finite `H^{d-1}` measure;
* `exists_facet_measure_ne_zero`, `voronoiPi_ne_zero`, `voronoiPi_ne_top`: (d), `0 < π(v) < ∞` for a bounded cell;
* `reflTransGen_voronoiAdj`: (e), the facet-adjacency graph is connected.

**Change from T1's proof of (e).** T1 runs a generic piecewise linear path through the tessellation. Here: if the nuclei split into two sets without
adjacency, the two unions of cells are closed, they cover the space, and their intersection is `H^{d-1}`-null; so its projection along the direction
joining two nuclei is null, and some line in this direction misses it, while it meets both unions: this contradicts connectedness of a line. The same
projection gives (d). No general position is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ} {S : Set (Euc d)} {v w : Euc d}

/-! ### Orthogonal projection along a direction -/

section Projection

variable (e : Euc d)

/-- The hyperplane orthogonal to `e`. -/
noncomputable abbrev perp : Submodule ℝ (Euc d) := (ℝ ∙ e)ᗮ

/-- The orthogonal projection along `e`. -/
noncomputable def proj : Euc d →L[ℝ] perp e := (perp e).orthogonalProjectionOnto

lemma lipschitzWith_proj : LipschitzWith 1 (proj e) := by
  refine (proj e).lipschitzWith.weaken ?_
  exact_mod_cast (perp e).orthogonalProjectionOnto_norm_le

lemma proj_add_smul (x : Euc d) (t : ℝ) : proj e (x + t • e) = proj e x := by
  have h0 : proj e e = 0 := by
    refine (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 ?_
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self e
  simp [map_add, map_smul, h0]

lemma finrank_perp (he : e ≠ 0) : finrank ℝ (perp e) = d - 1 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at h1
  show finrank ℝ ((ℝ ∙ e)ᗮ : Submodule ℝ (Euc d)) = d - 1
  omega

lemma proj_surjective : Function.Surjective (proj e) := fun x =>
  ⟨x, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩

/-- `H^k` does not grow under the projection. -/
lemma measure_image_proj_le (k : ℕ) (s : Set (Euc d)) : μHE[k] (proj e '' s) ≤ μHE[k] s := by
  have := (lipschitzWith_proj e).hausdorffMeasure_image_le (d := (k : ℝ)) (by positivity) s
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at this
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  gcongr

/-- The projection of a set with interior has positive `H^{d-1}` measure. -/
lemma measure_image_proj_pos (he : e ≠ 0) {A : Set (Euc d)} (hA : (interior A).Nonempty) : 0 < μHE[d - 1] (proj e '' A) := by
  have hopen : IsOpen (proj e '' interior A) := (proj e).isOpenMap (proj_surjective e) _ isOpen_interior
  rw [← finrank_perp e he]
  have hpos := hopen.measure_pos (μHE[finrank ℝ (perp e)] : Measure (perp e)) (hA.image _)
  exact hpos.trans_le (measure_mono (image_mono interior_subset))

end Projection

/-! ### Cells and facets -/

/-- **T1 Lemma 3.C(c)**: a bounded set meets finitely many closed cells. -/
theorem finite_cells_meeting (hS : LocFin S) (hne : S.Nonempty) (r : ℝ) :
    {v | v ∈ S ∧ (voronoiCell S v ∩ closedBall 0 r).Nonempty}.Finite := by
  obtain ⟨p, hp⟩ := hne
  refine (hS (2 * r + ‖p‖)).subset fun v hv => ⟨hv.1, ?_⟩
  obtain ⟨x, hxv, hxr⟩ := hv.2
  have hx : ‖x‖ ≤ r := by simpa using mem_closedBall.1 hxr
  have h1 := hxv p hp
  have h2 : ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
  have h3 : ‖v‖ ≤ ‖x‖ + ‖x - v‖ := by
    have e : v = x - (x - v) := by abel
    calc ‖v‖ = ‖x - (x - v)‖ := by rw [← e]
      _ ≤ _ := norm_sub_le _ _
  rw [mem_closedBall, dist_zero_right]
  linarith

/-- **T1 Lemma 3.C(d)**: a point of a cell outside its interior lies in another cell. -/
theorem exists_mem_voronoiCell_of_notMem_interior (hS : LocFin S) {x : Euc d} (hx : x ∈ voronoiCell S v)
    (hint : x ∉ interior (voronoiCell S v)) : ∃ w ∈ S, w ≠ v ∧ x ∈ voronoiCell S w := by
  by_contra hcon
  push Not at hcon
  have hstrict : ∀ w ∈ S, w ≠ v → ‖x - v‖ < ‖x - w‖ := by
    intro w hw hwv
    refine lt_of_le_of_ne (hx w hw) fun heq => hcon w hw hwv ?_
    intro u hu
    rw [← heq]
    exact hx u hu
  set F : Set (Euc d) := (S ∩ closedBall x (‖x - v‖ + 2)) \ {v} with hF
  have hFfin : F.Finite := (finite_ball_inter hS x _).subset sdiff_subset
  have hO : IsOpen (ball x 1 ∩ ⋂ w ∈ F, {y : Euc d | ‖y - v‖ < ‖y - w‖}) :=
    isOpen_ball.inter (hFfin.isOpen_biInter fun w _ => isOpen_lt (by fun_prop) (by fun_prop))
  refine hint (mem_interior.2 ⟨_, ?_, hO, ?_⟩)
  · rintro y ⟨hy1, hy2⟩ w hw
    by_cases hwv : w = v
    · rw [hwv]
    have hyx : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using mem_ball.1 hy1
    by_cases hwF : w ∈ F
    · exact (mem_iInter₂.1 hy2 w hwF).le
    · have hfar : ‖x - v‖ + 2 < ‖x - w‖ := by
        by_contra hle
        rw [not_lt] at hle
        exact hwF ⟨⟨hw, by rwa [mem_closedBall, dist_comm, dist_eq_norm]⟩, by simpa using hwv⟩
      have h1 : ‖x - w‖ ≤ ‖y - x‖ + ‖y - w‖ := by
        rw [norm_sub_rev y x]
        exact norm_sub_le_norm_sub_add_norm_sub x y w
      have h2 : ‖y - v‖ ≤ ‖y - x‖ + ‖x - v‖ := norm_sub_le_norm_sub_add_norm_sub y x v
      linarith
  · refine ⟨mem_ball_self one_pos, mem_iInter₂.2 fun w hw => ?_⟩
    exact hstrict w hw.1.1 (by simpa using hw.2)

/-- A facet has empty interior. -/
lemma interior_facet_eq_empty (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) : interior (voronoiCell S v ∩ voronoiCell S w) = ∅ := by
  rw [interior_inter]
  exact Set.disjoint_iff_inter_eq_empty.1 (disjoint_interior_voronoiCell hv hw hvw)

/-- **Facets have finite `H^{d-1}` measure.** -/
theorem facet_measure_ne_top (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) (hb : Bornology.IsBounded (voronoiCell S v)) :
    μHE[d - 1] (voronoiCell S v ∩ voronoiCell S w) ≠ ⊤ := by
  set s := voronoiCell S v ∩ voronoiCell S w with hs
  by_cases hne : s.Nonempty
  · have hcomp : IsCompact s :=
      Metric.isCompact_of_isClosed_isBounded ((isClosed_voronoiCell S v).inter (isClosed_voronoiCell S w))
        (hb.subset inter_subset_left)
    have hconv : Convex ℝ s := (convex_voronoiCell S v).inter (convex_voronoiCell S w)
    have hfin := (euclideanHausdorffMeasure_affineSpan_pos_lt_top hcomp hconv hne).2
    set k := finrank ℝ (affineSpan ℝ s).direction with hk
    have hle : k ≤ d := by simpa using Submodule.finrank_le (affineSpan ℝ s).direction
    have hkd : k ≠ d := by
      intro h
      have htop : (affineSpan ℝ s).direction = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [← hk, h, finrank_euclideanSpace_fin])
      have hspan : affineSpan ℝ s = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty (hne.affineSpan ℝ)).1 htop
      have hint := hconv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
      rw [hs, interior_facet_eq_empty hv hw hvw] at hint
      exact hint.ne_empty rfl
    rcases eq_or_lt_of_le (show k ≤ d - 1 by omega) with h | h
    · rw [← h]
      exact hfin.ne
    · rcases Measure.euclideanHausdorffMeasure_zero_or_top h s with h0 | h0
      · simp [h0]
      · exact absurd h0 hfin.ne
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp

/-- The frontier of a bounded cell has positive `H^{d-1}` measure: the projection along `e` of the cell equals that of its frontier (T1 Lemma 3.C(d)). -/
theorem frontier_measure_pos (hS : LocFin S) (hd : 1 ≤ d) (hb : Bornology.IsBounded (voronoiCell S v)) :
    0 < μHE[d - 1] (voronoiCell S v \ interior (voronoiCell S v)) := by
  set P := voronoiCell S v with hP
  have hPc : IsClosed P := isClosed_voronoiCell S v
  obtain ⟨e, he⟩ : ∃ e : Euc d, e ≠ 0 := by
    let i₀ : Fin d := ⟨0, hd⟩
    exact ⟨EuclideanSpace.single i₀ 1, by simp⟩
  have hsub : proj e '' P ⊆ proj e '' (P \ interior P) := by
    rintro _ ⟨x, hx, rfl⟩
    -- the highest point of `P` on the line through `x`
    have hT : IsCompact {t : ℝ | x + t • e ∈ P ∧ 0 ≤ t} := by
      obtain ⟨r, -, hr⟩ := exists_radius hb
      have hen : 0 < ‖e‖ := norm_pos_iff.2 he
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (hPc.preimage (by fun_prop)).inter isClosed_Ici
      · refine (Metric.isBounded_Icc 0 ((r + ‖x - v‖) / ‖e‖)).subset fun t ht => ⟨ht.2, ?_⟩
        have h1 := hr _ ht.1
        have h2 : t * ‖e‖ ≤ ‖x + t • e - v‖ + ‖x - v‖ := by
          have h3 : t * ‖e‖ = ‖t • e‖ := by rw [norm_smul, Real.norm_of_nonneg ht.2]
          rw [h3]
          have h4 : t • e = (x + t • e - v) - (x - v) := by abel
          calc ‖t • e‖ = ‖(x + t • e - v) - (x - v)‖ := by rw [← h4]
            _ ≤ _ := norm_sub_le _ _
        rw [le_div_iff₀ hen]
        linarith
    have hTne : {t : ℝ | x + t • e ∈ P ∧ 0 ≤ t}.Nonempty := ⟨0, by simpa using hx, le_rfl⟩
    have hmem := hT.sSup_mem hTne
    set t₀ := sSup {t : ℝ | x + t • e ∈ P ∧ 0 ≤ t} with ht₀
    refine ⟨x + t₀ • e, ⟨hmem.1, fun hint => ?_⟩, proj_add_smul e x t₀⟩
    -- slightly above `t₀` the line is still in `P`, a contradiction
    have hcont : Tendsto (fun s : ℝ => x + (t₀ + s) • e) (𝓝 0) (𝓝 (x + t₀ • e)) := by
      have : Continuous fun s : ℝ => x + (t₀ + s) • e := by fun_prop
      simpa using this.tendsto 0
    have hev := hcont.eventually (isOpen_interior.mem_nhds hint)
    obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hs0' : (0 : ℝ) < s := hs0
    have hle : t₀ + s ≤ t₀ := le_csSup hT.bddAbove ⟨interior_subset hs, by linarith [hmem.2]⟩
    linarith
  have hint : (interior P).Nonempty := ⟨v, mem_interior_voronoiCell hS v⟩
  calc 0 < μHE[d - 1] (proj e '' P) := measure_image_proj_pos e he hint
    _ ≤ μHE[d - 1] (proj e '' (P \ interior P)) := measure_mono hsub
    _ ≤ _ := measure_image_proj_le e _ _

/-- The nuclei whose cell touches the cell of `v` are finitely many. -/
lemma finite_touching (hS : LocFin S) (hb : Bornology.IsBounded (voronoiCell S v)) (hv : v ∈ S) :
    {w | w ∈ S ∧ (voronoiCell S v ∩ voronoiCell S w).Nonempty}.Finite := by
  obtain ⟨r, -, hr⟩ := exists_radius hb
  refine (finite_ball_inter hS v (2 * r)).subset fun w hw => ⟨hw.1, ?_⟩
  obtain ⟨x, hxv, hxw⟩ := hw.2
  have h1 := hr x hxv
  have h2 : ‖x - w‖ ≤ ‖x - v‖ := hxw v hv
  have h3 : ‖w - v‖ ≤ ‖x - w‖ + ‖x - v‖ := by
    rw [norm_sub_rev x w]
    simpa using norm_sub_le_norm_sub_add_norm_sub w x v
  rw [mem_closedBall, dist_eq_norm]
  linarith

/-- **`v` has a neighbour**: some facet has positive `H^{d-1}` measure (T1 Lemma 3.C(d)). -/
theorem exists_facet_measure_ne_zero (hS : LocFin S) (hd : 1 ≤ d) (hv : v ∈ S) (hb : Bornology.IsBounded (voronoiCell S v)) :
    ∃ w ∈ S, w ≠ v ∧ μHE[d - 1] (voronoiCell S v ∩ voronoiCell S w) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set F := {w | w ∈ S ∧ (voronoiCell S v ∩ voronoiCell S w).Nonempty} \ {v} with hF
  have hFfin : F.Finite := (finite_touching hS hb hv).subset sdiff_subset
  have hsub : voronoiCell S v \ interior (voronoiCell S v) ⊆ ⋃ w ∈ F, voronoiCell S v ∩ voronoiCell S w := by
    rintro x ⟨hx, hxi⟩
    obtain ⟨w, hw, hwv, hxw⟩ := exists_mem_voronoiCell_of_notMem_interior hS hx hxi
    exact mem_iUnion₂.2 ⟨w, ⟨⟨hw, x, hx, hxw⟩, by simpa using hwv⟩, hx, hxw⟩
  have hzero : μHE[d - 1] (⋃ w ∈ F, voronoiCell S v ∩ voronoiCell S w) = 0 :=
    (measure_biUnion_null_iff hFfin.countable).2 fun w hw => hcon w hw.1.1 (by simpa using hw.2)
  have := frontier_measure_pos hS hd hb (S := S) (v := v)
  exact absurd (measure_mono_null hsub hzero) this.ne'

/-- **`π(v) ≠ 0`** (T1 Lemma 3.C(d)). -/
theorem voronoiPi_ne_zero (hS : LocFin S) (hd : 1 ≤ d) (hv : v ∈ S) (hb : Bornology.IsBounded (voronoiCell S v)) :
    voronoiPi S v ≠ 0 := by
  classical
  obtain ⟨w, hw, hwv, hne⟩ := exists_facet_measure_ne_zero hS hd hv hb
  intro h0
  simp only [voronoiPi] at h0
  have hterm := ENNReal.tsum_eq_zero.1 h0 ⟨w, hw⟩
  simp only [hwv, ite_false, voronoiCond, ENNReal.div_eq_zero_iff] at hterm
  rcases hterm with h | h
  · exact hne h
  · exact ENNReal.ofReal_ne_top h

/-- **`π(v) ≠ ∞`** (T1 Lemma 3.C(d)). -/
theorem voronoiPi_ne_top (hS : LocFin S) (hv : v ∈ S) (hb : Bornology.IsBounded (voronoiCell S v)) :
    voronoiPi S v ≠ ⊤ := by
  classical
  have hfin := finite_touching hS hb hv
  have hfin' : {w : S | (w : Euc d) ∈ {w | w ∈ S ∧ (voronoiCell S v ∩ voronoiCell S w).Nonempty}}.Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have heq : voronoiPi S v = ∑ w ∈ hfin'.toFinset, if (w : Euc d) = v then 0 else voronoiCond S v w := by
    simp only [voronoiPi]
    refine tsum_eq_sum fun w hw => ?_
    have hempty : ¬ (voronoiCell S v ∩ voronoiCell S w).Nonempty := fun hn => hw (by
      simpa using (⟨w.2, hn⟩ : (w : Euc d) ∈ {w | w ∈ S ∧ (voronoiCell S v ∩ voronoiCell S w).Nonempty}))
    by_cases hwv : (w : Euc d) = v
    · simp [hwv]
    · simp only [hwv, ite_false, voronoiCond]
      rw [not_nonempty_iff_eq_empty.1 hempty]
      simp
  rw [heq]
  refine ENNReal.sum_ne_top.2 fun w _ => ?_
  by_cases hwv : (w : Euc d) = v
  · simp [hwv]
  · simp only [hwv, ite_false, voronoiCond]
    refine ENNReal.div_ne_top (facet_measure_ne_top hv w.2 (Ne.symm hwv) hb) ?_
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact norm_pos_iff.2 (sub_ne_zero.2 hwv)

/-! ### Connectivity -/

/-- The adjacency of the tessellation: `v ∼ w` iff the facet has positive `H^{d-1}` measure. -/
def VoronoiAdj (S : Set (Euc d)) (v w : Euc d) : Prop := v ∈ S ∧ w ∈ S ∧ v ≠ w ∧ voronoiCond S v w ≠ 0

lemma LocFin.countable (hS : LocFin S) : S.Countable := by
  have : S = ⋃ n : ℕ, S ∩ closedBall 0 n := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_and_left, iff_self_and]
    intro _
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, by simpa using hn⟩
  rw [this]
  exact countable_iUnion fun n => (hS n).countable

/-- **T1 Lemma 3.C(e)**: the graph `(S, ∼)` is connected. -/
theorem reflTransGen_voronoiAdj (hS : LocFin S) (hv : v ∈ S) (hw : w ∈ S) :
    Relation.ReflTransGen (VoronoiAdj S) v w := by
  classical
  by_contra hcon
  -- the component of `v`
  set A : Set (Euc d) := {u | u ∈ S ∧ Relation.ReflTransGen (VoronoiAdj S) v u} with hA
  set B : Set (Euc d) := S \ A with hB
  have hvA : v ∈ A := ⟨hv, Relation.ReflTransGen.refl⟩
  have hwB : w ∈ B := ⟨hw, fun h => hcon h.2⟩
  have hne : S.Nonempty := ⟨v, hv⟩
  have hBS : B ⊆ S := sdiff_subset
  have hAS : A ⊆ S := fun u hu => hu.1
  -- local finiteness of the cells
  have hlf : ∀ T : Set (Euc d), T ⊆ S → LocallyFinite fun u : T => voronoiCell S (u : Euc d) := by
    intro T hT x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    have hfin := finite_cells_meeting hS hne (‖x‖ + 1)
    refine (hfin.preimage Subtype.val_injective.injOn (f := fun u : T => (u : Euc d))).subset fun u hu => ⟨hT u.2, ?_⟩
    obtain ⟨y, hyu, hyb⟩ := hu
    refine ⟨y, hyu, ?_⟩
    have h1 : dist y x < 1 := mem_ball.1 hyb
    have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    rw [dist_eq_norm] at h1
    rw [mem_closedBall, dist_zero_right]
    linarith
  set U : Set (Euc d) := ⋃ u : A, voronoiCell S u with hU
  set V : Set (Euc d) := ⋃ u : B, voronoiCell S u with hV
  have hUc : IsClosed U := (hlf A hAS).isClosed_iUnion fun _ => isClosed_voronoiCell _ _
  have hVc : IsClosed V := (hlf B hBS).isClosed_iUnion fun _ => isClosed_voronoiCell _ _
  have hcover : ∀ x, x ∈ U ∨ x ∈ V := by
    intro x
    obtain ⟨u, hu, hxu⟩ := exists_mem_voronoiCell hS hne x
    by_cases huA : u ∈ A
    · exact Or.inl (mem_iUnion.2 ⟨⟨u, huA⟩, hxu⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨u, hu, huA⟩, hxu⟩)
  -- the interface is `H^{d-1}`-null
  have hAc : Countable A := (hS.countable.mono hAS).to_subtype
  have hBc : Countable B := (hS.countable.mono hBS).to_subtype
  set Z : Set (Euc d) := ⋃ a : A, ⋃ b : B, voronoiCell S a ∩ voronoiCell S b with hZ
  have hZ0 : μHE[d - 1] Z = 0 := by
    refine measure_iUnion_null fun a => measure_iUnion_null fun b => ?_
    have hab : (a : Euc d) ≠ b := fun e => b.2.2 (e ▸ a.2)
    have hnot : voronoiCond S a b = 0 := by
      by_contra hne'
      exact b.2.2 ⟨b.2.1, a.2.2.tail ⟨a.2.1, b.2.1, hab, hne'⟩⟩
    rw [voronoiCond, ENNReal.div_eq_zero_iff] at hnot
    exact hnot.resolve_right ENNReal.ofReal_ne_top
  have hUV : U ∩ V ⊆ Z := by
    rintro x ⟨hxU, hxV⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hxU
    obtain ⟨b, hb⟩ := mem_iUnion.1 hxV
    exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, ha, hb⟩⟩
  -- a line in the direction `w - v` that misses the interface
  have hvw : v ≠ w := fun e => hwB.2 (e ▸ hvA)
  set e : Euc d := w - v with he
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  obtain ⟨ρ₁, hρ₁, hsep₁⟩ := exists_separation hS v
  obtain ⟨ρ₂, hρ₂, hsep₂⟩ := exists_separation hS w
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hballv : ball v (ρ / 2) ⊆ voronoiCell S v := ball_subset_closedBall.trans
    (closedBall_subset_voronoiCell fun u hu huv => (min_le_left _ _).trans (hsep₁ u hu huv))
  have hballw : ball w (ρ / 2) ⊆ voronoiCell S w := ball_subset_closedBall.trans
    (closedBall_subset_voronoiCell fun u hu huv => (min_le_right _ _).trans (hsep₂ u hu huv))
  have hpos : 0 < μHE[d - 1] (proj e '' ball v (ρ / 2)) :=
    measure_image_proj_pos e he0 ⟨v, by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by positivity)⟩
  have hnull : μHE[d - 1] (proj e '' Z) = 0 := le_antisymm ((measure_image_proj_le e _ Z).trans hZ0.le) bot_le
  obtain ⟨x, hxball, hxZ⟩ : ∃ x ∈ ball v (ρ / 2), proj e x ∉ proj e '' Z := by
    by_contra hall
    push Not at hall
    have hsub : proj e '' ball v (ρ / 2) ⊆ proj e '' Z := by
      rintro _ ⟨x, hx, rfl⟩
      exact hall x hx
    exact hpos.ne' (measure_mono_null hsub hnull)
  have hx0 : x ∈ U := mem_iUnion.2 ⟨⟨v, hvA⟩, hballv hxball⟩
  have hx1 : x + (1 : ℝ) • e ∈ V := by
    refine mem_iUnion.2 ⟨⟨w, hwB⟩, hballw ?_⟩
    have hd : dist (x + (1 : ℝ) • e) w = dist x v := by
      rw [dist_eq_norm, dist_eq_norm, one_smul, he]
      congr 1
      abel
    rw [mem_ball, hd]
    exact mem_ball.1 hxball
  have hl : Continuous fun t : ℝ => x + t • e := by fun_prop
  obtain ⟨t, -, htU, htV⟩ := isPreconnected_closed_iff.1 isPreconnected_univ
    ((fun t : ℝ => x + t • e) ⁻¹' U) ((fun t : ℝ => x + t • e) ⁻¹' V) (hUc.preimage hl) (hVc.preimage hl)
    (fun t _ => hcover _) ⟨0, trivial, by simpa using hx0⟩ ⟨1, trivial, hx1⟩
  exact hxZ ⟨x + t • e, hUV ⟨htU, htV⟩, proj_add_smul e x t⟩

end GMCTilings.Voronoi
