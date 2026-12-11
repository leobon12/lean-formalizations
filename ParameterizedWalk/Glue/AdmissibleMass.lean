import ParameterizedWalk.Joint.KillingFunction
import ParameterizedWalk.Path.WalkVersion
import ParameterizedWalk.Tiling.DecayMeasure

/-!
# Glue: an admissible measure charges every open subset of `D` (PW-L15, requests Q53, Q56, Q67)

Paper Lemma 1.5(iv) (blueprint W1), from `measure_ball_pos` (PW-WP8A, Paper Lemma 6.A):

* `measure_pos_of_isOpen`, `IsAdmissible.measure_pos_of_isOpen`: `0 < μ O` for each non-empty open `O ⊆ D`;
* `IsAdmissible.measure_inter_pos`, `IsAdmissible.cellMass_pos`: `μ(P ∩ D) > 0` if `int P ∩ D ≠ ∅`; the mass of a cell meeting
  the open set `D` is positive and finite (a cell meeting `D` has interior points in `D`, by convexity);
* `exists_mem_cell_inter_of_mem_closedCellsMeeting`: a cell of `\overline{V[U]}` meets `D` as soon as the mesh is below the
  distance of `U` to `Dᶜ`; this is sharper than `cell_subset_cthickening_of_mem_closedCellsMeeting` by a factor `2`, and does
  not ask the cells to lie inside `D`;
* `IsAdmissible.cellMass_pos_of_mem_closedCellsMeeting`, **`IsAdmissible.eventually_cellMass_pos`**: `0 < μ(P_v)` on
  `\overline{V_n[U]}` for small mesh: the obligation of ruling W15;
* **`IsAdmissible.eventually_exists_isParamWalk`**: the parameterized walk exists for large `n`, with every measure input of
  `eventually_exists_isParamWalk` discharged.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {D O U : Set (Euc d)} {μ : Measure (Euc d)}

/-- **Paper Lemma 1.5(iv)** for a strict PCAF of full support: `μ` charges each non-empty open subset of `D`. -/
theorem measure_pos_of_isOpen (hd : 2 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) (hO : IsOpen O) (hOD : O ⊆ D) (hne : O.Nonempty) : 0 < μ O := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz
  exact lt_of_lt_of_le (measure_ball_pos hd hA hF hr (hball.trans hOD)) (measure_mono hball)

/-- **Paper Lemma 1.5(iv)**: an admissible measure charges each non-empty open subset of `D`. -/
theorem IsAdmissible.measure_pos_of_isOpen (hd : 2 ≤ d) (h : IsAdmissible D μ) (hO : IsOpen O) (hOD : O ⊆ D)
    (hne : O.Nonempty) : 0 < μ O := by
  obtain ⟨-, -, A, hA, hF⟩ := h
  exact ParameterizedWalk.measure_pos_of_isOpen hd hA hF hO hOD hne

/-- **Paper Lemma 1.5(iv), for cells**: `μ(P ∩ D) > 0` if `int P ∩ D ≠ ∅`. -/
theorem IsAdmissible.measure_inter_pos (hd : 2 ≤ d) (h : IsAdmissible D μ) (hD : IsOpen D) {P : Set (Euc d)}
    (hP : (interior P ∩ D).Nonempty) : 0 < μ (P ∩ D) :=
  lt_of_lt_of_le (h.measure_pos_of_isOpen hd (isOpen_interior.inter hD) inter_subset_right hP)
    (measure_mono (inter_subset_inter_left _ interior_subset))

/-- A polytope meeting an open set meets it in interior points: the polytope is the closure of its interior. -/
lemma interior_inter_nonempty_of_inter_nonempty (P : ConvexPolytope d) (hD : IsOpen D) (hP : (P.carrier ∩ D).Nonempty) :
    (interior P.carrier ∩ D).Nonempty := by
  obtain ⟨y, hyP, hyD⟩ := hP
  have hcl : y ∈ closure (interior P.carrier) := by
    rw [P.convex.closure_interior_eq_closure_of_nonempty_interior P.interior_nonempty]
    exact subset_closure hyP
  rw [inter_comm]
  exact _root_.mem_closure_iff.1 hcl D hD hyD

/-- **Paper Lemma 1.5(iv), for cell masses**: on a bounded open `D`, the mass of a cell meeting `D` is positive (and
finite, so the real number `cellMass` sees it). The cell may stick out of `D`. -/
theorem IsAdmissible.cellMass_pos (hd : 2 ≤ d) (h : IsAdmissible D μ) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : OrthogonalTiling d) {v : T.V} (hv : ((T.cell v).carrier ∩ D).Nonempty) : 0 < cellMass T μ v := by
  have hpos : 0 < μ (T.cell v).carrier :=
    lt_of_lt_of_le (h.measure_inter_pos hd hD (interior_inter_nonempty_of_inter_nonempty (T.cell v) hD hv))
      (measure_mono inter_subset_left)
  obtain ⟨hμD, ⟨δ, C, hdec⟩, -⟩ := h
  have hfin : μ (T.cell v).carrier < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (subset_univ _)) ?_
    rw [← measure_inter_conull hμD, univ_inter]
    exact measure_lt_top_of_isBounded hdec hDb
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

/-- The mesh bounds the distances inside each cell. -/
lemma dist_le_of_mesh_le (T : OrthogonalTiling d) {ε : ℝ} (hε : 0 ≤ ε) (hmesh : T.mesh ≤ ENNReal.ofReal ε) (v : T.V)
    {x y : Euc d} (hx : x ∈ (T.cell v).carrier) (hy : y ∈ (T.cell v).carrier) : dist x y ≤ ε := by
  have hdiam : ENNReal.ofReal (Metric.diam (T.cell v).carrier) ≤ ENNReal.ofReal ε :=
    (le_iSup (fun v => (T.cell v).diamENN) v).trans hmesh
  exact (Metric.dist_le_diam_of_mem (T.cell v).compact.isBounded hx hy).trans
    ((ENNReal.ofReal_le_ofReal_iff hε).1 hdiam)

/-- A cell of `\overline{V[U]}` meets the closed `ε`-thickening of `U`, `ε` a bound of the diameters of the cells: this holds
at a point of `U` for `v ∈ V[U]` and at a point of the common facet with a neighbour in `V[U]` otherwise. -/
theorem exists_mem_cell_inter_of_mem_closedCellsMeeting (T : OrthogonalTiling d) {ε : ℝ} (hε : 0 ≤ ε)
    (hmesh : T.mesh ≤ ENNReal.ofReal ε) {v : T.V} (hv : v ∈ closedCellsMeeting T U) :
    ((T.cell v).carrier ∩ cthickening ε U).Nonempty := by
  rcases hv with ⟨u, hu, huU⟩ | ⟨-, w, ⟨u, hu, huU⟩, hadj⟩
  · exact ⟨u, hu, self_subset_cthickening U huU⟩
  · obtain ⟨y, hyw, hyv⟩ := cells_meet_of_adj T hadj
    exact ⟨y, hyv, mem_cthickening_of_dist_le y u ε U huU (dist_le_of_mesh_le T hε hmesh w hyw hu)⟩

/-- **Paper Lemma 1.5(iv) on the reference graph**: `0 < μ(P_v)` on `\overline{V[U]}`, if the mesh is at most `ε` and the
closed `ε`-thickening of `U` lies in `D`. -/
theorem IsAdmissible.cellMass_pos_of_mem_closedCellsMeeting (hd : 2 ≤ d) (h : IsAdmissible D μ) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (T : OrthogonalTiling d) {ε : ℝ} (hε : 0 ≤ ε) (hmesh : T.mesh ≤ ENNReal.ofReal ε)
    (hsub : cthickening ε U ⊆ D) (v : closedCellsMeeting T U) : 0 < cellMass T μ v :=
  h.cellMass_pos hd hD hDb T
    ((exists_mem_cell_inter_of_mem_closedCellsMeeting T hε hmesh v.2).mono (inter_subset_inter_right _ hsub))

/-- **Requests Q53, Q56, Q67 (the obligation of ruling W15)**: `0 < μ(P_v)` on `\overline{V_n[U]}` for small mesh. -/
theorem IsAdmissible.eventually_cellMass_pos (hd : 2 ≤ d) (h : IsAdmissible D μ) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D) {G : ℕ → OrthogonalTiling d}
    (hG : MeshTendsToZero G) : ∀ᶠ n in atTop, ∀ v : closedCellsMeeting (G n) U, 0 < cellMass (G n) μ v := by
  obtain ⟨ε, hε, hsub⟩ := hUb.isCompact_closure.exists_cthickening_subset_open hD hUD
  rw [cthickening_closure] at hsub
  have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  filter_upwards [hG.eventually (gt_mem_nhds hlt)] with n hn v
  exact h.cellMass_pos_of_mem_closedCellsMeeting hd hD hDb (G n) hε.le hn.le hsub v

/-- **The parameterized walk exists for large `n`** on a tiling sequence, for an admissible measure: the measure inputs of
`eventually_exists_isParamWalk` are all discharged (positive masses: `IsAdmissible.eventually_cellMass_pos`; null frontiers and
finite total mass: the decay condition). -/
theorem IsAdmissible.eventually_exists_isParamWalk (h : IsAdmissible D μ) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hUo : IsOpen U)
    (hUc : IsConnected U) (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D) :
    ∀ᶠ n in atTop, ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) U), IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧 := by
  have hmass := h.eventually_cellMass_pos hd hDo hDb hUb hUD hG.mesh
  obtain ⟨hμD, ⟨δ, C, hdec⟩, -⟩ := h
  exact ParameterizedWalk.eventually_exists_isParamWalk hG hd hDo hUo hUc hUb hUD hmass
    (fun n v => measure_frontier_eq_zero hμD hdec (by omega) ((G n).cell v)) hμD
    (measure_lt_top_of_isBounded hdec hDb).ne

end ParameterizedWalk
