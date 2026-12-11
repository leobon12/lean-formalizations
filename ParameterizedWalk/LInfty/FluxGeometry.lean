import ParameterizedWalk.LInfty.DiscreteSolutions
import ParameterizedWalk.LInfty.Flux
import ParameterizedWalk.Tiling.Boundary
import ParameterizedWalk.Tiling.DecayMeasure
import ParameterizedWalk.Tiling.Poincare
import ParameterizedWalk.Frozen.IsC1HolderOn

/-!
# The setup of Paper §4; geometry near `U` and the fields (blueprint W3 Lemmas 4.A, 4.C)

* `EnergySetup T D`: Setup (S); `MeshCondition T U V ε`: (M), with the thickening form of `d(∂U, ∂V) > 2ε`
  (`exists_open_thickening` produces `V`; the inequality `d(∂U,∂V) > ½ d(∂U,∂D)` is not used, W3 after (S));
* `RegularOn u V Mu Mg Md α`: the constants (4.4); `IsC1HolderOn.exists_regularOn`;
* `MeshCondition.cell_subset`, `.segment_subset`, `.cellsAccessible`: Lemma 4.A(a), (b), (e);
* `fluxField T u`, `abs_fluxField_le` (4.5), `abs_sub_le_of_mem_facet` (4.6), `abs_fluxField_sub_gradField_le` (4.7),
  `edgeDiv_fluxField` (4.13/4.26);
* `MeshCondition.cellEnergy_lt_top` (4.C1), `summable_cellMass_of_decay` (Lemma 4.A(f)), `edgeVolumeSum_le` (4.A1).
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ}

/-- Setup (S) of blueprint W3 for one tiling. -/
structure EnergySetup (T : OrthogonalTiling d) (D : Set (Euc d)) : Prop where
  two_le : 2 ≤ d
  isOpen : IsOpen D
  isBounded : Bornology.IsBounded D
  domain_eq : T.domain = D \ singularSet T
  covers : CoversWithZeroPerimeter T D
  bounded : Bornology.IsBounded (⋃ v, (T.cell v).carrier)

/-- The mesh assumption (M) (ruling W7): the cells of `\overline{V[U]}` have diameter at most `ε`, and the closed
`2ε`-neighbourhood of `U` lies in `V`. -/
structure MeshCondition (T : OrthogonalTiling d) (U V : Set (Euc d)) (ε : ℝ) : Prop where
  dist_le : ∀ v ∈ closedCellsMeeting T U, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε
  cthickening_subset : Metric.cthickening (2 * ε) U ⊆ V

/-- The constants (4.4) of `u` on `V`, with `α = 1 - δ̄`. -/
structure RegularOn (u : Euc d → ℝ) (V : Set (Euc d)) (Mu Mg Md α : ℝ) : Prop where
  differentiableAt : ∀ x ∈ V, DifferentiableAt ℝ u x
  continuousOn : ContinuousOn u V
  continuousOn_fderiv : ContinuousOn (fderiv ℝ u) V
  abs_le : ∀ x ∈ V, |u x| ≤ Mu
  norm_fderiv_le : ∀ x ∈ V, ‖fderiv ℝ u x‖ ≤ Mg
  holder : ∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ Md * dist x y ^ α

/-- (S): the set `V` exists: for compact `closure U ⊆ D` there is an open `V` with compact closure in `D` containing a
closed neighbourhood of `U`. -/
theorem exists_open_thickening {U D : Set (Euc d)} (hU : IsCompact (closure U)) (hD : IsOpen D)
    (hUD : closure U ⊆ D) : ∃ (V : Set (Euc d)) (s : ℝ), 0 < s ∧ IsOpen V ∧ IsCompact (closure V) ∧
      closure V ⊆ D ∧ ∀ ε, 2 * ε < s → Metric.cthickening (2 * ε) U ⊆ V := by
  obtain ⟨s, hs, hsub⟩ := hU.exists_cthickening_subset_open hD hUD
  refine ⟨Metric.thickening s (closure U), s, hs, Metric.isOpen_thickening, ?_, ?_, fun ε hε => ?_⟩
  · exact (hU.cthickening (r := s)).of_isClosed_subset isClosed_closure
      (closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening)
  · exact (closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening).trans hsub
  · intro x hx
    rw [Metric.mem_thickening_iff_infEDist_lt, Metric.infEDist_closure]
    exact lt_of_le_of_lt (Metric.mem_cthickening_iff.1 hx)
      ((ENNReal.ofReal_lt_ofReal_iff hs).2 hε)

/-- (4.4): a `C^{1,α}_loc(D)` function satisfies `RegularOn` with finite constants on `V` with compact closure in `D`. -/
theorem IsC1HolderOn.exists_regularOn {u : Euc d → ℝ} {D V : Set (Euc d)} {α : ℝ≥0} (hu : IsC1HolderOn u D α)
    (hD : IsOpen D) (hV : IsCompact (closure V)) (hVD : closure V ⊆ D) :
    ∃ Mu Mg Md : ℝ, 0 ≤ Mu ∧ 0 ≤ Mg ∧ 0 ≤ Md ∧ RegularOn u V Mu Mg Md α := by
  have hcf : ContinuousOn (fderiv ℝ u) D := hu.1.continuousOn_fderiv_of_isOpen hD le_rfl
  obtain ⟨Mu, hMu⟩ := hV.exists_bound_of_continuousOn (hu.1.continuousOn.mono hVD)
  obtain ⟨Mg, hMg⟩ := hV.exists_bound_of_continuousOn (hcf.mono hVD)
  obtain ⟨C, hC⟩ := hu.2 (closure V) hVD hV
  have hsub : V ⊆ closure V := subset_closure
  refine ⟨max Mu 0, max Mg 0, C, le_max_right _ _, le_max_right _ _, C.coe_nonneg, ?_⟩
  refine ⟨fun x hx => ?_, hu.1.continuousOn.mono (hsub.trans hVD), hcf.mono (hsub.trans hVD),
    fun x hx => (show |u x| ≤ Mu by simpa using hMu x (hsub hx)).trans (le_max_left _ _),
    fun x hx => (hMg x (hsub hx)).trans (le_max_left _ _), fun x hx y hy => ?_⟩
  · exact (hu.1.contDiffAt (hD.mem_nhds (hVD (hsub hx)))).differentiableAt one_ne_zero
  · have := hC.dist_le (hsub hx) (hsub hy)
    simpa [dist_eq_norm] using this

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {ε : ℝ}

namespace MeshCondition

lemma exists_mem_dist_le (hM : MeshCondition T U V ε) {v : T.V} (hv : v ∈ cellsMeeting T U) {x : Euc d}
    (hx : x ∈ (T.cell v).carrier) : ∃ u ∈ U, dist x u ≤ ε := by
  obtain ⟨u, huv, huU⟩ := hv
  exact ⟨u, huU, hM.dist_le v (Or.inl ⟨u, huv, huU⟩) x hx u huv⟩

lemma mem_of_dist_le (hM : MeshCondition T U V ε) {x u : Euc d} (hu : u ∈ U) (h : dist x u ≤ 2 * ε) : x ∈ V :=
  hM.cthickening_subset (Metric.mem_cthickening_of_dist_le x u _ U hu h)

/-- **Lemma 4.A(a)**: `P_w ⊆ V` for `w ∈ \overline{V[U]}`. -/
theorem cell_subset (hM : MeshCondition T U V ε) {w : T.V} (hw : w ∈ closedCellsMeeting T U) :
    (T.cell w).carrier ⊆ V := by
  intro x hx
  rcases hw with hw | ⟨hwn, a, ha, haw⟩
  · have hε := (dist_self x).symm.le.trans (hM.dist_le w (Or.inl hw) x hx x hx)
    obtain ⟨u, hu, hxu⟩ := hM.exists_mem_dist_le hw hx
    exact hM.mem_of_dist_le hu (by linarith)
  · obtain ⟨z, hza, hzw⟩ := haw.2.1
    obtain ⟨u, hu, hzu⟩ := hM.exists_mem_dist_le ha hza
    have h1 := hM.dist_le w (Or.inr ⟨hwn, a, ha, haw⟩) x hx z hzw
    exact hM.mem_of_dist_le hu (by linarith [dist_triangle x z u])

lemma pos_mem_cell (T : OrthogonalTiling d) (w : T.V) : T.pos w ∈ (T.cell w).carrier :=
  interior_subset (T.pos_mem_interior w)

lemma pos_mem (hM : MeshCondition T U V ε) {w : T.V} (hw : w ∈ closedCellsMeeting T U) : T.pos w ∈ V :=
  hM.cell_subset hw (pos_mem_cell T w)

/-- **Lemma 4.A(b)**, second part: the segment of an edge with an endpoint in `V[U]` lies in `V`. -/
theorem segment_subset (hM : MeshCondition T U V ε) {a b : T.V} (ha : a ∈ cellsMeeting T U) (hab : T.adj a b) :
    segment ℝ (T.pos a) (T.pos b) ⊆ V := by
  obtain ⟨y, hya, hyb⟩ := hab.2.1
  have hb : b ∈ closedCellsMeeting T U := mem_closed_of_adj ha hab
  have h1 : dist (T.pos a) y ≤ ε := hM.dist_le a (Or.inl ha) _ (pos_mem_cell T a) y hya
  have h2 : dist (T.pos b) y ≤ ε := hM.dist_le b hb _ (pos_mem_cell T b) y hyb
  obtain ⟨u, hu, hyu⟩ := hM.exists_mem_dist_le ha hya
  have hseg : segment ℝ (T.pos a) (T.pos b) ⊆ Metric.closedBall y ε :=
    (convex_closedBall y ε).segment_subset h1 h2
  intro z hz
  have hz' : dist z y ≤ ε := hseg hz
  exact hM.mem_of_dist_le hu (by linarith [dist_triangle z y u])

/-- **Lemma 4.A(e)**: every non-empty subset of `V[U]` has a non-empty vertex boundary. -/
theorem cellsAccessible (hM : MeshCondition T U V ε) (hS : EnergySetup T D) (hVD : V ⊆ D) :
    CellsAccessible T (cellsMeeting T U) := fun _ hSU hne =>
  ParameterizedWalk.vertexBoundary_nonempty T hS.two_le hS.covers.2 hS.isOpen hS.covers.1 hne
    (fun _ hv => (hM.cell_subset (Or.inl (hSU hv))).trans hVD)
    (hS.bounded.subset (iUnion₂_subset fun v _ => subset_iUnion (fun v => (T.cell v).carrier) v))

end MeshCondition

/-! ### The fields -/

/-- The field (4.2): `θ(w, v) = ∫_{H_{v,w}} ∇u · (w - v)/‖w - v‖`. -/
noncomputable def fluxField (T : OrthogonalTiling d) (u : Euc d → ℝ) (w v : T.V) : ℝ := T.surfaceFlux u v w

lemma fluxField_anti (u : Euc d → ℝ) (x y : T.V) : fluxField T u x y = -fluxField T u y x :=
  T.surfaceFlux_rev u x y

variable {u : Euc d → ℝ} {Mu Mg Md α : ℝ}

lemma measure_facet_lt_top {v w : T.V} (hadj : T.adj v w) : (μHE[d - 1]) (T.facet v w) < ⊤ :=
  (T.toTilingData.facetVolume_ne_top hadj).lt_top

lemma measurableSet_facet (v w : T.V) : MeasurableSet (T.facet v w) :=
  ((T.cell v).compact.inter (T.cell w).compact).measurableSet

/-- (4.5): `|θ(e)| ≤ M_g Vol_{d-1}(H_e)`. -/
theorem abs_fluxField_le (hu : RegularOn u V Mu Mg Md α) {x y : T.V} (hadj : T.adj y x)
    (hV : T.facet y x ⊆ V) :
    |fluxField T u x y| ≤ Mg * (T.facetVolume x y).toReal := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := μHE[d - 1]) (s := T.facet y x)
    (f := fun z => fderiv ℝ u z (T.unitEdgeDirection y x)) (C := Mg) (measure_facet_lt_top hadj) fun z hz => by
      refine ((fderiv ℝ u z).le_opNorm _).trans ?_
      rw [T.norm_unitEdgeDirection hadj, mul_one]
      exact hu.norm_fderiv_le z (hV hz)
  have hsymm : T.facetVolume x y = T.facetVolume y x := T.toTilingData.facetVolume_symm x y
  rw [hsymm]
  rw [Real.norm_eq_abs] at h
  exact h

/-- (4.6): `|∇u(z)·(w - v) - (u(w) - u(v))| ≤ M_δ e^{α} ‖w - v‖`, for `z` within `e` of the segment `[v, w] ⊆ V`. -/
theorem abs_sub_le_of_mem_segment (hu : RegularOn u V Mu Mg Md α) (hα : 0 ≤ α) (hMd : 0 ≤ Md) {p q z : Euc d}
    (hseg : segment ℝ p q ⊆ V) (hz : z ∈ V) {e : ℝ} (he : ∀ c ∈ segment ℝ p q, dist c z ≤ e) :
    |fderiv ℝ u z (q - p) - (u q - u p)| ≤ Md * e ^ α * ‖q - p‖ := by
  let L := fderiv ℝ u z
  have hdiff : ∀ c ∈ segment ℝ p q, DifferentiableAt ℝ (fun t => u t - L t) c := fun c hc =>
    (hu.differentiableAt c (hseg hc)).sub L.differentiableAt
  have hbd : ∀ c ∈ segment ℝ p q, ‖fderiv ℝ (fun t => u t - L t) c‖ ≤ Md * e ^ α := fun c hc => by
    rw [fderiv_fun_sub (hu.differentiableAt c (hseg hc)) L.differentiableAt, L.fderiv]
    refine (hu.holder c (hseg hc) z hz).trans (mul_le_mul_of_nonneg_left ?_ hMd)
    exact Real.rpow_le_rpow dist_nonneg (he c hc) hα
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_segment p q)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  have heq : (u q - L q) - (u p - L p) = -(L (q - p) - (u q - u p)) := by
    rw [map_sub]
    ring
  rw [heq, norm_neg, Real.norm_eq_abs] at h
  exact h

/-- (4.7): `|θ̃(e)| ≤ M_δ e^{α} Vol_{d-1}(H_e)`. -/
theorem abs_fluxField_sub_gradField_le (hu : RegularOn u V Mu Mg Md α) (hα : 0 ≤ α) (hMd : 0 ≤ Md) {x y : T.V}
    (hadj : T.adj y x) (hV : T.facet y x ⊆ V) (hseg : segment ℝ (T.pos y) (T.pos x) ⊆ V) {e : ℝ}
    (he : ∀ z ∈ T.facet y x, ∀ c ∈ segment ℝ (T.pos y) (T.pos x), dist c z ≤ e) :
    |fluxField T u x y - gradField T (fun v => u (T.pos v)) x y| ≤
      Md * e ^ α * (T.facetVolume x y).toReal := by
  have hn : 0 < ‖T.pos x - T.pos y‖ := T.edge_norm_pos hadj
  set c : ℝ := (u (T.pos x) - u (T.pos y)) / ‖T.pos x - T.pos y‖ with hc
  have hgrad : gradField T (fun v => u (T.pos v)) x y = ∫ _ in T.facet y x, c ∂μHE[d - 1] := by
    rw [setIntegral_const, gradField, T.conductanceReal_symm, T.conductanceReal_of_adj hadj, smul_eq_mul, hc]
    simp only [Measure.real, TilingData.facetVolume, OrthogonalTiling.facetVolume]
    ring
  have hFi : IntegrableOn (fun z => fderiv ℝ u z (T.unitEdgeDirection y x)) (T.facet y x) (μHE[d - 1]) := by
    have : IsFiniteMeasure ((μHE[d - 1]).restrict (T.facet y x)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_facet_lt_top hadj⟩
    refine Integrable.of_bound ?_ Mg ?_
    · have hcont : ContinuousOn (fun z => fderiv ℝ u z (T.unitEdgeDirection y x)) (T.facet y x) :=
        (hu.continuousOn_fderiv.mono hV).clm_apply continuousOn_const
      exact hcont.aestronglyMeasurable (measurableSet_facet y x)
    · refine ae_restrict_of_forall_mem (measurableSet_facet y x) fun z hz => ?_
      refine ((fderiv ℝ u z).le_opNorm _).trans ?_
      rw [T.norm_unitEdgeDirection hadj, mul_one]
      exact hu.norm_fderiv_le z (hV hz)
  have hci : IntegrableOn (fun _ => c) (T.facet y x) (μHE[d - 1]) :=
    integrableOn_const (measure_facet_lt_top hadj).ne
  have hsymm : T.facetVolume x y = T.facetVolume y x := T.toTilingData.facetVolume_symm x y
  rw [hgrad, fluxField, OrthogonalTiling.surfaceFlux, ← integral_sub hFi hci, hsymm]
  have h := norm_setIntegral_le_of_norm_le_const (μ := μHE[d - 1]) (s := T.facet y x)
    (f := fun z => fderiv ℝ u z (T.unitEdgeDirection y x) - c) (C := Md * e ^ α) (measure_facet_lt_top hadj)
    fun z hz => by
      have hpt := abs_sub_le_of_mem_segment hu hα hMd hseg (hV hz) (he z hz)
      have hrw : fderiv ℝ u z (T.unitEdgeDirection y x) - c =
          (fderiv ℝ u z (T.pos x - T.pos y) - (u (T.pos x) - u (T.pos y))) / ‖T.pos x - T.pos y‖ := by
        rw [OrthogonalTiling.unitEdgeDirection, map_smul, smul_eq_mul, hc]
        field_simp
      rw [hrw, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_le_iff₀ hn]
      exact hpt
  rw [Real.norm_eq_abs] at h
  exact h

/-! ### The measures: Lemma 4.A(f) -/

section Measures

variable {m : Measure (Euc d)} {δ C : ℝ}

lemma measure_lt_top_of_subset (hm : DecayCondition D m δ C) (hDb : Bornology.IsBounded D) {K : Set (Euc d)}
    (hK : K ⊆ D) : m K < ⊤ :=
  (measure_mono hK).trans_lt (measure_lt_top_of_isBounded hm hDb)

/-- **Lemma 4.A(f)**: the cells inside `D` have `m`-null boundary. -/
lemma measure_frontier_cell_eq_zero (hm : DecayCondition D m δ C) (hd : 1 ≤ d) {v : T.V}
    (hv : (T.cell v).carrier ⊆ D) : m (frontier (T.cell v).carrier) = 0 := by
  have h := measure_frontier_inter_eq_zero hm hd (T.cell v)
  rwa [inter_eq_left.mpr (((T.cell v).compact.isClosed.frontier_subset).trans hv)] at h

/-- **Lemma 4.A(f)**: `∑_{v ∈ A} m(P_v) < ∞` for `A` with cells inside `D`. -/
theorem summable_cellMass_of_decay (hm : DecayCondition D m δ C) (hd : 1 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) {A : Set T.V} (hA : ∀ v ∈ A, (T.cell v).carrier ⊆ D) :
    Summable fun v : A => cellMass T m v := by
  have hle : ∑' v : A, m (T.cell v).carrier ≤ m D := by
    have h1 : ∑' v : A, m (T.cell v).carrier = ∑' v : A, m ((T.cell v).carrier ∩ D) :=
      tsum_congr fun v => by rw [inter_eq_left.mpr (hA v v.2)]
    rw [h1]
    exact (ENNReal.tsum_comp_le_tsum_of_injective (f := fun v : A => (v : T.V)) Subtype.val_injective
      (fun v => m ((T.cell v).carrier ∩ D))).trans (tsum_measure_cell_inter_le T hm hd hDo.measurableSet)
  exact ENNReal.summable_toReal (hle.trans_lt (measure_lt_top_of_isBounded hm hDb)).ne

/-- **Lemma 4.A(f)**: `∑_{v ∈ A} m(P_v) = m(P_A)`. -/
theorem ofReal_tsum_cellMass (hm : DecayCondition D m δ C) (hd : 1 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) {A : Set T.V} (hA : ∀ v ∈ A, (T.cell v).carrier ⊆ D) :
    ENNReal.ofReal (∑' v : A, cellMass T m v) = m (⋃ v : A, (T.cell v).carrier) := by
  have h := measure_iUnion_cell_inter (T := T) hm hd hDo.measurableSet A
  have hset : ∀ v : A, (T.cell v).carrier ∩ D = (T.cell v).carrier := fun v => inter_eq_left.mpr (hA v v.2)
  simp only [hset] at h
  have hs := summable_cellMass_of_decay (T := T) hm hd hDo hDb hA
  rw [h, ENNReal.ofReal_tsum_of_nonneg (f := fun v : A => cellMass T m v)
    (fun _ => ENNReal.toReal_nonneg) hs]
  refine tsum_congr fun v => ?_
  exact ENNReal.ofReal_toReal (measure_lt_top_of_subset hm hDb (hA v v.2)).ne

end Measures

/-- (4.13/4.26): `div θ(v) = ∫_{P_v} u dμ - ν(P_v)`, for `P_v ⊆ D`. -/
theorem edgeDiv_fluxField (hS : EnergySetup T D) (hfin : GraphLocallyFinite T) {u : Euc d → ℝ}
    (hcu : ContDiffOn ℝ 1 u D) {μ ν₁ ν₂ : Measure (Euc d)} (hw : IsWeakSolution D μ ν₁ ν₂ u)
    {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀) (hν₁ : DecayCondition D ν₁ δ₁ C₁)
    (hν₂ : DecayCondition D ν₂ δ₂ C₂) {v : T.V} (hv : (T.cell v).carrier ⊆ D) :
    edgeDiv T (fluxField T u) v =
      ∫ x in (T.cell v).carrier, u x ∂μ - (cellMass T ν₁ v - cellMass T ν₂ v) := by
  have hd : 1 ≤ d := by have := hS.two_le; omega
  rw [edgeDiv_eq_sum _ (hfin v)]
  have h := sum_surfaceFlux_eq_of_isWeakSolution hd
    (essentiallyCovered_of_zeroPerimeter hS.two_le hS.covers.2 hS.isOpen hS.domain_eq hv) (hfin v) hS.isOpen hv
    hcu hw (fun _ hK _ => measure_lt_top_of_subset hμ hS.isBounded hK)
    (fun _ hK _ => measure_lt_top_of_subset hν₁ hS.isBounded hK)
    (fun _ hK _ => measure_lt_top_of_subset hν₂ hS.isBounded hK)
    (measure_frontier_cell_eq_zero hμ hd hv) (measure_frontier_cell_eq_zero hν₁ hd hv)
    (measure_frontier_cell_eq_zero hν₂ hd hv)
  change ∑ w ∈ T.neighborFinset v (hfin v), T.surfaceFlux u v w = _
  rw [h, cellMass, cellMass]
  ring

/-- `∫_{P_v} u dμ` and the bound on `∫_{P_v} (u(y) - u(v)) dμ(y)` (the paper's (4.18)). -/
theorem abs_setIntegral_sub_le {u : Euc d → ℝ} {Mu Mg Md α : ℝ} (hu : RegularOn u V Mu Mg Md α) {v : T.V}
    (hv : (T.cell v).carrier ⊆ V) {μ : Measure (Euc d)} (hμ : μ (T.cell v).carrier < ⊤) (hMg : 0 ≤ Mg)
    {e : ℝ} (he : ∀ y ∈ (T.cell v).carrier, dist y (T.pos v) ≤ e) :
    |∫ x in (T.cell v).carrier, u x ∂μ| ≤ Mu * cellMass T μ v ∧
    |∫ x in (T.cell v).carrier, u x ∂μ - cellMass T μ v * u (T.pos v)| ≤ Mg * e * cellMass T μ v := by
  have hPm := (T.cell v).compact.measurableSet
  have : IsFiniteMeasure (μ.restrict (T.cell v).carrier) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ⟩
  have hint : Integrable u (μ.restrict (T.cell v).carrier) :=
    Integrable.of_bound ((hu.continuousOn.mono hv).aestronglyMeasurable hPm) Mu
      (ae_restrict_of_forall_mem hPm fun x hx => hu.abs_le x (hv hx))
  constructor
  · have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := (T.cell v).carrier) (f := u) (C := Mu) hμ
      fun x hx => hu.abs_le x (hv hx)
    rw [Real.norm_eq_abs] at h
    exact h
  · have hconst : cellMass T μ v * u (T.pos v) = ∫ _ in (T.cell v).carrier, u (T.pos v) ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
      rfl
    rw [hconst, ← integral_sub hint (integrable_const _)]
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := (T.cell v).carrier)
      (f := fun x => u x - u (T.pos v)) (C := Mg * e) hμ fun x hx => by
        have hc := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (s := (T.cell v).carrier) (C := Mg)
          (x := T.pos v) (y := x) (fun z hz => hu.differentiableAt z (hv hz))
          (fun z hz => hu.norm_fderiv_le z (hv hz)) (T.cell v).convex (MeshCondition.pos_mem_cell T v) hx
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hMg)
        rw [← dist_eq_norm]
        exact he x hx
    rw [Real.norm_eq_abs] at h
    exact h

/-- (4.A1), first relation: `∑_{e ∈ Ē[A]} ‖e‖ Vol_{d-1}(H_e) ≤ d Vol_d(Q_A)`. -/
theorem edgeVolumeSum_le (hd : 1 ≤ d) (A : Set T.V) : edgeVolumeSum T A ≤ d * volume (starRegion T A) := by
  classical
  let r : T.V → T.V → Prop := WellOrderingRel
  let t : T.V × T.V → ℝ≥0∞ := fun p => ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ * T.facetVolume p.1 p.2
  have ht : ∀ a b : T.V, t (a, b) = t (b, a) := fun a b => by
    simp only [t]
    rw [norm_sub_rev, show T.facetVolume a b = T.facetVolume b a from T.toTilingData.facetVolume_symm a b]
  let S : Set (T.V × T.V) := {p | touchingEdge T A p.1 p.2 ∧ r p.1 p.2}
  let S' : Set (T.V × T.V) := {p | touchingEdge T A p.1 p.2 ∧ r p.2 p.1}
  have hsplit : ∀ p, {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator t p = S.indicator t p + S'.indicator t p := by
    intro p
    by_cases hp : touchingEdge T A p.1 p.2
    · have hne : p.1 ≠ p.2 := hp.1.1
      rw [indicator_of_mem (show p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp)]
      rcases (trichotomous_of r p.1 p.2) with h | h | h
      · have hn : ¬ r p.2 p.1 := fun h' => asymm_of r h h'
        rw [indicator_of_mem (show p ∈ S from ⟨hp, h⟩), indicator_of_notMem (show p ∉ S' from fun h' => hn h'.2),
          add_zero]
      · exact absurd h hne
      · have hn : ¬ r p.1 p.2 := fun h' => asymm_of r h h'
        rw [indicator_of_notMem (show p ∉ S from fun h' => hn h'.2), indicator_of_mem (show p ∈ S' from ⟨hp, h⟩),
          zero_add]
    · rw [indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp),
        indicator_of_notMem (show p ∉ S from fun h => hp h.1),
        indicator_of_notMem (show p ∉ S' from fun h => hp h.1), add_zero]
  have hswap : ∑' p, S'.indicator t p = ∑' p, S.indicator t p := by
    rw [← (Equiv.prodComm T.V T.V).tsum_eq (S.indicator t)]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ S'
    · have hp' : (Equiv.prodComm T.V T.V) p ∈ S :=
        ⟨⟨T.adj_symm hp.1.1, hp.1.2.symm⟩, hp.2⟩
      rw [indicator_of_mem hp, indicator_of_mem hp']
      exact ht _ _
    · have hp' : (Equiv.prodComm T.V T.V) p ∉ S := fun h => hp
        ⟨⟨T.adj_symm h.1.1, h.1.2.symm⟩, h.2⟩
      rw [indicator_of_notMem hp, indicator_of_notMem hp']
  have hSo : CellGeometry.IsOrientedEdgeSet S :=
    ⟨fun p hp => hp.1.1, fun p hp hp' => asymm_of r hp.2 hp'.2⟩
  have hC : ∀ p ∈ S, T.toTilingData.dualPolytope p.1 p.2 ⊆ starRegion T A := by
    intro p hp
    rcases hp.1.2 with h | h
    · refine Subset.trans ?_ (subset_biUnion_of_mem (u := fun v => starCell T v) h)
      exact (subset_biUnion_of_mem (u := fun w => T.toTilingData.dualPolytope p.1 w) hp.1.1).trans
        subset_union_right
    · rw [T.toTilingData.dualPolytope_symm]
      refine Subset.trans ?_ (subset_biUnion_of_mem (u := fun v => starCell T v) h)
      exact (subset_biUnion_of_mem (u := fun w => T.toTilingData.dualPolytope p.2 w)
        (T.adj_symm hp.1.1)).trans subset_union_right
  have hle := tsum_norm_mul_facetVolume_le hd hSo hC
  have hS : ∑' p, S.indicator t p = ∑' p : S, t p := (tsum_subtype S t).symm
  rw [edgeVolumeSum]
  have heq : ∑' p, {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator t p =
      2 * ∑' p, S.indicator t p := by
    simp_rw [hsplit]
    rw [ENNReal.tsum_add, hswap, two_mul]
  change (∑' p, {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator t p) / 2 ≤ _
  rw [heq, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp), hS]
  exact hle

end ParameterizedWalk
