import BouRabeeGwynne.DualVolume
import BouRabeeGwynne.DualVolumeSums
import ParameterizedWalk.Prototype.PDE
import ParameterizedWalk.Tiling.FacetCoverage

/-!
# Flux of affine and quadratic functions, volumes of stars, and edge sums for cells touching `X`

Blueprint W2 Lemma 3.D(c)–(e), (3.3), (3.4), (3.42), (3.54), (3.A1); W3 Lemma 4.A(d), (4.A1).

The coverage `P_v = ⋃_{w ∼ v} Conv(v, H_{v,w})` up to a null set is proved through the divergence theorem for
the vector field `x - v` (`d Vol(P_v) = ∑_w dist(v, H_{v,w}) Vol_{d-1}(H_{v,w})`) and the pyramid volume
formula, instead of the radial projection of the blueprint; the two pyramid decompositions then have the
same total volume.
-/

open scoped BigOperators ENNReal MeasureTheory Topology
open MeasureTheory

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ}

private lemma inner_eq_sum_apply {m : ℕ} (a b : Euc m) : inner ℝ a b = ∑ i, a i * b i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma integrableOn_facet {T : OrthogonalTiling d} {v w : T.V} (hvw : T.adj v w)
    {f : Euc d → ℝ} (hf : ContinuousOn f (T.facet v w)) :
    IntegrableOn f (T.facet v w) (μHE[d - 1]) :=
  hf.integrableOn_of_subset_isCompact (T.toTilingData.facet_compact v w)
    (T.toTilingData.facet_compact v w).measurableSet Set.Subset.rfl
    (T.toTilingData.facetVolume_ne_top hvw)

section Succ

variable {n : ℕ} {T : OrthogonalTiling (n + 1)}

private lemma fderiv_coord_sub (i : Fin (n + 1)) (c : ℝ) (x : Euc (n + 1)) :
    (fderiv ℝ (fun y : Euc (n + 1) => y i - c) x) (coordinateAxis i) = 1 := by
  have h : HasFDerivAt (fun y : Euc (n + 1) => y i - c)
      (EuclideanSpace.proj i : Euc (n + 1) →L[ℝ] ℝ) x :=
    ((EuclideanSpace.proj i : Euc (n + 1) →L[ℝ] ℝ).hasFDerivAt).sub_const c
  rw [h.fderiv]
  simp

private lemma contDiff_coord_sub (i : Fin (n + 1)) (c : ℝ) :
    ContDiff ℝ 1 (fun y : Euc (n + 1) => y i - c) :=
  ((EuclideanSpace.proj i : Euc (n + 1) →L[ℝ] ℝ).contDiff).sub contDiff_const

private lemma sum_facetVolume_smul_unit_succ {v : T.V} (hv : EssentiallyCovered T v)
    (hfin : (T.neighbors v).Finite) :
    ∑ w ∈ T.neighborFinset v hfin, (T.facetVolume v w).toReal • T.unitEdgeDirection v w = 0 := by
  ext i
  have h := sum_coordinate_contact_integral_eq_integral_fderiv (T := T) i hv hfin isOpen_univ
    (Set.subset_univ _) (f := fun _ => (1 : ℝ)) contDiffOn_const
  simp only [mul_one, fderiv_fun_const, Pi.zero_apply, zero_apply,
    integral_zero, setIntegral_const, smul_eq_mul] at h
  rw [PiLp.zero_apply, ← h]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [OrthogonalTiling.unitEdgeDirection, PiLp.smul_apply, smul_eq_mul]
  change (μHE[n] (T.facet v w)).toReal * _ = (μHE[n] (T.facet v w)).toReal * _
  rw [div_eq_mul_inv, mul_comm ((T.pos w - T.pos v) i)]

private lemma sum_integral_height_succ {v : T.V} (hv : EssentiallyCovered T v)
    (hfin : (T.neighbors v).Finite) :
    ∑ w ∈ T.neighborFinset v hfin,
      ∫ x in T.facet v w, inner ℝ (T.unitEdgeDirection v w) (x - T.pos v) ∂μHE[n] =
        ((n : ℝ) + 1) * (volume (T.cell v).carrier).toReal := by
  have hcoord (i : Fin (n + 1)) := sum_coordinate_contact_integral_eq_integral_fderiv (T := T) i hv
    hfin isOpen_univ (Set.subset_univ _) (f := fun y => y i - T.pos v i)
    ((contDiff_coord_sub i _).contDiffOn)
  simp only [fderiv_coord_sub, setIntegral_const, smul_eq_mul, mul_one] at hcoord
  have hterm (w : T.V) (hw : w ∈ T.neighborFinset v hfin) :
      ∫ x in T.facet v w, inner ℝ (T.unitEdgeDirection v w) (x - T.pos v) ∂μHE[n] =
        ∑ i, ∫ x in T.facet v w, ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) *
          (x i - T.pos v i) ∂μHE[n] := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [inner_eq_sum_apply, OrthogonalTiling.unitEdgeDirection, PiLp.smul_apply,
        smul_eq_mul, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · intro i _
      exact integrableOn_facet (T := T) ((T.mem_neighborFinset hfin).mp hw)
        (Continuous.continuousOn (by fun_prop))
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl fun i _ => hcoord i]
  simp [Measure.real]

end Succ

/-- Blueprint Lemma 3.D(c), first form: the divergence theorem `∑_F Vol_{d-1}(F) ν_F = 0` for an essentially
covered cell, with the contacts with its neighbours in place of its facets. -/
theorem sum_facetVolume_smul_unit_eq_zero (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    ∑ w ∈ T.neighborFinset v hfin, (T.facetVolume v w).toReal • T.unitEdgeDirection v w = 0 := by
  cases d with
  | zero => omega
  | succ n => exact sum_facetVolume_smul_unit_succ hv hfin

/-- Blueprint Lemma 3.D(c): `∑_{w ∼ v} a(v,w)(w - v) = 0`. -/
theorem sum_conductance_smul_eq_zero (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    ∑ w ∈ T.neighborFinset v hfin, T.conductanceReal v w • (T.pos w - T.pos v) = 0 := by
  rw [← sum_facetVolume_smul_unit_eq_zero hd hv hfin]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [T.conductanceReal_of_adj ((T.mem_neighborFinset hfin).mp hw),
    OrthogonalTiling.unitEdgeDirection, smul_smul, div_eq_mul_inv]

/-- Blueprint (3.42) for all linear functionals: `∑_{w ∼ v} a(v,w)(⟨c,w⟩ - ⟨c,v⟩) = 0`. -/
theorem sum_conductance_mul_inner_sub_eq_zero (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) (c : Euc d) :
    ∑ w ∈ T.neighborFinset v hfin,
      T.conductanceReal v w * (inner ℝ c (T.pos w) - inner ℝ c (T.pos v)) = 0 := by
  have h := congrArg (fun z : Euc d => inner ℝ c z) (sum_conductance_smul_eq_zero hd hv hfin)
  simp only [inner_sum, inner_smul_right, inner_zero_right, inner_sub_right] at h
  exact h

/-- The volume of the pyramid `Conv(v, H_{v,w})` times `d` is its height times the base area. -/
private lemma integral_height_eq (hd : 1 ≤ d) {T : OrthogonalTiling d} {v w : T.V}
    (hvw : T.adj v w) :
    ∫ x in T.facet v w, inner ℝ (T.unitEdgeDirection v w) (x - T.pos v) ∂μHE[d - 1] =
      (d : ℝ) * (volume (T.toTilingData.cellPyramid v w)).toReal := by
  obtain ⟨r, hr, -, hbase⟩ := T.exists_facet_height hd hvw
  have he : T.pos w - T.pos v ≠ 0 :=
    sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hvw.1.symm)
  have hne : ‖T.pos w - T.pos v‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hpyr := pyramid_volume hd (T.pos v) he (T.toTilingData.facet_compact v w)
    (T.toTilingData.facet_convex v w) hvw.2.1 hr hbase
  change μHE[d] (T.toTilingData.cellPyramid v w) = _ at hpyr
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hpyr
  have hconst : ∀ x ∈ T.facet v w,
      inner ℝ (T.unitEdgeDirection v w) (x - T.pos v) = r * ‖T.pos w - T.pos v‖ := by
    intro x hx
    have h := (mem_perpendicularSlice (T.pos v) (T.pos w - T.pos v) x r).mp (hbase hx)
    rw [OrthogonalTiling.unitEdgeDirection, inner_smul_left, h, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  rw [setIntegral_congr_fun (T.toTilingData.facet_compact v w).measurableSet hconst,
    setIntegral_const, hpyr, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Measure.real]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hd)
  field_simp

/-- The volume of `P_v` is the sum of the volumes of the pyramids over the contacts. -/
theorem sum_volume_cellPyramid_eq (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    ∑ w ∈ T.neighborFinset v hfin, volume (T.toTilingData.cellPyramid v w) =
      volume (T.cell v).carrier := by
  have hflux : ∑ w ∈ T.neighborFinset v hfin,
      ∫ x in T.facet v w, inner ℝ (T.unitEdgeDirection v w) (x - T.pos v) ∂μHE[d - 1] =
        (d : ℝ) * (volume (T.cell v).carrier).toReal := by
    cases d with
    | zero => omega
    | succ n =>
      simpa using sum_integral_height_succ (T := T) hv hfin
  rw [Finset.sum_congr rfl fun w hw =>
    integral_height_eq hd ((T.mem_neighborFinset hfin).mp hw), ← Finset.mul_sum] at hflux
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hd)
  have hreal := mul_left_cancel₀ hd0 hflux
  have htop : ∀ w ∈ T.neighborFinset v hfin, volume (T.toTilingData.cellPyramid v w) ≠ ∞ :=
    fun w _ => (T.toTilingData.cellPyramid_compact v w).measure_lt_top.ne
  rw [← ENNReal.toReal_sum htop] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr htop)
    (T.cell v).compact.measure_lt_top.ne).mp hreal

/-- Blueprint Lemma 3.D(d), W3 Lemma 4.A(d): `P_v` agrees up to a null set with the union of the pyramids over
the contacts with its neighbours. -/
theorem measure_cell_diff_iUnion_cellPyramid (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    volume ((T.cell v).carrier \ ⋃ w ∈ T.neighborFinset v hfin,
      T.toTilingData.cellPyramid v w) = 0 := by
  classical
  have hmeas : ∀ w ∈ T.neighborFinset v hfin,
      MeasurableSet (T.toTilingData.cellPyramid v w) :=
    fun w _ => (T.toTilingData.cellPyramid_compact v w).measurableSet
  have hunion : volume (⋃ w ∈ T.neighborFinset v hfin, T.toTilingData.cellPyramid v w) =
      volume (T.cell v).carrier := by
    rw [← sum_volume_cellPyramid_eq hd hv hfin]
    apply measure_biUnion_finset₀
    · intro w hw u hu hwu
      have h := T.toTilingData.cellPyramid_aedisjoint hd
        ((T.mem_neighborFinset hfin).mp hw) ((T.mem_neighborFinset hfin).mp hu)
        (fun heq => hwu (congrArg Prod.snd heq))
      simpa only [Function.onFun, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using h
    · exact fun w hw => (hmeas w hw).nullMeasurableSet
  have hsub : (⋃ w ∈ T.neighborFinset v hfin, T.toTilingData.cellPyramid v w) ⊆
      (T.cell v).carrier := Set.iUnion₂_subset fun w _ => T.toTilingData.cellPyramid_subset_cell v w
  rw [measure_sdiff hsub (Finset.measurableSet_biUnion _ hmeas).nullMeasurableSet
    (by rw [hunion]; exact (T.cell v).compact.measure_lt_top.ne), hunion, tsub_self]

/-- `starCell` is `P_v` together with the dual polytopes of the finitely many neighbours. -/
theorem starCell_ae_eq (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    volume (starCell T v) =
      ∑ w ∈ T.neighborFinset v hfin, T.toTilingData.dualVolume v w := by
  classical
  have hunion : ∑ w ∈ T.neighborFinset v hfin, T.toTilingData.dualVolume v w =
      volume (⋃ w ∈ T.neighborFinset v hfin, T.toTilingData.dualPolytope v w) := by
    simp only [T.toTilingData.dualVolume_eq_volume]
    symm
    apply measure_biUnion_finset₀
    · intro w hw u hu hwu
      have hwa := (T.mem_neighborFinset hfin).mp hw
      have hua := (T.mem_neighborFinset hfin).mp hu
      have h := T.toTilingData.dualPolytope_aedisjoint hd hwa hua
        (fun heq => hwu (congrArg Prod.snd heq))
        (fun heq => hwa.1 (congrArg Prod.snd heq).symm)
      simpa only [Function.onFun, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using h
    · exact fun w _ => (T.toTilingData.dualPolytope_measurableSet v w).nullMeasurableSet
  rw [hunion]
  refine le_antisymm ?_ (measure_mono ?_)
  · have hsub : starCell T v ⊆ ((T.cell v).carrier \ ⋃ w ∈ T.neighborFinset v hfin,
        T.toTilingData.cellPyramid v w) ∪
        ⋃ w ∈ T.neighborFinset v hfin, T.toTilingData.dualPolytope v w := by
      rintro x (hx | hx)
      · by_cases hc : x ∈ ⋃ w ∈ T.neighborFinset v hfin, T.toTilingData.cellPyramid v w
        · right
          obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hc
          exact Set.mem_iUnion₂.mpr ⟨w, hw, Or.inl hxw⟩
        · exact Or.inl ⟨hx, hc⟩
      · right
        obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨w, (T.mem_neighborFinset hfin).mpr hw, hxw⟩
    calc volume (starCell T v) ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [measure_cell_diff_iUnion_cellPyramid hd hv hfin, zero_add]
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hx
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, (T.mem_neighborFinset hfin).mp hw, hxw⟩)

/-- Blueprint (3.3): `d Vol_d(Q_v) = ∑_{w ∼ v} Vol_{d-1}(H_{v,w}) ‖w - v‖`. -/
theorem dim_mul_volume_starCell (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) :
    (d : ℝ) * (volume (starCell T v)).toReal =
      ∑ w ∈ T.neighborFinset v hfin, ‖T.pos w - T.pos v‖ * (T.facetVolume v w).toReal := by
  rw [starCell_ae_eq hd hv hfin, ENNReal.toReal_sum
    (fun w _ => (T.toTilingData.dualVolume_lt_top v w).ne), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  exact (T.edgeLength_mul_facetVolume_eq_dim_mul_dualVolume hd
    ((T.mem_neighborFinset hfin).mp hw)).symm

/-- Blueprint (3.3), the inequality: `Vol_d(P_v) ≤ Vol_d(Q_v)`. -/
theorem volume_cell_le_volume_starCell {T : OrthogonalTiling d} (v : T.V) :
    volume (T.cell v).carrier ≤ volume (starCell T v) :=
  measure_mono Set.subset_union_left

/-- `a(v,w) ‖w - v‖² = Vol_{d-1}(H_{v,w}) ‖w - v‖` (blueprint (3.A1), first equality). -/
theorem conductance_mul_norm_sq {T : OrthogonalTiling d} {v w : T.V} (hvw : T.adj v w) :
    T.conductanceReal v w * ‖T.pos w - T.pos v‖ ^ 2 =
      ‖T.pos w - T.pos v‖ * (T.facetVolume v w).toReal := by
  have hne : ‖T.pos w - T.pos v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hvw.1.symm))
  rw [T.conductanceReal_of_adj hvw]
  field_simp

/-- Blueprint (3.54): `Δ(‖· - x‖²)(v) = d Vol_d(Q_v)`. -/
theorem sum_conductance_mul_normSq_sub (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) (x : Euc d) :
    ∑ w ∈ T.neighborFinset v hfin,
      T.conductanceReal v w * (‖T.pos w - x‖ ^ 2 - ‖T.pos v - x‖ ^ 2) =
        (d : ℝ) * (volume (starCell T v)).toReal := by
  have hlin := sum_conductance_mul_inner_sub_eq_zero hd hv hfin (T.pos v - x)
  rw [dim_mul_volume_starCell hd hv hfin]
  have hterm : ∀ w ∈ T.neighborFinset v hfin,
      T.conductanceReal v w * (‖T.pos w - x‖ ^ 2 - ‖T.pos v - x‖ ^ 2) =
        ‖T.pos w - T.pos v‖ * (T.facetVolume v w).toReal +
          2 * (T.conductanceReal v w *
            (inner ℝ (T.pos v - x) (T.pos w) - inner ℝ (T.pos v - x) (T.pos v))) := by
    intro w hw
    rw [← conductance_mul_norm_sq ((T.mem_neighborFinset hfin).mp hw)]
    have hexp : ‖T.pos w - x‖ ^ 2 =
        ‖T.pos w - T.pos v‖ ^ 2 + 2 * inner ℝ (T.pos w - T.pos v) (T.pos v - x) + ‖T.pos v - x‖ ^ 2 := by
      have hsplit : T.pos w - x = (T.pos w - T.pos v) + (T.pos v - x) := by abel
      rw [hsplit, norm_add_sq_real]
    rw [hexp, ← inner_sub_right, real_inner_comm]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hlin]
  ring

/-- The discrete Laplacian as a finite sum, for a vertex of finite degree. -/
theorem discreteLaplacian_eq_sum {T : OrthogonalTiling d} (v : T.V)
    (hfin : (T.neighbors v).Finite) (u : T.V → ℝ) :
    discreteLaplacian T u v = ∑ w ∈ T.neighborFinset v hfin,
      T.conductanceReal v w * (u w - u v) := by
  classical
  refine tsum_eq_sum fun w hw => ?_
  have hna : ¬ T.adj v w := fun h => hw ((T.mem_neighborFinset hfin).mpr h)
  simp [OrthogonalTiling.conductanceReal, hna]

/-- Blueprint Lemma 3.D(c): `Δℓ(v) = 0` for `ℓ` affine; this includes (3.42). -/
theorem discreteLaplacian_affine_eq_zero (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) (c : Euc d) (b : ℝ) :
    discreteLaplacian T (fun w => inner ℝ c (T.pos w) + b) v = 0 := by
  rw [discreteLaplacian_eq_sum v hfin, ← sum_conductance_mul_inner_sub_eq_zero hd hv hfin c]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- Blueprint (3.54) for the discrete Laplacian. -/
theorem discreteLaplacian_normSq_sub (hd : 1 ≤ d) {T : OrthogonalTiling d} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) (x : Euc d) :
    discreteLaplacian T (fun w => ‖T.pos w - x‖ ^ 2) v =
      (d : ℝ) * (volume (starCell T v)).toReal := by
  rw [discreteLaplacian_eq_sum v hfin, sum_conductance_mul_normSq_sub hd hv hfin]

section EdgeSums

variable {T : OrthogonalTiling d}

/-- A set of ordered adjacent pairs containing at most one orientation of each edge. -/
structure IsOrientedEdgeSet (S : Set (T.V × T.V)) : Prop where
  adj : ∀ p ∈ S, T.adj p.1 p.2
  antisymm : ∀ p ∈ S, p.swap ∉ S

/-- Blueprint (3.A1): for a set of edges, with one orientation each, the volumes of the dual polytopes add up to
the volume of their union. -/
theorem tsum_dualVolume_eq_volume_iUnion (hd : 1 ≤ d) {S : Set (T.V × T.V)}
    (hS : IsOrientedEdgeSet S) :
    ∑' p : S, T.toTilingData.dualVolume p.1.1 p.1.2 =
      volume (⋃ p : S, T.toTilingData.dualPolytope p.1.1 p.1.2) := by
  have := countable_vertices T
  simp only [T.toTilingData.dualVolume_eq_volume]
  symm
  apply measure_iUnion₀
  · intro p q hpq
    have hne : (p.1.1, p.1.2) ≠ (q.1.1, q.1.2) := fun h => hpq (Subtype.ext h)
    have hrev : (p.1.1, p.1.2) ≠ (q.1.2, q.1.1) := fun h => by
      have hq := q.2
      have hswap : q.1.swap = p.1 := h.symm
      exact hS.antisymm q.1 hq (hswap ▸ p.2)
    have h := T.toTilingData.dualPolytope_aedisjoint hd (hS.adj p.1 p.2) (hS.adj q.1 q.2) hne hrev
    simpa only [Function.onFun, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using h
  · exact fun p => (T.toTilingData.dualPolytope_measurableSet _ _).nullMeasurableSet

/-- `‖e‖ Vol_{d-1}(H_e) = d Vol_d(Q_e)` (blueprint (3.2)) in `ℝ≥0∞`. -/
theorem ofReal_norm_mul_facetVolume {v w : T.V} (hd : 1 ≤ d) (hvw : T.adj v w) :
    ENNReal.ofReal ‖T.pos w - T.pos v‖ * T.facetVolume v w =
      d * T.toTilingData.dualVolume v w := by
  have hone : ENNReal.ofReal (1 / (d : ℝ)) * (d : ℝ≥0∞) = 1 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    simp [hd0.ne']
  rw [T.dualVolume_eq hd hvw, ofReal_norm]
  calc
    _ = ‖T.pos w - T.pos v‖ₑ * (ENNReal.ofReal (1 / (d : ℝ)) * (d : ℝ≥0∞)) *
        T.facetVolume v w := by rw [hone, mul_one]
    _ = _ := by ring

/-- Blueprint (3.A1) with an ambient bound: `∑_{e ∈ S} ‖e‖ Vol_{d-1}(H_e) ≤ d Vol_d(C)` when all `Q_e ⊆ C`. -/
theorem tsum_norm_mul_facetVolume_le (hd : 1 ≤ d) {S : Set (T.V × T.V)} (hS : IsOrientedEdgeSet S)
    {C : Set (Euc d)} (hC : ∀ p ∈ S, T.toTilingData.dualPolytope p.1 p.2 ⊆ C) :
    ∑' p : S, ENNReal.ofReal ‖T.pos p.1.2 - T.pos p.1.1‖ * T.facetVolume p.1.1 p.1.2 ≤
      d * volume C := by
  have heq : ∀ p : S, ENNReal.ofReal ‖T.pos p.1.2 - T.pos p.1.1‖ * T.facetVolume p.1.1 p.1.2 =
      d * T.toTilingData.dualVolume p.1.1 p.1.2 :=
    fun p => ofReal_norm_mul_facetVolume hd (hS.adj p.1 p.2)
  rw [tsum_congr heq, ENNReal.tsum_mul_left, tsum_dualVolume_eq_volume_iUnion hd hS]
  gcongr
  exact Set.iUnion_subset fun p => hC p.1 p.2

/-- Blueprint (3.A1) for ordered pairs: `∑_{(v,w) : v ∼ w} ‖v - w‖ Vol_{d-1}(H_{v,w}) ≤ 2d Vol_d(⋃_v P_v)` (each
edge counted twice). -/
theorem tsum_adj_norm_mul_facetVolume_le (hd : 1 ≤ d) :
    ∑' p : T.V × T.V, {p : T.V × T.V | T.adj p.1 p.2}.indicator
      (fun p => ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ * T.facetVolume p.1 p.2) p ≤
        2 * (d * volume (⋃ v, (T.cell v).carrier)) := by
  have := countable_vertices T
  let Adj : Set (T.V × T.V) := {p | T.adj p.1 p.2}
  let Y : ℝ≥0∞ := ∑' p : T.V × T.V, Adj.indicator
    (fun p => volume (T.toTilingData.cellPyramid p.1 p.2)) p
  have hY : Y ≤ volume (⋃ v, (T.cell v).carrier) := by
    have heq : Y = volume (⋃ p : Adj, T.toTilingData.cellPyramid p.1.1 p.1.2) := by
      rw [show Y = ∑' p : Adj, volume (T.toTilingData.cellPyramid p.1.1 p.1.2) from
        (tsum_subtype Adj fun p => volume (T.toTilingData.cellPyramid p.1 p.2)).symm]
      symm
      apply measure_iUnion₀
      · intro p q hpq
        have h := T.toTilingData.cellPyramid_aedisjoint hd p.2 q.2
          (fun heq => hpq (Subtype.ext heq))
        simpa only [Function.onFun, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using h
      · exact fun p => (T.toTilingData.cellPyramid_compact _ _).measurableSet.nullMeasurableSet
    rw [heq]
    refine measure_mono (Set.iUnion_subset fun p => ?_)
    exact (T.toTilingData.cellPyramid_subset_cell _ _).trans
      (Set.subset_iUnion (fun v => (T.cell v).carrier) p.1.1)
  have hswap : ∑' p : T.V × T.V, Adj.indicator
      (fun p => volume (T.toTilingData.cellPyramid p.2 p.1)) p = Y := by
    refine ((Equiv.prodComm T.V T.V).tsum_eq _).symm.trans (tsum_congr fun p => ?_)
    by_cases hp : p ∈ Adj
    · have hp' : (Equiv.prodComm T.V T.V) p ∈ Adj := T.adj_symm hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
      rfl
    · have hp' : (Equiv.prodComm T.V T.V) p ∉ Adj := fun h => hp (T.adj_symm h)
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hterm : ∀ p : T.V × T.V, Adj.indicator
      (fun p => ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ * T.facetVolume p.1 p.2) p =
        d * (Adj.indicator (fun p => volume (T.toTilingData.cellPyramid p.1 p.2)) p +
          Adj.indicator (fun p => volume (T.toTilingData.cellPyramid p.2 p.1)) p) := by
    intro p
    by_cases hp : p ∈ Adj
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
        ofReal_norm_mul_facetVolume hd hp, T.toTilingData.dualVolume_eq_pyramid_add hd hp.1]
      simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    · simp [Set.indicator_of_notMem hp]
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, ENNReal.tsum_add, hswap]
  calc
    (d : ℝ≥0∞) * (Y + Y) = 2 * (d * Y) := by ring
    _ ≤ _ := by gcongr

end EdgeSums

end ParameterizedWalk.CellGeometry
