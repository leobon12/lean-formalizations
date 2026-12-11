import PositiveQMetric.S11.BoundaryDistances
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The retained boundary array

SV-11.5, paper §12.2, text lines 2224–2230. Symmetry, finiteness from a
fixed endpoint pair, nesting, and positivity from a finite annular cover.
The only positivity premise concerns retained nested annular crossings,
already supplied by SV-11.2; positivity for arbitrary disjoint compact
boundary sets is proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Nested inner and outer neighborhoods give a two-frontier barrier. -/
theorem nested_frontier_setEDist_le_edist {X : Type*} [PseudoEMetricSpace X]
    (hX : IsLengthSpace X) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) {x y : X} (hx : x ∈ U) (hy : y ∉ V) :
    setEDist (frontier U) (frontier V) ≤ edist x y := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP⟩ := hX x y ε (by exact_mod_cast hε)
  obtain ⟨s, hs⟩ := exists_mem_frontier_of_path hU P hx (fun h => hy (hUV h))
  obtain ⟨t, ht⟩ := exists_mem_frontier_of_path hV P (hUV hx) hy
  exact ((setEDist_le_edist hs ht).trans (edist_path_apply_le_length P s t)).trans
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hP)

theorem contMetric_nested_barrier_le {d : ℕ} (D : HigherDimLQGMetric.ContMetric d)
    (hD : D.IsLength) {U V : Set (Space d)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) {x y : Space d} (hx : x ∈ U) (hy : y ∉ V) :
    (⨅ u ∈ frontier U, ⨅ v ∈ frontier V, ENNReal.ofReal (D.1 (u, v))) ≤
      ENNReal.ofReal (D.1 (x, y)) := by
  rw [← contMetric_frontier_setEDist, D.image_pt_frontier, D.image_pt_frontier,
    ← D.edist_pt x y]
  apply nested_frontier_setEDist_le_edist hD (D.isOpen_image_pt hU) (D.isOpen_image_pt hV)
    (Set.image_mono hUV) ⟨x, hx, rfl⟩
  rintro ⟨z, hz, heq⟩
  exact hy (D.ptHomeomorph.injective heq ▸ hz)

theorem boundary_limit_symmetric {d : ℕ}
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hlim : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (V W : RationalCube d) : b V W = b W V := by
  have heq (n : ℕ) :
      (⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) =
      ⨅ u ∈ frontier W.openSet, ⨅ v ∈ frontier V.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v)) := by
    rw [← contMetric_frontier_setEDist, ← contMetric_frontier_setEDist, setEDist_comm]
  exact tendsto_nhds_unique (hlim V W) (by simpa only [heq] using hlim W V)

theorem boundary_limit_lt_top_of_point_limit {d : ℕ}
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d)
    {V W : RationalCube d} {b r : ℝ≥0∞}
    (hb : Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
      ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 b))
    {x y : Space d} (hx : x ∈ frontier V.openSet) (hy : y ∈ frontier W.openSet)
    (hr : Tendsto (fun n => ENNReal.ofReal ((Dn n).1 (x, y))) atTop (𝓝 r))
    (hfin : r < ∞) : b < ∞ := by
  have h : b ≤ r := le_of_tendsto_of_tendsto hb hr (Eventually.of_forall fun n =>
    iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le y (iInf_le_of_le hy le_rfl))))
  exact h.trans_lt hfin

/-- The scalar limits inherit the genuine path-based nesting inequality. -/
theorem boundary_limit_nested_le {d : ℕ}
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hlim : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (V W V' W' : RationalCube d) (hVW : Disjoint V.openSet W.openSet)
    (hV' : closure V'.openSet ⊆ V.openSet) (hW' : closure W'.openSet ⊆ W.openSet) :
    b V W ≤ b V' W' := by
  apply le_of_tendsto_of_tendsto (hlim V W) (hlim V' W')
  apply Eventually.of_forall
  intro n
  exact le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy =>
    contMetric_boundary_le (Dn n) (hDn n) V.isOpen W.isOpen hVW
      (hV' (frontier_subset_closure hx)) (hW' (frontier_subset_closure hy))

/-- The concentric doubled cube uses the existing rational-cube code. -/
def boundaryDoubleCube {d : ℕ} (V : RationalCube d) : RationalCube d :=
  ⟨V.1, ⟨2 * V.2.1, mul_pos (by norm_num) V.2.2⟩⟩

theorem boundaryDoubleCube_buffer {d : ℕ} (V : RationalCube d) :
    closure V.openSet ⊆ (boundaryDoubleCube V).openSet := by
  intro x hx i
  have hi := V.closure_subset_closedSet hx i
  have hr : 0 < (V.2.1 : ℝ) := by exact_mod_cast V.2.2
  change |x i - HigherDimLFPP.ratPt V.1 i| < ((2 * V.2.1 : ℚ) : ℝ)
  rw [Rat.cast_mul, Rat.cast_ofNat]
  exact hi.trans_lt (by linarith)

/-- A neighborhood admits a rational inner cube whose doubled closure stays
inside it. This is the elementary buffered-template adapter, not a new annulus
moment assumption. -/
theorem exists_doubled_rationalCube {d : ℕ} {O : Set (Space d)}
    (hO : IsOpen O) {x : Space d} (hx : x ∈ O) :
    ∃ V : RationalCube d, x ∈ V.openSet ∧ closure (boundaryDoubleCube V).openSet ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  have hs : 0 < 2 * Real.sqrt d + 1 := by positivity
  obtain ⟨r, hr, hre⟩ := exists_rat_btwn (div_pos hε hs)
  obtain ⟨q, hq⟩ := HigherDimLFPP.denseRange_ratPt.exists_dist_lt x hr
  let V : RationalCube d := ⟨q, ⟨r, by exact_mod_cast hr⟩⟩
  have hxV : x ∈ V.openSet := by
    intro i
    have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (x - HigherDimLFPP.ratPt q) i
    have hi' : |x i - HigherDimLFPP.ratPt q i| ≤ dist x (HigherDimLFPP.ratPt q) := by
      simpa only [PiLp.sub_apply, dist_eq_norm] using hi
    exact hi'.trans_lt hq
  refine ⟨V, hxV, fun y hy => hball ?_⟩
  have hy' := (boundaryDoubleCube V).closure_subset_closedSet hy
  have hnorm : dist y (HigherDimLFPP.ratPt q) ≤ Real.sqrt d * (2 * (r : ℝ)) := by
    rw [dist_eq_norm]
    apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
    intro i
    simpa only [boundaryDoubleCube, V, Rat.cast_mul, Rat.cast_ofNat] using hy' i
  have hsmall : (2 * Real.sqrt d + 1) * (r : ℝ) < ε := by
    rw [mul_comm]; exact (lt_div_iff₀ hs).mp hre
  have hqx : dist (HigherDimLFPP.ratPt q) x < (r : ℝ) := by simpa only [dist_comm] using hq
  exact lt_of_le_of_lt (dist_triangle y (HigherDimLFPP.ratPt q) x) (by linarith)

/-- A finite concentric-annular cover proves positivity for arbitrary
compact boundary pairs. Only retained crossings of U and its double are used. -/
theorem boundary_limit_pos {d : ℕ}
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hlim : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (hann : ∀ U : RationalCube d, 0 < b U (boundaryDoubleCube U))
    (V W : RationalCube d)
    (hdis : Disjoint (frontier V.openSet) (frontier W.openSet)) : 0 < b V W := by
  classical
  let T := frontier W.openSet
  let I := {U : RationalCube d // Disjoint (closure (boundaryDoubleCube U).openSet) T}
  have hcover : frontier V.openSet ⊆ ⋃ i : I, i.val.openSet := by
    intro x hx
    have hxT : x ∉ T := fun h => Set.disjoint_left.mp hdis hx h
    obtain ⟨U, hxU, hUT⟩ := exists_doubled_rationalCube isClosed_frontier.isOpen_compl hxT
    let i : I := ⟨U, Set.disjoint_left.mpr fun z hz hzT => hUT hz hzT⟩
    exact mem_iUnion.mpr ⟨i, hxU⟩
  have hS : IsCompact (frontier V.openSet) :=
    V.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun i : I => i.val.openSet)
    (fun i => i.val.isOpen) hcover
  have hpos : 0 < s.inf (fun i : I => b i.val (boundaryDoubleCube i.val)) :=
    (Finset.lt_inf_iff (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top)).mpr
      (fun i _ => hann _)
  obtain ⟨c, hc, hcinf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hci (i : I) (hi : i ∈ s) : (c : ℝ≥0∞) < b i.val (boundaryDoubleCube i.val) :=
    hcinf.trans_le (Finset.inf_le hi)
  have hev : ∀ᶠ n in atTop, ∀ i ∈ s, (c : ℝ≥0∞) ≤
      ⨅ u ∈ frontier i.val.openSet, ⨅ v ∈ frontier (boundaryDoubleCube i.val).openSet,
        ENNReal.ofReal ((Dn n).1 (u, v)) := by
    apply s.eventually_all.mpr
    intro i hi
    exact ((hlim _ _).eventually (lt_mem_nhds (hci i hi))).mono fun _ h => h.le
  have hcost : ∀ᶠ n in atTop, (c : ℝ≥0∞) ≤
      ⨅ x ∈ frontier V.openSet, ⨅ y ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (x, y)) := by
    filter_upwards [hev] with n hn
    refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    have hyi : y ∉ (boundaryDoubleCube i.val).openSet := fun h =>
      Set.disjoint_left.mp i.property (subset_closure h) hy
    exact (hn i hi).trans (contMetric_nested_barrier_le (Dn n) (hDn n)
      i.val.isOpen (boundaryDoubleCube i.val).isOpen
      (fun z hz => boundaryDoubleCube_buffer i.val (subset_closure hz)) hxi hyi)
  exact (show (0 : ℝ≥0∞) < c by exact_mod_cast hc).trans_le
    (le_of_tendsto_of_tendsto tendsto_const_nhds (hlim V W) hcost)

end PositiveQMetric

#print axioms PositiveQMetric.boundary_limit_symmetric
#print axioms PositiveQMetric.boundary_limit_nested_le
#print axioms PositiveQMetric.boundary_limit_pos
