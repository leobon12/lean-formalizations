import GMCTilings.Voronoi.Enumerate
import BouRabeeGwynne.Section3CylinderVolume

/-!
# The conductances as measurable functions of the configuration (T1 Lemma 1.S(a))

On `goodSet`:

* `mem_voronoiCell_iff_locPart`: `x` lies in the cell of `v` iff the ball around `x` through `v` carries no mass;
* `voronoiCond_eq_condF`: the facet measure is a volume: the orthogonal cylinder of height `|w - v|` over the facet has volume `|w - v| H^{d-1}(facet)` (BRG's `orthogonalCylinder_volume`), so `H^{d-1}` of the facet is
  a Lebesgue integral with jointly measurable integrand;
* `voronoiPi_eq_piF`, `jumpProb_enum`: `π` and the jump probabilities, along the enumeration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk GMCTilings.Poisson

variable {d : ℕ} {N : Config (Euc d)}

/-- The cell, through the mass of a ball. -/
theorem mem_voronoiCell_iff_locPart (h : N ∈ goodSet d) (v x : Euc d) :
    x ∈ voronoiCell (nuclei N) v ↔ locPart N (ball x ‖x - v‖) = 0 := by
  rw [locPart_of_mem_goodSet h]
  constructor
  · intro hx
    by_contra hne
    obtain ⟨a, ha, haN⟩ := exists_atom_of_goodSet h measurableSet_ball hne
    have h1 := hx a haN
    have h2 : ‖x - a‖ < ‖x - v‖ := by
      have := mem_ball.1 ha
      rwa [dist_comm, dist_eq_norm] at this
    linarith
  · intro h0 w hw
    by_contra hlt
    rw [not_le] at hlt
    have hmem : w ∈ ball x ‖x - v‖ := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact hlt
    exact hw (measure_mono_null (singleton_subset_iff.2 hmem) h0)

/-- The events `x ∈ cell`, in parameters. -/
lemma measurableSet_cellRel {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)} (hM : Measurable M) {V X : P → Euc d}
    (hV : Measurable V) (hX : Measurable X) : MeasurableSet {p | locPart (M p) (ball (X p) ‖X p - V p‖) = 0} := by
  have hA : MeasurableSet {q : P × Euc d | dist q.2 (X q.1) < ‖X q.1 - V q.1‖} :=
    measurableSet_lt (measurable_snd.dist (hX.comp measurable_fst)) ((hX.comp measurable_fst).sub (hV.comp measurable_fst)).norm
  have := measurable_locPart_section hM hA
  have h2 : (fun p => locPart (M p) (ball (X p) ‖X p - V p‖)) = fun p => locPart (M p) (Prod.mk p ⁻¹' {q : P × Euc d | dist q.2 (X q.1) < ‖X q.1 - V q.1‖}) := by
    funext p
    congr 1
  have h3 : Measurable fun p => locPart (M p) (ball (X p) ‖X p - V p‖) := by
    rw [h2]
    exact this
  exact h3 (measurableSet_singleton 0)

/-- The point of the bisector of `v`, `w` above `x`. -/
noncomputable def footPoint (v w x : Euc d) : Euc d :=
  x - (⟪w - v, x⟫ / ⟪w - v, w - v⟫) • (w - v) + (1 / 2 : ℝ) • (v + w)

lemma measurable_footPoint {P : Type*} [MeasurableSpace P] {V W X : P → Euc d} (hV : Measurable V) (hW : Measurable W) (hX : Measurable X) :
    Measurable fun p => footPoint (V p) (W p) (X p) := by
  unfold footPoint
  have he := hW.sub hV
  have h1 : Measurable fun p => ⟪W p - V p, X p⟫ := he.inner hX
  have h2 : Measurable fun p => ⟪W p - V p, W p - V p⟫ := he.inner he
  have h3 : Measurable fun p => (1 / 2 : ℝ) • (V p + W p) := by fun_prop
  exact ((hX.sub ((h1.div h2).smul he))).add h3

/-- The volume of the cylinder over the facet of `v`, `w`. -/
noncomputable def cylVolume (N : Config (Euc d)) (v w : Euc d) : ℝ≥0∞ :=
  volume {x : Euc d | locPart N (ball (footPoint v w x) ‖footPoint v w x - v‖) = 0 ∧
    locPart N (ball (footPoint v w x) ‖footPoint v w x - w‖) = 0 ∧ ⟪w - v, x⟫ / ⟪w - v, w - v⟫ ∈ Icc (0 : ℝ) 1}

/-- The conductance, by the cylinder. -/
noncomputable def condF (N : Config (Euc d)) (v w : Euc d) : ℝ≥0∞ := cylVolume N v w / ENNReal.ofReal (‖w - v‖ ^ 2)

/-- **Joint measurability of the conductance.** -/
theorem measurable_condF {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)} (hM : Measurable M) {V W : P → Euc d}
    (hV : Measurable V) (hW : Measurable W) : Measurable fun p => condF (M p) (V p) (W p) := by
  have hM' : Measurable fun q : P × Euc d => M q.1 := hM.comp measurable_fst
  have hV' : Measurable fun q : P × Euc d => V q.1 := hV.comp measurable_fst
  have hW' : Measurable fun q : P × Euc d => W q.1 := hW.comp measurable_fst
  have hF : Measurable fun q : P × Euc d => footPoint (V q.1) (W q.1) q.2 := measurable_footPoint hV' hW' measurable_snd
  have hA : MeasurableSet {q : P × Euc d | locPart (M q.1) (ball (footPoint (V q.1) (W q.1) q.2) ‖footPoint (V q.1) (W q.1) q.2 - V q.1‖) = 0 ∧
      locPart (M q.1) (ball (footPoint (V q.1) (W q.1) q.2) ‖footPoint (V q.1) (W q.1) q.2 - W q.1‖) = 0 ∧
      ⟪W q.1 - V q.1, q.2⟫ / ⟪W q.1 - V q.1, W q.1 - V q.1⟫ ∈ Icc (0 : ℝ) 1} := by
    refine (measurableSet_cellRel hM' hV' hF).inter ((measurableSet_cellRel hM' hW' hF).inter ?_)
    have he := hW'.sub hV'
    exact ((he.inner measurable_snd).div (he.inner he)) measurableSet_Icc
  have hvol : Measurable fun p => cylVolume (M p) (V p) (W p) := measurable_measure_prodMk_left hA
  refine hvol.div ?_
  exact ENNReal.measurable_ofReal.comp ((hW.sub hV).norm.pow_const 2)

/-- **The facet measure as a volume.** -/
theorem voronoiCond_eq_condF (h : N ∈ goodSet d) {v w : Euc d} (hv : v ∈ nuclei N) (hw : w ∈ nuclei N) (hvw : v ≠ w) :
    voronoiCond (nuclei N) v w = condF N v w := by
  set S := nuclei N with hS
  set e := w - v with he
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  set m : Euc d := (1 / 2 : ℝ) • (v + w) with hm
  set F := voronoiCell S v ∩ voronoiCell S w with hF
  have hFm : MeasurableSet F := ((isClosed_voronoiCell S v).inter (isClosed_voronoiCell S w)).measurableSet
  let Y : Set (Euc d) := (fun y => y + m) ⁻¹' F
  have hYm : MeasurableSet Y := (measurable_id.add_const m) hFm
  have hinnerm : ⟪e, m⟫ = (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
    rw [hm, inner_smul_right, he, inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm v w]
    ring
  have hY : ∀ y ∈ Y, ⟪e, y⟫ = 0 := by
    intro y hy
    have h1 := inner_eq_of_mem_cells hv hw hy.1 hy.2
    rw [inner_add_right, ← he, hinnerm] at h1
    linarith
  -- the cylinder
  have hcyl : orthogonalCylinder e 0 1 Y = {x : Euc d | locPart N (ball (footPoint v w x) ‖footPoint v w x - v‖) = 0 ∧
      locPart N (ball (footPoint v w x) ‖footPoint v w x - w‖) = 0 ∧ ⟪w - v, x⟫ / ⟪w - v, w - v⟫ ∈ Icc (0 : ℝ) 1} := by
    ext x
    have hfoot : hyperplaneProjection (w - v) x + m = footPoint v w x := by
      rw [hyperplaneProjection_apply]
      rfl
    simp only [orthogonalCylinder, mem_ofPred_eq, Y, mem_preimage, hF, mem_inter_iff, and_assoc, he]
    rw [hfoot, mem_voronoiCell_iff_locPart h, mem_voronoiCell_iff_locPart h]
  have hvol := orthogonalCylinder_volume e he0 0 1 hYm hY
  rw [hcyl, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hvol
  have hiso : Isometry fun y : Euc d => y + m := isometry_add_right m
  have hYF : μHE[d - 1] Y = μHE[d - 1] F := by
    have hr : range (fun y : Euc d => y + m) = univ := (Equiv.addRight m).surjective.range_eq
    have := hiso.euclideanHausdorffMeasure_preimage (d := d - 1) F
    rwa [hr, inter_univ] at this
  have henorm : ‖e‖ₑ = ENNReal.ofReal ‖e‖ := (ofReal_norm e).symm
  have hne0 : ENNReal.ofReal ‖e‖ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact norm_pos_iff.2 he0
  have hsq : ENNReal.ofReal (‖e‖ ^ 2) = ENNReal.ofReal ‖e‖ * ENNReal.ofReal ‖e‖ := by
    rw [pow_two, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [condF, cylVolume, ← he, hvol, hYF, hsq, henorm, voronoiCond]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]
  rw [ENNReal.mul_div_mul_left _ _ hne0 ENNReal.ofReal_ne_top]

/-! ### `π` and the jump probabilities along the enumeration -/

open Classical in
/-- `π(v)`, along the enumeration. -/
noncomputable def piF (N : Config (Euc d)) (v : Euc d) : ℝ≥0∞ :=
  ∑' k, if enum d k N = v then 0 else condF N v (enum d k N)

theorem voronoiPi_eq_piF (hd : 1 ≤ d) (h : N ∈ goodSet d) {v : Euc d} (hv : v ∈ nuclei N) :
    voronoiPi (nuclei N) v = piF N v := by
  classical
  simp only [voronoiPi, piF]
  rw [← (enumEquiv hd h).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [coe_enumEquiv]
  by_cases hk : enum d k N = v
  · simp [hk]
  · simp only [hk, ite_false]
    exact voronoiCond_eq_condF h hv (enum_spec hd h k).1 (Ne.symm hk)

theorem measurable_piF {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)} (hM : Measurable M) {V : P → Euc d} (hV : Measurable V) :
    Measurable fun p => piF (M p) (V p) := by
  classical
  refine Measurable.tsum fun k => ?_
  have hE : Measurable fun p => enum d k (M p) := (measurable_enum k).comp hM
  exact Measurable.ite (measurableSet_eq_fun hE hV) measurable_const (measurable_condF hM hV hE)

/-- The jump probability between the `k`-th and `l`-th nuclei. -/
noncomputable def jumpF (N : Config (Euc d)) (k l : ℕ) : ℝ≥0∞ :=
  haveI := Classical.dec
  if k = l then 0 else condF N (enum d k N) (enum d l N) / piF N (enum d k N)

theorem measurable_jumpF (k l : ℕ) : Measurable fun N : Config (Euc d) => jumpF N k l := by
  classical
  by_cases hkl : k = l
  · simp [jumpF, hkl]
  · simp only [jumpF, hkl, ite_false]
    exact (measurable_condF measurable_id (measurable_enum k) (measurable_enum l)).div
      (measurable_piF measurable_id (measurable_enum k))

theorem jumpProb_enum (hd : 1 ≤ d) (h : N ∈ goodSet d) (k l : ℕ) :
    jumpProb (nuclei N) (enum d k N) (enum d l N) = jumpF N k l := by
  classical
  have hk := (enum_spec hd h k).1
  have hl := (enum_spec hd h l).1
  by_cases hkl : k = l
  · simp [jumpProb, jumpF, hkl]
  · have hne : enum d l N ≠ enum d k N := fun e => hkl (enum_injective hd h e.symm)
    simp only [jumpProb, hk, hl, ne_eq, hne, not_false_eq_true, and_self, ite_true, jumpF, hkl, ite_false]
    rw [voronoiCond_eq_condF h hk hl (Ne.symm hne), voronoiPi_eq_piF hd h hk]

end GMCTilings.Voronoi
