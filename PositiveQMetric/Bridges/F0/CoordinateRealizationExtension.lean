import PositiveQMetric.Field.WhiteNoise
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# A measurable continuous-extension operator from a countable dense set (packet COORD-1)

Vocabulary for the coordinate realization of `S02CoordinateRealizationInput`
(`PositiveQMetric/S06/Inputs.lean`). A function on a fixed countable dense set `D ⊆ ℝ^d` is
the restriction of a continuous function iff it is uniformly continuous on every bounded part of
`D` (`LocUnifCont`, stated with rational moduli, so that it is a measurable condition). The
operator `coordExtend` returns the continuous extension when it exists and `0` otherwise; it is
measurable for the product σ-algebra on `D → ℝ` and the Borel σ-algebra of `C(ℝ^d, ℝ)`, it inverts
restriction (`coordExtend_restrict`) and it commutes with adding a continuous function
(`coordExtend_add_restrict`). No probability is used here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace PositiveQMetric.Bridges

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-! ### The countable dense set and approximating points -/

/-- A fixed countable dense set of points of `ℝ^d`. -/
def coordDense (d : ℕ) : Set (Space d) :=
  Classical.choose (TopologicalSpace.exists_countable_dense (Space d))

theorem coordDense_countable : (coordDense d).Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (Space d))).1

theorem coordDense_dense : Dense (coordDense d) :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (Space d))).2

/-- The points of the countable dense set, as a type. -/
abbrev CoordPt (d : ℕ) : Type := ↥(coordDense d)

instance coordPt_countable : Countable (CoordPt d) := coordDense_countable.to_subtype

theorem exists_coordApprox (z : Space d) (l : ℕ) :
    ∃ t : CoordPt d, dist (t : Space d) z < 1 / ((l : ℝ) + 1) := by
  obtain ⟨t, htD, ht⟩ := coordDense_dense.exists_mem_open isOpen_ball
    ⟨z, mem_ball_self (by positivity : (0 : ℝ) < 1 / ((l : ℝ) + 1))⟩
  exact ⟨⟨t, htD⟩, ht⟩

/-- A point of the dense set within `1/(l+1)` of `z`. -/
def coordApprox (z : Space d) (l : ℕ) : CoordPt d := Classical.choose (exists_coordApprox z l)

theorem dist_coordApprox_lt (z : Space d) (l : ℕ) :
    dist (coordApprox z l : Space d) z < 1 / ((l : ℝ) + 1) :=
  Classical.choose_spec (exists_coordApprox z l)

theorem tendsto_coordApprox (z : Space d) :
    Tendsto (fun l => (coordApprox z l : Space d)) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun l => (dist_coordApprox_lt z l).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Local uniform continuity with rational moduli -/

/-- Uniform continuity on every bounded part of the dense set, with moduli `1/(e+1)`, `1/(δ+1)`. -/
def LocUnifCont (f : CoordPt d → ℝ) : Prop :=
  ∀ M e : ℕ, ∃ δ : ℕ, ∀ a b : CoordPt d, ‖(a : Space d)‖ ≤ M → ‖(b : Space d)‖ ≤ M →
    dist (a : Space d) b < 1 / ((δ : ℝ) + 1) → |f a - f b| ≤ 1 / ((e : ℝ) + 1)

theorem measurableSet_locUnifCont : MeasurableSet {f : CoordPt d → ℝ | LocUnifCont f} := by
  have hbase : ∀ (a b : CoordPt d) (M δ e : ℕ), MeasurableSet {f : CoordPt d → ℝ |
      ‖(a : Space d)‖ ≤ M → ‖(b : Space d)‖ ≤ M → dist (a : Space d) b < 1 / ((δ : ℝ) + 1) →
        |f a - f b| ≤ 1 / ((e : ℝ) + 1)} := by
    intro a b M δ e
    by_cases h : ‖(a : Space d)‖ ≤ M ∧ ‖(b : Space d)‖ ≤ M ∧
        dist (a : Space d) b < 1 / ((δ : ℝ) + 1)
    · simp only [h.1, h.2.1, h.2.2, true_implies]
      exact measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply a).sub (measurable_pi_apply b)))
        measurable_const
    · have he : {f : CoordPt d → ℝ | ‖(a : Space d)‖ ≤ M → ‖(b : Space d)‖ ≤ M →
          dist (a : Space d) b < 1 / ((δ : ℝ) + 1) → |f a - f b| ≤ 1 / ((e : ℝ) + 1)} = univ := by
        ext f
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro h1 h2 h3
        exact absurd ⟨h1, h2, h3⟩ h
      rw [he]
      exact MeasurableSet.univ
  have hset : {f : CoordPt d → ℝ | LocUnifCont f} = ⋂ M : ℕ, ⋂ e : ℕ, ⋃ δ : ℕ, ⋂ a : CoordPt d,
      ⋂ b : CoordPt d, {f : CoordPt d → ℝ | ‖(a : Space d)‖ ≤ M → ‖(b : Space d)‖ ≤ M →
        dist (a : Space d) b < 1 / ((δ : ℝ) + 1) → |f a - f b| ≤ 1 / ((e : ℝ) + 1)} := by
    ext f
    simp only [LocUnifCont, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [hset]
  exact MeasurableSet.iInter fun M => MeasurableSet.iInter fun e => MeasurableSet.iUnion fun δ =>
    MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => hbase a b M δ e

/-- Restrictions of continuous functions are locally uniformly continuous (Heine–Cantor). -/
theorem locUnifCont_restrict (F : C(Space d, ℝ)) : LocUnifCont (fun t : CoordPt d => F t) := by
  intro M e
  have huc : UniformContinuousOn F (closedBall (0 : Space d) M) :=
    (isCompact_closedBall (0 : Space d) M).uniformContinuousOn_of_continuous
      F.continuous.continuousOn
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / ((e : ℝ) + 1)) (by positivity)
  obtain ⟨δ', hδ'⟩ := exists_nat_one_div_lt hδ
  refine ⟨δ', fun a b ha hb hab => ?_⟩
  have h := hF a (mem_closedBall_zero_iff.2 ha) b (mem_closedBall_zero_iff.2 hb)
    (hab.trans hδ')
  rw [Real.dist_eq] at h
  exact h.le

/-- A locally uniformly continuous function on the dense set has a continuous extension. -/
theorem exists_extension_of_locUnifCont {f : CoordPt d → ℝ} (hf : LocUnifCont f) :
    ∃ F : C(Space d, ℝ), ∀ t : CoordPt d, F t = f t := by
  have hdi : IsDenseInducing (Subtype.val : CoordPt d → Space d) :=
    coordDense_dense.isDenseInducing_val
  have hlim : ∀ z : Space d, ∃ c, Tendsto f (comap (Subtype.val : CoordPt d → Space d) (𝓝 z))
      (𝓝 c) := by
    intro z
    have : (comap (Subtype.val : CoordPt d → Space d) (𝓝 z)).NeBot := hdi.comap_nhds_neBot z
    apply cauchy_map_iff_exists_tendsto.1
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := exists_nat_gt (‖z‖ + 1)
    obtain ⟨δ, hδ⟩ := hf M e
    set ρ : ℝ := min (1 / ((δ : ℝ) + 1) / 2) 1 with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) one_pos
    refine ⟨f '' (Subtype.val ⁻¹' ball z ρ),
      image_mem_map (preimage_mem_comap (ball_mem_nhds z hρ0)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha' : dist (a : Space d) z < ρ := ha
    have hb' : dist (b : Space d) z < ρ := hb
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    have hρ2 : ρ ≤ 1 / ((δ : ℝ) + 1) / 2 := min_le_left _ _
    have hna : ‖(a : Space d)‖ ≤ M := by
      have := norm_le_norm_add_norm_sub' (a : Space d) z
      rw [← dist_eq_norm] at this
      linarith
    have hnb : ‖(b : Space d)‖ ≤ M := by
      have := norm_le_norm_add_norm_sub' (b : Space d) z
      rw [← dist_eq_norm] at this
      linarith
    have hab : dist (a : Space d) b < 1 / ((δ : ℝ) + 1) := by
      have := dist_triangle_right (a : Space d) b z
      linarith
    rw [Real.dist_eq]
    exact (hδ a b hna hnb hab).trans_lt he
  refine ⟨⟨hdi.extend f, hdi.continuous_extend hlim⟩, fun t => ?_⟩
  change hdi.extend f t = f t
  apply hdi.extend_eq_at
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := exists_nat_gt (‖(t : Space d)‖ + 1)
  obtain ⟨δ, hδ⟩ := hf M e
  refine ⟨min (1 / ((δ : ℝ) + 1)) 1, lt_min (by positivity) one_pos, fun {b} hb => ?_⟩
  have hb' : dist (b : Space d) t < min (1 / ((δ : ℝ) + 1)) 1 := hb
  have hb1 := hb'.trans_le (min_le_right _ _)
  have hb2 := hb'.trans_le (min_le_left _ _)
  have hnb : ‖(b : Space d)‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' (b : Space d) t
    rw [← dist_eq_norm] at this
    linarith
  have hnt : ‖(t : Space d)‖ ≤ M := by linarith
  rw [Real.dist_eq]
  exact (hδ b t hnb hnt hb2).trans_lt he

/-! ### The extension operator -/

/-- The continuous extension of `f` from the dense set when `f` is locally uniformly continuous;
`0` otherwise. -/
def coordExtend (f : CoordPt d → ℝ) : C(Space d, ℝ) :=
  if hf : LocUnifCont f then Classical.choose (exists_extension_of_locUnifCont hf) else 0

theorem coordExtend_apply_coe {f : CoordPt d → ℝ} (hf : LocUnifCont f) (t : CoordPt d) :
    coordExtend f t = f t := by
  simp only [coordExtend, hf, ↓reduceDIte]
  exact Classical.choose_spec (exists_extension_of_locUnifCont hf) t

/-- Restriction followed by extension is the identity. -/
theorem coordExtend_restrict (F : C(Space d, ℝ)) :
    coordExtend (fun t : CoordPt d => F t) = F := by
  have hf := locUnifCont_restrict F
  ext z
  have h := Continuous.ext_on coordDense_dense (coordExtend (fun t : CoordPt d => F t)).continuous
    F.continuous (fun t ht => coordExtend_apply_coe hf ⟨t, ht⟩)
  exact congrFun h z

/-- The extension, evaluated through the approximating points. -/
theorem coordExtend_apply (f : CoordPt d → ℝ) (z : Space d) :
    coordExtend f z =
      if LocUnifCont f then limsup (fun l => f (coordApprox z l)) atTop else 0 := by
  by_cases hf : LocUnifCont f
  · simp only [hf, ↓reduceIte]
    have ht : Tendsto (fun l => coordExtend f (coordApprox z l)) atTop (𝓝 (coordExtend f z)) :=
      ((coordExtend f).continuous.tendsto z).comp (tendsto_coordApprox z)
    simp only [coordExtend_apply_coe hf] at ht
    exact ht.limsup_eq.symm
  · simp only [coordExtend, hf, ↓reduceDIte, ↓reduceIte]
    rfl

theorem measurable_coordExtend : Measurable (coordExtend : (CoordPt d → ℝ) → C(Space d, ℝ)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  have he : (fun f : CoordPt d → ℝ => coordExtend f z) = fun f =>
      if LocUnifCont f then limsup (fun l => f (coordApprox z l)) atTop else 0 :=
    funext fun f => coordExtend_apply f z
  rw [he]
  exact Measurable.ite measurableSet_locUnifCont
    (Measurable.limsup fun l => measurable_pi_apply _) measurable_const

/-- Adding the restriction of a continuous function preserves local uniform continuity. -/
theorem locUnifCont_add_restrict {f : CoordPt d → ℝ} (hf : LocUnifCont f) (F : C(Space d, ℝ)) :
    LocUnifCont (fun t => f t + F t) := by
  have h := locUnifCont_restrict (coordExtend f + F)
  have he : (fun t : CoordPt d => (coordExtend f + F) t) = fun t : CoordPt d => f t + F t := by
    funext t
    rw [ContinuousMap.add_apply, coordExtend_apply_coe hf]
  rwa [he] at h

/-- The extension commutes with adding a continuous function. -/
theorem coordExtend_add_restrict {f : CoordPt d → ℝ} (hf : LocUnifCont f) (F : C(Space d, ℝ)) :
    coordExtend (fun t => f t + F t) = coordExtend f + F := by
  have he : (fun t : CoordPt d => f t + F t) = fun t : CoordPt d => (coordExtend f + F) t := by
    funext t
    rw [ContinuousMap.add_apply, coordExtend_apply_coe hf]
  rw [he, coordExtend_restrict]

end PositiveQMetric.Bridges
