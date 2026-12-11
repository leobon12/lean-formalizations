import PositiveQMetric.S06.Objective
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Semicontinuity.Lindelof
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A fixed countable family for the literal marked-network infimum

SV-06.6, equation (6.2). The countable family is selected before all density,
barrier, scale and penalty parameters. We reuse the countable-envelope theorem
on the second-countable space of continuous parameters. Fixed-network costs
are continuous there, since their traces are compact and have finite length.
-/

noncomputable section

open Set MeasureTheory Topology Filter

namespace PositiveQMetric

/-- Attained minima on the same compact fiber change by at most the uniform
change of the continuous function on the whole compact trace. -/
theorem sectionMinimum_abs_sub_le {E : Type*} [TopologicalSpace E] [T2Space E]
    {A : Set E} {coord Z Z' : E → ℝ} (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : ContinuousOn Z A) (hZ' : ContinuousOn Z' A)
    {M : ℝ} (hM : ∀ x ∈ A, |Z x - Z' x| ≤ M) (t : coord '' A) :
    |sectionMinimum A coord Z t - sectionMinimum A coord Z' t| ≤ M := by
  obtain ⟨x, hx, hxt, hxZ⟩ := exists_sectionMinimum hA hcoord hZ t
  obtain ⟨y, hy, hyt, hyZ⟩ := exists_sectionMinimum hA hcoord hZ' t
  have hx' := sectionMinimum_le hA hcoord hZ' t hx hxt
  have hy' := sectionMinimum_le hA hcoord hZ t hy hyt
  have hbx := abs_le.mp (hM x hx)
  have hby := abs_le.mp (hM y hy)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The normalized section integral is 1-Lipschitz for uniform changes on its
fixed compact trace. -/
theorem sectionPenalty_abs_sub_le {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} {coord Z Z' : E → ℝ} {a b : ℝ} (hab : a < b)
    (hA : IsCompact A) (hcoord : Continuous coord) (hZ : Continuous Z)
    (hZ' : Continuous Z') {M : ℝ} (hM : ∀ x ∈ A, |Z x - Z' x| ≤ M)
    (hcover : Icc a b ⊆ coord '' A) :
    |sectionPenalty A coord Z a b hcover -
      sectionPenalty A coord Z' a b hcover| ≤ M := by
  have hi := integrable_sectionMinimum_interval hA hcoord hZ hcover
  have hi' := integrable_sectionMinimum_interval hA hcoord hZ' hcover
  have hdiff := norm_integral_le_of_norm_le_const
    (μ := sectionLevelMeasure a b) (C := M)
    (f := fun t : Icc a b => sectionMinimum A coord Z ⟨t.val, hcover t.property⟩ -
      sectionMinimum A coord Z' ⟨t.val, hcover t.property⟩)
    (Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using sectionMinimum_abs_sub_le hA hcoord
        hZ.continuousOn hZ'.continuousOn hM ⟨t.val, hcover t.property⟩)
  rw [integral_sub hi hi', Real.norm_eq_abs, Measure.real,
    sectionLevelMeasure_univ, ENNReal.toReal_ofReal (sub_pos.mpr hab).le] at hdiff
  unfold sectionPenalty
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
  calc
    _ ≤ (b - a)⁻¹ * (M * (b - a)) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (sub_pos.mpr hab).le)
    _ = M := by field_simp [(sub_pos.mpr hab).ne']

/-- Uniform control on a fixed compact restriction implies continuity. -/
private theorem continuous_of_compact_control {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {A : Set E} [CompactSpace A] {r : X → C(E, ℝ)}
    (hr : Continuous r) (F : X → ℝ) (K : ℝ)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖(r x).restrict A - (r y).restrict A‖) :
    Continuous F := by
  refine continuous_iff_continuousAt.mpr fun y =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (g := fun x => K * ‖(r x).restrict A - (r y).restrict A‖)
    (fun x => norm_nonneg _) (fun x => ?_) ?_
  · simpa only [Real.norm_eq_abs] using hF x y
  · have ht := (((ContinuousMap.continuous_restrict A).comp hr).tendsto y).sub
      (tendsto_const_nhds (x := (r y).restrict A))
    simpa only [Function.comp_apply, sub_self, norm_zero, mul_zero] using ht.norm.const_mul K

/-- A fixed literal section penalty depends continuously on the barrier in the
compact-open topology. -/
theorem continuous_sectionPenalty {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} {coord : E → ℝ} {a b : ℝ} (hab : a < b)
    (hA : IsCompact A) (hcoord : Continuous coord)
    (hcover : Icc a b ⊆ coord '' A) :
    Continuous (fun Z : C(E, ℝ) => sectionPenalty A coord Z a b hcover) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  apply continuous_of_compact_control (A := A) continuous_id _ 1
  intro Z Z'
  simp only [one_mul]
  apply sectionPenalty_abs_sub_le hab hA hcoord Z.continuous Z'.continuous
  intro x hx
  exact (Z.restrict A - Z'.restrict A).norm_coe_le_norm ⟨x, hx⟩

namespace PolygonalTrace

variable {d : ℕ}

/-- On positive continuous densities the finite Hausdorff mass is its ordinary
real integral, before any continuity argument. -/
theorem mass_toReal_eq_integral (A : PolygonalTrace (Space d)) (w : NetworkDensity d) :
    (A.mass (fun x => ENNReal.ofReal (w.val x))).toReal =
      ∫ x in A.trace, w.val x ∂(Measure.hausdorffMeasure 1) := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (w.property x).le)
    w.val.continuous.measurable.aestronglyMeasurable

/-- A fixed polygonal trace's mass depends continuously on the density. -/
theorem continuous_mass_toReal (A : PolygonalTrace (Space d)) :
    Continuous (fun w : NetworkDensity d =>
      (A.mass (fun x => ENNReal.ofReal (w.val x))).toReal) := by
  have : CompactSpace A.trace := isCompact_iff_compactSpace.mp A.isCompact_trace
  have : IsFiniteMeasure ((Measure.hausdorffMeasure 1).restrict A.trace) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using A.hausdorff_trace_lt_top⟩
  apply continuous_of_compact_control (A := A.trace) continuous_subtype_val _
    (((Measure.hausdorffMeasure 1).restrict A.trace).real univ)
  intro w w'
  rw [mass_toReal_eq_integral, mass_toReal_eq_integral]
  have hi (v : NetworkDensity d) : Integrable v.val
      ((Measure.hausdorffMeasure 1).restrict A.trace) := by
    obtain ⟨M, hM⟩ := A.isCompact_trace.bddAbove_image v.val.continuous.norm.continuousOn
    apply Integrable.of_bound v.val.continuous.measurable.aestronglyMeasurable M
    exact (ae_restrict_iff' A.measurableSet_trace).mpr
      (Eventually.of_forall fun x hx => hM (mem_image_of_mem _ hx))
  rw [← integral_sub (hi w) (hi w')]
  have h := norm_integral_le_of_norm_le_const
    (μ := (Measure.hausdorffMeasure 1).restrict A.trace)
    (f := fun x => w.val x - w'.val x)
    (C := ‖w.val.restrict A.trace - w'.val.restrict A.trace‖)
    ((ae_restrict_iff' A.measurableSet_trace).mpr
      (Eventually.of_forall fun x hx =>
        (w.val.restrict A.trace - w'.val.restrict A.trace).norm_coe_le_norm ⟨x, hx⟩))
  simpa only [Real.norm_eq_abs, mul_comm] using h

end PolygonalTrace

/-- All parameters varied after the deterministic countable family is chosen. -/
abbrev NetworkObjectiveParameters (d : ℕ) :=
  NetworkDensity d × (Fin 2 → NetworkBarrier d) × Scale × NetworkPenaltyParameter

namespace MarkedPolygonalNetwork

variable {d : ℕ} {T : NetworkGeometry d}

/-- Each fixed network gives a continuous function on the whole source parameter
space, including both positive scale and penalty coefficient. -/
theorem continuous_objective (G : MarkedPolygonalNetwork T) :
    Continuous (fun p : NetworkObjectiveParameters d =>
      G.objective p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hm := G.graph.continuous_mass_toReal.comp
    (continuous_fst : Continuous (fun p : NetworkObjectiveParameters d => p.1))
  have hp (i : Fin 2) : Continuous (fun p : NetworkObjectiveParameters d =>
      G.penalty (p.2.1 i) i) := by
    exact (continuous_sectionPenalty (T.interval_pos i) (G.mark i).isCompact_trace
      (T.continuous_coord i) (G.covers i)).comp
        (continuous_subtype_val.comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have hC : Continuous (fun p : NetworkObjectiveParameters d => p.2.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hlam : Continuous (fun p : NetworkObjectiveParameters d => p.2.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact (hm.add (hC.mul (hlam.mul (hp 0)).rexp)).add
    (hC.mul (hlam.mul (hp 1)).rexp)

end MarkedPolygonalNetwork

/-- One deterministic nonempty countable family gives the literal unrestricted
infimum simultaneously for every positive continuous density, nonnegative
continuous barrier pair, positive scale and penalty coefficient at least one. -/
theorem exists_countable_network_family {d : ℕ} (T : NetworkGeometry d) :
    ∃ S : Set (MarkedPolygonalNetwork T), S.Countable ∧ S.Nonempty ∧
      ∀ (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (C : Scale)
        (lam : NetworkPenaltyParameter),
        sInf ((fun G => G.objective w Z C lam) '' S) = networkF T w Z C lam := by
  classical
  let f : MarkedPolygonalNetwork T → NetworkObjectiveParameters d → ℝ :=
    fun G p => G.objective p.1 p.2.1 p.2.2.1 p.2.2.2
  let F : NetworkObjectiveParameters d → ℝ :=
    fun p => networkF T p.1 p.2.1 p.2.2.1 p.2.2.2
  have hne := exists_markedPolygonalNetwork T
  have : Nonempty (MarkedPolygonalNetwork T) := hne
  have hglb : IsGLB (range f) F := by
    rw [isGLB_pi]
    intro p
    have hb : BddBelow (range (fun G : MarkedPolygonalNetwork T => f G p)) := by
      refine ⟨2 * p.2.2.1.val, ?_⟩
      rintro _ ⟨G, rfl⟩
      exact G.objective_ge_two _ _ _ _
    rw [← range_comp']
    change IsGLB (range (fun G : MarkedPolygonalNetwork T => f G p))
      (sInf (range (fun G : MarkedPolygonalNetwork T => f G p)))
    exact isGLB_csInf (range_nonempty (fun G : MarkedPolygonalNetwork T => f G p)) hb
  have : SecondCountableTopology (NetworkDensity d) := by
    change SecondCountableTopology {w : C(Space d, ℝ) // ∀ x, 0 < w x}
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (NetworkBarrier d) := by
    change SecondCountableTopology {Z : C(Space d, ℝ) // ∀ x, 0 ≤ Z x}
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨A, hAsub, hAc, hAglb⟩ := exists_countable_upperSemicontinuous_isGLB
    (fun g hg => by
      obtain ⟨G, rfl⟩ := hg
      exact G.continuous_objective.upperSemicontinuous) hglb
  let rep : A → MarkedPolygonalNetwork T := fun g => Classical.choose (hAsub g.property)
  have hrep (g : A) : f (rep g) = g.val := Classical.choose_spec (hAsub g.property)
  have : Countable A := hAc.to_subtype
  let G₀ : MarkedPolygonalNetwork T := Classical.choice hne
  let S : Set (MarkedPolygonalNetwork T) := range rep ∪ {G₀}
  have hS : S.Nonempty := ⟨G₀, Or.inr (mem_singleton G₀)⟩
  refine ⟨S, (countable_range rep).union (countable_singleton G₀), hS, ?_⟩
  intro w Z C lam
  let p : NetworkObjectiveParameters d := (w, Z, C, lam)
  apply IsGLB.csInf_eq ?_ (hS.image _)
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    exact networkF_le_objective T w Z C lam G
  · intro b hb
    apply (isGLB_pi.mp hAglb p).2
    rintro _ ⟨g, hg, rfl⟩
    change b ≤ g p
    have heq := congrFun (hrep ⟨g, hg⟩) p
    change f (rep ⟨g, hg⟩) p = g p at heq
    rw [← heq]
    have hgS : rep (⟨g, hg⟩ : A) ∈ S := Or.inl ⟨⟨g, hg⟩, rfl⟩
    exact hb (mem_image_of_mem (fun G => G.objective w Z C lam) hgS)

end PositiveQMetric
