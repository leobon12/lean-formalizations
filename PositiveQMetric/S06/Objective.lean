import PositiveQMetric.S06.Network
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The literal marked-network objective and infimum

SV-06.6–7, definition (6.2), paper pp. 25–26, text lines 1363–1377.
The mass term is the Hausdorff union mass from `NetworkMass`, converted
to a real only after its finiteness theorem. All densities are continuous
and positive on their public carrier; all barriers are nonnegative.
The infimum is over every admissible source network, before any countable
reduction. Its nonempty competitor family was proved in `Network`.
-/

noncomputable section

open Set MeasureTheory Topology

namespace PositiveQMetric

/-- The source's continuous positive density, before specializing to `exp (ξ Xₙ)`. -/
abbrev NetworkDensity (d : ℕ) := {w : C(Space d, ℝ) // ∀ x, 0 < w x}

/-- The nonnegative continuous barriers used in (6.1). -/
abbrev NetworkBarrier (d : ℕ) := {Z : C(Space d, ℝ) // ∀ x, 0 ≤ Z x}

/-- The source parameter range in (6.2). -/
abbrev NetworkPenaltyParameter := {lam : ℝ // 1 ≤ lam}

namespace MarkedPolygonalNetwork

variable {d : ℕ} {T : NetworkGeometry d}

/-- The two literal penalties of a marked network. -/
def penalty (G : MarkedPolygonalNetwork T) (Z : NetworkBarrier d) (i : Fin 2) : ℝ :=
  sectionPenalty (G.mark i).trace (T.coord i) Z.val (T.left i) (T.right i) (G.covers i)

theorem penalty_nonneg (G : MarkedPolygonalNetwork T) (Z : NetworkBarrier d) (i : Fin 2) :
    0 ≤ G.penalty Z i :=
  sectionPenalty_nonneg (T.interval_pos i) (G.mark i).isCompact_trace
    (T.continuous_coord i) Z.val.continuous (fun x _ => Z.property x) (G.covers i)

/-- Every density on the source carrier has finite literal mass. -/
theorem density_mass_lt_top (G : MarkedPolygonalNetwork T) (w : NetworkDensity d) :
    G.graph.mass (fun x => ENNReal.ofReal (w.val x)) < ⊤ :=
  G.graph.mass_ofReal_lt_top w.val.continuous.continuousOn

/-- The objective inside the infimum in (6.2). -/
def objective (G : MarkedPolygonalNetwork T) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter) : ℝ :=
  (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal +
    C.val * Real.exp (lam.val * G.penalty (Z 0) 0) +
    C.val * Real.exp (lam.val * G.penalty (Z 1) 1)

theorem objective_ge_two (G : MarkedPolygonalNetwork T) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter) :
    2 * C.val ≤ G.objective w Z C lam := by
  have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
  have h0 : 1 ≤ Real.exp (lam.val * G.penalty (Z 0) 0) :=
    Real.one_le_exp (mul_nonneg hlam (G.penalty_nonneg (Z 0) 0))
  have h1 : 1 ≤ Real.exp (lam.val * G.penalty (Z 1) 1) :=
    Real.one_le_exp (mul_nonneg hlam (G.penalty_nonneg (Z 1) 1))
  have hm := ENNReal.toReal_nonneg
    (a := G.graph.mass (fun x => ENNReal.ofReal (w.val x)))
  have hp0 := mul_le_mul_of_nonneg_left h0 C.property.le
  have hp1 := mul_le_mul_of_nonneg_left h1 C.property.le
  dsimp [objective]
  linarith

/-- Each fixed admissible graph gives a measurable objective, including both
literal interval penalties and its Hausdorff union mass. -/
theorem measurable_objective {Ω : Type*} [MeasurableSpace Ω]
    (G : MarkedPolygonalNetwork T) {w : Ω → NetworkDensity d}
    {Z : Fin 2 → Ω → NetworkBarrier d} (hw : Measurable w)
    (hZ : ∀ i, Measurable (Z i)) (C : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun ω => G.objective (w ω) (fun i => Z i ω) C lam) := by
  have heval : Measurable (fun p : C(Space d, ℝ) × Space d => p.1 p.2) :=
    continuous_eval.measurable
  have hpair : Measurable (fun p : Ω × Space d => ((w p.1).val, p.2)) :=
    ((measurable_subtype_coe.comp hw).comp measurable_fst).prodMk measurable_snd
  have hdensity := (heval.comp hpair).ennreal_ofReal
  have hmass := G.graph.measurable_mass
    (w := fun ω x => ENNReal.ofReal ((w ω).val x)) hdensity
  have hpen (i : Fin 2) : Measurable (fun ω => G.penalty (Z i ω) i) := by
    have h := measurable_random_sectionPenalty (G.mark i).isCompact_trace
      (T.continuous_coord i) (fun ω => (Z i ω).val)
        (measurable_subtype_coe.comp (hZ i)) (G.covers i)
    exact h
  have hraw := (hmass.ennreal_toReal.add
    (((hpen 0).const_mul lam.val).exp.const_mul C.val)).add
      (((hpen 1).const_mul lam.val).exp.const_mul C.val)
  exact hraw

end MarkedPolygonalNetwork

/-- The literal unrestricted infimum (6.2), with every admissible network as competitor. -/
def networkF {d : ℕ} (T : NetworkGeometry d) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter) : ℝ :=
  sInf (Set.range fun G : MarkedPolygonalNetwork T => G.objective w Z C lam)

theorem networkF_ge_two {d : ℕ} (T : NetworkGeometry d) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter) :
    2 * C.val ≤ networkF T w Z C lam := by
  haveI := exists_markedPolygonalNetwork T
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨G, rfl⟩
  exact G.objective_ge_two w Z C lam

theorem networkF_pos {d : ℕ} (T : NetworkGeometry d) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter) :
    0 < networkF T w Z C lam :=
  (mul_pos (by norm_num) C.property).trans_le (networkF_ge_two T w Z C lam)

theorem networkF_le_objective {d : ℕ} (T : NetworkGeometry d) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter)
    (G : MarkedPolygonalNetwork T) : networkF T w Z C lam ≤ G.objective w Z C lam := by
  apply csInf_le
  · refine ⟨2 * C.val, ?_⟩
    rintro _ ⟨G, rfl⟩
    exact G.objective_ge_two w Z C lam
  · exact mem_range_self G

/-- Before countable selection, the true infimum already has arbitrarily close competitors. -/
theorem exists_objective_lt_networkF_add {d : ℕ} (T : NetworkGeometry d)
    (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : MarkedPolygonalNetwork T, G.objective w Z C lam < networkF T w Z C lam + ε := by
  haveI := exists_markedPolygonalNetwork T
  obtain ⟨x, ⟨G, rfl⟩, hx⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun G : MarkedPolygonalNetwork T => G.objective w Z C lam))
    (lt_add_of_pos_right (networkF T w Z C lam) hε)
  exact ⟨G, hx⟩

end PositiveQMetric

#print axioms PositiveQMetric.MarkedPolygonalNetwork.objective_ge_two
#print axioms PositiveQMetric.MarkedPolygonalNetwork.measurable_objective
#print axioms PositiveQMetric.networkF_ge_two
#print axioms PositiveQMetric.networkF_pos
#print axioms PositiveQMetric.exists_objective_lt_networkF_add
