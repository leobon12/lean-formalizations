import SubcriticalLimit.StatementCheckForms
import SubcriticalLimit.StatementCheckMetric
import SubcriticalLimit.StatementCheckUse

/-!
# A realization with the conclusions of Theorem A is an element of `ContMetric d`

* `exists_contMetric`: a finite metric which induces the Euclidean topology is an element of `ContMetric d`; `N3` for `HasCriticalTopology`.
* `exists_measurable_contMetric`: from a measurable assignment `D` with almost surely finite values which induce the Euclidean topology, a measurable map
  `Distribution d → ContMetric d` which agrees with `D` almost surely. On a null set the value is the Euclidean metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.Cn2

variable {d : ℕ}

/-- The distance function in `[0,∞]` is continuous for the Euclidean topology. -/
theorem continuous_of_induces {D : LSCMetric (Space d)} (h : InducesEuclideanTopology D) : Continuous fun p : Space d × Space d => D p := by
  have h1 : Continuous (X := Space d) D.toExtMetric.pt := continuous_iff_le_induced.2 ((ST.inducesEuclideanTopology_iff D).1 h).ge
  exact continuous_edist.comp ((h1.comp continuous_fst).prodMk (h1.comp continuous_snd))

/-- **A finite metric which induces the Euclidean topology is an element of `ContMetric d`.** -/
theorem exists_contMetric {D : LSCMetric (Space d)} (hf : ∀ x y : Space d, D (x, y) < ∞) (h : InducesEuclideanTopology D) :
    ∃ M : ContMetric d, ∀ p, M.1 p = (D p).toReal := by
  have hc : Continuous fun p : Space d × Space d => (D p).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (continuous_of_induces h) fun p => (hf p.1 p.2).ne
  refine ⟨⟨⟨fun p => (D p).toReal, hc⟩, ⟨⟨fun x => ?_, fun x y h0 => ?_, fun x y => ?_, fun x y z => ?_⟩, fun x ε hε => ?_⟩⟩, fun p => rfl⟩
  · exact (congrArg ENNReal.toReal (D.toExtMetric.self x)).trans ENNReal.toReal_zero
  · have h0' : (D (x, y)).toReal = 0 := h0
    exact (D.toExtMetric.eq_zero_iff x y).1 (((ENNReal.toReal_eq_zero_iff _).1 h0').resolve_right (hf x y).ne)
  · exact congrArg ENNReal.toReal (D.toExtMetric.comm x y)
  · refine (ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hf x y, hf y z⟩).ne (D.toExtMetric.triangle x y z)).trans ?_
    exact (ENNReal.toReal_add (hf x y).ne (hf y z).ne).le
  · obtain ⟨r, hr, hb⟩ := (h (Metric.ball x ε)).1 Metric.isOpen_ball x (Metric.mem_ball_self hε)
    have hr' : min r 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min r 1).toReal, ENNReal.toReal_pos (lt_min hr one_pos).ne' hr', fun y hy => ?_⟩
    have hy' : (D (x, y)).toReal < (min r 1).toReal := hy
    have h1 : y ∈ Metric.ball x ε := hb (((ENNReal.toReal_lt_toReal (hf x y).ne hr').1 hy').trans_le (min_le_left _ _))
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at h1

/-- **A realization with the conclusions of Theorem A is an element of `ContMetric d`.** -/
theorem N3 {D : LSCMetric (Space d)} (hD : HasCriticalTopology D) : ∃ M : ContMetric d, ∀ x y, D (x, y) = ENNReal.ofReal (M.1 (x, y)) := by
  obtain ⟨M, hM⟩ := exists_contMetric hD.finite hD.topology
  exact ⟨M, fun x y => by rw [hM, ENNReal.ofReal_toReal (hD.finite x y).ne]⟩

/-- A map to `ContMetric d` is measurable if the distances of all pairs of points are. -/
theorem measurable_contMetric {Ω : Type*} [MeasurableSpace Ω] {M : Ω → ContMetric d} (h : ∀ p, Measurable fun ω => (M ω).1 p) : Measurable M := by
  have h1 : Measurable fun ω => (M ω).1 := ContinuousMap.measurable_iff_eval.2 h
  exact h1.subtype_mk

/-- **The measurable version, for any law `μ`**; only finiteness and the topology are used. -/
theorem exists_measurable_contMetric' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → LSCMetric (Space d)} (hDm : Measurable D)
    (h : ∀ᵐ ω ∂μ, (∀ x y : Space d, D ω (x, y) < ∞) ∧ InducesEuclideanTopology (D ω)) :
    ∃ M : Ω → ContMetric d, Measurable M ∧ ∀ᵐ ω ∂μ, ∀ x y, D ω (x, y) = ENNReal.ofReal ((M ω).1 (x, y)) := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hgood : ∀ ω, ω ∉ N → ∃ M : ContMetric d, ∀ p, M.1 p = (D ω p).toReal := fun ω hω => by
    have h1 : (∀ x y : Space d, D ω (x, y) < ∞) ∧ InducesEuclideanTopology (D ω) := by_contra fun hn => hω (hN hn)
    exact exists_contMetric h1.1 h1.2
  let M : Ω → ContMetric d := fun ω => if hω : ω ∈ N then ST.euclidCont d else (hgood ω hω).choose
  have hM : ∀ p ω, (M ω).1 p = if ω ∈ N then (ST.euclidCont d).1 p else (D ω p).toReal := fun p ω => by
    by_cases hω : ω ∈ N
    · simp only [M, hω, dite_true, ite_true]
    · simp only [M, hω, dite_false, ite_false]
      exact (hgood ω hω).choose_spec p
  refine ⟨M, measurable_contMetric fun p => ?_, ?_⟩
  · simp only [hM]
    exact Measurable.ite hNm measurable_const ((ST.measurable_eval p).comp hDm).ennreal_toReal
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, h] with ω h1 h2 x y
    rw [hM, ite_eq_right h1, ENNReal.ofReal_toReal (h2.1 x y).ne]

/-- **Measurable version**: a measurable map `Distribution d → ContMetric d` which agrees with `D` almost surely, for all pairs of points at once. -/
theorem exists_measurable_contMetric {D : Distribution d → LSCMetric (Space d)} (hDm : Measurable D) (h : ∀ᵐ g ∂normLGFLaw d, HasCriticalTopology (D g)) :
    ∃ M : Distribution d → ContMetric d, Measurable M ∧ ∀ᵐ g ∂normLGFLaw d, ∀ x y, D g (x, y) = ENNReal.ofReal ((M g).1 (x, y)) :=
  exists_measurable_contMetric' hDm (h.mono fun _ hg => ⟨hg.finite, hg.topology⟩)

/-- The same for a strong metric, with the equality for every normalized field on every probability space, as in `IsModification`. -/
theorem exists_measurable_contMetric_field (hd : 2 ≤ d) {ζ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ q D) (h : ∀ᵐ g ∂normLGFLaw d, HasCriticalTopology (D g)) :
    ∃ M : Distribution d → ContMetric d, Measurable M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = ENNReal.ofReal ((M (h ω)).1 (x, y)) := by
  obtain ⟨M, hM, hM'⟩ := exists_measurable_contMetric hD.strong.measurable h
  refine ⟨M, hM, fun P _ h hh => ae_of_ae_map (p := fun g => ∀ x y : Space d, D g (x, y) = ENNReal.ofReal ((M g).1 (x, y))) hh.1.measurable.aemeasurable ?_⟩
  rw [ST.map_eq_normLGFLaw hd hh]
  exact hM'

end SubcriticalLimit.Cn2
