import NonposCharge.Defs.S15
import PositiveQMetric.Appendix.A78

/-!
# Lemma 15.15 (`lem:lev2`), Step 1: measurability of the set of bad levels

`IBad`, `OBad`: inner bad and outer bad for every element of `LSC`, metric or not. The set of bad `(φ, r)` is a union of projections of Borel sets, so it is null measurable for every finite measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal
namespace NonposCharge.Proofs
variable {d : ℕ}

/-- inner bad for an arbitrary element of LSC -/
def IBad (φ : LSC d) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) : Prop :=
  ∃ x, (∃ y, y ≠ x ∧ φ (x, y) < ∞) ∧ N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, N (y - z) < r → e ≤ φ (y, x)
def OBad (φ : LSC d) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) : Prop :=
  ∃ x, (∃ y, y ≠ x ∧ φ (x, y) < ∞) ∧ N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, r < N (y - z) → e ≤ φ (y, x)

theorem innerBad_iff (D : LSCMetric (Space d)) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) :
    InnerBad D.toExtMetric N z r ↔ IBad D.toEpigraph N z r := by
  simp only [InnerBad, IBad, mem_nonsing_iff]; rfl
theorem outerBad_iff (D : LSCMetric (Space d)) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) :
    OuterBad D.toExtMetric N z r ↔ OBad D.toEpigraph N z r := by
  simp only [OuterBad, OBad, mem_nonsing_iff]; rfl

local instance : MeasurableSpace (LSC d) := borel _
local instance : BorelSpace (LSC d) := ⟨rfl⟩
local instance : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1

abbrev LevY (d : ℕ) := (LSC d × ℝ) × Space d

/-- the projection of a closed set along `ℝ^d` is Borel -/
theorem meas_proj {C : Set (LevY d × Space d)} (hC : IsClosed C) : MeasurableSet {q : LevY d | ∃ y, (q, y) ∈ C} := by
  have h : {q : LevY d | ∃ y, (q, y) ∈ C} = Prod.fst '' C := by ext q; simp
  rw [h]
  obtain ⟨K, hK, hKC⟩ := (IsSigmaCompact.of_isClosed_subset isSigmaCompact_univ hC (subset_univ _)).image continuous_fst
  rw [← hKC]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

theorem isClosed_ev (θ : ℝ≥0∞) {a : LevY d × Space d → Space d × Space d} (ha : Continuous a) :
    IsClosed {p : LevY d × Space d | p.1.1.1 (a p) ≤ θ} := by
  have h := (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space d × Space d)).comp
    (show Continuous fun p : LevY d × Space d => (p.1.1.1, a p) by fun_prop)
  exact h.isClosed_preimage θ

theorem cont_semi (N : Seminorm ℝ (Space d)) : Continuous N := by
  have h := N.convexOn.continuousOn_interior (E := Space d)
  rw [interior_univ] at h
  exact continuousOn_univ.1 h

theorem meas_nonsing : MeasurableSet {q : LevY d | ∃ y, y ≠ q.2 ∧ q.1.1 (q.2, y) < ∞} := by
  have h : {q : LevY d | ∃ y, y ≠ q.2 ∧ q.1.1 (q.2, y) < ∞} = ⋃ n : ℕ, {q : LevY d | ∃ y, (q, y) ∈
      ({p : LevY d × Space d | 1 / ((n : ℝ) + 1) ≤ dist p.2 p.1.2} ∩ {p | p.1.1.1 (p.1.2, p.2) ≤ (n : ℝ≥0∞)})} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hy)
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h.ne
      refine ⟨max n m, y, le_trans ?_ hn.le, hm.le.trans (by exact_mod_cast le_max_right n m)⟩
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_left n m
      linarith
    · rintro ⟨n, y, h1, h2⟩
      exact ⟨y, dist_pos.1 (lt_of_lt_of_le (by positivity) h1), h2.trans_lt (ENNReal.natCast_lt_top n)⟩
  rw [h]
  refine MeasurableSet.iUnion fun n => meas_proj (IsClosed.inter ?_ (isClosed_ev _ (by fun_prop)))
  exact isClosed_le continuous_const (by fun_prop)

/-- `s = 1`: inner, `s = -1`: outer -/
theorem meas_gap (N : Seminorm ℝ (Space d)) (z : Space d) (s : ℝ) :
    MeasurableSet {q : LevY d | ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, s * N (y - z) < s * q.1.2 → e ≤ q.1.1 (y, q.2)} := by
  have h : {q : LevY d | ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, s * N (y - z) < s * q.1.2 → e ≤ q.1.1 (y, q.2)} =
      ⋃ n : ℕ, ⋂ k : ℕ, {q : LevY d | ∃ y, (q, y) ∈ ({p : LevY d × Space d | s * N (p.2 - z) + 1 / ((k : ℝ) + 1) ≤ s * p.1.1.2} ∩
        {p | p.1.1.1 (p.2, p.1.2) ≤ ((n : ℝ≥0∞) + 1)⁻¹})}ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_compl_iff, mem_inter_iff, not_exists, not_and, not_le]
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt he.ne'
      refine ⟨n, fun k y hy => ?_⟩
      have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
      refine lt_of_lt_of_le ?_ (h y (by linarith))
      exact lt_of_le_of_lt (ENNReal.inv_le_inv.2 (by simp)) hn
    · rintro ⟨n, h⟩
      refine ⟨((n : ℝ≥0∞) + 1)⁻¹, ENNReal.inv_pos.2 (by finiteness), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact (h k y (by linarith)).le
  rw [h]
  have hN := cont_semi N
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => (meas_proj (IsClosed.inter ?_ (isClosed_ev _ (by fun_prop)))).compl
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- Step 1 of Lemma 15.15: the bad set is null measurable for every finite measure on `LSC × ℝ`. -/
theorem nullMeasurable_bad (N : Seminorm ℝ (Space d)) (z : Space d) (μ : Measure (LSC d × ℝ)) [IsFiniteMeasure μ] :
    NullMeasurableSet {p : LSC d × ℝ | IBad p.1 N z p.2 ∨ OBad p.1 N z p.2} μ := by
  have hN := cont_semi N
  have hl : MeasurableSet {q : LevY d | N (q.2 - z) = q.1.2} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have h1 := (Appendix.lemmaA8_borel_projection ((meas_nonsing.inter hl).inter (meas_gap N z 1))).2 μ inferInstance
  have h2 := (Appendix.lemmaA8_borel_projection ((meas_nonsing.inter hl).inter (meas_gap N z (-1)))).2 μ inferInstance
  convert h1.1.union h2.1 using 1
  ext p
  constructor
  · rintro (⟨x, h1, h2, e, he, h3⟩ | ⟨x, h1, h2, e, he, h3⟩)
    · exact Or.inl ⟨(p, x), ⟨⟨h1, h2⟩, e, he, fun y hy => h3 y (by simpa using hy)⟩, rfl⟩
    · exact Or.inr ⟨(p, x), ⟨⟨h1, h2⟩, e, he, fun y hy => h3 y (by simpa using hy)⟩, rfl⟩
  · rintro (⟨⟨p, x⟩, ⟨⟨h1, h2⟩, e, he, h3⟩, rfl⟩ | ⟨⟨p, x⟩, ⟨⟨h1, h2⟩, e, he, h3⟩, rfl⟩)
    · exact Or.inl ⟨x, h1, h2, e, he, fun y hy => h3 y (by simpa using hy)⟩
    · exact Or.inr ⟨x, h1, h2, e, he, fun y hy => h3 y (by simpa using hy)⟩
end NonposCharge.Proofs
