import PositiveQMetric.S21.OptimalConstant
import PositiveQMetric.Assembly.Vocab
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Sec4.Lemma41Uniform

/-!
# SV-21.4 for actual strong assignments

Theorem 13.46, opening paragraph, paper p. 96, text lines 5044–5047
(SV-21.4 of `blueprint/SV-21.md`). The earlier file `OptimalConstant.lean`
proves positivity/attainment of the optimal one-sided constant from a
finite distinct connection. Here that connection is *derived* from axiom
(v) of Definition 1.1 (`Assembly.PreStrong.set_finite`) for the competitor,
applied to two fixed disjoint nondegenerate segments in `ℝ^d`. No
deterministic-point finiteness of the competitor is used.

The comparison constant set is taken under the canonical normalized field law
`normLGFLaw`; `s21_upper_comparison_transfer` transports every almost-sure
comparison to an arbitrary probability space carrying a normalized field,
so the optimal constant depends only on the assignment pair, not on the
realization (last sentence of SV-21.4's proof).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Two fixed disjoint nondegenerate compact connected sets of `ℝ^d`
(segments `[0,v]` and `[3v,4v]` for a unit vector `v`). -/
theorem s21_two_disjoint_continua {d : ℕ} (hd : 1 ≤ d) :
    ∃ K₁ K₂ : Set (Space d), IsCompact K₁ ∧ IsCompact K₂ ∧ IsConnected K₁ ∧
      IsConnected K₂ ∧ K₁.Nontrivial ∧ K₂.Nontrivial ∧ Disjoint K₁ K₂ := by
  let v : Space d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  refine ⟨segment ℝ 0 v, segment ℝ ((3 : ℝ) • v) ((4 : ℝ) • v), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [segment_eq_image ℝ]
    exact isCompact_Icc.image (by fun_prop)
  · rw [segment_eq_image ℝ]
    exact isCompact_Icc.image (by fun_prop)
  · exact (convex_segment 0 v).isConnected ⟨0, left_mem_segment ℝ 0 v⟩
  · exact (convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩
  · exact ⟨0, left_mem_segment ℝ 0 v, v, right_mem_segment ℝ 0 v, hv0.symm⟩
  · refine ⟨(3 : ℝ) • v, left_mem_segment ℝ _ _, (4 : ℝ) • v, right_mem_segment ℝ _ _, ?_⟩
    intro h
    have h' : ((3 : ℝ) - 4) • v = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h' with h3 | h3
    · norm_num at h3
    · exact hv0 h3
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have hb1 : x ∈ Metric.closedBall (0 : Space d) 1 := by
      have hsub := (convex_closedBall (0 : Space d) 1).segment_subset
        (Metric.mem_closedBall_self zero_le_one) (by simp [hv] : v ∈ Metric.closedBall (0 : Space d) 1)
      exact hsub hx1
    have hb2 : x ∈ Metric.closedBall ((3 : ℝ) • v) 1 := by
      have h4 : (4 : ℝ) • v ∈ Metric.closedBall ((3 : ℝ) • v) 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sub_smul]
        norm_num [norm_smul, hv]
      exact (convex_closedBall ((3 : ℝ) • v) 1).segment_subset
        (Metric.mem_closedBall_self zero_le_one) h4 hx2
    rw [Metric.mem_closedBall, dist_zero_right] at hb1
    rw [Metric.mem_closedBall, dist_eq_norm] at hb2
    have h3 : ‖(3 : ℝ) • v‖ = 3 := by rw [norm_smul, hv]; norm_num
    have htri : ‖(3 : ℝ) • v‖ ≤ ‖x‖ + ‖x - (3 : ℝ) • v‖ := by
      have := norm_sub_le x (x - (3 : ℝ) • v)
      simpa using this
    linarith

/-- Axiom (v) of Definition 1.1, applied to two fixed disjoint continua in
the connected open set `ℝ^d`, gives almost surely two *distinct* points at
finite competitor distance. This is exactly the consequence of axiom (v)
used in SV-21.4's positivity argument. -/
theorem s21_finite_distinct_connection (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → Distribution p.d) (hg : HigherDimLQGMetric.IsLGFPlusCont g μ) :
    ∀ᵐ ω ∂μ, ∃ x y : Space p.d, x ≠ y ∧ (D (g ω)).toExtMetric (x, y) ≠ ⊤ := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁c, hK₂c, hK₁n, hK₂n, hdisj⟩ :=
    s21_two_disjoint_continua (d := p.d) (le_trans (by norm_num) p.dimension)
  have hU : IsConnected ((⊤ : TopologicalSpace.Opens (Space p.d)) : Set (Space p.d)) := by
    simpa using (convex_univ : Convex ℝ (univ : Set (Space p.d))).isConnected univ_nonempty
  have hfin := hD.set_finite μ g hg ⊤ hU K₁ K₂ hK₁ hK₂ hK₁c hK₂c hK₁n hK₂n
    (by simp) (by simp) hdisj
  filter_upwards [hfin] with ω hω
  simp only [Assembly.internalSetDist, iInf_lt_iff] at hω
  obtain ⟨x, hx, y, hy, hxy⟩ := hω
  refine ⟨x, y, fun h => Set.disjoint_left.mp hdisj hx (h ▸ hy), ?_⟩
  have hle : (D (g ω)).toExtMetric (x, y) ≤
      Assembly.internal (D (g ω)) ((⊤ : TopologicalSpace.Opens (Space p.d)) : Set (Space p.d)) x y := by
    rw [← ExtMetric.edist_pt]
    exact LQGMetric.MetricGeometry.edist_le_internalEDist _ _ _
  exact (hle.trans_lt hxy).ne

/-- SV-21.4 (Theorem 13.46, first paragraph) for an actual strong competitor:
with only the one-sided comparison of Corollary 13.9 (SV-14.21) as input,
the optimal constant `C = inf USet` is strictly positive, attained, and every
smaller positive constant fails with positive probability. -/
theorem s21_optimal_upper_constant_strong (p : Assembly.Parameters) (D E : Assembly.Rule p)
    (hD : Assembly.PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → Distribution p.d) (hg : HigherDimLQGMetric.IsLGFPlusCont g μ)
    (hupper : S21UpperComparisonInput μ (fun ω => (D (g ω)).toExtMetric)
      (fun ω => (E (g ω)).toExtMetric)) :
    let C := sInf (s21_upperConstants μ (fun ω => (D (g ω)).toExtMetric)
      (fun ω => (E (g ω)).toExtMetric))
    0 < C ∧
      (∀ᵐ ω ∂μ, ∀ x y, (E (g ω)).toExtMetric (x, y) ≤
        ENNReal.ofReal C * (D (g ω)).toExtMetric (x, y)) ∧
      ∀ c : ℝ, 0 < c → c < C →
        0 < μ {ω | ∃ x y, ENNReal.ofReal c * (D (g ω)).toExtMetric (x, y) <
          (E (g ω)).toExtMetric (x, y)} :=
  optimal_upper_constant_of_comparison μ _ _ hupper
    (s21_finite_distinct_connection p D hD μ g hg)

/-- Law transfer (last sentence of SV-21.4's proof): an almost-sure property
of the pair `(D h, E h)` under the canonical law `normLGFLaw` holds almost
surely for every normalized field on any probability space. Measurability of
the property is not needed. -/
theorem s21_ae_transfer_of_law {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (Φ : Distribution d → Prop)
    (hΦ : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, Φ g) :
    ∀ᵐ ω ∂P, Φ (h ω) := by
  rw [← HigherDimLQGMetric.l9b_map_eq_normLGFLaw hd hh] at hΦ
  exact ae_of_ae_map hh.1.measurable.aemeasurable hΦ

/-- The canonical normalized law carries a normalized field (`id`), hence a
whole-space LGF plus a continuous function; used to apply the strong axioms
under `normLGFLaw`. -/
theorem s21_normLGFLaw_isLGFPlusCont {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw d) ∧
      HigherDimLQGMetric.IsNormalizedLGF (id : Distribution d → Distribution d)
        (HigherDimLQGMetric.normLGFLaw d) ∧
      HigherDimLQGMetric.IsLGFPlusCont (id : Distribution d → Distribution d)
        (HigherDimLQGMetric.normLGFLaw d) := by
  obtain ⟨hprob, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  exact ⟨hprob, hnorm, hnorm.1.isLGFPlusCont⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_two_disjoint_continua
#print axioms PositiveQMetric.s21_finite_distinct_connection
#print axioms PositiveQMetric.s21_optimal_upper_constant_strong
#print axioms PositiveQMetric.s21_ae_transfer_of_law
#print axioms PositiveQMetric.s21_normLGFLaw_isLGFPlusCont
