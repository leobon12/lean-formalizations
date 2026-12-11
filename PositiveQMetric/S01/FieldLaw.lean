import PositiveQMetric.Field.WholeSpace

/-!
# Law, scaling, and uniform sphere-average variances

SV-01.10; Lemma 2.1, (2.4)–(2.5), paper text lines 218–258.
These are consequences of the normalized LGF characterization on any
probability space. The arbitrary-kernel construction `h = F + g - (F+g)(σ)` has that
characterization by `S01.exists_sourceField`/`S01.sv01_9_spherePinning` (SourceField.lean),
so all four statements apply to it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace PositiveQMetric
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {h : Ω → Distribution d}

/-- Similarity followed by repinning preserves the entire distribution law. -/
theorem normalizedField_affine_law (hd : 3 ≤ d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) (r : Scale) (z : Space d) :
    P.map (fun ω => HigherDimLQGMetric.addConst
      (HigherDimLQGMetric.affineComp r.1 z (h ω))
      (-HigherDimLQGMetric.sphereAvg (h ω) r.1 z)) = P.map h :=
  hh.map_affineComp_sub_sphereAvg (by omega) r.2 z

/-- The small-radius estimate is uniform on an arbitrary compact set of centers.
The nonnegative constant depends only on dimension and that set. -/
theorem normalizedField_smallSphere_variance (hd : 3 ≤ d)
    (V : Set (Space d)) (hV : IsCompact V) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d},
        HigherDimLQGMetric.IsNormalizedLGF h P →
        ∀ r : Scale, r.1 ≤ 1 → ∀ z ∈ V,
          |Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) r.1 z; P] -
            Real.log (1 / r.1)| ≤ C := by
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.mp hV.isBounded
  obtain ⟨C, hC⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le
    (d := d) (by omega) L
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro Ω _ P h hh r hr z hz
  have hb := hC hh.1 r.2 hr z 0 (by simpa only [sub_zero, mul_one] using hL z hz)
  have he : (fun ω => HigherDimLQGMetric.sphereAvg (h ω) r.1 z -
      HigherDimLQGMetric.sphereAvg (h ω) 1 0) =ᵐ[P]
      (fun ω => HigherDimLQGMetric.sphereAvg (h ω) r.1 z) := by
    filter_upwards [hh.2] with ω hω
    rw [hω, sub_zero]
  rw [variance_congr he] at hb
  exact hb.trans (le_max_left _ _)

/-- The large-radius bound is uniform for every `R ≥ 1`, and its constant
depends only on the dimension. -/
theorem normalizedField_largeSphere_variance (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d},
        HigherDimLQGMetric.IsNormalizedLGF h P → ∀ R : Scale, 1 ≤ R.1 →
          |Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) R.1 0; P] - Real.log R.1| ≤ C := by
  obtain ⟨C, hC⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le
    (d := d) (by omega) 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro Ω _ P h hh R hR
  have hb := hC hh.1 one_pos hR (0 : Space d) 0 (by simp)
  have he : (fun ω => HigherDimLQGMetric.sphereAvg (h ω) 1 0 -
      HigherDimLQGMetric.sphereAvg (h ω) R.1 0) =ᵐ[P]
      (fun ω => -HigherDimLQGMetric.sphereAvg (h ω) R.1 0) := by
    filter_upwards [hh.2] with ω hω
    rw [hω, zero_sub]
  rw [variance_congr he, variance_fun_neg, div_one] at hb
  exact hb.trans (le_max_left _ _)

/-- Any two normalized LGFs, on any probability spaces, have the same law.
In particular the law cannot depend on the admissible noise kernel once
the explicit construction has been identified as a normalized LGF. -/
theorem normalizedField_law_unique (hd : 3 ≤ d) [IsProbabilityMeasure P]
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h' : Ω' → Distribution d} (hh' : HigherDimLQGMetric.IsNormalizedLGF h' P') :
    P.map h = P'.map h' :=
  (wholeSpaceLaw_bridge ⟨d, hd⟩ P hh).trans (wholeSpaceLaw_bridge ⟨d, hd⟩ P' hh').symm

#print axioms normalizedField_affine_law
#print axioms normalizedField_smallSphere_variance
#print axioms normalizedField_largeSphere_variance
#print axioms normalizedField_law_unique

end PositiveQMetric
