import PositiveQMetric.S09.BridgedSplitCoarse

/-!
# Region subspaces of the white-noise index space (bridged, SV-09.1)

For a region `R ⊆ ℝ × ℝ^d` (scale × space), `regionSub d R` is the closed span of the indicators of
the finite-measure measurable subsets of `R`, i.e. `L²(R)`. The coarse subspace of round 4 is
`regionSub d {t ≥ c}` (`coarseSub_eq_regionSub`). This file proves:

* `mem_regionSub_orthogonal`: a vector vanishing a.e. on `R` is orthogonal to `regionSub d R`;
* `regionSub_le_orthogonal`: region subspaces of disjoint regions are orthogonal;
* `ae_zero_of_mem_regionSub_orthogonal` (density): a vector orthogonal to `regionSub d R` vanishes
  a.e. on `R`;
* `orthonormal_normIndicator`: normalized indicators of pairwise disjoint sets of positive finite
  measure are orthonormal; they lie in the region subspace of any region containing them.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The indicators of the finite-measure measurable subsets of a region. -/
def regionGen (d : ℕ) (R : Set (ℝ × Space d)) : Set (WhiteNoiseIndex d) :=
  {u | ∃ (S : Set (ℝ × Space d)) (hS : MeasurableSet S) (hSv : volume S ≠ ⊤),
    S ⊆ R ∧ u = indicatorConstLp 2 hS hSv (1 : ℝ)}

/-- The region subspace `L²(R)`: the closed span of the indicators of subsets of `R`. -/
def regionSub (d : ℕ) (R : Set (ℝ × Space d)) : Submodule ℝ (WhiteNoiseIndex d) :=
  (Submodule.span ℝ (regionGen d R)).topologicalClosure

theorem coarseSub_eq_regionSub (c : ℝ) : coarseSub d c = regionSub d (coarseRegion d c) := rfl

theorem isClosed_regionSub (R : Set (ℝ × Space d)) :
    IsClosed (regionSub d R : Set (WhiteNoiseIndex d)) :=
  Submodule.isClosed_topologicalClosure _

theorem indicator_mem_regionSub {R S : Set (ℝ × Space d)} (hS : MeasurableSet S)
    (hSv : volume S ≠ ⊤) (hSR : S ⊆ R) : indicatorConstLp 2 hS hSv (1 : ℝ) ∈ regionSub d R :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S, hS, hSv, hSR, rfl⟩)

/-- A vector vanishing almost everywhere on `R` is orthogonal to the region subspace. -/
theorem mem_regionSub_orthogonal {R : Set (ℝ × Space d)} {v : WhiteNoiseIndex d}
    (hv : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ R → v p = 0) :
    v ∈ (regionSub d R)ᗮ := by
  rw [regionSub, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, hSv, hSR, rfl⟩ := hu
    rw [L2.inner_indicatorConstLp_one]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hv] with p hp hpS
    exact hp (hSR hpS)
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]

/-- The indicator of a set disjoint from `R'` vanishes on `R'`. -/
theorem indicator_ae_zero_on {S R' : Set (ℝ × Space d)} (hS : MeasurableSet S)
    (hSv : volume S ≠ ⊤) (hdisj : Disjoint S R') :
    ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ R' →
      (indicatorConstLp 2 hS hSv (1 : ℝ) : ℝ × Space d → ℝ) p = 0 := by
  have h : ⇑(indicatorConstLp 2 hS hSv (1 : ℝ)) =ᵐ[volume] S.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with p hp hpR
  rw [hp]
  exact Set.indicator_of_notMem (fun hpS => Set.disjoint_left.1 hdisj hpS hpR) _

/-- **Disjoint regions give orthogonal subspaces.** -/
theorem regionSub_le_orthogonal {R R' : Set (ℝ × Space d)} (hdisj : Disjoint R R') :
    regionSub d R ≤ (regionSub d R')ᗮ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rw [Submodule.span_le]
  rintro _ ⟨S, hS, hSv, hSR, rfl⟩
  exact mem_regionSub_orthogonal (indicator_ae_zero_on hS hSv (hdisj.mono_left hSR))

theorem inner_regionSub_eq_zero {R R' : Set (ℝ × Space d)} (hdisj : Disjoint R R')
    {u v : WhiteNoiseIndex d} (hu : u ∈ regionSub d R) (hv : v ∈ regionSub d R') :
    ⟪u, v⟫ = 0 :=
  Submodule.inner_left_of_mem_orthogonal hv (regionSub_le_orthogonal hdisj hu)

/-- **Density on a region.** A vector orthogonal to the region subspace of a measurable region
vanishes almost everywhere on it. -/
theorem ae_zero_of_mem_regionSub_orthogonal {R : Set (ℝ × Space d)} (hR : MeasurableSet R)
    {y : WhiteNoiseIndex d} (hy : y ∈ (regionSub d R)ᗮ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ R → y p = 0 := by
  have hzero : (y : ℝ × Space d → ℝ) =ᵐ[volume.restrict R] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hsl => ?_)
      (fun s hs hsl => ?_)
    · have : IsFiniteMeasure ((volume.restrict R).restrict s) :=
        isFiniteMeasure_restrict.2 hsl.ne
      exact ((Lp.memLp y).mono_measure
        (Measure.restrict_le_self.trans Measure.restrict_le_self)).integrable one_le_two
    · rw [Measure.restrict_restrict hs]
      rw [Measure.restrict_apply hs] at hsl
      have hgen := indicator_mem_regionSub (d := d) (hs.inter hR) hsl.ne Set.inter_subset_right
      have h := Submodule.inner_right_of_mem_orthogonal hgen hy
      rwa [L2.inner_indicatorConstLp_one] at h
  exact (ae_restrict_iff' hR).1 hzero

/-- A vector orthogonal to an orthonormal sequence that is complete in a closed subspace `U` is
orthogonal to `U`. -/
theorem mem_orthogonal_of_complete {U : Submodule ℝ (WhiteNoiseIndex d)}
    {b : ℕ → WhiteNoiseIndex d} (hbs : ∀ x ∈ U, HasSum (fun i => ⟪x, b i⟫ • b i) x)
    {v : WhiteNoiseIndex d} (hv : ∀ i, ⟪b i, v⟫ = 0) : v ∈ Uᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h := (innerSL ℝ v).hasSum (hbs u hu)
  have h0 : (fun i => innerSL ℝ v (⟪u, b i⟫ • b i)) = fun _ => (0 : ℝ) := by
    funext i
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (b i) v, hv i, mul_zero]
  rw [h0, innerSL_apply_apply] at h
  rw [real_inner_comm]
  exact h.unique hasSum_zero

/-! ### Normalized indicators -/

/-- The normalized indicator of a measurable set of finite measure. -/
def normIndicator {S : Set (ℝ × Space d)} (hS : MeasurableSet S) (hSv : volume S ≠ ⊤) :
    WhiteNoiseIndex d :=
  (Real.sqrt (volume.real S))⁻¹ • indicatorConstLp 2 hS hSv (1 : ℝ)

theorem normIndicator_mem_regionSub {R S : Set (ℝ × Space d)} (hS : MeasurableSet S)
    (hSv : volume S ≠ ⊤) (hSR : S ⊆ R) : normIndicator hS hSv ∈ regionSub d R :=
  Submodule.smul_mem _ _ (indicator_mem_regionSub hS hSv hSR)

theorem orthonormal_normIndicator {S : ℕ → Set (ℝ × Space d)} (hS : ∀ l, MeasurableSet (S l))
    (hSv : ∀ l, volume (S l) ≠ ⊤) (hpos : ∀ l, 0 < volume.real (S l))
    (hdisj : Pairwise (Function.onFun Disjoint S)) :
    Orthonormal ℝ (fun l => normIndicator (hS l) (hSv l)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [normIndicator]
  rw [real_inner_smul_left, real_inner_smul_right,
    L2.inner_indicatorConstLp_indicatorConstLp (hS i) (hS j) (hSv i) (hSv j)]
  have h11 : (inner ℝ (1 : ℝ) (1 : ℝ)) = 1 := by simp
  rw [h11, smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, inter_self]
    have hc := hpos i
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · simp only [hij, ↓reduceIte]
    rw [Set.disjoint_iff_inter_eq_empty.1 (hdisj hij), measureReal_empty, mul_zero, mul_zero]

end PositiveQMetric

#print axioms PositiveQMetric.regionSub_le_orthogonal
#print axioms PositiveQMetric.ae_zero_of_mem_regionSub_orthogonal
#print axioms PositiveQMetric.mem_orthogonal_of_complete
#print axioms PositiveQMetric.orthonormal_normIndicator
