import PositiveQMetric.Field.WhiteNoise
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Separated fine-buffer noise restrictions

SV-12.16, Proposition 12.17, paper pp. 49–50, text lines 2621–2657.
The statements concern the full isonormal restriction, indexed by every
square-integrable test vector supported in the designated space-scale region.
Thus mutual independence concerns entire noise blocks, rather than a finite
family of point values. The scale coordinate is first, as in F-0.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace

namespace PositiveQMetric

/-- Inner products of test vectors supported in disjoint space-scale regions
vanish. The regions need not be Cartesian products. -/
theorem inner_eq_zero_of_disjoint_noise_supports {d : ℕ}
    {A B : Set (ℝ × Space d)} (hAB : Disjoint A B)
    {f g : WhiteNoiseIndex d}
    (hf : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f p = 0)
    (hg : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ B → g p = 0) :
    ⟪f, g⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf, hg] with p hp hq
  simp only [Pi.zero_apply]
  by_cases hpa : p ∈ A
  · have hpb : p ∉ B := fun h => Set.disjoint_left.mp hAB hpa h
    rw [hq hpb, inner_zero_right]
  · rw [hp hpa, inner_zero_left]

/-- SV-12.16: all white-noise restrictions on pairwise disjoint regions are
mutually independent, including when one region is a complementary region.
Each restriction retains every supported square-integrable test vector. -/
theorem independent_full_noise_restrictions {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise μ W) (A : ι → Set (ℝ × Space d))
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndepFun (fun i ω
      (f : {f : WhiteNoiseIndex d //
        ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A i → f p = 0}) => W f ω) μ := by
  apply hW.iIndepFun_of_ae_eq (fun _ f => f.1)
  · intro i j hij f g
    exact inner_eq_zero_of_disjoint_noise_supports (hA hij) f.2 g.2
  · intro i f
    exact EventuallyEq.rfl

/-- Positive separation of the compact working buffers gives disjoint open
footprints as soon as their twice-enlarged radius is below that separation.
This formulation also handles empty working buffers correctly. -/
theorem pairwise_disjoint_fine_footprints {E ι : Type*} [PseudoMetricSpace E]
    (K : ι → Set E) {Δ r : ℝ} (hr : 2 * r < Δ)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Δ ≤ dist x y) :
    Pairwise fun i j => Disjoint (thickening r (K i)) (thickening r (K j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hz
  obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz'
  have hxy := dist_triangle x z y
  rw [dist_comm x z] at hxy
  have := hsep i j hij x hx y hy
  linarith

/-- The actual fine space-scale regions in SV-12.16 are disjoint when
`2 * (R_K * s + δ) < Δ`, irrespective of overlap of their time intervals. -/
theorem pairwise_disjoint_fine_noise_regions {d : ℕ} {ι : Type*}
    (K : ι → Set (Space d)) {Δ R s δ : ℝ}
    (hclear : 2 * (R * s + δ) < Δ)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Δ ≤ dist x y) :
    Pairwise fun i j => Disjoint
      (Ioo 0 s ×ˢ thickening (R * s + δ) (K i))
      (Ioo 0 s ×ˢ thickening (R * s + δ) (K j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hp hq =>
    Set.disjoint_left.mp (pairwise_disjoint_fine_footprints K hclear hsep hij) hp.2 hq.2

end PositiveQMetric

#print axioms PositiveQMetric.independent_full_noise_restrictions
#print axioms PositiveQMetric.pairwise_disjoint_fine_noise_regions
