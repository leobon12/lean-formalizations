import PositiveQMetric.S09.Entropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the two-mark entropy estimate

SV-09.12, paper (9.5), p. 35, text lines 1862–1872: the entropy estimate
for each mark and `(a+b)^2 ≤ 2(a^2+b^2)` give the summed penalty energy.
These are analytic adapters for the actual surgery quantities; constructing
those quantities is SV-09.8–SV-09.10. No independence assumption occurs.
-/

open MeasureTheory

namespace PositiveQMetric

/-- The two-mark pointwise estimate used in SV-09.12. -/
theorem sum_sq_two_mark_subset_entropy_le {ι : Type*} (s : Finset ι)
    (x P d : Fin 2 → ι → ℝ) {δ B C M : ℝ}
    (hδ : 0 < δ) (hx : ∀ i S, S ∈ s → 0 ≤ x i S)
    (hxδ : ∀ i S, S ∈ s → x i S ≤ δ)
    (hB : ∀ i, ∑ S ∈ s, x i S ≤ B)
    (hP : ∀ i S, S ∈ s → 1 ≤ P i S)
    (hM : ∀ i S, S ∈ s → P i S ≤ M)
    (hd : ∀ i S, S ∈ s → 0 ≤ d i S)
    (hzero : ∀ i S, S ∈ s → x i S = 0 → d i S = 0)
    (hbound : ∀ i S, S ∈ s → 0 < x i S →
      d i S ≤ C * x i S * (P i S + Real.log (δ / x i S))) :
    ∑ S ∈ s, (d 0 S + d 1 S) ^ 2 ≤
      32 * C ^ 2 * B * δ * (1 + M ^ 2) := by
  have h₀ := sum_sq_subset_entropy_le_of_upperBound s (x 0) (P 0) (d 0)
    hδ (hx 0) (hxδ 0) (hB 0) (hP 0) (hM 0) (hd 0) (hzero 0) (hbound 0)
  have h₁ := sum_sq_subset_entropy_le_of_upperBound s (x 1) (P 1) (d 1)
    hδ (hx 1) (hxδ 1) (hB 1) (hP 1) (hM 1) (hd 1) (hzero 1) (hbound 1)
  calc
    ∑ S ∈ s, (d 0 S + d 1 S) ^ 2 ≤
        ∑ S ∈ s, 2 * (d 0 S ^ 2 + d 1 S ^ 2) :=
      Finset.sum_le_sum fun _ _ => add_sq_le
    _ = 2 * ((∑ S ∈ s, d 0 S ^ 2) + ∑ S ∈ s, d 1 S ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 32 * C ^ 2 * B * δ * (1 + M ^ 2) := by linarith

/-- Finite sums of squares dominated by an integrable function are
integrable term by term, and their integrals obey the same bound. -/
theorem sum_integral_sq_le_of_sum_sq_le {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (D : ι → Ω → ℝ) (F : Ω → ℝ)
    (hD : ∀ S ∈ s, AEStronglyMeasurable (D S) μ)
    (hF : Integrable F μ)
    (hsum : ∀ᵐ ω ∂μ, ∑ S ∈ s, D S ω ^ 2 ≤ F ω) :
    (∀ S ∈ s, Integrable (fun ω => D S ω ^ 2) μ) ∧
      (∑ S ∈ s, ∫ ω, D S ω ^ 2 ∂μ) ≤ ∫ ω, F ω ∂μ := by
  have hI : ∀ S ∈ s, Integrable (fun ω => D S ω ^ 2) μ := by
    intro S hS
    refine hF.mono_nonneg ((hD S hS).pow 2) (ae_of_all _ fun _ => sq_nonneg _) ?_
    filter_upwards [hsum] with ω hω
    exact (Finset.single_le_sum (fun T _ => sq_nonneg (D T ω)) hS).trans hω
  refine ⟨hI, ?_⟩
  rw [← integral_finsetSum s hI]
  exact integral_mono_ae (integrable_finsetSum s hI) hF hsum

/-- The integrated SV-09.12 argument from pointwise entropy data.
The conclusion records integrability before the bound on ordinary real
integrals. `M` is a common upper bound on both marks' coefficients. -/
theorem sum_integral_two_mark_subset_entropy_le {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (x P d : Fin 2 → ι → Ω → ℝ) (M : Ω → ℝ) {δ B C : ℝ}
    (hδ : 0 < δ)
    (hM2 : Integrable (fun ω => M ω ^ 2) μ)
    (hmeas : ∀ i S, S ∈ s → AEStronglyMeasurable (d i S) μ)
    (hx : ∀ ω i S, S ∈ s → 0 ≤ x i S ω)
    (hxδ : ∀ ω i S, S ∈ s → x i S ω ≤ δ)
    (hB : ∀ ω i, ∑ S ∈ s, x i S ω ≤ B)
    (hP : ∀ ω i S, S ∈ s → 1 ≤ P i S ω)
    (hM : ∀ ω i S, S ∈ s → P i S ω ≤ M ω)
    (hd : ∀ ω i S, S ∈ s → 0 ≤ d i S ω)
    (hzero : ∀ ω i S, S ∈ s → x i S ω = 0 → d i S ω = 0)
    (hbound : ∀ ω i S, S ∈ s → 0 < x i S ω →
      d i S ω ≤ C * x i S ω * (P i S ω + Real.log (δ / x i S ω))) :
    (∀ S ∈ s, Integrable (fun ω => (d 0 S ω + d 1 S ω) ^ 2) μ) ∧
      (∑ S ∈ s, ∫ ω, (d 0 S ω + d 1 S ω) ^ 2 ∂μ) ≤
        32 * C ^ 2 * B * δ * (μ.real Set.univ + ∫ ω, M ω ^ 2 ∂μ) := by
  have hF : Integrable (fun ω => 32 * C ^ 2 * B * δ * (1 + M ω ^ 2)) μ :=
    ((integrable_const 1).add hM2).const_mul _
  have h := sum_integral_sq_le_of_sum_sq_le μ s
    (fun S ω => d 0 S ω + d 1 S ω)
    (fun ω => 32 * C ^ 2 * B * δ * (1 + M ω ^ 2))
    (fun S hS => (hmeas 0 S hS).add (hmeas 1 S hS)) hF
    (ae_of_all _ fun ω => sum_sq_two_mark_subset_entropy_le s
      (fun i S => x i S ω) (fun i S => P i S ω) (fun i S => d i S ω)
      hδ (hx ω) (hxδ ω) (hB ω) (hP ω) (hM ω) (hd ω) (hzero ω) (hbound ω))
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  rw [integral_const_mul, integral_add (integrable_const 1) hM2, integral_const]
  simp only [smul_eq_mul, mul_one]

/-- On a probability space, a coefficient second-moment bound `E M² ≤ A²`
with `A ≥ 1` gives the SV-09.12 rate, with explicit constant `64 C² B`.
The construction and moment estimate of `M` come from SV-09.10. -/
theorem sum_integral_two_mark_subset_entropy_le_of_second_moment
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (x P d : Fin 2 → ι → Ω → ℝ) (M : Ω → ℝ) {δ B C A : ℝ}
    (hδ : 0 < δ) (hB0 : 0 ≤ B) (hA : 1 ≤ A)
    (hM2 : Integrable (fun ω => M ω ^ 2) μ)
    (hmoment : (∫ ω, M ω ^ 2 ∂μ) ≤ A ^ 2)
    (hmeas : ∀ i S, S ∈ s → AEStronglyMeasurable (d i S) μ)
    (hx : ∀ ω i S, S ∈ s → 0 ≤ x i S ω)
    (hxδ : ∀ ω i S, S ∈ s → x i S ω ≤ δ)
    (hB : ∀ ω i, ∑ S ∈ s, x i S ω ≤ B)
    (hP : ∀ ω i S, S ∈ s → 1 ≤ P i S ω)
    (hM : ∀ ω i S, S ∈ s → P i S ω ≤ M ω)
    (hd : ∀ ω i S, S ∈ s → 0 ≤ d i S ω)
    (hzero : ∀ ω i S, S ∈ s → x i S ω = 0 → d i S ω = 0)
    (hbound : ∀ ω i S, S ∈ s → 0 < x i S ω →
      d i S ω ≤ C * x i S ω * (P i S ω + Real.log (δ / x i S ω))) :
    (∀ S ∈ s, Integrable (fun ω => (d 0 S ω + d 1 S ω) ^ 2) μ) ∧
      (∑ S ∈ s, ∫ ω, (d 0 S ω + d 1 S ω) ^ 2 ∂μ) ≤
        64 * C ^ 2 * B * δ * A ^ 2 := by
  have h := sum_integral_two_mark_subset_entropy_le μ s x P d M hδ hM2
    hmeas hx hxδ hB hP hM hd hzero hbound
  refine ⟨h.1, h.2.trans ?_⟩
  have hK : 0 ≤ 32 * C ^ 2 * B * δ := by positivity
  calc
    32 * C ^ 2 * B * δ * (μ.real Set.univ + ∫ ω, M ω ^ 2 ∂μ) =
        32 * C ^ 2 * B * δ * (1 + ∫ ω, M ω ^ 2 ∂μ) := by simp
    _ ≤ 32 * C ^ 2 * B * δ * (1 + A ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    _ ≤ 32 * C ^ 2 * B * δ * (2 * A ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - 1)]) hK
    _ = 64 * C ^ 2 * B * δ * A ^ 2 := by ring

end PositiveQMetric

#print axioms PositiveQMetric.sum_sq_two_mark_subset_entropy_le
#print axioms PositiveQMetric.sum_integral_two_mark_subset_entropy_le_of_second_moment
