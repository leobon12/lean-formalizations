import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Positive moment bounds under epigraph lower limits

SV-12.5–SV-12.6, Corollary 12.12 and equation (12.8), paper pp. 46–47,
text lines 2448–2494. These scalar Fatou adapters apply to the actual
distance coordinates. No independence or measurable path selection is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace PositiveQMetric

/-- A positive power commutes with the extended nonnegative lower limit,
including infinite values. -/
theorem rpow_liminf_nat (f : ℕ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (liminf f atTop) ^ p = liminf (fun n => f n ^ p) atTop := by
  let e := ENNReal.orderIsoRpow p hp
  change e (liminf f atTop) = liminf (fun n => e (f n)) atTop
  simp only [liminf_eq_iSup_iInf_of_nat, OrderIso.map_iSup, OrderIso.map_iInf]

/-- Fatou transfers a uniform positive moment bound through an almost sure
epigraph lower inequality. The limiting distance need not be finite a priori. -/
theorem lintegral_rpow_le_of_le_liminf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ≥0∞} {Xn : ℕ → Ω → ℝ≥0∞}
    (hXn : ∀ n, AEMeasurable (Xn n) μ) {p : ℝ} (hp : 0 < p)
    (hlower : ∀ᵐ ω ∂μ, X ω ≤ liminf (fun n => Xn n ω) atTop)
    {C : ℝ≥0∞} (hbound : ∀ n, (∫⁻ ω, Xn n ω ^ p ∂μ) ≤ C) :
    (∫⁻ ω, X ω ^ p ∂μ) ≤ C := by
  calc
    (∫⁻ ω, X ω ^ p ∂μ) ≤ ∫⁻ ω, liminf (fun n => Xn n ω ^ p) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlower] with ω hω
      rw [← rpow_liminf_nat _ hp]
      exact ENNReal.rpow_le_rpow hω hp.le
    _ ≤ liminf (fun n => ∫⁻ ω, Xn n ω ^ p ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hXn n).pow_const p
    _ ≤ C := le_trans (liminf_le_limsup) (limsup_le_of_le (h := Eventually.of_forall hbound))

/-- In particular, a finite positive moment makes the limiting coordinate
finite almost surely; it is never converted to a real number before this. -/
theorem ae_lt_top_of_liminf_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ≥0∞} {Xn : ℕ → Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hXn : ∀ n, AEMeasurable (Xn n) μ)
    {p : ℝ} (hp : 0 < p)
    (hlower : ∀ᵐ ω ∂μ, X ω ≤ liminf (fun n => Xn n ω) atTop)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ n, (∫⁻ ω, Xn n ω ^ p ∂μ) ≤ C) :
    ∀ᵐ ω ∂μ, X ω < ∞ := by
  have hfin := (lintegral_rpow_le_of_le_liminf μ hXn hp hlower hbound).trans_lt hC
  filter_upwards [ae_lt_top' (hX.pow_const p) hfin.ne] with ω hω
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).mp hω

end PositiveQMetric

#print axioms PositiveQMetric.lintegral_rpow_le_of_le_liminf
#print axioms PositiveQMetric.ae_lt_top_of_liminf_moment
