import PositiveQMetric.Metric.Internal
import LQGMetric.Metric.CurveNatural

/-!
# Actual intrinsic near minimizers and their parametrization

Deterministic helpers for SV-12.2–SV-12.4, Proposition 12.11,
paper pp. 45–46, text lines 2410–2446. The constant-speed construction
reuses the proved natural-parametrization theorem for extended metrics.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- Every strict upper bound for an actual intrinsic distance is realized
by a metric-continuous curve on a compact parameter interval. -/
theorem exists_curve_of_internal_lt (D : ExtMetric α) {U : Set α}
    (x y : U) {r : ℝ≥0∞} (h : D.internal U (x, y) < r) :
    ∃ (P : ℝ → α) (a b : ℝ), D.IsCurve P a b ∧ MapsTo P (Icc a b) U ∧
      P a = (x : α) ∧ P b = (y : α) ∧ D.len P a b < r := by
  rw [D.internal_eq_iInf_len] at h
  simpa only [iInf_lt_iff, exists_prop] using h

/-- A finite strict upper bound supplies a constant-speed near minimizer on
`[0,1]`, preserving endpoints and confinement in the original open set. -/
theorem exists_lipschitz_curve_of_internal_lt (D : ExtMetric α)
    {U : Set α} (x y : U) {r : ℝ≥0∞} (hr : r < ∞)
    (h : D.internal U (x, y) < r) :
    ∃ P : ℝ → α, D.IsCurve P 0 1 ∧ MapsTo P (Icc 0 1) U ∧
      P 0 = (x : α) ∧ P 1 = (y : α) ∧ D.len P 0 1 < r ∧
      LipschitzOnWith r.toNNReal (D.pt ∘ P) (Icc (0 : ℝ) 1) := by
  change (⨅ γ : {γ : Path (D.pt x) (D.pt y) // ∀ t, γ t ∈ D.pt '' U},
    pathLength γ.1) < r at h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp h
  obtain ⟨δ, hδlen, hδrange, hδlip⟩ := exists_lipschitz_path γ.1 (hγ.trans hr).ne
  let P : ℝ → α := D.val ∘ δ.extend
  have hcurve : D.IsCurve P 0 1 := ⟨zero_le_one, δ.continuous_extend.continuousOn⟩
  have hmem : MapsTo P (Icc 0 1) U := by
    intro t ht
    obtain ⟨s, hs⟩ := hδrange ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨z, hz, he⟩ := γ.2 s
    have hzt : D.pt z = δ.extend t := by
      rw [δ.extend_apply ht]
      exact he.trans hs
    change D.val (δ.extend t) ∈ U
    rw [← hzt]
    exact hz
  refine ⟨P, hcurve, hmem, congrArg D.val δ.extend_zero,
    congrArg D.val δ.extend_one, hδlen.trans_lt hγ, ?_⟩
  have hδlip' : LipschitzWith r.toNNReal δ :=
    hδlip.weaken (ENNReal.toNNReal_mono hr.ne hγ.le)
  intro s hs t ht
  change edist (δ.extend s) (δ.extend t) ≤ r.toNNReal * edist s t
  rw [δ.extend_apply hs, δ.extend_apply ht]
  exact hδlip' ⟨s, hs⟩ ⟨t, ht⟩

/-- A middle subinterval of a finite curve stays below the full length. -/
theorem len_subinterval_le (D : ExtMetric α) (P : ℝ → α)
    {a b s t : ℝ} (has : a ≤ s) (htb : t ≤ b) :
    D.len P s t ≤ D.len P a b :=
  curveLength_mono _ has htb

end PositiveQMetric.ExtMetric
