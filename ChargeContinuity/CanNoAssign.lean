import ChargeContinuity.CanNoMed

/-!
# `0 < T(D_g) < ∞` almost surely for every metric assignment; the median of `T(D_h)`

* `ae_crossing_assignment`: for a metric assignment (Definition 1.1) and every admissible field `g`, almost surely `0 < T(D_g) < ∞`; `median_assignment`: `Med T(D_h) ∈ (0,∞)`, the same number on all probability spaces.
* `exists_median`, `isNormalized_of_ae`: the same for every Borel map with `T(D_h) < ∞` almost surely; the multiple `m⁻¹ D` is normalized.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.CanNo

variable {d : ℕ}

/-- The balls `B(0,ρ)`, `B(4ρe₁,ρ)` in the whole space. -/
theorem ballPair [NeZero d] : BallPair (⊤ : Opens (Space d)) 0 (far d) (rho d) (rho d) :=
  ⟨by simpa using isConnected_univ, ST.rho_pos, ST.rho_pos, subset_univ _, subset_univ _, disjoint_balls⟩

theorem exists_of_intDist {M : ExtMetric (Space d)} {A B S : Set (Space d)} (h : (⨅ x ∈ A, ⨅ y ∈ B, intDist M S x y) < ∞) : ∃ x ∈ A, ∃ y ∈ B, M (x, y) < ∞ := by
  simp only [iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hx, y, hy, (LQGMetric.MetricGeometry.edist_le_internalEDist (M.pt '' S) (M.pt x) (M.pt y)).trans_lt h⟩

/-! ### Metric assignments -/

/-- **`0 < T(D_g) < ∞` almost surely**, for every metric assignment and every admissible field `g`, in particular for the field `h` pinned on the unit sphere and for `X`. -/
theorem ae_crossing_assignment [NeZero d] {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsAdmissible g P) : ∀ᵐ ω ∂P, 0 < shellCrossing (D (g ω)) ∧ shellCrossing (D (g ω)) < ∞ := by
  filter_upwards [hD.length P g hg, hD.curves P g hg, hD.ball_finite P g hg ⊤ _ _ _ _ ballPair] with ω h1 h2 h3
  exact ⟨shellCrossing_pos _, shellCrossing_lt_top _ h1 h2 (exists_of_intDist h3)⟩

/-- If `T(D_h) < ∞` almost surely for the pinned field, the median is one number in `(0,∞)`, on all probability spaces. -/
theorem exists_median [NeZero d] (hd : 2 ≤ d) {D : Distr d → LSCMetric (Space d)} (hD : Measurable[cylinder ⊤] D)
    (hf : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, shellCrossing (D (h ω)) < ∞) :
    ∃ m : ℝ, 0 < m ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → lowerMedian P (fun ω => shellCrossing (D (h ω))) = ENNReal.ofReal m := by
  obtain ⟨Ω₀, _, P₀, _, h₀, hh₀⟩ := ST.exists_isSpherePinnedField hd
  have h1 := lowerMedian_pos P₀ (measurable_crossing hD hh₀.field.measurable).aemeasurable (Eventually.of_forall fun ω => shellCrossing_pos (D (h₀ ω)))
  have h2 := lowerMedian_lt_top P₀ (hf P₀ h₀ hh₀)
  exact ⟨_, ENNReal.toReal_pos h1.ne' h2.ne, fun P _ h hh => (lowerMedian_unique hd hD hh hh₀).trans (ENNReal.ofReal_toReal h2.ne).symm⟩

/-- **The median of `T(D_h)` for a metric assignment**: one number `m ∈ (0,∞)`, the same on all probability spaces. -/
theorem median_assignment [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) :
    ∃ m : ℝ, 0 < m ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → lowerMedian P (fun ω => shellCrossing (D (h ω))) = ENNReal.ofReal m :=
  exists_median hd hD.measurable fun P _ h hh => (ae_crossing_assignment hD P h (ST.isAdmissible_of_field hh.field)).mono fun _ hω => hω.2

/-- If the median is `m` and `E_h = m⁻¹ D_h` almost surely, then `E` is normalized. -/
theorem isNormalized_of_ae {D E : Distr d → LSCMetric (Space d)} {m : ℝ} (hm : 0 < m)
    (h : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → lowerMedian P (fun ω => shellCrossing (D (h ω))) = ENNReal.ofReal m)
    (hE : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ᵐ ω ∂P, ∀ x y, E (h ω) (x, y) = ENNReal.ofReal m⁻¹ * D (h ω) (x, y)) :
    IsNormalized E := by
  intro Ω _ P _ g hg
  refine Eq.trans (lowerMedian_congr P ?_) (ST.isNormalized_smul hm h P g hg)
  filter_upwards [hE P g hg] with ω hω
  exact congrArg shellCrossing (Subtype.ext (funext fun p => hω p.1 p.2) : E (g ω) = ST.smul m⁻¹ (inv_pos.2 hm) (D (g ω)))

end ChargeContinuity.CanNo
