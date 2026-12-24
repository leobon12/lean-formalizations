import StrongConfluence.PlaneCanonical
import SupercriticalLQGUniqueness.Implementation.Exists_strongLQGMetric_lfppLimit
import SupercriticalLQGUniqueness.Implementation.StrongLQGMetric_unique
import SupercriticalLQGUniqueness.Implementation.ExistsUnique_isLFPPNormalizer
import SupercriticalLQGUniqueness.Implementation.WeakLQGMetric_unique
import SupercriticalLQGUniqueness.B2.PfeAxioms.Section4InternalFinite
import SupercriticalLQGUniqueness.B2.PfeAxioms.S2GFFPlusCont
import SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.AX3

/-!
# Definition 1.1 in the plane, part 2: fixed points have finite internal distance

* `plane_internal_finite`: `D` any strong LQG metric, `h` the normalized whole-plane field, `x ≠ y` in a connected open `U`: `D_h(x,y;U) < ∞` almost surely.
* `internal_finite`: the same for every admissible field `h`: `h = k + F` with `k` normalized and `F` continuous; on a connected `V ⋐ U` with `x, y ∈ V` the weight `e^{ξF}` is bounded.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric LQGMetric.LFPP LQGMetric.DDDF SupercriticalLQGUniqueness.B2.DG20Pt
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2 SupercriticalLQGUniqueness.B2.Iface

namespace ChargeContinuity.CanPl

theorem section4 : DG20Section4 := Final.dg20Interfaces_proved.1
theorem pfe17 : PfeThm17 := Final.iface_pfeThm17_of_3bnew Final.dg20Interfaces_proved ⟨PfeAxioms.s2IdentificationSite_proved, PfeLocal.s2LocalitySite_proved⟩
theorem pl19 : PLThm19Limit := Final.iface_plThm19Limit_of_dg20Interfaces Final.dg20Interfaces_proved

/-- For every strong LQG metric, fixed points have finite internal distance (normalized field). -/
theorem plane_internal_finite (ξ : Ioi (0 : ℝ)) (Q : ℝ) (hQ : IsLFPPExponent ξ Q) (D : DistC → LSCMetric) (hD : IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsNormalizedWholePlaneGFF h P)
    (U : TopologicalSpace.Opens ℂ) (hU : IsConnected (U : Set ℂ)) (x y : U) (hxy : (x : ℂ) ≠ y) : ∀ᵐ ω ∂P, (D (h ω)).internal U (x, y) < ∞ := by
  choose m hm using fun ε => (Implementation.existsUnique_isLFPPNormalizer_impl ξ ε).exists
  let ε : ℕ → Ioo (0 : ℝ) 1 := fun n => ⟨1 / ((n : ℝ) + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨φ, hφ, D₀, c, hw, hsub, -⟩ := pfe17 ξ m hm (fun n => ⟨(ε n : ℝ), (ε n).2.1⟩) hε
  have hweak := (pl19 ξ Q hQ m hm _ (hε.comp hφ.tendsto_atTop) D₀ hsub c hw).2
  obtain ⟨C, hC, heq⟩ := Implementation.weakLQGMetric_unique_impl ξ Q hQ D D₀ (B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric hD) hweak
  let X : Ioi (0 : ℝ) → Ω → C(ℂ, ℝ) := fun δ => Classical.choose (exists_heatVersion hh δ δ.property)
  have hX : ∀ δ, IsHeatSmoothing P h δ (X δ) := fun δ => (Classical.choose_spec (exists_heatVersion hh δ δ.property)).2
  have h1 := PfeAxioms.ae_internal_lt_top_of_section4 section4 ξ Q hQ m hm (fun n => ε (φ n)) D₀ hsub P h hh X hX U hU x y hxy
  filter_upwards [h1, heq P h (PfeAxioms.isGFFPlusCont_of_normalized hh)] with ω h2 h3
  rw [Uniqueness.Positivity.Witnesses.internal_eq_mul_of_dist_scale (D₀ (h ω)) (D (h ω)) (ENNReal.ofReal C) (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top h3]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2

open PositiveQMetric in
/-- If `f ≤ b` on `U`, the action of `e^{ξf}` enlarges the internal distance in `U` at most by `e^{ξb}`. -/
theorem internal_le_of_weyl {M N : PositiveQMetric.LSCMetric ℂ} (hM : Continuous M.toExtMetric.val) {w : ℂ → ℝ} (hw : Continuous w) (hpos : ∀ z, 0 < w z)
    (h : ∀ x y : ℂ, N (x, y) = NonposCharge.weyl M.toExtMetric w (x, y)) {U : Set ℂ} {b : ℝ} (hb : 0 < b) (hU : ∀ z ∈ U, w z ≤ b) (x y : U) :
    N.toExtMetric.internal U (x, y) ≤ ENNReal.ofReal b * M.toExtMetric.internal U (x, y) := by
  have hc : Continuous (w ∘ M.toExtMetric.val) := hw.comp hM
  have e : N.toExtMetric = M.toExtMetric.weighted w hc hpos := ExtMetric.ext fun p => by
    refine (h p.1 p.2).trans ?_
    rw [NonposCharge.weyl_eq_weightedDistOn _ hc hpos]; rfl
  rw [e, ExtMetric.internal_weighted, ← M.toExtMetric.weightedDistOn_const U hb]
  exact M.toExtMetric.weightedDistOn_mono_weight U hU (x, y)

/-- **Fixed points have finite internal distance**, for every admissible field. -/
theorem internal_finite (ξ : Ioi (0 : ℝ)) (Q : ℝ) (hQ : IsLFPPExponent ξ Q) (D : DistC → LSCMetric) (hD : IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsGFFPlusCont h P)
    (U : TopologicalSpace.Opens ℂ) (hU : IsConnected (U : Set ℂ)) (x y : U) (hxy : (x : ℂ) ≠ y) : ∀ᵐ ω ∂P, (D (h ω)).internal U (x, y) < ∞ := by
  obtain ⟨V, hVc, hVk, hVU, hxV, hyV⟩ := PfeAxioms.exists_connected_compact_buffer U hU x y
  obtain ⟨k, F, hk, hk', -, hrep⟩ := Uniqueness.TwoScale.GapChecks.exists_normalized_decomposition hh
  filter_upwards [plane_internal_finite ξ Q hQ D hD P k hk V hVc ⟨x, hxV⟩ ⟨y, hyV⟩ hxy, StrongConfluence.Plane.ae_smooth hD P hk',
    SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P k hk'] with ω h1 h2 h3
  obtain ⟨b, hb⟩ := (hVk.image (F ω).continuous).bddAbove
  have h4 := internal_le_of_weyl (M := PositiveQMetric.LSCMetric.ofPlanar (D (k ω))) (N := PositiveQMetric.LSCMetric.ofPlanar (D (h ω))) h3.1
    (w := fun z => Real.exp (ξ * F ω z)) (Real.continuous_exp.comp (continuous_const.mul (F ω).continuous)) (fun _ => Real.exp_pos _)
    (fun u v => by rw [hrep ω]; exact h2 (F ω) u v) (U := (V : Set ℂ)) (b := Real.exp (ξ * b)) (Real.exp_pos _)
    (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb (mem_image_of_mem _ (subset_closure hz))) (le_of_lt ξ.2))) ⟨x, hxV⟩ ⟨y, hyV⟩
  rw [PositiveQMetric.LSCMetric.ofPlanar_internal, PositiveQMetric.LSCMetric.ofPlanar_internal] at h4
  have h5 : (D (h ω)).internal V (⟨x, hxV⟩, ⟨y, hyV⟩) < ∞ := h4.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
  refine lt_of_le_of_lt ?_ h5
  rw [← PositiveQMetric.LSCMetric.ofPlanar_internal, ← PositiveQMetric.LSCMetric.ofPlanar_internal]
  exact LQGMetric.MetricGeometry.internalEDist_anti (image_mono (subset_closure.trans hVU)) _ _

end ChargeContinuity.CanPl
