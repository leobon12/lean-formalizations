import PositiveQMetric.S12.LocalArray
import HigherDimLQGMetric.Field.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Locality of the buffered distributional formula

SV-12.21, Proposition 12.18, paper pp. 50–51, text lines 2682–2700.
Compact mollifier support and strict buffer containment give eventual
prelimit locality. The countable outer infimum of lower/upper limits
therefore depends only on the input distribution restricted to the open set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace PositiveQMetric

/-- Compact mollifier tests have the literal scaled support bound. -/
theorem mollifierTest_tsupport_subset_closedBall {d : ℕ} (ρ : Mollifier d)
    (ε : Scale) (x : Space d) {R : ℝ}
    (hR : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ R) :
    tsupport (mollifierTest ρ ε x : Space d → ℝ) ⊆ closedBall x (ε.1 * R) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hn : ρ.1 (ε.1⁻¹ • (x - y)) ≠ 0 := by
    intro hz
    exact hy (by simp [mollifierTest_apply, hz])
  have hb := hR _ (subset_tsupport _ hn)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ε.2.le)] at hb
  have hm := mul_le_mul_of_nonneg_left hb ε.2.le
  simp only [← mul_assoc, mul_inv_cancel₀ ε.2.ne', one_mul] at hm
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact hm

/-- Equality of input restrictions gives eventual equality of the mollified
fields uniformly over a fixed compact subset of the open determining set. -/
theorem eventually_mollify_eqOn_of_restrict_eq {d : ℕ} (ρ : Mollifier d)
    (ε : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) {K : Set (Space d)}
    (hK : IsCompact K) (hKU : K ⊆ U) {g g' : Distribution d}
    (hgg : HigherDimLQGMetric.restrictTo U g = HigherDimLQGMetric.restrictTo U g') :
    ∀ᶠ n in atTop, EqOn (mollify ρ (ε n) g) (mollify ρ (ε n) g') K := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp
    ρ.1.hasCompactSupport.isCompact.isBounded
  have hR' : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ R := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hR hz
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  have hev : ∀ᶠ n in atTop, (ε n).1 * R < δ :=
    ((hε.mul_const R).congr' (Eventually.of_forall fun _ => rfl)).eventually
      (by simpa using (gt_mem_nhds hδ))
  filter_upwards [hev] with n hn x hx
  apply (HigherDimLQGMetric.restrictTo_eq_restrictTo_iff U).mp hgg
  intro y hy
  apply hδU
  apply mem_thickening_iff.mpr
  refine ⟨x, hx, ?_⟩
  exact (mollifierTest_tsupport_subset_closedBall ρ (ε n) x hR' hy).trans_lt hn

/-- The actual LFPP path infimum uses only the field inside its constraint. -/
theorem weightedDistanceIn_congr_on {d : ℕ} (ξ : ℝ) {φ ψ : Space d → ℝ}
    {V : Set (Space d)} (h : EqOn φ ψ V) (x y : Space d) :
    weightedDistanceIn ξ φ V x y = weightedDistanceIn ξ ψ V x y := by
  unfold weightedDistanceIn HigherDimLQGMetric.fieldDistIn
  apply iInf_congr
  intro P
  unfold HigherDimLQGMetric.lfppLen
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [h (P.2.2 ht)]

/-- Every raw buffer coordinate is eventually determined by the restriction
to the larger open set, including endpoint values of infinity. -/
theorem eventually_lfpp_buffer_eq_of_restrict_eq {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) (V : RationalPolycube d)
    (hVU : closure V.openSet ⊆ U) {g g' : Distribution d}
    (hgg : HigherDimLQGMetric.restrictTo U g = HigherDimLQGMetric.restrictTo U g')
    (x y : Space d) :
    ∀ᶠ n in atTop, lfppDistanceIn ξ ρ (ε n) g V.openSet x y =
      lfppDistanceIn ξ ρ (ε n) g' V.openSet x y := by
  filter_upwards [eventually_mollify_eqOn_of_restrict_eq ρ ε hε U
    V.isCompact_closure hVU hgg] with n hn
  exact weightedDistanceIn_congr_on ξ (hn.mono subset_closure) x y

/-- SV-12.21: the literal local array depends only on the restriction of
the distribution to `U`, on every input distribution. -/
theorem bufferedLFPPArray_eq_of_restrict_eq (d : Dimension) (ξ : ℝ)
    (ρ : Mollifier d.1) (ε : ℕ → Scale)
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d.1)) (p q : Fin d.1 → ℚ)
    {g g' : Distribution d.1}
    (hgg : HigherDimLQGMetric.restrictTo U g = HigherDimLQGMetric.restrictTo U g') :
    bufferedLFPPArray d ξ ρ ε U p q g = bufferedLFPPArray d ξ ρ ε U p q g' := by
  unfold bufferedLFPPArray
  apply iInf_congr
  intro V
  apply Filter.limsup_congr
  filter_upwards [eventually_lfpp_buffer_eq_of_restrict_eq ξ ρ ε hε U V.1 V.2.2.2.2
    hgg (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q)] with n hn
  rw [hn]

end PositiveQMetric

#print axioms PositiveQMetric.bufferedLFPPArray_eq_of_restrict_eq
