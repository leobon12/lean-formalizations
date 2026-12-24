import SubcriticalLimit.StatementCheckForms
import SubcriticalLimit.StatementCheckMetric
import NonposCharge.Proofs.S14Ax

/-!
# The logarithmic bound on balls gives a finite metric with the Euclidean topology (end of the proof of Theorem A)

**A length metric with the bound (1.2) on every ball need not induce the Euclidean topology.** Example: identify `0` and `∞` in the round sphere `S^d = ℝ^d ∪ {∞}` and pull the quotient length metric back to `ℝ^d`.
It is a continuous finite length metric with the bound, but points which tend to infinity converge to `0`. A curve can leave a ball through infinity, without crossing the sphere. One fact "nothing comes back from infinity" is needed:
* `finite_and_topology`: `D`-convergence implies Euclidean convergence (`Continuous D.toExtMetric.val`), a theorem for strong metrics (`NonposCharge.Proofs.axioms_locallyRegular`);
* `finite_and_topology_of_bounded`: each point has one `D`-ball of positive radius which is bounded; by `topology_iff_bounded` this is also necessary.
With it, the length property is not used. `ae_finite_and_topology` is the form for `A17Topology`: for a strong metric the bound alone is enough, almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace SubcriticalLimit.A17

variable {d : ℕ}

/-- `C (log(1/r))^{-θ} → 0` as `r ↓ 0`. -/
theorem tendsto_modulus {θ : ℝ} (hθ : 0 < θ) (C : ℝ) : Tendsto (fun r : ℝ => ENNReal.ofReal (C * Real.log (1 / r) ^ (-θ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h2 := ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop hθ).comp h1).const_mul C)
  simpa using h2

/-- The bound makes the identity from the Euclidean space to the metric space continuous. -/
theorem continuous_pt {D : LSCMetric (Space d)} {θ : ℝ} (hθ : 0 < θ)
    (hD : ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) :
    Continuous (X := Space d) D.toExtMetric.pt := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨R, hR⟩ := exists_nat_ge (‖x‖ + 1)
  obtain ⟨C, hC⟩ := hD R
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := (tendsto_modulus hθ C).eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hδ : (0 : ℝ) < δ := hδ
  filter_upwards [Metric.ball_mem_nhds x (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
  rw [mem_ball_iff_norm'] at hy
  change D (y, x) < ε
  rw [show D (y, x) = D (x, y) from D.toExtMetric.comm y x]
  rcases eq_or_ne x y with rfl | hxy
  · rw [show D (x, x) = 0 from D.toExtMetric.self x]; exact hε
  · have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have h3 := hy.trans_le (min_le_right _ _)
    have h4 : ‖y‖ ≤ R := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this; linarith
    exact (hC x y (by linarith) h4 h0 h3.le).trans_lt (h2 ⟨h0, hy.trans_le (min_le_left _ _)⟩)

/-- Finiteness: the set of points at finite distance from `x` is open and closed. -/
theorem finite_of_continuous_pt {D : LSCMetric (Space d)} (hD : Continuous (X := Space d) D.toExtMetric.pt) (x y : Space d) : D (x, y) < ∞ := by
  have h1 : ∀ z : Space d, ∀ᶠ w in 𝓝 z, D (z, w) < ∞ := fun z => by
    filter_upwards [EMetric.tendsto_nhds.1 hD.continuousAt 1 one_pos] with w hw
    exact (show D (z, w) < 1 from (D.toExtMetric.comm z w).trans_lt hw).trans ENNReal.one_lt_top
  have h2 : IsClopen {w : Space d | D (x, w) < ∞} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_), isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · filter_upwards [h1 z] with w hw hxw
      exact hz ((D.toExtMetric.triangle x w z).trans_lt (ENNReal.add_lt_top.2 ⟨hxw, (D.toExtMetric.comm w z).trans_lt hw⟩))
    · filter_upwards [h1 z] with w hw
      exact (D.toExtMetric.triangle x z w).trans_lt (ENNReal.add_lt_top.2 ⟨hz, hw⟩)
  have h3 := h2.eq_univ ⟨x, show D (x, x) < ∞ from (D.toExtMetric.self x).trans_lt ENNReal.zero_lt_top⟩
  exact h3.ge (mem_univ y)

/-- The two topologies agree if both identities are continuous. -/
theorem induces_of_continuous {D : LSCMetric (Space d)} (h1 : Continuous (X := Space d) D.toExtMetric.pt) (h2 : Continuous D.toExtMetric.val) : InducesEuclideanTopology D := by
  refine (ST.inducesEuclideanTopology_iff D).2 (le_antisymm ?_ (continuous_iff_le_induced.1 h1))
  have h3 := induced_mono (g := (D.toExtMetric.pt : Space d → D.toExtMetric.Space)) (continuous_iff_le_induced.1 h2)
  rw [induced_compose] at h3
  exact h3.trans_eq induced_id

/-- If each point has a bounded `D`-ball of positive radius, `D`-convergence implies Euclidean convergence; only the lower semicontinuity of `D` is used. -/
theorem continuous_val_of_bounded {D : LSCMetric (Space d)} (hb : ∀ x : Space d, ∃ r : ℝ≥0∞, 0 < r ∧ Bornology.IsBounded {y | D (x, y) < r}) : Continuous D.toExtMetric.val := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, hbr⟩ := hb x
  suffices h : ∃ s : ℝ≥0∞, 0 < s ∧ ∀ y : Space d, D (x, y) < s → dist y x < ε by
    obtain ⟨s, hs, h⟩ := h
    filter_upwards [Metric.eball_mem_nhds x hs] with y hy
    exact h y ((D.toExtMetric.comm x y).trans_lt hy)
  let K : Set (Space d) := closure {y | D (x, y) < r} \ Metric.ball x ε
  have hK : IsCompact K := hbr.isCompact_closure.diff Metric.isOpen_ball
  have hsub : ∀ y : Space d, D (x, y) < r → ¬ dist y x < ε → y ∈ K := fun y h1 h2 => ⟨subset_closure h1, h2⟩
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact ⟨r, hr, fun y hy => by_contra fun hn => by simpa [h0] using hsub y hy hn⟩
  · have hl : LowerSemicontinuousOn (fun y : Space d => D (x, y)) K := (D.lowerSemicontinuous.comp (Continuous.prodMk_right (X := Space d) (Y := Space d) x)).lowerSemicontinuousOn K
    obtain ⟨z, hz, hmin⟩ := hl.exists_isMinOn h0 hK
    have hz0 : 0 < D (x, z) := pos_iff_ne_zero.2 fun h => by
      obtain rfl := (D.toExtMetric.eq_zero_iff x z).1 h
      exact hz.2 (Metric.mem_ball_self hε)
    exact ⟨min r (D (x, z)), lt_min hr hz0, fun y hy => by_contra fun hn =>
      ((hmin (hsub y (hy.trans_le (min_le_left _ _)) hn)).trans_lt (hy.trans_le (min_le_right _ _))).false⟩

/-- **`A17Topology`.** If `D` satisfies the logarithmic bound for one `θ > 0` on every ball and `D`-convergence implies Euclidean convergence, then `D` is finite and induces the Euclidean topology. -/
theorem finite_and_topology {D : LSCMetric (Space d)} (hreg : Continuous D.toExtMetric.val) {θ : ℝ} (hθ : 0 < θ)
    (hD : ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) :
    (∀ x y : Space d, D (x, y) < ∞) ∧ InducesEuclideanTopology D :=
  have h := continuous_pt hθ hD
  ⟨finite_of_continuous_pt h, induces_of_continuous h hreg⟩

/-- The same with a bounded `D`-ball at each point. -/
theorem finite_and_topology_of_bounded {D : LSCMetric (Space d)} (hb : ∀ x : Space d, ∃ r : ℝ≥0∞, 0 < r ∧ Bornology.IsBounded {y | D (x, y) < r}) {θ : ℝ} (hθ : 0 < θ)
    (hD : ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) :
    (∀ x y : Space d, D (x, y) < ∞) ∧ InducesEuclideanTopology D :=
  finite_and_topology (continuous_val_of_bounded hb) hθ hD

/-- The additional hypothesis is necessary: under the bound, `D` induces the Euclidean topology if and only if each point has a bounded `D`-ball. -/
theorem topology_iff_bounded {D : LSCMetric (Space d)} {θ : ℝ} (hθ : 0 < θ)
    (hD : ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) :
    InducesEuclideanTopology D ↔ ∀ x : Space d, ∃ r : ℝ≥0∞, 0 < r ∧ Bornology.IsBounded {y | D (x, y) < r} := by
  refine ⟨fun h x => ?_, fun hb => (finite_and_topology_of_bounded hb hθ hD).2⟩
  obtain ⟨r, hr, hs⟩ := (h (Metric.ball x 1)).1 Metric.isOpen_ball x (Metric.mem_ball_self one_pos)
  exact ⟨r, hr, Metric.isBounded_ball.subset hs⟩

/-- **The form for `A17Topology`.** For a strong metric (any `ζ > 0`, any charge), almost surely: if the bound holds on every ball for some `θ > 0`, then `D_h` is finite and induces the Euclidean topology. -/
theorem ae_finite_and_topology (hd : 3 ≤ d) {ζ q : ℝ} (hζ : 0 < ζ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ, 0 < θ →
      (∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D (h ω) (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) →
      (∀ x y : Space d, D (h ω) (x, y) < ∞) ∧ InducesEuclideanTopology (D (h ω)) := by
  filter_upwards [NonposCharge.Proofs.axioms_locallyRegular hd hζ hD.strong P h (ST.isLGFPlusCont hh)] with ω hω θ hθ hb
  exact finite_and_topology hω.continuous_val hθ hb

end SubcriticalLimit.A17
