import SubcriticalLimit.StatementDefs

/-!
# Tests of `StatementDefs.lean`: the topology, the supremum, the modulus

* `inducesEuclideanTopology_iff`: `InducesEuclideanTopology D` says that the topology of the metric space `(ℝ^d, D)` is the Euclidean one.
* `tendsto_supDiff_iff`: `supDiff K (M i) N → 0` is uniform convergence of the distance functions on `K × K`.
* `euclid_hasCriticalTopology`: the Euclidean metric has all properties of `HasCriticalTopology`, so the structure is not contradictory, whatever `zetaC d` is.
* `not_hasCriticalTopology_discrete`: the metric with all distances `∞` has not.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.ST

variable {d : ℕ}

theorem inducesEuclideanTopology_iff (D : LSCMetric (Space d)) :
    InducesEuclideanTopology D ↔ TopologicalSpace.induced D.toExtMetric.pt inferInstance = (inferInstance : TopologicalSpace (Space d)) := by
  have key : ∀ U : Set (Space d), IsOpen[TopologicalSpace.induced D.toExtMetric.pt inferInstance] U ↔ ∀ x ∈ U, ∃ r : ℝ≥0∞, 0 < r ∧ {y | D (x, y) < r} ⊆ U := fun U => by
    have h1 : IsOpen[TopologicalSpace.induced D.toExtMetric.pt inferInstance] U ↔ IsOpen (X := D.toExtMetric.Space) U :=
      ⟨fun ⟨V, hV, h⟩ => h ▸ hV, fun h => ⟨U, h, rfl⟩⟩
    refine h1.trans ((EMetric.isOpen_iff (α := D.toExtMetric.Space)).trans ?_)
    refine forall₂_congr fun x _ => exists_congr fun r => and_congr_right fun _ => ?_
    have h2 : Metric.eball (α := D.toExtMetric.Space) x r = {y | D (x, y) < r} := by
      ext y; exact ⟨fun h => (D.toExtMetric.comm x y).trans_lt h, fun h => (D.toExtMetric.comm y x).trans_lt h⟩
    rw [h2]; rfl
  constructor
  · intro h
    exact TopologicalSpace.ext_iff.2 fun U => (key U).trans (h U).symm
  · intro h U
    rw [← key U, h]

theorem tendsto_supDiff_iff {ι : Type*} {l : Filter ι} (K : Set (Space d)) (M : ι → ContMetric d) (N : ContMetric d) :
    Tendsto (fun i => supDiff K (M i) N) l (𝓝 0) ↔ TendstoUniformlyOn (fun i p => (M i).1 p) (fun p => N.1 p) l (K ×ˢ K) := by
  have h1 : ∀ (M : ContMetric d) (e : ℝ≥0∞), supDiff K M N ≤ e ↔ ∀ p ∈ K ×ˢ K, edist (M.1 p) (N.1 p) ≤ e := fun M e => by
    simp only [supDiff, iSup_le_iff, mem_prod, Prod.forall, edist_dist, Real.dist_eq]
    exact ⟨fun h x y hp => h x hp.1 y hp.2, fun h x hx y hy => h x y ⟨hx, hy⟩⟩
  rw [ENNReal.tendsto_nhds_zero, EMetric.tendstoUniformlyOn_iff]
  constructor
  · intro h e he
    obtain ⟨e', h0, h2⟩ := exists_between he
    filter_upwards [h e' h0] with i hi p hp
    rw [edist_comm]; exact ((h1 _ _).1 hi p hp).trans_lt h2
  · intro h e he
    filter_upwards [h e he] with i hi
    exact (h1 _ _).2 fun p hp => by rw [edist_comm]; exact (hi p hp).le

/-- The Euclidean metric. -/
def euclidLSC (d : ℕ) : LSCMetric (Space d) :=
  ⟨fun p => edist p.1 p.2, ⟨fun x => edist_self x, fun _ _ h => eq_of_edist_eq_zero h, fun x y => edist_comm x y, fun x y z => edist_triangle x y z⟩, continuous_edist.lowerSemicontinuous⟩

/-- `r ≤ θ^θ (log(1/r))^{-θ}` for `0 < r ≤ 1/2`. -/
theorem le_logModulus {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hr2 : r ≤ 1 / 2) : r ≤ θ ^ θ * Real.log (1 / r) ^ (-θ) := by
  have h1 : 1 < 1 / r := by rw [lt_div_iff₀ hr]; linarith
  have hl : 0 < Real.log (1 / r) := Real.log_pos h1
  have h2 : Real.log (1 / r) ≤ θ * (1 / r) ^ (1 / θ) := by
    have h := Real.log_le_rpow_div (x := 1 / r) (by positivity) (one_div_pos.2 hθ)
    rwa [div_div_eq_mul_div, div_one, mul_comm] at h
  have h3 : Real.log (1 / r) ^ θ ≤ θ ^ θ * (1 / r) := by
    have h := Real.rpow_le_rpow hl.le h2 hθ.le
    rwa [Real.mul_rpow hθ.le (by positivity), ← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one] at h
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
  calc r * Real.log (1 / r) ^ θ ≤ r * (θ ^ θ * (1 / r)) := mul_le_mul_of_nonneg_left h3 hr.le
    _ = θ ^ θ := by field_simp

/-- **`HasCriticalTopology` can be satisfied.** -/
theorem euclid_hasCriticalTopology (hd : 0 < d) : HasCriticalTopology (euclidLSC d) where
  finite x y := edist_lt_top x y
  topology U := by
    rw [EMetric.isOpen_iff]
    refine forall₂_congr fun x _ => exists_congr fun r => and_congr_right fun _ => ?_
    have h : Metric.eball x r = {y | euclidLSC d (x, y) < r} := by ext y; exact ⟨fun h => (edist_comm x y).trans_lt h, fun h => (edist_comm y x).trans_lt h⟩
    rw [h]
  modulus K _ θ hθ := ⟨θ ^ θ, fun x _ y _ h0 h1 => by
    change edist x y ≤ _
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (le_logModulus hθ.1 h0 h1)⟩
  no_singular x h := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨y, hy⟩ := exists_ne x
    exact (edist_lt_top x y).ne (h y hy)

/-- The metric with all distances `∞` between different points. -/
def discreteLSC (d : ℕ) : LSCMetric (Space d) := by
  classical
  refine ⟨fun p => if p.1 = p.2 then 0 else ∞, ⟨fun x => ite_eq_left rfl, fun x y h => by_contra fun hne => by simp [hne] at h, fun x y => by simp only [eq_comm], fun x y z => ?_⟩, ?_⟩
  · by_cases h1 : x = y
    · subst h1; simp
    · simp [h1]
  · intro p e he
    by_cases h : p.1 = p.2
    · simp [h] at he
    · filter_upwards [(isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds h] with q hq
      have hq' : ¬ q.1 = q.2 := hq
      simp only [h, ite_false] at he
      simpa only [hq', ite_false] using he

theorem not_hasCriticalTopology_discrete (hd : 0 < d) : ¬ HasCriticalTopology (discreteLSC d) := fun h => by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : Space d)
  refine h.no_singular 0 fun z hz => ?_
  change (if (0 : Space d) = z then (0 : ℝ≥0∞) else ∞) = ∞
  rw [ite_eq_right hz.symm]

end SubcriticalLimit.ST
