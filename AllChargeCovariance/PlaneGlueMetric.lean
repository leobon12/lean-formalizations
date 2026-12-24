import AllChargeCovariance.PlaneInternal

/-!
# The metric glued from compatible local metrics (every dimension)

`U` is covered by open sets `B i ⊆ C i ⊆ U`; on `C i` lives the internal metric of an extended metric `D i` of the whole space, whose topology is finer than the
ambient one; `D i` and `D j` have the same internal metric on `C i ∩ C j`. No finiteness, no connectedness, no lower semicontinuity.

* `glueMet`: the metric `d` on `U` glued from the internal metrics of the `C i`; it separates points.
* `continuous_val_glueMet`: its topology is finer than the ambient one, so its curves are continuous.
* `isLength_glueMet`: it is a length metric.
* `intDist_glueMet`: for `S ⊆ B i` its internal metric on `S` is the one of `D i`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open PositiveQMetric LQGMetric.MetricGeometry

namespace AllChargeCovariance.Plane

theorem extOn_tri {X : Type*} {W : Set X} {m : W × W → ℝ≥0∞} (h : ∀ x y z, m (x, z) ≤ m (x, y) + m (y, z)) : Tri (extOn m) := by
  intro x y z
  by_cases h1 : extOn m x y = ∞
  · rw [h1]; simp
  by_cases h2 : extOn m y z = ∞
  · rw [h2]; simp
  obtain ⟨hx, hy⟩ := extOn_ne_top h1
  obtain ⟨_, hz⟩ := extOn_ne_top h2
  rw [extOn_of_mem m hx hz, extOn_of_mem m hx hy, extOn_of_mem m hy hz]
  exact h _ _ _

/-- Compatible local metrics on a cover. -/
structure GlueData {E : Type*} [MetricSpace E] {ι : Type*} (U : Set E) (B C : ι → Set E) (D : ι → ExtMetric E) : Prop where
  isOpen : ∀ i, IsOpen (B i)
  sub : ∀ i, B i ⊆ C i
  subU : ∀ i, C i ⊆ U
  cover : U ⊆ ⋃ i, B i
  cont : ∀ i, Continuous (D i).val
  compat : ∀ i j x y, intDist (D i) (C i ∩ C j) x y = intDist (D j) (C i ∩ C j) x y

namespace GlueData
variable {E : Type*} [MetricSpace E] {ι : Type*} {U : Set E} {B C : ι → Set E} {D : ι → ExtMetric E}

/-- **The glued metric controls the local one near every point.** -/
theorem key (H : GlueData U B C D) (i : ι) {x : E} (hx : x ∈ B i) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ z, glue (fun i => intDist (D i) (C i)) x z < δ →
      dist z x ≤ r ∧ intDist (D i) (C i) x z ≤ glue (fun i => intDist (D i) (C i)) x z := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((H.isOpen i).mem_nhds hx)
  let r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  have hsub : Metric.closedBall x r' ⊆ B i := (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hball
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ z, D i (x, z) < δ → dist z x < r' := by
    have h1 := (H.cont i).continuousAt (x := (D i).pt x) (Metric.ball_mem_nhds _ hr')
    obtain ⟨δ, hδ, h2⟩ := EMetric.mem_nhds_iff.1 h1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have h3 : (D i).pt z ∈ Metric.eball ((D i).pt x) δ := by
      rw [Metric.mem_eball, edist_comm]; exact hz
    exact h2 h3
  let m := intDist (D i) (C i)
  let u : E → ℝ≥0∞ := fun z => min δ (m x z)
  have hm : ∀ z, m x z < δ → dist z x < r' := fun z hz => hδr z ((le_intDist_self (D i) (C i) x z).trans_lt hz)
  have hE : Tri fun a b => u b - u a := fun a b c => by
    simp only
    rw [add_comm]
    exact tsub_le_tsub_add_tsub
  have hle : ∀ j a b, u b - u a ≤ intDist (D j) (C j) a b := by
    intro j a b
    refine le_intDist_of_cover (E := fun a b => u b - u a) (curvesCont_of_continuous (H.cont j) _) (T := fun b : Bool => if b then B i else (Metric.closedBall x r')ᶜ)
      (fun b => by cases b <;> simp [H.isOpen i, Metric.isClosed_closedBall.isOpen_compl]) (fun z _ => ?_) hE (fun b => ?_) a b
    · by_cases hz : z ∈ Metric.closedBall x r'
      · exact mem_iUnion.2 ⟨true, by simpa using hsub hz⟩
      · exact mem_iUnion.2 ⟨false, by simpa using hz⟩
    · cases b with
      | true =>
        simp only [ite_true]
        intro a ha b hb
        have hT : C j ∩ B i ⊆ C i ∩ C j := fun z hz => ⟨H.sub i hz.2, hz.1⟩
        have h1 : m a b ≤ intDist (D j) (C j ∩ B i) a b := by
          rw [← intDist_congr_subset hT fun x _ z _ => H.compat i j x z]
          exact intDist_anti (D i) (fun z hz => H.sub i hz.2) a b
        rw [tsub_le_iff_left]
        have h2 : m x b ≤ m x a + m a b := intDist_tri (D i) (C i) x a b
        rcases le_total δ (m x a) with h | h
        · simp only [u, min_eq_left h]; exact (min_le_left _ _).trans le_self_add
        · simp only [u, min_eq_right h]; exact (min_le_right _ _).trans (h2.trans (add_le_add le_rfl h1))
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        intro a ha b hb
        have h1 : ∀ z, z ∉ Metric.closedBall x r' → u z = δ := fun z hz => min_eq_left (le_of_not_gt fun h => hz (Metric.mem_closedBall.2 (hm z h).le))
        rw [h1 a ha.2, h1 b hb.2, tsub_self]
        exact bot_le
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have h1 : u z - u x ≤ glue (fun i => intDist (D i) (C i)) x z := le_glue hE hle x z
  have h2 : u x = 0 := by
    simp only [u, m, intDist_self (D i) (H.sub i hx)]
    exact min_eq_right bot_le
  rw [h2, tsub_zero] at h1
  have h3 : m x z < δ := by
    by_contra h
    exact absurd (h1.trans_lt hz) (by simp only [u, min_eq_left (not_lt.1 h), lt_irrefl, not_false_iff])
  exact ⟨(hm z h3).le.trans (min_le_left _ _), (min_eq_right h3.le).ge.trans h1⟩

theorem glue_eq_zero (H : GlueData U B C D) {x y : E} (hx : x ∈ U) (h : glue (fun i => intDist (D i) (C i)) x y = 0) : x = y := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (H.cover hx)
  obtain ⟨δ, hδ, h1⟩ := H.key i hi one_pos
  have h2 := (h1 y (by rw [h]; exact hδ)).2
  rw [h] at h2
  exact ((D i).eq_zero_iff _ _).1 (le_antisymm ((le_intDist_self _ _ _ _).trans h2) bot_le)

theorem glue_zero (H : GlueData U B C D) {x : E} (hx : x ∈ U) : glue (fun i => intDist (D i) (C i)) x x = 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (H.cover hx)
  exact glue_self (M := fun i => intDist (D i) (C i)) (i := i) (intDist_self (D i) (H.sub i hi))

theorem isExtMetric_glue (H : GlueData U B C D) :
    SupercriticalLQGUniqueness.IsExtMetric fun p : U × U => glue (fun i => intDist (D i) (C i)) p.1 p.2 :=
  ⟨fun x => H.glue_zero x.2, fun x _ h => Subtype.ext (H.glue_eq_zero x.2 h),
    fun x y => glue_comm (M := fun i => intDist (D i) (C i)) (fun i a b => intDist_comm (D i) (C i) a b) x y,
    fun x y z => glue_tri (fun i => intDist (D i) (C i)) x y z⟩

/-- **The glued metric** on `U`. -/
def glueMet (H : GlueData U B C D) : ExtMetric U := ⟨fun p => glue (fun i => intDist (D i) (C i)) p.1 p.2, H.isExtMetric_glue⟩

theorem glueMet_apply (H : GlueData U B C D) (p : U × U) : H.glueMet p = glue (fun i => intDist (D i) (C i)) p.1 p.2 := rfl

theorem continuous_val_glueMet (H : GlueData U B C D) : Continuous H.glueMet.val := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun r hr => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (H.cover (H.glueMet.val x).2)
  obtain ⟨δ, hδ, h1⟩ := H.key i hi hr
  filter_upwards [Metric.eball_mem_nhds x hδ] with z hz
  have h2 : H.glueMet (H.glueMet.val x, H.glueMet.val z) < δ := by
    rw [Metric.mem_eball, edist_comm] at hz; exact hz
  exact (h1 _ h2).1

/-- The glued metric is at most the local ones, also for internal distances. -/
theorem intDist_glueMet_le (H : GlueData U B C D) (i : ι) {S : Set E} (hS : S ⊆ C i) (x y : U) :
    intDist H.glueMet {z : U | (z : E) ∈ S} x y ≤ intDist (D i) S x y := by
  classical
  let e : E → U := fun z => if h : z ∈ U then ⟨z, h⟩ else x
  have he : ∀ z (h : z ∈ U), e z = ⟨z, h⟩ := fun z h => dite_eq_left h
  have h := intDist_le_of_intDist_le (D := D i) (D' := H.glueMet) (S := C i) (T := S) (T' := {z : U | (z : E) ∈ S}) hS e
    (fun z hz => by rw [he z (H.subU i (hS hz))]; exact hz)
    (fun a ha b hb => by rw [he a (H.subU i ha), he b (H.subU i hb)]; exact glue_le (fun i => intDist (D i) (C i)) i a b) x y
  rwa [he x x.2, he y y.2] at h

theorem isLength_glueMet (H : GlueData U B C D) : H.glueMet.IsLength := by
  refine isLength_of_intDist fun x y => ?_
  have h1 : Tri (extOn fun p : U × U => intDist H.glueMet univ p.1 p.2) := extOn_tri fun a b c => intDist_tri _ _ a b c
  have h2 := le_glue h1 (M := fun i => intDist (D i) (C i)) (fun i a b => ?_) x y
  · rwa [extOn_of_mem _ x.2 y.2] at h2
  · by_cases h : intDist (D i) (C i) a b = ∞
    · rw [h]; exact le_top
    · obtain ⟨ha, hb⟩ := mem_of_intDist_ne_top _ h
      rw [extOn_of_mem _ (H.subU i ha) (H.subU i hb)]
      exact (intDist_anti _ (subset_univ _) _ _).trans (H.intDist_glueMet_le i Subset.rfl ⟨a, H.subU i ha⟩ ⟨b, H.subU i hb⟩)

/-- **The glued metric has the prescribed internal metrics.** -/
theorem intDist_glueMet (H : GlueData U B C D) (i : ι) {S : Set E} (hS : S ⊆ B i) (x y : U) :
    intDist H.glueMet {z : U | (z : E) ∈ S} x y = intDist (D i) S x y := by
  refine le_antisymm (H.intDist_glueMet_le i (hS.trans (H.sub i)) x y) ?_
  refine intDist_le_of_locally (D := H.glueMet) (D' := D i) (Subtype.val : U → E) (fun z hz => hz) (fun a ha => ?_) x y
  obtain ⟨δ, hδ, h1⟩ := H.key i (hS ha) one_pos
  exact ⟨δ, hδ, fun z _ hz => (le_intDist_self _ _ _ _).trans (h1 z hz).2⟩

end GlueData
end AllChargeCovariance.Plane
