import Mathlib.Topology.MetricSpace.HausdorffDistance
import PositiveQMetric.Field.WhiteNoise
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# The literal collapsed-set distance

SV-20.2, Lemma 13.39, paper p. 89, text lines 4720–4723.
The distance is the stated minimum, and the carrier is its separation quotient.
The construction is given for a closed collapsed set, then specialized below
to the annulus. No ambient extended metric is replaced by a finite one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace PositiveQMetric

variable {X : Type*} [MetricSpace X]

/-- The literal distance obtained by allowing travel through the collapsed set. -/
def collapsedDist (F : Set X) (x y : X) : ℝ :=
  min (dist x y) (infDist x F + infDist y F)

theorem collapsedDist_nonneg (F : Set X) (x y : X) : 0 ≤ collapsedDist F x y :=
  le_min dist_nonneg (add_nonneg infDist_nonneg infDist_nonneg)

@[simp] theorem collapsedDist_self (F : Set X) (x : X) : collapsedDist F x x = 0 := by
  simp [collapsedDist, add_nonneg infDist_nonneg infDist_nonneg]

theorem collapsedDist_comm (F : Set X) (x y : X) :
    collapsedDist F x y = collapsedDist F y x := by
  simp only [collapsedDist, dist_comm, add_comm]

/-- The four choices of direct travel and cemetery travel give the triangle
inequality before passing to the quotient. -/
theorem collapsedDist_triangle (F : Set X) (x y z : X) :
    collapsedDist F x z ≤ collapsedDist F x y + collapsedDist F y z := by
  unfold collapsedDist
  simp only [min_add, add_min, le_min_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (min_le_left _ _).trans (dist_triangle x y z)
  · have h := infDist_le_infDist_add_dist (x := z) (y := y) (s := F)
    rw [dist_comm z y] at h
    exact (min_le_right _ _).trans (by linarith)
  · have h := infDist_le_infDist_add_dist (x := x) (y := y) (s := F)
    exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith [infDist_nonneg (x := y) (s := F)])

/-- A separate carrier with precisely the collapsed pseudometric. -/
structure CollapseCarrier (_F : Set X) where
  val : X

instance (F : Set X) : PseudoMetricSpace (CollapseCarrier F) where
  dist x y := collapsedDist F x.val y.val
  dist_self x := collapsedDist_self F x.val
  dist_comm x y := collapsedDist_comm F x.val y.val
  dist_triangle x y z := collapsedDist_triangle F x.val y.val z.val

/-- The separation quotient of the displayed pseudometric, rather than an
unspecified compactification. -/
abbrev CollapsedSpace (F : Set X) := SeparationQuotient (CollapseCarrier F)

/-- The canonical quotient map on the original ambient metric space. -/
def collapseMap (F : Set X) (x : X) : CollapsedSpace F :=
  SeparationQuotient.mk (CollapseCarrier.mk x)

@[simp] theorem collapsed_dist_formula (F : Set X) (x y : X) :
    dist (collapseMap F x) (collapseMap F y) =
      min (dist x y) (infDist x F + infDist y F) := rfl

theorem collapseMap_lipschitz (F : Set X) : LipschitzWith 1 (collapseMap F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [NNReal.coe_one, one_mul, collapsed_dist_formula] using
    (min_le_left (dist x y) (infDist x F + infDist y F))

theorem collapseMap_surjective (F : Set X) : Function.Surjective (collapseMap F) := by
  intro q
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨x.val, rfl⟩

/-- The zero classes are single points outside the closed set, and the entire
closed set. Nonemptiness prevents the `infDist` empty-set convention. -/
theorem collapseMap_eq_iff {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) (x y : X) :
    collapseMap F x = collapseMap F y ↔ x = y ∨ x ∈ F ∧ y ∈ F := by
  rw [← dist_eq_zero, collapsed_dist_formula]
  have hzero : min (dist x y) (infDist x F + infDist y F) = 0 ↔
      dist x y = 0 ∨ infDist x F + infDist y F = 0 := by
    constructor
    · intro h
      rcases le_total (dist x y) (infDist x F + infDist y F) with hle | hle
      · exact Or.inl ((min_eq_left hle).symm.trans h)
      · exact Or.inr ((min_eq_right hle).symm.trans h)
    · rintro (h | h)
      · rw [h, min_eq_left (add_nonneg infDist_nonneg infDist_nonneg)]
      · rw [h, min_eq_right dist_nonneg]
  rw [hzero, dist_eq_zero,
    add_eq_zero_iff_of_nonneg infDist_nonneg infDist_nonneg]
  rw [← hF.mem_iff_infDist_zero hne, ← hF.mem_iff_infDist_zero hne]

/-- Distance to the cemetery point is exactly distance to the collapsed set. -/
theorem collapsed_dist_cemetery {F : Set X} {c : X} (hc : c ∈ F) (x : X) :
    dist (collapseMap F x) (collapseMap F c) = infDist x F := by
  rw [collapsed_dist_formula, infDist_zero_of_mem hc, add_zero]
  exact min_eq_right (infDist_le_dist_of_mem hc)

/-- A compact set of representatives covering the complement and meeting the
collapsed set already covers the entire quotient. -/
theorem isCompact_collapsedSpace {F K : Set X} (hK : IsCompact K)
    (hcover : Fᶜ ⊆ K) (hc : (K ∩ F).Nonempty) :
    IsCompact (univ : Set (CollapsedSpace F)) := by
  obtain ⟨c, hcK, hcF⟩ := hc
  have heq : collapseMap F '' K = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := collapseMap_surjective F q
    by_cases hx : x ∈ F
    · refine ⟨c, hcK, ?_⟩
      apply dist_eq_zero.mp
      rw [collapsed_dist_formula, infDist_zero_of_mem hcF, infDist_zero_of_mem hx]
      simp
    · exact ⟨x, hcover hx, rfl⟩
  rw [← heq]
  exact hK.image (collapseMap_lipschitz F).continuous

/-- On a compact buffer away from the collapsed set the map is an embedding. -/
theorem isEmbedding_collapseMap {F K : Set X} (hF : IsClosed F) (hne : F.Nonempty)
    (hK : IsCompact K) (hKF : Disjoint K F) :
    Topology.IsEmbedding (fun x : K => collapseMap F (x : X)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (collapseMap_lipschitz F).continuous.comp continuous_subtype_val
    |>.isClosedEmbedding (by
      intro x y hxy
      rcases (collapseMap_eq_iff hF hne x y).mp hxy with h | h
      · exact Subtype.ext h
      · exact (Set.disjoint_left.mp hKF x.property h.1).elim) |>.isEmbedding

/-- Uniform quotient convergence of curves in a fixed compact buffer lifts to
uniform ambient convergence. The parameter type and filter are arbitrary. -/
theorem uniform_lift_on_compact_buffer {F K : Set X} (hF : IsClosed F)
    (hne : F.Nonempty) (hK : IsCompact K) (hKF : Disjoint K F)
    {ι A : Type*} {l : Filter ι} {f : ι → A → K} {g : A → K}
    (h : TendstoUniformly (fun n t => collapseMap F (f n t : X))
      (fun t => collapseMap F (g t : X)) l) :
    TendstoUniformly (fun n t => (f n t : X)) (fun t => (g t : X)) l := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun n t => False.elim (by simpa [hKe] using (g t).property)
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt F).continuousOn
  have hδ : 0 < infDist x F := (hF.notMem_iff_infDist_pos hne).mp
    (fun hxF => Set.disjoint_left.mp hKF hxK hxF)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hevent := Metric.tendstoUniformly_iff.mp h (min ε (infDist x F))
    (lt_min hε hδ)
  filter_upwards [hevent] with n hn
  intro t
  have hsmall := hn t
  rw [collapsed_dist_formula] at hsmall
  have hlow : infDist x F ≤ infDist (g t : X) F + infDist (f n t : X) F :=
    (hx (g t).property).trans (le_add_of_nonneg_right infDist_nonneg)
  rcases (min_lt_iff.mp hsmall) with hd | hd
  · exact hd.trans_le (min_le_left _ _)
  · exact False.elim ((not_lt_of_ge hlow) (hd.trans_le (min_le_right _ _)))

#print axioms collapsedDist_triangle
#print axioms collapseMap_eq_iff
#print axioms isCompact_collapsedSpace
#print axioms uniform_lift_on_compact_buffer

end PositiveQMetric

namespace PositiveQMetric

/-- The literal open sup-norm annulus `1 < ‖x‖∞ < 4` of SV-20.2. -/
def s20Annulus (d : ℕ) : Set (Space d) :=
  {x | 1 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < 4}

theorem isOpen_s20Annulus (d : ℕ) : IsOpen (s20Annulus d) :=
  (isOpen_lt continuous_const (PiLp.continuous_ofLp _ _).norm).inter
    (isOpen_lt (PiLp.continuous_ofLp _ _).norm continuous_const)

theorem zero_notMem_s20Annulus (d : ℕ) : (0 : Space d) ∉ s20Annulus d := by
  simp [s20Annulus]

/-- The compact metric space used for the obstacle curves. -/
abbrev CollapsedAnnulus (d : ℕ) := CollapsedSpace (s20Annulus d)ᶜ

/-- The quotient map in the paper, on the unchanged Euclidean ambient carrier. -/
abbrev annulusQuotient {d : ℕ} : Space d → CollapsedAnnulus d :=
  collapseMap (s20Annulus d)ᶜ

@[simp] theorem collapsed_annulus_dist_formula {d : ℕ} (x y : Space d) :
    dist (annulusQuotient x) (annulusQuotient y) =
      min (dist x y) (infDist x (s20Annulus d)ᶜ + infDist y (s20Annulus d)ᶜ) := rfl

@[simp] theorem collapsed_annulus_dist_cemetery {d : ℕ} (x : Space d) :
    dist (annulusQuotient x) (annulusQuotient (0 : Space d)) =
      infDist x (s20Annulus d)ᶜ :=
  collapsed_dist_cemetery (zero_notMem_s20Annulus d) x

/-- A closed sup-norm cube is compact in the Euclidean topology. Its image
covers the entire quotient, since the origin represents every collapsed point. -/
instance compactSpace_collapsedAnnulus (d : ℕ) : CompactSpace (CollapsedAnnulus d) := by
  let K : Set (Space d) := {x | ‖WithLp.ofLp x‖ ≤ 4}
  have hK : IsCompact K := by
    have heq : K = WithLp.toLp 2 '' (Metric.closedBall (0 : Fin d → ℝ) 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx,
          WithLp.toLp_ofLp 2 x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
    rw [heq]
    exact (isCompact_closedBall (0 : Fin d → ℝ) 4).image (PiLp.continuous_toLp _ _)
  apply isCompact_univ_iff.mp
  apply isCompact_collapsedSpace hK
  · intro x hx
    exact (show x ∈ s20Annulus d from by simpa only [compl_compl] using hx).2.le
  · refine ⟨0, ?_, zero_notMem_s20Annulus d⟩
    simp [K]

theorem isEmbedding_annulusQuotient {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ s20Annulus d) :
    Topology.IsEmbedding (fun x : K => annulusQuotient (x : Space d)) :=
  isEmbedding_collapseMap (isOpen_s20Annulus d).isClosed_compl
    ⟨0, zero_notMem_s20Annulus d⟩ hK
    (Set.disjoint_left.mpr fun _ hx hxc => hxc (hKO hx))

theorem uniform_lift_annulus_on_compact_buffer {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    {ι A : Type*} {l : Filter ι} {f : ι → A → K} {g : A → K}
    (h : TendstoUniformly (fun n t => annulusQuotient (f n t : Space d))
      (fun t => annulusQuotient (g t : Space d)) l) :
    TendstoUniformly (fun n t => (f n t : Space d)) (fun t => (g t : Space d)) l :=
  uniform_lift_on_compact_buffer (isOpen_s20Annulus d).isClosed_compl
    ⟨0, zero_notMem_s20Annulus d⟩ hK
    (Set.disjoint_left.mpr fun _ hx hxc => hxc (hKO hx)) h

#print axioms compactSpace_collapsedAnnulus
#print axioms isEmbedding_annulusQuotient
#print axioms uniform_lift_annulus_on_compact_buffer

end PositiveQMetric
