import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Paths.Measurable
import HigherDimLQGMetric.DGZ.Functionals

/-!
# Rational coordinate cubes for §12.5

SV-12.1 of `blueprint/SV-12.md`; paper Proposition 12.11 and its buffered
reconstruction (12.7), text lines 2409–2438. Cubes are the existing open
coordinate cubes, not balls for the Euclidean norm. Their countable codes
use the existing canonical embedding `HigherDimLFPP.ratPt`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric

namespace PositiveQMetric

/-- A rational center and a strictly positive rational coordinate radius. -/
abbrev RationalCube (d : ℕ) := (Fin d → ℚ) × {r : ℚ // 0 < r}

namespace RationalCube
variable {d : ℕ}

/-- Interpret a cube code using the library's coordinate cube. -/
def openSet (c : RationalCube d) : Set (Space d) :=
  HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt c.1) c.2.1

/-- The corresponding closed coordinate cube. -/
def closedSet (c : RationalCube d) : Set (Space d) :=
  HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt c.1) c.2.1

theorem isOpen (c : RationalCube d) : IsOpen c.openSet :=
  HigherDimLFPP.DGZ.isOpen_obox _ _

theorem isCompact_closedSet (c : RationalCube d) : IsCompact c.closedSet :=
  HigherDimLQGMetric.DGZ.isCompact_cbox _ _

theorem closure_subset_closedSet (c : RationalCube d) : closure c.openSet ⊆ c.closedSet :=
  closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox _ _)
    (HigherDimLFPP.DGZ.isClosed_cbox _ _)

theorem isCompact_closure (c : RationalCube d) : IsCompact (closure c.openSet) :=
  c.isCompact_closedSet.of_isClosed_subset isClosed_closure c.closure_subset_closedSet

theorem isBounded (c : RationalCube d) : Bornology.IsBounded c.openSet :=
  c.isCompact_closedSet.isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)

theorem center_mem (c : RationalCube d) : HigherDimLFPP.ratPt c.1 ∈ c.openSet :=
  HigherDimLFPP.DGZ.mem_obox_self _ (by exact_mod_cast c.2.2)

theorem isConnected (c : RationalCube d) : IsConnected c.openSet :=
  (HigherDimLFPP.DGZ.convex_obox _ _).isConnected ⟨_, c.center_mem⟩

/-- The closed positive-radius cube is exactly the closure of its open cube. -/
theorem closure_openSet_eq_closedSet (c : RationalCube d) :
    closure c.openSet = c.closedSet := by
  let a := HigherDimLFPP.ratPt c.1
  let r : ℝ := c.2.1
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hr : 0 < r := by
    change 0 < (c.2.1 : ℝ)
    exact_mod_cast c.2.2
  have hopen : c.openSet = e ⁻¹' pi univ (fun i => Ioo (a i - r) (a i + r)) := by
    ext z
    change (∀ i, |z i - a i| < r) ↔ ∀ i ∈ univ, (e z) i ∈ Ioo (a i - r) (a i + r)
    simp only [mem_univ, true_implies, mem_Ioo]
    apply forall_congr' fun i => ?_
    change |z i - a i| < r ↔ a i - r < z i ∧ z i < a i + r
    rw [abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hopen, ← e.preimage_closure, closure_pi_set]
  ext z
  simp only [mem_preimage, mem_pi, mem_univ, true_implies]
  change (∀ i, (e z) i ∈ closure (Ioo (a i - r) (a i + r))) ↔
    ∀ i, |z i - a i| ≤ r
  apply forall_congr' fun i => ?_
  rw [closure_Ioo (show a i - r ≠ a i + r by linarith)]
  change (a i - r ≤ z i ∧ z i ≤ a i + r) ↔ |z i - a i| ≤ r
  rw [abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The closed code always represents a nonempty cube. -/
theorem closedSet_nonempty (c : RationalCube d) : c.closedSet.Nonempty :=
  ⟨_, c.closure_subset_closedSet (subset_closure c.center_mem)⟩

end RationalCube

/-- SV-12.1: every open neighborhood contains the closure of a rational
coordinate cube whose interior contains the specified point. -/
theorem exists_rationalCube {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) {x : Space d} (hx : x ∈ U) :
    ∃ c : RationalCube d, x ∈ c.openSet ∧ closure c.openSet ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hs : 0 < Real.sqrt d + 1 := by positivity
  obtain ⟨r, hr, hre⟩ := exists_rat_btwn (div_pos hε hs)
  obtain ⟨q, hq⟩ := HigherDimLFPP.denseRange_ratPt.exists_dist_lt x hr
  let c : RationalCube d := ⟨q, ⟨r, by exact_mod_cast hr⟩⟩
  have hxc : x ∈ c.openSet := by
    intro i
    have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (x - HigherDimLFPP.ratPt q) i
    have hi' : |x i - HigherDimLFPP.ratPt q i| ≤ dist x (HigherDimLFPP.ratPt q) := by
      simpa only [PiLp.sub_apply, dist_eq_norm] using hi
    exact hi'.trans_lt hq
  refine ⟨c, hxc, fun y hy => hball ?_⟩
  have hyc : y ∈ c.closedSet := c.closure_subset_closedSet hy
  have hnorm : dist y (HigherDimLFPP.ratPt q) ≤ Real.sqrt d * (r : ℝ) := by
    rw [dist_eq_norm]
    exact HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hyc
  have hsmall : (Real.sqrt d + 1) * (r : ℝ) < ε :=
    by simpa only [mul_comm] using (lt_div_iff₀ hs).mp hre
  apply lt_of_le_of_lt (dist_triangle y (HigherDimLFPP.ratPt q) x)
  have hqx : dist (HigherDimLFPP.ratPt q) x < (r : ℝ) := by
    simpa only [dist_comm] using hq
  linarith

/-- SV-12.1: the buffered rational cubes can be chosen arbitrarily small in
the Euclidean topology, while remaining compactly contained in `U`. -/
theorem exists_small_rationalCube {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) {x : Space d} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : RationalCube d, x ∈ c.openSet ∧
      closure c.openSet ⊆ U ∧ closure c.openSet ⊆ ball x ε := by
  obtain ⟨c, hc, hcU⟩ := exists_rationalCube (hU.inter isOpen_ball)
    (show x ∈ U ∩ ball x ε from ⟨hx, mem_ball_self hε⟩)
  exact ⟨c, hc, fun y hy => (hcU hy).1, fun y hy => (hcU hy).2⟩

/-- A closed rational cube, with the point in its open interior, can be
chosen inside every specified open neighborhood. -/
theorem exists_rationalCube_closedSubset {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) {x : Space d} (hx : x ∈ U) :
    ∃ c : RationalCube d, x ∈ c.openSet ∧ c.closedSet ⊆ U := by
  obtain ⟨c, hc, hcU⟩ := exists_rationalCube hU hx
  exact ⟨c, hc, c.closure_openSet_eq_closedSet ▸ hcU⟩

end PositiveQMetric
