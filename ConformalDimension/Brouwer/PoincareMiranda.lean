import ConformalDimension.Brouwer.FixedPoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# B7: the Poincaré–Miranda theorem (in the form used for the lower bound)

Packet PA-6, blueprint A §A9.2 (B7). Let `Q = [0,1]^ι ⊆ EuclideanSpace ℝ ι` (`ι` finite) and `f : Q → ℝ^ι` continuous
with `f_i = 0` on the face `{x_i = 0}` and `f_i = 1` on the face `{x_i = 1}`. Then `(0,1)^ι ⊆ f(Q)`.

*Proof.* For `y ∈ (0,1)^ι` the map `G x = (clamp_{[0,1]}(x_i + y_i - f_i x))_i` is a continuous self-map of `Q`; by
Brouwer (B6) it has a fixed point `x`. If `x_i = 0` then `G(x)_i = y_i > 0`, if `x_i = 1` then `G(x)_i = y_i < 1`;
so `0 < x_i < 1`, the clamp is inactive, and `f_i x = y_i`. (Compared with the blueprint, `f(Q) ⊆ Q` is not needed.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Metric Set

namespace ConformalDimension.Brouwer

variable {ι : Type*} [Fintype ι]

/-- The closed unit cube `[0,1]^ι` in `EuclideanSpace ℝ ι`. -/
def unitCube (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- The open unit cube `(0,1)^ι` in `EuclideanSpace ℝ ι`. -/
def openUnitCube (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

omit [Fintype ι] in
theorem zero_mem_unitCube : (0 : EuclideanSpace ℝ ι) ∈ unitCube ι := fun i => by
  simp

omit [Fintype ι] in
theorem convex_unitCube : Convex ℝ (unitCube ι) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hxi hyi ⊢
  constructor
  · nlinarith
  · nlinarith

omit [Fintype ι] in
theorem isCompact_unitCube : IsCompact (unitCube ι) := by
  have h : unitCube ι = (EuclideanSpace.equiv ι ℝ) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [h]
  exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ => isCompact_Icc)

theorem isOpen_openUnitCube : IsOpen (openUnitCube ι) := by
  have h : openUnitCube ι = ⋂ i, (fun x : EuclideanSpace ℝ ι => x i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x; simp [openUnitCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

omit [Fintype ι] in
theorem openUnitCube_nonempty : (openUnitCube ι).Nonempty :=
  ⟨WithLp.toLp 2 fun _ => 1 / 2, fun i => by norm_num⟩

/-- Clamping to `[0, 1]`. -/
def clamp01 (v : ℝ) : ℝ := max 0 (min v 1)

theorem clamp01_mem (v : ℝ) : clamp01 v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : clamp01 v = v := by
  rw [clamp01, min_eq_left hv.2, max_eq_right hv.1]

theorem clamp01_eq_of_mem_Ioo {v : ℝ} (hv : clamp01 v ∈ Ioo (0 : ℝ) 1) : clamp01 v = v := by
  obtain ⟨h0, h1⟩ := hv
  rw [clamp01] at h0 h1 ⊢
  have h1' : min v 1 < 1 := lt_of_le_of_lt (le_max_right _ _) h1
  have hv1 : v < 1 := by
    by_contra h; push Not at h; rw [min_eq_right h] at h1'; exact lt_irrefl _ h1'
  have hv0 : 0 < v := by
    by_contra h; push Not at h
    have : max 0 (min v 1) = 0 := max_eq_left ((min_le_left _ _).trans h)
    rw [this] at h0; exact lt_irrefl _ h0
  rw [min_eq_left hv1.le, max_eq_right hv0.le]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- **B7 (Poincaré–Miranda).** A map `f`, continuous on the unit cube `Q`, with `f_i = 0` on `{x ∈ Q : x_i = 0}` and
`f_i = 1` on `{x ∈ Q : x_i = 1}`, covers the open unit cube: `(0,1)^ι ⊆ f(Q)`. -/
theorem openUnitCube_subset_image {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : ContinuousOn f (unitCube ι))
    (h0 : ∀ x ∈ unitCube ι, ∀ i, x i = 0 → f x i = 0)
    (h1 : ∀ x ∈ unitCube ι, ∀ i, x i = 1 → f x i = 1) :
    openUnitCube ι ⊆ f '' unitCube ι := by
  intro y hy
  set G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 fun i => clamp01 (x i + y i - f x i) with hG
  have hGc : ContinuousOn G (unitCube ι) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact continuous_clamp01.comp_continuousOn
      ((((PiLp.continuous_apply 2 _ i).continuousOn).add continuousOn_const).sub
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn hf))
  have hGmaps : MapsTo G (unitCube ι) (unitCube ι) := fun x _ i => by
    simp only [hG, PiLp.toLp_apply]
    exact clamp01_mem _
  obtain ⟨x, hxQ, hx⟩ := exists_fixedPoint_of_convex_compact convex_unitCube isCompact_unitCube
    ⟨0, zero_mem_unitCube⟩ hGc hGmaps
  refine ⟨x, hxQ, PiLp.ext fun i => ?_⟩
  have hxi : clamp01 (x i + y i - f x i) = x i := by
    have h := congrArg (fun z : EuclideanSpace ℝ ι => z i) hx
    simpa [hG] using h
  have hyi := hy i
  have hx0 : x i ≠ 0 := fun h => by
    rw [h, h0 x hxQ i h, zero_add, sub_zero, clamp01_of_mem (Ioo_subset_Icc_self hyi)] at hxi
    exact hyi.1.ne' hxi
  have hx1 : x i ≠ 1 := fun h => by
    rw [h, h1 x hxQ i h, add_sub_cancel_left, clamp01_of_mem (Ioo_subset_Icc_self hyi)] at hxi
    exact hyi.2.ne hxi
  have hxIoo : x i ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (hxQ i).1 (Ne.symm hx0), lt_of_le_of_ne (hxQ i).2 hx1⟩
  have hcl := clamp01_eq_of_mem_Ioo (hxi ▸ hxIoo)
  rw [hxi] at hcl
  linarith

end ConformalDimension.Brouwer
