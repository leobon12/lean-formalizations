import ConformalDimension.Brouwer.PoincareMiranda
import ConformalDimension.Frozen.ConfDim
import HigherDimLQGMetric.Metric.ContMetric
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Theorem B: the lower bound `dim_H ≥ d`, hence `Cdim(ℝ^d, D) ≥ d`

Packet PA-6, blueprint A §A1.5 and §A9.3 (Theorem B).

* **A1.5** (`continuous_pt_comp_of_isQuasisymmetric`, `isHomeomorph_pt_comp_of_isQuasisymmetric`,
  `MetricOn.toContMetric`): if the identity `(ℝ^d, D) → (ℝ^d, δ)` is quasisymmetric (only its homeomorphism part is
  used), the identity `ℝ^d → (ℝ^d, δ)` is a homeomorphism for the Euclidean topology, and `δ` repackages as a
  `HigherDimLQGMetric.ContMetric d`.
* **Theorem B** (`natCast_le_dimH_of_continuous_pt`): for every metric `δ` on `ℝ^d` such that the identity
  `ℝ^d → (ℝ^d, δ)` is continuous, `d ≤ dim_H (ℝ^d, δ)`. Proof: the faces `F_i^∓ = {x ∈ [0,1]^d : x_i = 0 / 1}` are
  disjoint `δ`-compact sets, so `δ(F_i^+, F_i^-) > r_i > 0`; the map
  `f(x)_i = min(1, δ(x, F_i^-)/r_i)` is `δ`-Lipschitz, continuous for the Euclidean topology, and satisfies the
  Poincaré–Miranda boundary conditions, so `(0,1)^d ⊆ f([0,1]^d)` (B7); Lipschitz maps do not raise Hausdorff
  dimension and `dim_H (0,1)^d = d`. (Compared with the blueprint, `f_i = min(1, g₋ / r_i)` replaces
  `g₋ / (g₋ + g₊)`, `g₋ = δ(·, F_i^-)`, `g₊ = δ(·, F_i^+)`; the boundary values and the Lipschitz bound are
  immediate.)
* Specialisations to the frozen surface: `natCast_le_dimH_of_isQuasisymmetric` (for `δ : MetricOn D.Space` with
  `IsQuasisymmetric δ.pt`) and `natCast_le_confDim` (`d ≤ confDim D.Space`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLFPP (Rd)
open HigherDimLQGMetric (ContMetric)
open Brouwer (unitCube openUnitCube)

variable {d : ℕ}

/-! ### A1.5: a quasisymmetric identity induces the Euclidean topology -/

/-- The identity `ℝ^d → (ℝ^d, δ)` is continuous when `id : (ℝ^d, D) → (ℝ^d, δ)` is quasisymmetric. -/
theorem continuous_pt_comp_of_isQuasisymmetric (D : ContMetric d) (δ : MetricOn D.Space)
    (hδ : IsQuasisymmetric δ.pt) : Continuous fun x : Rd d => δ.pt (D.pt x) :=
  hδ.1.continuous.comp D.continuous_pt

/-- The identity `ℝ^d → (ℝ^d, δ)` is a homeomorphism when `id : (ℝ^d, D) → (ℝ^d, δ)` is quasisymmetric. -/
theorem isHomeomorph_pt_comp_of_isQuasisymmetric (D : ContMetric d) (δ : MetricOn D.Space)
    (hδ : IsQuasisymmetric δ.pt) : IsHomeomorph fun x : Rd d => δ.pt (D.pt x) :=
  hδ.1.comp D.ptHomeomorph.isHomeomorph

/-- **A1.5 (repackaging).** A metric `δ` on `ℝ^d` for which the identity `ℝ^d → (ℝ^d, δ)` is a homeomorphism is a
continuous metric inducing the Euclidean topology, i.e. a `HigherDimLQGMetric.ContMetric d`. -/
def MetricOn.toContMetric (δ : MetricOn (Rd d)) (hδ : IsHomeomorph δ.pt) : ContMetric d :=
  ⟨⟨fun p => δ.toFun p.1 p.2,
      (continuous_dist.comp ((hδ.continuous.comp continuous_fst).prodMk
        (hδ.continuous.comp continuous_snd)) : _)⟩,
    { self_eq_zero := fun x => δ.self_eq_zero x
      eq_of_eq_zero := fun x y h => δ.eq_of_eq_zero x y h
      symm := fun x y => δ.symm x y
      triangle := fun x y z => δ.triangle x y z
      euclidean_of_small := fun x ε hε => by
        set e := hδ.homeomorph δ.pt
        have he : ∀ y : Rd d, e.symm (δ.pt y) = y := fun y => e.symm_apply_apply y
        obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 e.symm.continuous (δ.pt x) ε hε
        refine ⟨η, hη, fun y hy => ?_⟩
        have hy' : dist (δ.pt y) (δ.pt x) < η := by
          show δ.toFun y x < η
          rw [δ.symm]; exact hy
        have h1 := h (δ.pt y) hy'
        rw [he y, he x, dist_eq_norm, norm_sub_rev] at h1
        exact h1 }⟩

@[simp] theorem MetricOn.toContMetric_apply (δ : MetricOn (Rd d)) (hδ : IsHomeomorph δ.pt)
    (p : Rd d × Rd d) : (δ.toContMetric hδ).1 p = δ.toFun p.1 p.2 := rfl

/-! ### B6 and B7 for `E = ℝ^d` (the packet's items 1 and 2, verbatim instances of the general theorems) -/

/-- **B6 on `ℝ^d`.** For every `d`, every continuous self-map of a nonempty compact convex subset of
`HigherDimLFPP.Rd d` has a fixed point. -/
theorem brouwerFPT_Rd (d : ℕ) : ∀ s : Set (Rd d), Convex ℝ s → IsCompact s → s.Nonempty →
    ∀ f : C(s, s), ∃ x, f x = x :=
  Brouwer.brouwerFPT

/-- **B7 on `ℝ^d` (Poincaré–Miranda).** A map continuous on the cube `Q = [0,1]^d` with `f_i = 0` on `{x_i = 0}` and
`f_i = 1` on `{x_i = 1}` satisfies `(0,1)^d ⊆ f(Q)`. -/
theorem openUnitCube_subset_image_Rd {f : Rd d → Rd d} (hf : ContinuousOn f (unitCube (Fin d)))
    (h0 : ∀ x ∈ unitCube (Fin d), ∀ i, x i = 0 → f x i = 0)
    (h1 : ∀ x ∈ unitCube (Fin d), ∀ i, x i = 1 → f x i = 1) :
    openUnitCube (Fin d) ⊆ f '' unitCube (Fin d) :=
  Brouwer.openUnitCube_subset_image hf h0 h1

/-! ### Theorem B -/

/-- **Theorem B (general form).** If `δ` is a metric on `ℝ^d` such that the identity `ℝ^d → (ℝ^d, δ)` is continuous
for the Euclidean topology (for instance if `δ` induces the Euclidean topology), then `d ≤ dim_H (ℝ^d, δ)`. -/
theorem natCast_le_dimH_of_continuous_pt (δ : MetricOn (Rd d)) (hδ : Continuous δ.pt) :
    (d : ℝ≥0∞) ≤ dimH (univ : Set δ.Space) := by
  set Q := unitCube (Fin d) with hQ
  set face : Fin d → ℝ → Set (Rd d) := fun i a => Q ∩ {x | x i = a} with hface
  have hfacec : ∀ i a, IsCompact (face i a) := fun i a =>
    Brouwer.isCompact_unitCube.inter_right (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const)
  set Km : Fin d → Set δ.Space := fun i => δ.pt '' face i 0 with hKm
  set Kp : Fin d → Set δ.Space := fun i => δ.pt '' face i 1 with hKp
  have hKmne : ∀ i, (Km i).Nonempty := fun i =>
    ⟨δ.pt 0, mem_image_of_mem _ ⟨Brouwer.zero_mem_unitCube, by simp⟩⟩
  -- the opposite faces are at positive `δ`-distance
  have hsep : ∀ i : Fin d, ∃ r : ℝ≥0, 0 < r ∧ ∀ x ∈ Kp i, ∀ y ∈ Km i, (r : ℝ≥0∞) < edist x y := by
    intro i
    refine Metric.exists_pos_forall_lt_edist ((hfacec i 1).image hδ) ((hfacec i 0).image hδ).isClosed ?_
    refine Set.disjoint_left.2 fun z hz1 hz0 => ?_
    obtain ⟨a, ha, rfl⟩ := hz1
    obtain ⟨b, hb, hab⟩ := hz0
    have hab' : b = a := hab
    have h1 : a i = 1 := ha.2
    have h0 : b i = 0 := hb.2
    rw [hab', h1] at h0
    exact one_ne_zero h0
  choose r hrpos hr using hsep
  have hrinf : ∀ i, ∀ x ∈ Kp i, (r i : ℝ) ≤ infDist x (Km i) := fun i x hx =>
    (Metric.le_infDist (hKmne i)).2 fun y hy => by
      have h := hr i x hx y hy
      rw [edist_nndist, ENNReal.coe_lt_coe] at h
      rw [← coe_nndist]
      exact (NNReal.coe_lt_coe.2 h).le
  -- the coordinates of the Poincaré–Miranda map
  set φ : Fin d → δ.Space → ℝ := fun i x => min 1 ((r i : ℝ)⁻¹ * infDist x (Km i)) with hφ
  have hφlip : ∀ i, LipschitzWith (r i)⁻¹ (φ i) := fun i =>
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [hφ, Real.dist_eq, NNReal.coe_inv]
      have hri : (0 : ℝ) < r i := hrpos i
      calc |min 1 ((r i : ℝ)⁻¹ * infDist x (Km i)) - min 1 ((r i : ℝ)⁻¹ * infDist y (Km i))|
          ≤ max |(1 : ℝ) - 1| |(r i : ℝ)⁻¹ * infDist x (Km i) - (r i : ℝ)⁻¹ * infDist y (Km i)| :=
            abs_min_sub_min_le_max _ _ _ _
        _ = (r i : ℝ)⁻¹ * |infDist x (Km i) - infDist y (Km i)| := by
            rw [sub_self, abs_zero, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hri),
              max_eq_right (by positivity)]
        _ ≤ (r i : ℝ)⁻¹ * dist x y := by
            gcongr
            have h := (lipschitz_infDist_pt (Km i)).dist_le_mul x y
            rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h
  set K : ℝ≥0 := ∑ i, (r i)⁻¹ with hK
  have hgLip : LipschitzWith K fun x : δ.Space => fun i => φ i x :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_pi_le_iff (by positivity)]
      intro i
      calc dist (φ i x) (φ i y) ≤ (r i)⁻¹ * dist x y := (hφlip i).dist_le_mul x y
        _ ≤ K * dist x y := by
            gcongr
            exact Finset.single_le_sum (f := fun j => (r j)⁻¹) (fun j _ => by positivity)
              (Finset.mem_univ i)
  set F : δ.Space → Rd d := fun x => WithLp.toLp 2 fun i => φ i x with hF
  have hFLip : LipschitzWith _ F := (PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ).comp hgLip
  -- Poincaré–Miranda (B7)
  have hsub : openUnitCube (Fin d) ⊆ (fun x => F (δ.pt x)) '' Q := by
    refine Brouwer.openUnitCube_subset_image (hFLip.continuous.comp hδ).continuousOn ?_ ?_
    · intro x hx i hxi
      have hmem : δ.pt x ∈ Km i := mem_image_of_mem _ ⟨hx, hxi⟩
      show min 1 ((r i : ℝ)⁻¹ * infDist (δ.pt x) (Km i)) = 0
      rw [Metric.infDist_zero_of_mem hmem, mul_zero, min_eq_right zero_le_one]
    · intro x hx i hxi
      have hmem : δ.pt x ∈ Kp i := mem_image_of_mem _ ⟨hx, hxi⟩
      show min 1 ((r i : ℝ)⁻¹ * infDist (δ.pt x) (Km i)) = 1
      have hri : (0 : ℝ) < r i := hrpos i
      have h1 : 1 ≤ (r i : ℝ)⁻¹ * infDist (δ.pt x) (Km i) := by
        rw [inv_mul_eq_div, le_div_iff₀ hri, one_mul]
        exact hrinf i _ hmem
      exact min_eq_left h1
  have hO : dimH (openUnitCube (Fin d)) = d := by
    rw [Real.dimH_of_nonempty_interior, finrank_euclideanSpace_fin]
    rw [Brouwer.isOpen_openUnitCube.interior_eq]
    exact Brouwer.openUnitCube_nonempty
  calc (d : ℝ≥0∞) = dimH (openUnitCube (Fin d)) := hO.symm
    _ ≤ dimH ((fun x => F (δ.pt x)) '' Q) := dimH_mono hsub
    _ = dimH (F '' (δ.pt '' Q)) := by rw [image_image]
    _ ≤ dimH (δ.pt '' Q) := hFLip.lipschitzOnWith.dimH_image_le
    _ ≤ dimH (univ : Set δ.Space) := dimH_mono (subset_univ _)

/-- **Theorem B** on the frozen surface: for `D : ContMetric d` and a metric `δ` on `D.Space` such that the identity
`(ℝ^d, D) → (ℝ^d, δ)` is quasisymmetric, `d ≤ dim_H (ℝ^d, δ)`. -/
theorem natCast_le_dimH_of_isQuasisymmetric (D : ContMetric d) (δ : MetricOn D.Space)
    (hδ : IsQuasisymmetric δ.pt) : (d : ℝ≥0∞) ≤ dimH (univ : Set δ.Space) :=
  natCast_le_dimH_of_continuous_pt (d := d) δ (continuous_pt_comp_of_isQuasisymmetric D δ hδ)

/-- **Theorem B, conformal dimension form:** `d ≤ Cdim(ℝ^d, D)` for every `D : ContMetric d`. -/
theorem natCast_le_confDim (D : ContMetric d) : (d : ℝ≥0∞) ≤ confDim D.Space :=
  le_iInf₂ fun δ hδ => natCast_le_dimH_of_isQuasisymmetric D δ hδ

end ConformalDimension
