import PositiveQMetric.S03.NiceGeometry
import PositiveQMetric.S03.Routing

/-!
# Going one level down in the lattice (deterministic)

This step and `StA05`, `StA06` join the scales along lattice clusters. They take the place of the separators and crossings of Section 3 and of their gluing in the proof of Theorem A.

`Zd d` is the lattice `ℤ^d`, `WithinInf r u v` is `|u - v|_∞ ≤ r`, `latPt s v` is the point `s v` of `ℝ^d`, and `infCluster T` is the infinite cluster of `T`
(unique if `Tᶜ` is finite and `d ≥ 3`).

* `main`: the statement for arbitrary sets `T⁺ ⊆ T` (level `l`), `T'⁺ ⊆ T'` (level `l+1`).
* `Plus`, `Trunc`: good⁺ labels and truncated sets, for an arbitrary family of labels `G l v`, base radius `ρ`, centre `z` and mesh `s`.
  With `ρ = 5 e^{-n}`, `s = 2^{-l}`, `G = Gd` they are the sets `Td n z l`, `Tp n z l` of `SkelDef.lean`.
* `trunc_step`: the truncated sets of one configuration satisfy the hypothesis of `main`; the box shrinks by exactly the finer reach.
* `trunc_main`: the statement for the truncated sets.
* `route_down`: the form which `StA06` uses: from a cluster vertex of level `l` to a cluster vertex of level `l+1` along good vertices of level `l+1`.
-/

set_option autoImplicit false
noncomputable section
open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox)
open HigherDimLQGMetric.DGZ
open PositiveQMetric (infCluster_mono unique_infinite_good_component good_route_near)

namespace SubcriticalLimit.A04

variable {d : ℕ}

/-! ### Arbitrary sets -/

/-- `|u - 2v|_∞ ≤ r` in coordinates. -/
theorem withinInf_two_smul_iff {r : ℤ} {u v : Zd d} : WithinInf r u (2 • v) ↔ ∀ i, |u i - 2 * v i| ≤ r :=
  forall_congr' fun i => by rw [two_smul_apply]

/-- A path in `T⁺` from `v` to `w` gives a path in `T'` from `2v` to `2w`, through the midpoints `a + b` of its edges. -/
theorem path_down {Tp T' : Set (Zd d)} (h : ∀ v ∈ Tp, ∀ u, WithinInf 2 u (2 • v) → u ∈ T') {v w : Zd d}
    (hvw : ReflTransGen (StepIn Tp LAdj) v w) : ReflTransGen (StepIn T' LAdj) (2 • v) (2 • w) := by
  refine reflTransGen_two_smul (fun a ha => h a ha _ (withinInf_refl (by norm_num) _)) (fun a b ha _ hab => h a ha _ fun i => ?_) hvw
  have hh := hab.withinInf i
  rw [Pi.add_apply, two_smul_apply]
  rw [abs_le] at hh ⊢
  omega

/-- `2 · infCluster T⁺ ⊆ infCluster T'`. No finiteness and no condition on `d` is needed. -/
theorem two_smul_mem_infCluster {Tp T' : Set (Zd d)} (h : ∀ v ∈ Tp, ∀ u, WithinInf 2 u (2 • v) → u ∈ T') {v : Zd d}
    (hv : v ∈ infCluster Tp) : 2 • v ∈ infCluster T' := by
  refine ⟨h v hv.1 _ (withinInf_refl (by norm_num) _), fun R => ?_⟩
  obtain ⟨w, hw, hvw⟩ := hv.2 (max R 0)
  refine ⟨2 • w, fun hbd => hw fun i => ?_, path_down h hvw⟩
  have hh := hbd i
  rw [two_smul_apply] at hh
  simp only [Pi.zero_apply, sub_zero] at hh ⊢
  rw [abs_le] at hh ⊢
  omega

/-- **`A04Main`.** Let `T⁺ ⊆ T` (level `l`) and `T'⁺ ⊆ T'` (level `l+1`) have finite complements, and suppose that `v ∈ T⁺`, `|u - 2v|_∞ ≤ 2` imply `u ∈ T'`.
Then `2 · infCluster T⁺ ⊆ infCluster T'` and `infCluster T'⁺ ⊆ infCluster T'`, and `infCluster T'` is the only infinite cluster of `T'`.
(The set `T` plays no part.) -/
theorem main (hd : 3 ≤ d) {Tp T' Tp' : Set (Zd d)} (hf : T'ᶜ.Finite) (hsub : Tp' ⊆ T') (h : ∀ v ∈ Tp, ∀ u, WithinInf 2 u (2 • v) → u ∈ T') :
    (fun v : Zd d => 2 • v) '' infCluster Tp ⊆ infCluster T' ∧ infCluster Tp' ⊆ infCluster T' ∧
      IsOpenCluster T' (infCluster T') ∧ (infCluster T').Infinite ∧ ∀ K, IsOpenCluster T' K → K.Infinite → K = infCluster T' :=
  ⟨image_subset_iff.2 fun _ hv => two_smul_mem_infCluster h hv, infCluster_mono hsub, unique_infinite_good_component hd hf⟩

/-! ### The truncated sets of one configuration -/

/-- Good⁺: `v` is good at level `l`, and every `u` with `|u - 2v|_∞ ≤ 2` is good at level `l+1`. -/
def Plus (G : ℕ → Zd d → Prop) (l : ℕ) (v : Zd d) : Prop := G l v ∧ ∀ u, WithinInf 2 u (2 • v) → G (l + 1) u

/-- The truncated set: a vertex `v` whose point `s v` lies in the closed box of radius `ρ + 2s` around `z` has to be good (`g`), all other vertices belong to it. -/
def Trunc (g : Zd d → Prop) (ρ : ℝ) (z : Rd d) (s : ℝ) : Set (Zd d) := {v | latPt s v ∈ cbox z (ρ + 2 * s) → g v}

theorem trunc_mono {g g' : Zd d → Prop} (h : ∀ v, g v → g' v) (ρ : ℝ) (z : Rd d) (s : ℝ) : Trunc g ρ z s ⊆ Trunc g' ρ z s :=
  fun v hv hb => h v (hv hb)

/-- `Tp ⊆ Td`. -/
theorem trunc_plus_subset (G : ℕ → Zd d → Prop) (l : ℕ) (ρ : ℝ) (z : Rd d) (s : ℝ) : Trunc (Plus G l) ρ z s ⊆ Trunc (G l) ρ z s :=
  trunc_mono (fun _ h => h.1) ρ z s

/-- Only finitely many vertices lie in a box. -/
theorem finite_box {s : ℝ} (hs : 0 < s) (z : Rd d) (r : ℝ) : {v : Zd d | latPt s v ∈ cbox z r}.Finite := by
  refine finite_of_forall_withinInf (R' := ⌈(r + ‖z‖) / s⌉) fun v hv i => ?_
  have h1 : |s * (v i : ℝ) - z i| ≤ r := hv i
  have h2 : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
  have h3 : |s * (v i : ℝ)| ≤ r + ‖z‖ := by
    have := abs_add_le (s * (v i : ℝ) - z i) (z i)
    rw [sub_add_cancel] at this
    linarith
  rw [abs_mul, abs_of_pos hs] at h3
  have h4 : |(v i : ℝ)| ≤ (r + ‖z‖) / s := by rw [le_div_iff₀ hs]; linarith
  have h5 := h4.trans (Int.le_ceil _)
  rw [Pi.zero_apply, sub_zero]
  exact_mod_cast h5

/-- The truncated sets have finite complements. -/
theorem trunc_compl_finite (g : Zd d → Prop) (ρ : ℝ) (z : Rd d) {s : ℝ} (hs : 0 < s) : (Trunc g ρ z s)ᶜ.Finite :=
  (finite_box hs z (ρ + 2 * s)).subset fun v hv => by
    by_contra h
    exact hv fun hb => absurd hb h

/-- The point of `2v` at mesh `s'` is the point of `v` at mesh `2s'`. -/
theorem latPt_two_smul {s s' : ℝ} (hs : s = 2 * s') (v : Zd d) : latPt s' (2 • v) = latPt s v := by
  ext i
  rw [latPt_apply, latPt_apply, two_smul_apply, hs]
  push_cast
  ring

/-- **The boxes shrink by exactly the reach of good⁺**: if `s = 2s'`, `|u - 2v|_∞ ≤ 2` and `s'u` lies in the box of level `l+1` (radius `ρ + 2s'`), then `s v` lies in the
box of level `l` (radius `ρ + 2s`). -/
theorem box_up {s s' : ℝ} (hs' : 0 < s') (hs : s = 2 * s') {ρ : ℝ} {z : Rd d} {u v : Zd d} (huv : WithinInf 2 u (2 • v))
    (hu : latPt s' u ∈ cbox z (ρ + 2 * s')) : latPt s v ∈ cbox z (ρ + 2 * s) := by
  intro i
  have h1 : |s' * (u i : ℝ) - z i| ≤ ρ + 2 * s' := hu i
  have h2 : |(u i : ℝ) - 2 * v i| ≤ 2 := by exact_mod_cast withinInf_two_smul_iff.1 huv i
  change |s * (v i : ℝ) - z i| ≤ ρ + 2 * s
  have h3 : |s' * ((u i : ℝ) - 2 * v i)| ≤ s' * 2 := by
    rw [abs_mul, abs_of_pos hs']; exact mul_le_mul_of_nonneg_left h2 hs'.le
  rw [abs_le] at h1 h3 ⊢
  subst hs
  constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]

/-- **The truncated sets of one configuration satisfy the hypothesis of `main`.** -/
theorem trunc_step (G : ℕ → Zd d → Prop) (l : ℕ) (ρ : ℝ) (z : Rd d) {s s' : ℝ} (hs' : 0 < s') (hs : s = 2 * s') :
    ∀ v ∈ Trunc (Plus G l) ρ z s, ∀ u, WithinInf 2 u (2 • v) → u ∈ Trunc (G (l + 1)) ρ z s' :=
  fun _ hv u huv hu => (hv (box_up hs' hs huv hu)).2 u huv

/-- **`A04Main` for one configuration**, any sequence of meshes which are halved at each level (in `StA06` `s l = 2^{-l}`) and any `ρ` (in `StA06` `5 e^{-n}`). -/
theorem trunc_main (hd : 3 ≤ d) (G : ℕ → Zd d → Prop) (ρ : ℝ) (z : Rd d) {s : ℕ → ℝ} (hpos : ∀ l, 0 < s l) (hs : ∀ l, s l = 2 * s (l + 1)) (l : ℕ) :
    (∀ v ∈ infCluster (Trunc (Plus G l) ρ z (s l)), 2 • v ∈ infCluster (Trunc (G (l + 1)) ρ z (s (l + 1)))) ∧
      infCluster (Trunc (Plus G (l + 1)) ρ z (s (l + 1))) ⊆ infCluster (Trunc (G (l + 1)) ρ z (s (l + 1))) ∧
      (∀ K, IsOpenCluster (Trunc (G (l + 1)) ρ z (s (l + 1))) K → K.Infinite → K = infCluster (Trunc (G (l + 1)) ρ z (s (l + 1)))) := by
  have h := main hd (trunc_compl_finite (G (l + 1)) ρ z (hpos (l + 1))) (trunc_plus_subset G (l + 1) ρ z (s (l + 1)))
    (trunc_step G l ρ z (hpos (l + 1)) (hs l))
  exact ⟨fun v hv => h.1 (mem_image_of_mem _ hv), h.2.1, h.2.2.2.2⟩

/-- The mesh `2^{-l}`, written `(2⁻¹)^l`, is halved at each level. -/
theorem mesh_halved (l : ℕ) : ((2 : ℝ)⁻¹) ^ l = 2 * ((2 : ℝ)⁻¹) ^ (l + 1) := by rw [pow_succ]; ring

/-! ### The step of the chain in `StA06` -/

/-- **One step down along good vertices.** `v` is in the infinite cluster of `T⁺` (mesh `s = 2s'`), `w` in that of `T'⁺` (mesh `s'`), the clusters of the complement of `T'⁺` have
diameter `≤ D`, and the points `s v`, `s' w` are joined inside the open set `V`. Then there is a route without repeated vertices from `2v` (the same point as `v`) to `w` in
`T'`, within `(D+2)s'` of `V`. -/
theorem route_down (hd : 3 ≤ d) {Tp T' Tp' : Set (Zd d)} (hf : T'ᶜ.Finite) (hsub : Tp' ⊆ T') (h : ∀ v ∈ Tp, ∀ u, WithinInf 2 u (2 • v) → u ∈ T')
    {D : ℕ} (hD : SmallClusters Tp' D) {s s' : ℝ} (hs' : 0 < s') (hs : s = 2 * s') {V : Set (Rd d)} (hV : IsOpen V) {v w : Zd d}
    (hv : v ∈ infCluster Tp) (hw : w ∈ infCluster Tp') (hj : JoinedIn V (latPt s v) (latPt s' w)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some (2 • v) ∧ γ.getLast? = some w ∧
      ∀ y ∈ γ, y ∈ T' ∧ ∃ x ∈ V, latPt s' y ∈ obox x (((D : ℝ) + 2) * s') :=
  good_route_near hd hf (smallClusters_of_subset hD hsub) hs' hV (two_smul_mem_infCluster h hv) (infCluster_mono hsub hw)
    (by rwa [latPt_two_smul hs])

end SubcriticalLimit.A04
