import PositiveQMetric.S03.RoutingBounds
import PositiveQMetric.S03.NiceGeometry
import PositiveQMetric.S03.Inputs
import HigherDimLQGMetric.DGZ.CompareDisc

/-!
# SV-03.10: compatible representatives and a finite route skeleton

This module formalizes the deterministic construction in the proof of paper
Proposition 3.3, text lines 828–845. The input configurations are the modified
good sets on an outcome of the good-mesh event. The routes are actual finite
lists; the consecutive route is charged to the finer level `m+1`.
-/

noncomputable section

namespace PositiveQMetric

open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ

variable {d : ℕ}

/-- Consecutive dyadic meshes have ratio exactly two. -/
theorem rscale_double_succ (m : ℕ) : rscale m = 2 * rscale (m + 1) := by
  unfold rscale
  rw [pow_succ]
  ring

/-- A simple finite route at mesh level `j`, including its paid edge cubes.
The constants depend only on `B,d`, never on a cutoff or endpoint. -/
def SkeletonRoute (B : ℕ) (Good : ℕ → Set (Zd d)) (j : ℕ)
    (u v : Zd d) (x : Rd d) (γ : List (Zd d)) : Prop :=
  γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧ γ.getLast? = some v ∧
    (γ.length : ℝ) ≤ ((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) ∧
    ∀ a ∈ γ, a ∈ Good j ∧
      latPt (rscale j) a ∈ cbox x
        (((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) ∧
      obox (latPt (rscale j) a) (2 * rscale j) ⊆ obox x
        (((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j)

/-- Nice representatives on the finite interval `[r,n)`. -/
def MeshRepresentatives (B : ℕ) (Good : ℕ → Set (Zd d)) (r n : ℕ)
    (x : Rd d) (sx : ℕ → Zd d) : Prop :=
  ∀ m, r ≤ m → m < n →
    sx m ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) (sx m) ∈ cbox x
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m)

/-- The finite-box routing estimate with polynomial cluster and endpoint
radii. This is a deterministic local helper for SV-03.10. -/
theorem polynomial_mesh_route (hd : 3 ≤ d) (B : ℕ) (Good : ℕ → Set (Zd d))
    (j : ℕ) (hf : (Good j)ᶜ.Finite)
    (hs : SmallClusters (Good j) (B * (1 + j) ^ 2)) {u v : Zd d}
    (hu : u ∈ infCluster (Good j)) (hv : v ∈ infCluster (Good j)) {x : Rd d}
    (hux : latPt (rscale j) u ∈ cbox x
      (((2 * B + 6 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hvx : latPt (rscale j) v ∈ cbox x
      (((2 * B + 6 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j)) :
    ∃ γ, SkeletonRoute B Good j u v x γ := by
  let A := 2 * B + 6
  let p := (1 + j) ^ 2
  have hsep : WithinInf ((2 * A * p : ℕ) : ℤ) u v := by
    intro i
    have h1 := hux i
    have h2 := hvx i
    have h3 := abs_sub_le (latPt (rscale j) u i) (x i) (latPt (rscale j) v i)
    have h4 : |latPt (rscale j) u i - latPt (rscale j) v i| ≤
        rscale j * (2 * A * p : ℕ) := by
      rw [abs_sub_comm (x i) (latPt (rscale j) v i)] at h3
      dsimp [A, p]
      push_cast at h1 h2 ⊢
      nlinarith
    rw [HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply,
      ← mul_sub, abs_mul, abs_of_pos (rscale_pos j)] at h4
    have hreal : |(u i : ℝ) - (v i : ℝ)| ≤ ((2 * A * p : ℕ) : ℝ) :=
      le_of_mul_le_mul_left h4 (rscale_pos j)
    exact_mod_cast hreal
  obtain ⟨γ, hnd, hch, hh, hl, hlen, hmem⟩ := good_route_box hd hf hs
    (rscale_pos j) hu hv hsep hux hvx
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by nlinarith [show 0 ≤ (j : ℝ) by positivity]
  have hcount : ((2 * (2 * A * p + B * (1 + j) ^ 2 + 1) + 1 : ℕ) : ℝ) ≤
      ((10 * B + 27 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 := by
    dsimp [A, p]
    push_cast
    nlinarith
  have hlen' : (γ.length : ℝ) ≤
      ((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) := by
    calc
      (γ.length : ℝ) ≤ ((2 * (2 * A * p + B * (1 + j) ^ 2 + 1) + 1 : ℕ) : ℝ) ^ d :=
        by exact_mod_cast hlen
      _ ≤ (((10 * B + 27 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2) ^ d :=
        pow_le_pow_left₀ (by positivity) hcount d
      _ = _ := by rw [mul_pow, ← pow_mul]
  refine ⟨γ, hnd, hch, hh, hl, hlen', fun a ha => ?_⟩
  obtain ⟨hgood, haB, hedge⟩ := hmem a ha
  have hmargin : (((2 * B + 6 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j +
      ((B * (1 + j) ^ 2 : ℕ) + 3 : ℝ) * rscale j) ≤
      ((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j := by
    push_cast
    nlinarith [rscale_pos j]
  refine ⟨hgood, fun i => ?_, fun y hy i => ?_⟩
  · have h1 := haB i
    have h2 : (0 : ℝ) ≤ rscale j := (rscale_pos j).le
    push_cast at h1 hmargin ⊢
    nlinarith
  · exact lt_of_lt_of_le (hedge hy i) hmargin

/-- Hole-lemma representatives exist simultaneously at all required levels;
this is a finite deterministic choice, with no measurability requirement. -/
theorem exists_mesh_representatives (hd : 3 ≤ d) (B : ℕ) (Good : ℕ → Set (Zd d))
    (hf : ∀ m, (Good m)ᶜ.Finite) {r n : ℕ}
    (hs : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2))
    (x : Rd d) : ∃ sx, MeshRepresentatives B Good r n x sx := by
  classical
  have hex : ∀ m : ℕ, ∃ v : Zd d, r ≤ m → m < n →
      v ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) v ∈ cbox x
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m) := by
    intro m
    by_cases h : r ≤ m ∧ m < n
    · obtain ⟨v, hv, hnear⟩ := exists_infCluster_near_point hd
        (niceSitesOf_compl_finite (hf m) (hf (m + 1))) (hs m h.1 h.2)
        (rscale_pos m) x
      refine ⟨v, fun _ _ => ⟨hv, fun i => ?_⟩⟩
      have h1 := hnear i
      have hp : (1 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by nlinarith [show 0 ≤ (m : ℝ) by positivity]
      push_cast at h1
      nlinarith [rscale_pos m]
    · exact ⟨0, fun hr hm => False.elim (h ⟨hr, hm⟩)⟩
  choose sx hsx using hex
  exact ⟨sx, hsx⟩

/-- The initial connection uses the level-`r` good configuration. -/
theorem mesh_representatives_initial_route (hd : 3 ≤ d) (B : ℕ)
    (Good : ℕ → Set (Zd d)) {r n : ℕ} (hrn : r < n)
    (hf : (Good r)ᶜ.Finite) (hs : SmallClusters (Good r) (B * (1 + r) ^ 2))
    {x y : Rd d} {sx sy : ℕ → Zd d}
    (hsx : MeshRepresentatives B Good r n x sx)
    (hsy : MeshRepresentatives B Good r n y sy)
    (hxy : ∀ i, |x i - y i| ≤ rscale r) :
    ∃ γ, SkeletonRoute B Good r (sx r) (sy r) x γ := by
  obtain ⟨hxr, hxn⟩ := hsx r le_rfl hrn
  obtain ⟨hyr, hyn⟩ := hsy r le_rfl hrn
  apply polynomial_mesh_route hd B Good r hf hs
    (nice_infCluster_coarse _ _ hxr) (nice_infCluster_coarse _ _ hyr)
  · intro i
    have hh := hxn i
    have hp : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by nlinarith [show 0 ≤ (r : ℝ) by positivity]
    have hpr : 0 ≤ (1 + (r : ℝ)) ^ 2 * rscale r :=
      mul_nonneg (sq_nonneg _) (rscale_pos r).le
    push_cast at hh hpr ⊢
    nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hpr]
  · intro i
    have h1 := hyn i
    have h2 := hxy i
    have h3 := abs_sub_le (latPt (rscale r) (sy r) i) (y i) (x i)
    rw [abs_sub_comm (y i) (x i)] at h3
    have hp : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by nlinarith [show 0 ≤ (r : ℝ) by positivity]
    have hpp : rscale r ≤ (1 + (r : ℝ)) ^ 2 * rscale r :=
      le_mul_of_one_le_left (rscale_pos r).le hp
    have hpr : 0 ≤ (1 + (r : ℝ)) ^ 2 * rscale r :=
      mul_nonneg (sq_nonneg _) (rscale_pos r).le
    push_cast at h1 hpr ⊢
    nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hpr]

/-- Consecutive representatives are connected at the finer level `m+1`,
using membership in the common successive component from SV-03.7. -/
theorem mesh_representatives_successive_route (hd : 3 ≤ d) (B : ℕ)
    (Good : ℕ → Set (Zd d)) {r n m : ℕ} (hrm : r ≤ m) (hmn : m + 1 < n)
    (hf : (Good (m + 1))ᶜ.Finite)
    (hs : SmallClusters (Good (m + 1)) (B * (1 + (m + 1)) ^ 2))
    {x : Rd d} {sx : ℕ → Zd d} (hsx : MeshRepresentatives B Good r n x sx) :
    ∃ γ, SkeletonRoute B Good (m + 1) (2 • sx m) (sx (m + 1)) x γ := by
  obtain ⟨hxm, hnear⟩ := hsx m hrm (by omega)
  obtain ⟨hxnext, hnnext⟩ := hsx (m + 1) (by omega) hmn
  apply polynomial_mesh_route hd B Good (m + 1) hf hs
    (nice_infCluster_fine hxm) (nice_infCluster_coarse _ _ hxnext)
  · intro i
    rw [show latPt (rscale (m + 1)) (2 • sx m) = latPt (rscale m) (sx m) from
      latPt_two_smul m (sx m)]
    calc
      |latPt (rscale m) (sx m) i - x i| ≤
          ((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m := hnear i
      _ = (2 * ((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2) * rscale (m + 1) := by
        rw [rscale_double_succ m]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (rscale_pos (m + 1)).le
        have hp : (1 + (m : ℝ)) ^ 2 ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          push_cast
          nlinarith [show 0 ≤ (m : ℝ) by positivity]
        have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * ((B : ℝ) + 2) by positivity)
        push_cast at hh ⊢
        nlinarith [sq_nonneg (1 + ((m + 1 : ℕ) : ℝ))]
  · intro i
    have hh := hnnext i
    have hpr : 0 ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) :=
      mul_nonneg (sq_nonneg _) (rscale_pos (m + 1)).le
    push_cast at hh hpr ⊢
    nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hpr]

/-- The last representative has the terminal-scale maximum displacement
claimed in SV-03.10. Consequently its straight segment stays in this cube. -/
theorem mesh_representatives_terminal (B : ℕ) (Good : ℕ → Set (Zd d))
    {r n : ℕ} (hrn : r < n) {x : Rd d} {sx : ℕ → Zd d}
    (hsx : MeshRepresentatives B Good r n x sx) :
    latPt (rscale (n - 1)) (sx (n - 1)) ∈ cbox x
      (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n) ∧
    ‖latPt (rscale (n - 1)) (sx (n - 1)) - x‖ ≤ Real.sqrt d *
      (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n) := by
  obtain ⟨-, hnear⟩ := hsx (n - 1) (by omega) (by omega)
  have hlast : n - 1 + 1 = n := by omega
  have hscale : rscale (n - 1) = 2 * rscale n := by
    have hh := rscale_double_succ (n - 1)
    rwa [hlast] at hh
  have hbound : ∀ i, |latPt (rscale (n - 1)) (sx (n - 1)) i - x i| ≤
      ((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n := by
    intro i
    calc
      |latPt (rscale (n - 1)) (sx (n - 1)) i - x i| ≤
          ((B : ℝ) + 2) * (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 * rscale (n - 1) := hnear i
      _ = (2 * ((B : ℝ) + 2) * (1 + ((n - 1 : ℕ) : ℝ)) ^ 2) * rscale n := by
        rw [hscale]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (rscale_pos n).le
        have hp : (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ 2 := by
          gcongr
          exact_mod_cast Nat.sub_le n 1
        have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * ((B : ℝ) + 2) by positivity)
        push_cast at hh ⊢
        nlinarith [sq_nonneg (1 + (n : ℝ))]
  exact ⟨hbound, norm_sub_le_of_forall_abs_le hbound⟩

/-- Actual finite representative and route witnesses for SV-03.10. There
are no field, exponent, metric, or independence premises in this record. -/
structure FiniteMeshSkeleton (B : ℕ) (Good : ℕ → Set (Zd d)) (r n : ℕ)
    (x y : Rd d) where
  sx : ℕ → Zd d
  sy : ℕ → Zd d
  representatives_x : MeshRepresentatives B Good r n x sx
  representatives_y : MeshRepresentatives B Good r n y sy
  initial : List (Zd d)
  initial_route : SkeletonRoute B Good r (sx r) (sy r) x initial
  route_x : ℕ → List (Zd d)
  route_y : ℕ → List (Zd d)
  successive_x : ∀ m, r ≤ m → m + 1 < n →
    SkeletonRoute B Good (m + 1) (2 • sx m) (sx (m + 1)) x (route_x m)
  successive_y : ∀ m, r ≤ m → m + 1 < n →
    SkeletonRoute B Good (m + 1) (2 • sy m) (sy (m + 1)) y (route_y m)
  terminal_x : latPt (rscale (n - 1)) (sx (n - 1)) ∈ cbox x
    (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n)
  terminal_y : latPt (rscale (n - 1)) (sy (n - 1)) ∈ cbox y
    (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n)
  terminal_x_length : ‖latPt (rscale (n - 1)) (sx (n - 1)) - x‖ ≤ Real.sqrt d *
    (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n)
  terminal_y_length : ‖latPt (rscale (n - 1)) (sy (n - 1)) - y‖ ≤ Real.sqrt d *
    (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n)

/-- SV-03.10, the complete deterministic finite skeleton. `Good` is the
already modified label configuration at the fixed outcome; the assumptions
are precisely the small-cluster conclusions of the good-mesh event.
The initial route is at `r`, successive routes are at `m+1`, and the last
segments are bounded at `n`. The construction is simultaneous in endpoints. -/
theorem finite_mesh_skeleton (hd : 3 ≤ d) (B : ℕ) (Good : ℕ → Set (Zd d))
    (hf : ∀ m, (Good m)ᶜ.Finite) {r n : ℕ} (hrn : r < n)
    (hgood : ∀ m, r ≤ m → m < n → SmallClusters (Good m) (B * (1 + m) ^ 2))
    (hnice : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2))
    {x y : Rd d} (hxy : ∀ i, |x i - y i| ≤ rscale r) :
    Nonempty (FiniteMeshSkeleton B Good r n x y) := by
  classical
  obtain ⟨sx, hsx⟩ := exists_mesh_representatives hd B Good hf hnice x
  obtain ⟨sy, hsy⟩ := exists_mesh_representatives hd B Good hf hnice y
  obtain ⟨initial, hinitial⟩ := mesh_representatives_initial_route hd B Good hrn
    (hf r) (hgood r le_rfl hrn) hsx hsy hxy
  have hex : ∀ (z : Rd d) (sz : ℕ → Zd d), MeshRepresentatives B Good r n z sz →
      ∃ route : ℕ → List (Zd d), ∀ m, r ≤ m → m + 1 < n →
        SkeletonRoute B Good (m + 1) (2 • sz m) (sz (m + 1)) z (route m) := by
    intro z sz hsz
    have hm : ∀ m, ∃ γ, r ≤ m → m + 1 < n →
        SkeletonRoute B Good (m + 1) (2 • sz m) (sz (m + 1)) z γ := by
      intro m
      by_cases h : r ≤ m ∧ m + 1 < n
      · obtain ⟨γ, hγ⟩ := mesh_representatives_successive_route hd B Good h.1 h.2
          (hf (m + 1)) (hgood (m + 1) (by omega) h.2) hsz
        exact ⟨γ, fun _ _ => hγ⟩
      · exact ⟨[], fun hr hm => False.elim (h ⟨hr, hm⟩)⟩
    choose route hroute using hm
    exact ⟨route, hroute⟩
  obtain ⟨rx, hrx⟩ := hex x sx hsx
  obtain ⟨ry, hry⟩ := hex y sy hsy
  have hxlast := mesh_representatives_terminal B Good hrn hsx
  have hylast := mesh_representatives_terminal B Good hrn hsy
  exact ⟨⟨sx, sy, hsx, hsy, initial, hinitial, rx, ry, hrx, hry,
    hxlast.1, hylast.1, hxlast.2, hylast.2⟩⟩

/-- The dyadic radii decrease with the cutoff. -/
theorem rscale_le_of_le {j n : ℕ} (hjn : j ≤ n) : rscale n ≤ rscale j := by
  have hmono : Antitone rscale := antitone_nat_of_succ_le fun m => by
    rw [rscale_double_succ m]
    linarith [rscale_pos (m + 1)]
  exact hmono hjn

/-- The paid edge cube and its mollifier support buffer remain in a fixed
polynomial cube. This is the deterministic buffer inclusion in SV-03.10;
`Rρ` is the actual support radius, without a radius-one restriction. -/
theorem skeletonRoute_buffer {B : ℕ} {Good : ℕ → Set (Zd d)} {j : ℕ}
    {u v : Zd d} {x : Rd d} {γ : List (Zd d)}
    (hγ : SkeletonRoute B Good j u v x γ) {n : ℕ} (hjn : j ≤ n)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {a : Zd d} (ha : a ∈ γ)
    {z y : Rd d} (hz : z ∈ obox (latPt (rscale j) a) (2 * rscale j))
    (hy : y ∈ cbox z (Rρ * rscale n)) :
    y ∈ cbox x ((((3 * B + 9 : ℕ) : ℝ) + Rρ) *
      (1 + (j : ℝ)) ^ 2 * rscale j) := by
  obtain ⟨-, -, -, -, -, hmem⟩ := hγ
  have hz' := (hmem a ha).2.2 hz
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [show 0 ≤ (j : ℝ) by positivity]
  have hshift : Rρ * rscale n ≤ Rρ * ((1 + (j : ℝ)) ^ 2 * rscale j) := by
    apply mul_le_mul_of_nonneg_left _ hRρ
    exact (rscale_le_of_le hjn).trans (le_mul_of_one_le_left (rscale_pos j).le hp)
  intro i
  have h1 := hy i
  have h2 := hz' i
  have h3 := abs_sub_le (y i) (z i) (x i)
  nlinarith

/-- The actual terminal straight segments lie in the terminal polynomial
tubes; the preceding terminal length fields use Euclidean arclength. -/
theorem FiniteMeshSkeleton.terminal_segments {B : ℕ} {Good : ℕ → Set (Zd d)}
    {r n : ℕ} {x y : Rd d} (h : FiniteMeshSkeleton B Good r n x y) :
    segment ℝ x (latPt (rscale (n - 1)) (h.sx (n - 1))) ⊆ cbox x
      (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n) ∧
    segment ℝ y (latPt (rscale (n - 1)) (h.sy (n - 1))) ⊆ cbox y
      (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n) := by
  have hrad : 0 ≤ ((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (rscale_pos n).le
  constructor
  · exact (cmp_convex_cbox _ _).segment_subset (fun i => by simpa using hrad) h.terminal_x
  · exact (cmp_convex_cbox _ _).segment_subset (fun i => by simpa using hrad) h.terminal_y

end PositiveQMetric
