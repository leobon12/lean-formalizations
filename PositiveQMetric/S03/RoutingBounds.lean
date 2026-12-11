import PositiveQMetric.S03.Routing

/-!
# SV-03.5: physical rounding and uniform finite-box constants

These are the physical-mesh and real-diameter forms of paper Lemma 3.2,
text lines 698–768. They preserve actual finite route witnesses, including
all containing edge cubes, for use in the chaining of Proposition 3.3.
-/

noncomputable section

namespace PositiveQMetric

open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox roundLat)
open HigherDimLQGMetric.DGZ

variable {d : ℕ}

/-- Round a physical point to the mesh and then apply the hole lemma.
The resulting site belongs to the infinite good component. -/
theorem exists_infCluster_near_point (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D)
    {s : ℝ} (hsp : 0 < s) (x : Rd d) :
    ∃ v ∈ infCluster Good, ∀ i, |latPt s v i - x i| < ((D : ℝ) + 2) * s := by
  obtain ⟨v, hv, hnear⟩ := infinite_good_component_dense hd hf hs (roundLat s x)
  refine ⟨v, hv, fun i => ?_⟩
  have h1 := abs_latPt_sub_le_of_withinInf hsp.le hnear i
  have h2 := HigherDimLFPP.DGZ.abs_latPt_roundLat_sub_lt hsp x i
  have h3 := abs_sub_le (latPt s v i) (latPt s (roundLat s x) i) (x i)
  push_cast at h1
  nlinarith

/-- The literal real-diameter density conclusion of Lemma 3.2, with
an explicit constant `2`, independent of the configuration. -/
theorem infinite_good_component_dense_real (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L) (x : Zd d) :
    ∃ y ∈ infCluster Good, ∀ i, |(y i : ℝ) - (x i : ℝ)| ≤ 2 * (L + 1) := by
  obtain ⟨y, hy, hnear⟩ := infinite_good_component_dense hd hf
    (smallClusters_of_bad_diameter hf hdiam) x
  refine ⟨y, hy, fun i => ?_⟩
  have h1 : |(y i : ℝ) - (x i : ℝ)| ≤ (⌈L⌉₊ : ℝ) + 1 := by
    exact_mod_cast hnear i
  have h2 := Nat.ceil_lt_add_one hL
  linarith

/-- Lemma 3.2's real-diameter finite-box clause. For any fixed endpoint
cube radius coefficient `C₀ > 0`, the route and every paid edge cube
lie in a cube with radius coefficient `C₀+4`; even the number of vertices
is bounded by `(4 C₀+9)^d (L+1)^d`.

Thus the paper's diameter and edge-count constants can be chosen uniformly
in `L` and the configuration. A cube described by its diameter is covered
by this statement using its (smaller) radius. -/
theorem good_route_box_real (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {L C₀ : ℝ} (hL : 0 ≤ L) (hC₀ : 0 < C₀)
    (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L)
    {u v : Zd d} (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    {w : Rd d} (huB : latPt 1 u ∈ cbox w (C₀ * (L + 1)))
    (hvB : latPt 1 v ∈ cbox w (C₀ * (L + 1))) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ (γ.length : ℝ) ≤ (4 * C₀ + 9) ^ d * (L + 1) ^ d ∧
      ∀ z ∈ γ, z ∈ Good ∧ latPt 1 z ∈ cbox w ((C₀ + 4) * (L + 1)) ∧
        obox (latPt 1 z) 2 ⊆ obox w ((C₀ + 4) * (L + 1)) := by
  let A : ℕ := ⌈2 * C₀ * (L + 1)⌉₊
  let D : ℕ := ⌈L⌉₊
  have hA : WithinInf (A : ℤ) u v := by
    intro i
    have h1 := huB i
    have h2 := hvB i
    have h3 := abs_sub_le (latPt 1 u i) (w i) (latPt 1 v i)
    have h4 : |(u i : ℝ) - (v i : ℝ)| ≤ (A : ℝ) := by
      have hceil : 2 * C₀ * (L + 1) ≤ (A : ℝ) := Nat.le_ceil _
      simp only [HigherDimLFPP.DGZ.latPt_apply, one_mul] at h1 h2 h3
      rw [abs_sub_comm (w i) (v i : ℝ)] at h3
      linarith
    exact_mod_cast h4
  obtain ⟨γ, hnd, hch, hhead, hlast, hlen, hmem⟩ := good_route_box hd hf
    (D := D) (smallClusters_of_bad_diameter hf hdiam) one_pos hu hv hA huB hvB
  have hD : (D : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have hA' : (A : ℝ) < 2 * C₀ * (L + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hcount : ((2 * (A + D + 1) + 1 : ℕ) : ℝ) ≤ (4 * C₀ + 9) * (L + 1) := by
    push_cast
    nlinarith
  have hlen' : (γ.length : ℝ) ≤ (4 * C₀ + 9) ^ d * (L + 1) ^ d := by
    calc
      (γ.length : ℝ) ≤ (((2 * (A + D + 1) + 1 : ℕ) : ℝ) ^ d) := by exact_mod_cast hlen
      _ ≤ ((4 * C₀ + 9) * (L + 1)) ^ d :=
        pow_le_pow_left₀ (by positivity) hcount d
      _ = (4 * C₀ + 9) ^ d * (L + 1) ^ d := mul_pow _ _ _
  refine ⟨γ, hnd, hch, hhead, hlast, hlen', fun z hz => ?_⟩
  obtain ⟨hgood, hzB, hedge⟩ := hmem z hz
  simp only [mul_one] at hzB hedge
  refine ⟨hgood, fun i => ?_, fun y hy i => ?_⟩
  · have hh := hzB i
    nlinarith
  · have hh := hedge hy i
    nlinarith

/-- The real-diameter open-set routing clause of Lemma 3.2, with the
configuration-independent maximum-norm neighborhood constant `3`. -/
theorem good_route_near_real (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L)
    {V : Set (Rd d)} (hVo : IsOpen V) {u v : Zd d}
    (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hjoin : JoinedIn V (latPt 1 u) (latPt 1 v)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ ∀ z ∈ γ, z ∈ Good ∧
        ∃ w ∈ V, latPt 1 z ∈ obox w (3 * (L + 1)) := by
  obtain ⟨γ, hnd, hch, hhead, hlast, hmem⟩ := good_route_near hd hf
    (smallClusters_of_bad_diameter hf hdiam) one_pos hVo hu hv hjoin
  refine ⟨γ, hnd, hch, hhead, hlast, fun z hz => ?_⟩
  obtain ⟨hgood, w, hw, hzw⟩ := hmem z hz
  refine ⟨hgood, w, hw, fun i => ?_⟩
  have hh := hzw i
  have hD := Nat.ceil_lt_add_one hL
  simp only [mul_one] at hh
  linarith

end PositiveQMetric
