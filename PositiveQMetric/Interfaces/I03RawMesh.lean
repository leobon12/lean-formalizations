import PositiveQMetric.S03.Sharp

/-!
# Proposition 3.3 for the sharp field at any fixed proximity constant (for I03)

SV-03.8–SV-03.11, Proposition 3.3, (3.4)–(3.5), paper text lines 794–847, sharp model. PR-SV-03's
`sv03RawSuccessiveMeshInput_sharp` gives `SV03RawSuccessiveMeshInput` for proximity constants
`C₀ ≤ 1`. §6's menu (Proposition 6.2, SV-06.12) needs `C₀ = 12d` (§6's named input
`S03SharpRawMeshInput`, `S06/BridgedAssembly.lean`). The source remark in
`S04/B_Inputs.lean` ("other fixed values use the same initial good-component route with an
enlarged constant") is carried out here:

* the proximity enters only through the level-`r` initial route of the finite mesh skeleton
  (SV-03.10); with the cluster multiplier `B ≥ C₀ - 4` that route stays in the polynomial box
  of `polynomial_mesh_route` (`i03_initial_route_prox`, `i03_finite_mesh_skeleton_prox`);
* the good-mesh event of PR-SV-03 (`sharpGoodMeshEvent`) is unchanged: its clusters of size
  `2(1+j)²` are a fortiori of size `B(1+j)²` (`i03_smallClusters_mono`);
* the paid-edge and terminal costs and the raw bound are PR-SV-03's sharp proofs with the
  constant `15 = 3·2+9` replaced by `3B+9` and the tube constant `17` by `3B+11`
  (`i03_raw_successive_mesh_bound_sharp_prox`);
* `i03_sv03RawSuccessiveMeshInput_sharp_prox`: the named input for every `C₀ ≤ B + 4`;
  `i03_s03SharpRawMeshInput`: §6's `S03SharpRawMeshInput d` for `d ≥ 3` (with `B = 12d`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox nbr)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped NNReal ENNReal

namespace PositiveQMetric.Interfaces

open PositiveQMetric

variable {d : ℕ}

/-- `SmallClusters` is monotone in the diameter bound. -/
theorem i03_smallClusters_mono {O : Set (Zd d)} {D D' : ℕ} (h : SmallClusters O D)
    (hD : D ≤ D') : SmallClusters O D' := by
  intro C hC
  obtain ⟨hb, hdiam⟩ := h C hC
  refine ⟨hb, fun y hy y' hy' i => (hdiam y hy y' hy' i).trans ?_⟩
  exact_mod_cast hD

/-! ### The skeleton at proximity `C₀ ≤ B + 4` -/

/-- SV-03.10's initial route for endpoints at maximum distance `C₀·2^{-r}`, `C₀ ≤ B + 4`. -/
theorem i03_initial_route_prox (hd : 3 ≤ d) (B : ℕ)
    (Good : ℕ → Set (Zd d)) {r n : ℕ} (hrn : r < n)
    (hf : (Good r)ᶜ.Finite) (hs : SmallClusters (Good r) (B * (1 + r) ^ 2))
    {x y : Rd d} {sx sy : ℕ → Zd d}
    (hsx : MeshRepresentatives B Good r n x sx)
    (hsy : MeshRepresentatives B Good r n y sy) {C₀ : ℝ} (hC₀ : C₀ ≤ B + 4)
    (hxy : ∀ i, |x i - y i| ≤ C₀ * rscale r) :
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
    have hrs := rscale_pos r
    have hC : C₀ * rscale r ≤ ((B : ℝ) + 4) * ((1 + (r : ℝ)) ^ 2 * rscale r) := by
      have hB4 : (0 : ℝ) ≤ (B : ℝ) + 4 := by positivity
      calc C₀ * rscale r ≤ ((B : ℝ) + 4) * rscale r := mul_le_mul_of_nonneg_right hC₀ hrs.le
        _ ≤ ((B : ℝ) + 4) * ((1 + (r : ℝ)) ^ 2 * rscale r) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hrs.le hp) hB4
    have hpr : 0 ≤ (1 + (r : ℝ)) ^ 2 * rscale r :=
      mul_nonneg (sq_nonneg _) (rscale_pos r).le
    push_cast at h1 hpr hC ⊢
    nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hpr]

/-- SV-03.10, the finite skeleton for endpoints at maximum distance `C₀·2^{-r}`, `C₀ ≤ B + 4`. -/
theorem i03_finite_mesh_skeleton_prox (hd : 3 ≤ d) (B : ℕ) (Good : ℕ → Set (Zd d))
    (hf : ∀ m, (Good m)ᶜ.Finite) {r n : ℕ} (hrn : r < n)
    (hgood : ∀ m, r ≤ m → m < n → SmallClusters (Good m) (B * (1 + m) ^ 2))
    (hnice : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2))
    {C₀ : ℝ} (hC₀ : C₀ ≤ B + 4)
    {x y : Rd d} (hxy : ∀ i, |x i - y i| ≤ C₀ * rscale r) :
    Nonempty (FiniteMeshSkeleton B Good r n x y) := by
  classical
  obtain ⟨sx, hsx⟩ := exists_mesh_representatives hd B Good hf hnice x
  obtain ⟨sy, hsy⟩ := exists_mesh_representatives hd B Good hf hnice y
  obtain ⟨initial, hinitial⟩ := i03_initial_route_prox hd B Good hrn
    (hf r) (hgood r le_rfl hrn) hsx hsy hC₀ hxy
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

/-! ### Sharp costs with the enlarged constant -/

/-- The tube constant for cluster multiplier `B`. -/
def i03TubeConstant (B : ℕ) : ℝ := 3 * B + 11

/-- The raw chain constant for cluster multiplier `B`. -/
def i03ChainConstant (d B : ℕ) : ℝ :=
  2 * ((10 * B + 27 : ℕ) : ℝ) ^ d + 2 * ((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d + 1

theorem i03ChainConstant_pos (d B : ℕ) : 0 < i03ChainConstant d B := by
  unfold i03ChainConstant; positivity

private theorem i03_distance_le_tube_sup (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
    {A : ℝ} {m : ℕ} {S U V : Set (Space d)} (hS : Bornology.IsBounded S)
    (hVc : Convex ℝ V) (hVT : V ⊆ tube A m S) (hVU : V ⊆ U)
    {x y : Space d} (hx : x ∈ V) (hy : y ∈ V) :
    weightedDistanceIn ξ φ U x y ≤
      ENNReal.ofReal (Real.exp (ξ * tubeSup φ A m S) * ‖y - x‖) := by
  calc weightedDistanceIn ξ φ U x y ≤ weightedDistanceIn ξ φ V x y :=
        weightedDistanceIn_anti ξ φ hVU x y
    _ = ENNReal.ofReal (lfppDistOn ξ φ V x y) :=
      weightedDistanceIn_eq_ofReal ξ φ.continuous (PcwJoined.of_convex hVc hx hy)
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex φ.continuous hVc hx hy
        (fun z hz => mul_le_mul_of_nonneg_left (le_tubeSup φ A m hS (hVT hz)) hξ))

private theorem i03_edge_mem_tube (B : ℕ) {j : ℕ} {S : Set (Space d)} {x a z : Space d}
    (hx : x ∈ S) (ha : a ∈ cbox x (((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hz : z ∈ obox a (2 * rscale j)) :
    z ∈ tube (i03TubeConstant B) j S := by
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  apply cbox_subset_tube (by unfold i03TubeConstant; positivity) hx le_rfl
  intro i
  have h₂ := hz i
  have h₃ := ha i
  have htri : |z i - x i| ≤ |z i - a i| + |a i - x i| := abs_sub_le _ _ _
  have htwo : 2 * rscale j ≤ 2 * (1 + (j : ℝ)) ^ 2 * rscale j := by
    nlinarith [rscale_pos j]
  unfold i03TubeConstant
  push_cast at h₃
  nlinarith

private theorem i03_paid_edge_cost (B : ℕ) {j : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ)
    (φ f G : C(Space d, ℝ))
    {b : ℝ} {S U Wplus : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (i03TubeConstant B) j S ⊆ U ∩ Wplus)
    {x : Space d} (hx : x ∈ S) {a v : Zd d}
    (ha : latPt (rscale j) a ∈ cbox x (((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hgood : latPt (rscale j) a ∉ Wplus ∨ ∀ v, LAdj a v →
      lfppDistOn ξ f (obox (latPt (rscale j) a) (2 * rscale j))
        (latPt (rscale j) a) (latPt (rscale j) v) ≤ rscale j * b)
    (hav : LAdj a v) (hsplit : ∀ w, φ w = G w + f w) :
    weightedDistanceIn ξ φ U (latPt (rscale j) a) (latPt (rscale j) v) ≤
      ENNReal.ofReal (rscale j * b * Real.exp (ξ * tubeSup G (i03TubeConstant B) j S)) := by
  have hedge : obox (latPt (rscale j) a) (2 * rscale j) ⊆ tube (i03TubeConstant B) j S :=
    fun z hz => i03_edge_mem_tube B hx ha hz
  have haT : latPt (rscale j) a ∈ tube (i03TubeConstant B) j S :=
    hedge (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
  have hactual := hgood.resolve_left (not_not.mpr (hfit haT).2)
  refine (weightedDistanceIn_anti ξ φ (fun z hz => (hfit (hedge hz)).1) _ _).trans ?_
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous (edge_pcwJoined (rscale_pos j) hav)]
  apply ENNReal.ofReal_le_ofReal
  have he : ∀ z ∈ obox (latPt (rscale j) a) (2 * rscale j),
      Real.exp (ξ * φ z) ≤
        Real.exp (ξ * tubeSup G (i03TubeConstant B) j S) * Real.exp (ξ * f z) := by
    intro z hz
    rw [hsplit z, mul_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_tubeSup G _ j hS (hedge hz)) hξ)) (Real.exp_pos _).le
  calc lfppDistOn ξ φ _ _ _ ≤
        Real.exp (ξ * tubeSup G (i03TubeConstant B) j S) * lfppDistOn ξ f _ _ _ :=
      lfppDistOn_le_mul_of_exp_le φ.continuous f.continuous (Real.exp_pos _).le he
    _ ≤ Real.exp (ξ * tubeSup G (i03TubeConstant B) j S) * (rscale j * b) :=
      mul_le_mul_of_nonneg_left (hactual v hav) (Real.exp_pos _).le
    _ = _ := by ring

private theorem i03_terminal_cost (B : ℕ) (hd : 1 ≤ d) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (φ : C(Space d, ℝ))
    {n : ℕ} {S U : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (i03TubeConstant B) n S ⊆ U) {x y : Space d} (hx : x ∈ S)
    (hy : y ∈ cbox x (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n))
    (hlen : ‖y - x‖ ≤ Real.sqrt d * (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n)) :
    weightedDistanceIn ξ φ U x y ≤ ENNReal.ofReal
      (((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup φ (i03TubeConstant B) n S)) := by
  have hr := rscale_pos n
  have hVT : cbox x (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n) ⊆
      tube (i03TubeConstant B) n S := by
    apply cbox_subset_tube (by unfold i03TubeConstant; positivity) hx
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hr.le
    unfold i03TubeConstant; push_cast; linarith
  have hxbox : x ∈ cbox x (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n) := by
    intro i
    simp only [sub_self, abs_zero]
    positivity
  have hh := i03_distance_le_tube_sup ξ hξ φ hS
    (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) hVT (fun z hz => hfit (hVT hz)) hxbox hy
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpoly : (1 + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ (2 * d) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)
  calc Real.exp (ξ * tubeSup φ (i03TubeConstant B) n S) * ‖y - x‖
      ≤ Real.exp (ξ * tubeSup φ (i03TubeConstant B) n S) *
        (Real.sqrt d * (((3 * B + 9 : ℕ) : ℝ) * (1 + (n : ℝ)) ^ 2 * rscale n)) :=
      mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le
    _ = (((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d * rscale n *
          Real.exp (ξ * tubeSup φ (i03TubeConstant B) n S)) * (1 + (n : ℝ)) ^ 2 := by ring
    _ ≤ (((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d * rscale n *
          Real.exp (ξ * tubeSup φ (i03TubeConstant B) n S)) * (1 + (n : ℝ)) ^ (2 * d) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

/-! ### The raw bound (3.5) at proximity `C₀ ≤ B + 4` -/

/-- SV-03.11, sharp model, (3.5) for endpoints at maximum distance `C₀·2^{-r}` with
`C₀ ≤ B + 4`, `2 ≤ B`, on PR-SV-03's sharp good-mesh event. -/
theorem i03_raw_successive_mesh_bound_sharp_prox (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x))
    (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1) (B : ℕ) (hB : 2 ≤ B)
    {C₀ : ℝ} (hC₀ : C₀ ≤ B + 4)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sharpGoodMeshEvent P Hs hc ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r) (hrn : r ≤ n) {S U W : Set (Space d)}
    (hS : Bornology.IsBounded S) (hW : W ⊆ Wplus)
    (hfit : ∀ j ∈ Finset.Icc r n, tube (i03TubeConstant B) j S ⊆ U ∩ W)
    {x y : Space d} (hx : x ∈ S) (hy : y ∈ S) (hxy : maxDistance x y ≤ C₀ * rscale r) :
    weightedDistanceIn ξ (sourceSharp Hs hc n ω) U x y ≤ ENNReal.ofReal
      (i03ChainConstant d B * rawChainBudget ξ (fun j => sourceSharp Hs hc j ω)
        (fun j => sourceSharp Hs hc j ω)
        (pointQuantile P (fun k => sourceSharp Hs hc k) ξ q) (i03TubeConstant B) S r n) := by
  let X := sourceSharp Hs hc
  let F := sharpFine Hs hc
  have hX : ∀ t, Measurable (X t) := fun t => Bridges.measurable_sourceSharp hc hm t
  let A := i03TubeConstant B
  let b := pointQuantile P (fun k => X k) ξ q
  let φ := X n ω
  have hA : 0 ≤ A := by dsimp [A, i03TubeConstant]; positivity
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hfit' : ∀ j ∈ Finset.Icc r n, tube A j S ⊆ U ∩ Wplus := by
    intro j hj z hz
    exact ⟨(hfit j hj hz).1, hW (hfit j hj hz).2⟩
  have hxU : x ∈ U := (hfit r (by simp [hrn]) (subset_tube A hA r S hx)).1
  have hrs := rscale_pos r
  have hC₀' : 0 ≤ C₀ * rscale r := (show 0 ≤ maxDistance x y from dist_nonneg).trans hxy
  have hcoords := (maxDistance_le_iff hC₀').mp hxy
  have hCc : (2 : ℝ) * ((10 * B + 27 : ℕ) : ℝ) ^ d ≤ i03ChainConstant d B := by
    unfold i03ChainConstant
    have : 0 ≤ 2 * ((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d := by positivity
    linarith
  have hCt : 2 * ((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d ≤ i03ChainConstant d B := by
    unfold i03ChainConstant
    have : 0 ≤ 2 * ((10 * B + 27 : ℕ) : ℝ) ^ d := by positivity
    linarith
  rcases lt_or_eq_of_le hrn with hrn | heq
  · let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
    have hf : ∀ j, (Good j)ᶜ.Finite :=
      fun j => cutoffGoodLabels_bad_finite P X F ξ q hWplus n j ω
    have hgood : ∀ j, r ≤ j → j < n → SmallClusters (Good j) (B * (1 + j) ^ 2) := by
      intro j hj hjn
      exact i03_smallClusters_mono (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).1
        (Nat.mul_le_mul_right _ hB)
    have hnice : ∀ j, r ≤ j → j < n →
        SmallClusters (NiceSitesOf (Good j) (Good (j + 1))) (B * (1 + j) ^ 2) := by
      intro j hj hjn
      have hh := (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).2
      change SmallClusters {v | ω ∈ meshNice
        (cutoffGoodLabels P X F ξ q Wplus n j)
        (cutoffGoodLabels P X F ξ q Wplus n (j + 1)) v} _ at hh
      rw [meshNice_sites] at hh
      exact i03_smallClusters_mono hh (Nat.mul_le_mul_right _ hB)
    obtain ⟨sk⟩ := i03_finite_mesh_skeleton_prox hd B Good hf hrn hgood hnice hC₀ hcoords
    let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
    let E : ℕ → ℝ := fun j => rscale j * b (n - j) * Real.exp (ξ * tubeSup (X j ω) A j S)
    let T : ℝ := ((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      Real.exp (ξ * tubeSup φ A n S)
    have hE : ∀ j ∈ Finset.Ico r n, 0 ≤ E j := by
      intro j _
      exact mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
    have hT : 0 ≤ T := by dsimp [T]; have := rscale_pos n; positivity
    have hedge : ∀ j ∈ Finset.Ico r n, ∀ z ∈ ({x, y} : Set (Rd d)),
        ∀ a ∈ Good j, latPt (rscale j) a ∈ cbox z
          (((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
        ∀ v, LAdj a v → D (latPt (rscale j) a) (latPt (rscale j) v) ≤ ENNReal.ofReal (E j) := by
      intro j hj z hz a hagood hanear v hav
      have hjn : j ≤ n := (Finset.mem_Ico.mp hj).2.le
      have hzS : z ∈ S := by
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hag := hagood
      change ω ∈ cutoffGoodLabels P X F ξ q Wplus n j a at hag
      rw [cutoffGoodLabels_eq P X F ξ q Wplus hjn] at hag
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (i03_paid_edge_cost B ξ hξ.le φ (F (natCutoffs j n hjn) ω) (X j ω) hS
          (hfit' j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, hjn⟩)) hzS
          hanear hag hav (fun w => sharp_split Hs hc ω j n hjn w))
    have hxterm : D x (latPt (rscale (n - 1)) (sk.sx (n - 1))) ≤ ENNReal.ofReal T := by
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (i03_terminal_cost B (by omega) ξ hξ.le φ hS
          (fun z hz => (hfit n (by simp [hrn.le]) hz).1) hx
          sk.terminal_x sk.terminal_x_length)
    have hyterm : D y (latPt (rscale (n - 1)) (sk.sy (n - 1))) ≤ ENNReal.ofReal T := by
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (i03_terminal_cost B (by omega) ξ hξ.le φ hS
          (fun z hz => (hfit n (by simp [hrn.le]) hz).1) hy
          sk.terminal_y sk.terminal_y_length)
    have hraw := finite_mesh_raw_bound sk hrn D (HigherDimLQGMetric.diagPatch_self _)
      (diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U))
      (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
      E hE hT hedge hxterm hyterm
    have hrecovery : weightedDistanceIn ξ φ U x y ≤ D x y :=
      HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
    refine (hrecovery.trans hraw).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) (hE j hj)
    have hterminal : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup φ A n S) := by have := rscale_pos n; positivity
    have hsumEq : (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) =
        ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          Real.exp (ξ * tubeSup (X j ω) A j S) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [E]
      ring
    calc 2 * ((10 * B + 27 : ℕ) : ℝ) ^ d *
          (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) + 2 * T
        = 2 * ((10 * B + 27 : ℕ) : ℝ) ^ d *
            (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) +
          2 * ((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup φ A n S)) := by dsimp [T]; ring
      _ ≤ i03ChainConstant d B * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) +
          i03ChainConstant d B * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup φ A n S)) :=
        add_le_add (mul_le_mul_of_nonneg_right hCc hsum) (mul_le_mul_of_nonneg_right hCt hterminal)
      _ = _ := by rw [hsumEq]; unfold rawChainBudget; dsimp [A, b, φ, X]; ring
  · subst r
    have hp : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hrad : C₀ * rscale n ≤ A * (1 + (n : ℝ)) ^ 2 * rscale n := by
      have hCA : C₀ ≤ A := by dsimp [A, i03TubeConstant]; linarith
      have hA1 : A ≤ A * (1 + (n : ℝ)) ^ 2 := le_mul_of_one_le_right hA hp
      exact mul_le_mul_of_nonneg_right (hCA.trans hA1) (rscale_pos n).le
    have hVT : cbox x (C₀ * rscale n) ⊆ tube A n S := cbox_subset_tube hA hx hrad
    have hxbox : x ∈ cbox x (C₀ * rscale n) := fun i => by simpa using hC₀'
    have hybox : y ∈ cbox x (C₀ * rscale n) := fun i => by
      simpa only [abs_sub_comm] using hcoords i
    have hh := i03_distance_le_tube_sup ξ hξ.le φ hS
      (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _)
      hVT (fun z hz => (hfit n (by simp) (hVT hz)).1) hxbox hybox
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm : ‖y - x‖ ≤ Real.sqrt d * (C₀ * rscale n) :=
      HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hybox
    have hC0B : C₀ ≤ ((3 * B + 9 : ℕ) : ℝ) := by push_cast; linarith
    have hsd := Real.sqrt_nonneg (d : ℝ)
    have hCp : Real.sqrt d * C₀ ≤ i03ChainConstant d B * (1 + (n : ℝ)) ^ (2 * d) := by
      have h1 : Real.sqrt d * C₀ ≤ 2 * ((3 * B + 9 : ℕ) : ℝ) * Real.sqrt d := by
        have h3 : (0 : ℝ) ≤ ((3 * B + 9 : ℕ) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hC0B hsd]
      exact (h1.trans hCt).trans (le_mul_of_one_le_right (i03ChainConstant_pos d B).le
        (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)))
    calc Real.exp (ξ * tubeSup φ A n S) * ‖y - x‖
        ≤ Real.exp (ξ * tubeSup φ A n S) * (Real.sqrt d * (C₀ * rscale n)) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ = Real.exp (ξ * tubeSup φ A n S) * ((Real.sqrt d * C₀) * rscale n) := by ring
      _ ≤ Real.exp (ξ * tubeSup φ A n S) *
          (i03ChainConstant d B * (1 + (n : ℝ)) ^ (2 * d) * rscale n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCp (rscale_pos n).le)
          (Real.exp_pos _).le
      _ = _ := by
        unfold rawChainBudget
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        dsimp [φ, A, X]
        ring

/-! ### The named input at proximity `C₀ ≤ B + 4` -/

private theorem i03_summable_mesh_failure (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => (2 : ℝ) ^ (d * k) *
      Real.exp (-c * (1 + (k : ℝ)) ^ 2)) := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  have hlarge : ∀ᶠ k : ℕ in Filter.atTop,
      ((d : ℝ) * Real.log 2 + 1) / c ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hlarge] with k hk
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hck : (d : ℝ) * Real.log 2 + 1 ≤ c * (k : ℝ) := by
    have := (div_le_iff₀ hc).mp hk
    linarith
  have hmul := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  push_cast
  nlinarith [show (0 : ℝ) ≤ k by positivity]

/-- **`SV03RawSuccessiveMeshInput` for the sharp field at every proximity constant
`C₀ ≤ B + 4`** (`2 ≤ B`), on every working set `Wk ⊆ B̄_R(z)`. The event is PR-SV-03's
`sharpGoodMeshEvent`; the tube constant is `3B+11`. -/
theorem i03_sv03RawSuccessiveMeshInput_sharp_prox (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) {z : Space d} {R : ℝ} {Wk : Set (Space d)}
    (hWk : Wk ⊆ cbox z R) {ξ : ℝ} (hξ : 0 < ξ) (B : ℕ) (hB : 2 ≤ B) {C₀ : ℝ}
    (hC₀ : C₀ ≤ B + 4) :
    SV03RawSuccessiveMeshInput P ξ
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n) Wk C₀ := by
  have := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, hq₀, hq₀1, hc, hC, h⟩ := proposition_3_3_sharp hd hW K hH hK z R
  have hCr := i03ChainConstant_pos d B
  refine ⟨q₀, max C (i03ChainConstant d B), c, i03TubeConstant B, hq₀, hq₀1,
    lt_max_of_lt_left hC, hc, by unfold i03TubeConstant; positivity, fun q hq hq1 => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  let E : ℕ → ℕ → Set Ω := fun m n =>
    if m ≤ n then sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) m n
    else univ
  refine ⟨E, fun m n => ?_, fun m n hmn => ?_,
    fun m n hmn ω hω r hmr hrn S U hU hS hSb hfit x hx y hy hxy => ?_⟩
  · by_cases hmn : m ≤ n
    · simp only [E, hmn, ite_true]; exact (h ξ q hξ hq hq1 m n hmn).1
    · simp only [E, hmn, ite_false]; exact MeasurableSet.univ
  · simp only [E, hmn, ite_true]
    have h2 := (h ξ q hξ hq hq1 m n hmn).2.1
    let f : ℕ → ℝ := fun j => (2 : ℝ) ^ (d * j) * Real.exp (-c * (1 + (j : ℝ)) ^ 2)
    have hf : Summable f := i03_summable_mesh_failure d hc
    have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
    have hg : Summable (fun j : ℕ => if m - 1 ≤ j then f j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hf
      · split_ifs
        · exact hf0 j
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hf0 j
    have hshift : (∑' j : ℕ, if m - 1 ≤ j then f j else 0) = ∑' k : ℕ, f (k + (m - 1)) := by
      rw [← hg.sum_add_tsum_nat_add (m - 1)]
      have h0 : ∑ i ∈ Finset.range (m - 1), (if m - 1 ≤ i then f i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp only [Finset.mem_range] at hi
          simp only [show ¬ (m - 1 ≤ i) by omega, ite_false]
      rw [h0, zero_add]
      exact tsum_congr fun k => by simp only [show m - 1 ≤ k + (m - 1) by omega, ite_true]
    have hsN : Summable fun k => f (k + (m - 1)) := (summable_nat_add_iff (m - 1)).mpr hf
    have hT0 : 0 ≤ ∑' k : ℕ, f (k + (m - 1)) := tsum_nonneg fun k => hf0 _
    calc P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) m n)ᶜ
        = ENNReal.ofReal (P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q
            (cbox z R) m n)ᶜ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C * ∑' k : ℕ, f (k + (m - 1))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hshift]
          exact h2
      _ ≤ ENNReal.ofReal (max C (i03ChainConstant d B) * ∑' k : ℕ, f (k + (m - 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
      _ = ENNReal.ofReal (max C (i03ChainConstant d B)) *
            ∑' k : ℕ, ENNReal.ofReal (f (k + (m - 1))) := by
          rw [ENNReal.ofReal_mul (le_max_of_le_left hC.le),
            ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 _) hsN]
  · simp only [E, hmn, ite_true] at hω
    have hfit' : ∀ j ∈ Finset.Icc r n, tube (i03TubeConstant B) j S ⊆ U ∩ Wk :=
      fun j hj w hw => hfit j hj hw
    have h3 := i03_raw_successive_mesh_bound_sharp_prox hd P Hs (fun k => (hH k).continuous)
      (fun k x => (hH k).measurable x) ξ q hξ hq0 hq1 B hB hC₀ (subset_refl (cbox z R)) hω
      hmr hrn hSb hWk hfit' hx hy hxy
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold rawChainBudget
    have hSum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
        pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q (n - j) *
        Real.exp (ξ * tubeSup (sourceSharp Hs (fun k => (hH k).continuous) j ω)
          (i03TubeConstant B) j S) := by
      apply Finset.sum_nonneg
      intro j _
      have hb := point_quantile_pos hd P
        (fun k : ℕ => sourceSharp Hs (fun k => (hH k).continuous) k)
        (fun k => Bridges.measurable_sourceSharp (fun k => (hH k).continuous)
          (fun k => (hH k).measurable) _) ξ q hq0 hq1 (n - j)
      have := rscale_pos j
      positivity
    have hT : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup (sourceSharp Hs (fun k => (hH k).continuous) n ω)
          (i03TubeConstant B) n S) := by
      have := rscale_pos n
      positivity
    have h1 := mul_le_mul_of_nonneg_right (le_max_right C (i03ChainConstant d B)) hSum
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C (i03ChainConstant d B)) hT
    simp only [Finset.mul_sum] at h1 ⊢
    rw [mul_add]
    simp only [Finset.mul_sum]
    linarith

/-- A support radius of the noise kernel. -/
theorem i03_kernel_radius (K : NoiseKernel d) :
    ∃ R_K : ℝ, ∀ v : Space d, R_K ≤ ‖v‖ → K.1 v = 0 := by
  obtain ⟨r, hr⟩ := K.2.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨r + 1, fun v hv => ?_⟩
  by_contra h
  have hv' := hr (subset_tsupport _ (Function.mem_support.mpr h))
  rw [Metric.mem_closedBall, dist_zero_right] at hv'
  linarith

/-- **Proposition 3.3 for the sharp field at proximity `C₀ = 12d`** on the working cube
`B̄₃`, every white-noise space, every kernel and every `ξ > 0` (the content of §6's
`S03SharpRawMeshInput d`). -/
theorem i03_sv03_sharp_twelve (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {ξ : ℝ}
    (hξ : 0 < ξ) :
    SV03RawSuccessiveMeshInput P ξ
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
      (cbox (0 : Space d) 3) (12 * d) := by
  obtain ⟨R_K, hK⟩ := i03_kernel_radius K
  exact i03_sv03RawSuccessiveMeshInput_sharp_prox hd hW K hH hK (subset_refl _) hξ (12 * d)
    (by omega) (by push_cast; linarith)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_raw_successive_mesh_bound_sharp_prox
#print axioms PositiveQMetric.Interfaces.i03_sv03RawSuccessiveMeshInput_sharp_prox
#print axioms PositiveQMetric.Interfaces.i03_sv03_sharp_twelve
