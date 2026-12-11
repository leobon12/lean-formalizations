import PositiveQMetric.S03.RawBound
import PositiveQMetric.S08.Cells

/-!
# SV-08.5: the one-sided charged chain to a cell's eligible vertex

Proposition 8.2, proof, paper text lines 1702–1706 (PDF p. 31): "On `M ≤ N`, raw chaining gives an
upper attachment charge at depth `ℓ` of the form `C(1+ℓ)^C 2^{-ℓ} B_{N-ℓ} e^{ξ H_ℓ(z) + ξ O_ℓ}`."

Corrected blueprint SV-08.5: the eligible coarse vertex `q_m(x)` depends only on the level-`m` cell
`z_m(x)` (it is the nice representative `rep m z` of that cell, chosen once per outcome, before any
arm); the chain from `x` is *one-sided*: `x → q_{N-1}` (straight terminal segment, charged at the
terminal scale), `q_{ℓ-1} → q_ℓ` (level-`ℓ` good route near `x`, charged at the finer level `ℓ`),
ending at `q_m(x)`. No initial two-point route and no second endpoint chain is paid.

Here `rep` comes from the §3 source event (`sourceGoodMeshEvent`), whose small-cluster bounds at
every level `[M-1, n)` give infinite nice components (Lemma 3.2). The per-level costs are bounded with
the §3 good-edge threshold `2^{-ℓ} b_{n-ℓ}(q)` and the coarse supremum over the polynomial tube around
`x` (later compared to the tube around the cell `z_ℓ(x)` and to `B_{n-ℓ}`).

The three private helpers of `S03/RawBound.lean` (`distance_le_tube_sup`, `paid_edge_cost`,
`terminal_cost`) are restated here with the larger cube constant `18` of the cell representatives;
their proofs are those of S03.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The tube constant of the cell-representative chain. -/
def chainTubeConstant (Rρ : ℝ) : ℝ := 21 + Rρ

/-- `SmallClusters` is monotone in the diameter bound. -/
theorem smallClusters_mono {O : Set (Zd d)} {D D' : ℕ} (h : SmallClusters O D) (hD : D ≤ D') :
    SmallClusters O D' := by
  intro C hC
  obtain ⟨hb, hdiam⟩ := h C hC
  refine ⟨hb, fun y hy y' hy' i => (hdiam y hy y' hy' i).trans ?_⟩
  exact_mod_cast hD

theorem s08_distance_le_tube_sup (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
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

theorem s08_paid_buffer_point_mem_tube {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    {j n : ℕ} (hjn : j ≤ n) {S : Set (Space d)} {x a z y : Space d}
    (hx : x ∈ S)
    (ha : a ∈ cbox x (18 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hz : z ∈ obox a (2 * rscale j)) (hy : y ∈ cbox z (Rρ * rscale n)) :
    y ∈ tube (chainTubeConstant Rρ) j S := by
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hscale : rscale n ≤ (1 + (j : ℝ)) ^ 2 * rscale j :=
    (rscale_le_of_le hjn).trans (le_mul_of_one_le_left (rscale_pos j).le hp)
  have hshift := mul_le_mul_of_nonneg_left hscale hRρ
  apply cbox_subset_tube (by unfold chainTubeConstant; linarith) hx le_rfl
  intro i
  have h₁ := hy i
  have h₂ := hz i
  have h₃ := ha i
  have htri : |y i - x i| ≤ |y i - z i| + |z i - a i| + |a i - x i| := by
    calc |y i - x i| = |(y i - z i) + (z i - a i) + (a i - x i)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have htwo : 2 * rscale j ≤ 2 * (1 + (j : ℝ)) ^ 2 * rscale j := by
    nlinarith [rscale_pos j]
  have hps : 0 ≤ (1 + (j : ℝ)) ^ 2 * rscale j := mul_nonneg (sq_nonneg _) (rscale_pos j).le
  unfold chainTubeConstant
  nlinarith

theorem s08_paid_edge_cost (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {j n : ℕ} (hjn : j ≤ n)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (φ f H : C(Space d, ℝ)) {b : ℝ}
    {S U Wplus : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (chainTubeConstant Rρ) j S ⊆ U ∩ Wplus)
    {x : Space d} (hx : x ∈ S) {a v : Zd d}
    (ha : latPt (rscale j) a ∈ cbox x (18 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hgood : latPt (rscale j) a ∉ Wplus ∨ ∀ v, LAdj a v →
      lfppDistOn ξ f (obox (latPt (rscale j) a) (2 * rscale j))
        (latPt (rscale j) a) (latPt (rscale j) v) ≤ rscale j * b)
    (hav : LAdj a v)
    (hsplit : ∀ x, φ x = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x + f x) :
    weightedDistanceIn ξ φ U (latPt (rscale j) a) (latPt (rscale j) v) ≤
      ENNReal.ofReal (rscale j * b *
        Real.exp (ξ * tubeSup H (chainTubeConstant Rρ) j S)) := by
  have hself : ∀ z : Space d, z ∈ cbox z (Rρ * rscale n) := by
    intro z i
    simpa only [sub_self, abs_zero] using mul_nonneg hRρ (rscale_pos n).le
  have hedge : obox (latPt (rscale j) a) (2 * rscale j) ⊆
      tube (chainTubeConstant Rρ) j S := by
    intro z hz
    exact s08_paid_buffer_point_mem_tube hRρ hjn hx ha hz (hself z)
  have haT : latPt (rscale j) a ∈ tube (chainTubeConstant Rρ) j S :=
    hedge (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
  have hactual := hgood.resolve_left (not_not.mpr (hfit haT).2)
  have hbuffer : edgeMollifierBuffer ρ n (obox (latPt (rscale j) a) (2 * rscale j)) ⊆
      tube (chainTubeConstant Rρ) j S := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨z, hz, hy⟩ := hy
    exact s08_paid_buffer_point_mem_tube hRρ hjn hx ha hz
      (mollifierTest_tsupport_subset ρ hρ n z hy)
  exact (weightedDistanceIn_anti ξ φ (fun z hz => (hfit (hedge hz)).1) _ _).trans
    (good_edge_full_cost ρ n j φ f H hξ hav hsplit (hactual v hav)
      (isCompact_tube (chainTubeConstant Rρ) j hS) hbuffer)

theorem s08_terminal_cost (hd : 1 ≤ d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ)) {n : ℕ}
    {S U : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (chainTubeConstant Rρ) n S ⊆ U) {x y : Space d} (hx : x ∈ S)
    (hy : y ∈ cbox x (18 * (1 + (n : ℝ)) ^ 2 * rscale n))
    (hlen : ‖y - x‖ ≤ Real.sqrt d * (18 * (1 + (n : ℝ)) ^ 2 * rscale n)) :
    weightedDistanceIn ξ φ U x y ≤ ENNReal.ofReal
      (18 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup φ (chainTubeConstant Rρ) n S)) := by
  have hr := rscale_pos n
  have hVT : cbox x (18 * (1 + (n : ℝ)) ^ 2 * rscale n) ⊆
      tube (chainTubeConstant Rρ) n S := by
    apply cbox_subset_tube (by unfold chainTubeConstant; linarith) hx
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold chainTubeConstant; linarith) (sq_nonneg _)) hr.le
  have hxbox : x ∈ cbox x (18 * (1 + (n : ℝ)) ^ 2 * rscale n) := by
    intro i
    simp only [sub_self, abs_zero]
    positivity
  have hh := s08_distance_le_tube_sup ξ hξ φ hS
    (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) hVT (fun z hz => hfit (hVT hz)) hxbox hy
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpoly : (1 + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ (2 * d) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)
  calc Real.exp (ξ * tubeSup φ (chainTubeConstant Rρ) n S) * ‖y - x‖
      ≤ Real.exp (ξ * tubeSup φ (chainTubeConstant Rρ) n S) *
        (Real.sqrt d * (18 * (1 + (n : ℝ)) ^ 2 * rscale n)) :=
      mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le
    _ = (18 * Real.sqrt d * rscale n *
          Real.exp (ξ * tubeSup φ (chainTubeConstant Rρ) n S)) * (1 + (n : ℝ)) ^ 2 := by ring
    _ ≤ (18 * Real.sqrt d * rscale n *
          Real.exp (ξ * tubeSup φ (chainTubeConstant Rρ) n S)) * (1 + (n : ℝ)) ^ (2 * d) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

/-- **Cell representatives.** On a configuration whose nice sites have small clusters at every
level of `[r,n)`, every level-`m` cell `z` has a representative in the infinite nice component within
`(B+2)(1+m)² 2^{-m}` of the cell corner `2^{-m} z`. One choice serves every point and every arm. -/
theorem exists_cell_representatives (hd : 3 ≤ d) (B : ℕ) (Good : ℕ → Set (Zd d))
    (hf : ∀ m, (Good m)ᶜ.Finite) {r n : ℕ}
    (hs : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (B * (1 + m) ^ 2)) :
    ∃ rep : ℕ → Zd d → Zd d, ∀ m, r ≤ m → m < n → ∀ z : Zd d,
      rep m z ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) (rep m z) ∈ cbox (latPt (rscale m) z)
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m) := by
  -- choose per level and cell, from the representatives of the cell corner
  have hex : ∀ (m : ℕ) (z : Zd d), ∃ v : Zd d, r ≤ m → m < n →
      v ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) v ∈ cbox (latPt (rscale m) z)
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m) := by
    intro m z
    obtain ⟨sx, hsx⟩ := exists_mesh_representatives hd B Good hf hs (latPt (rscale m) z)
    by_cases hm : r ≤ m ∧ m < n
    · exact ⟨sx m, fun _ _ => hsx m hm.1 hm.2⟩
    · exact ⟨0, fun h1 h2 => False.elim (hm ⟨h1, h2⟩)⟩
  choose rep hrep using hex
  exact ⟨rep, fun m hr hn z => hrep m z hr hn⟩

/-- The representatives of the cells containing `x` form a §3 representative sequence for `x`,
with the cube constant enlarged by one cell width. -/
theorem cellRepresentatives_mesh {B : ℕ} {Good : ℕ → Set (Zd d)} {r n : ℕ}
    {rep : ℕ → Zd d → Zd d}
    (hrep : ∀ m, r ≤ m → m < n → ∀ z : Zd d,
      rep m z ∈ infCluster (NiceSitesOf (Good m) (Good (m + 1))) ∧
      latPt (rscale m) (rep m z) ∈ cbox (latPt (rscale m) z)
        (((B : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m)) (x : Space d) :
    MeshRepresentatives (B + 1) Good r n x (fun m => rep m (armCellIndex m x)) := by
  intro m hrm hmn
  obtain ⟨hinf, hnear⟩ := hrep m hrm hmn (armCellIndex m x)
  refine ⟨hinf, fun i => ?_⟩
  have hcell := mem_armDyadicCell_index m x i
  have h1 := hnear i
  have hlat : latPt (rscale m) (armCellIndex m x) i = rscale m * (armCellIndex m x i : ℝ) :=
    HigherDimLFPP.DGZ.latPt_apply _ _ _
  have hxc : |latPt (rscale m) (armCellIndex m x) i - x i| ≤ rscale m := by
    rw [hlat, abs_le]
    change rscale m * (armCellIndex m x i : ℝ) ≤ x.ofLp i ∧
      x.ofLp i < rscale m * ((armCellIndex m x i : ℝ) + 1) at hcell
    constructor <;> nlinarith [hcell.1, hcell.2]
  have htri := abs_sub_le (latPt (rscale m) (rep m (armCellIndex m x)) i)
    (latPt (rscale m) (armCellIndex m x) i) (x i)
  have hp : (1 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hs : rscale m ≤ (1 + (m : ℝ)) ^ 2 * rscale m :=
    le_mul_of_one_le_left (rscale_pos m).le hp
  push_cast
  nlinarith

/-- The cell-indexed chain budget of SV-08.5 at a point: levels `r+1,…,n-1` and the terminal term. -/
def s08ChainBudget (ξ : ℝ) (H X : ℕ → C(Space d, ℝ)) (b : ℕ → ℝ) (A : ℝ)
    (S : Set (Space d)) (r n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
    Real.exp (ξ * tubeSup (H j) A j S)) +
  (1 + (n : ℝ)) ^ (2 * d) * rscale n * Real.exp (ξ * tubeSup (X n) A n S)

/-- The universal constant of the one-sided chain. -/
def s08ChainConstant (d : ℕ) : ℝ := (57 : ℝ) ^ d + 18 * Real.sqrt d + 1

theorem s08ChainConstant_pos (d : ℕ) : 0 < s08ChainConstant d := by
  unfold s08ChainConstant; positivity

/-- **SV-08.5, upper chain.** On the §3 source event from depth `M`, for every depth `r ∈ [M, n)`,
there are cell representatives `rep` (chosen once per outcome) such that every point `x` whose chain
tubes lie in `U ∩ W` is joined inside `U` to the eligible vertex `rep r (z_r(x))` of its level-`r`
cell at weighted cost at most `C ∑_{ℓ=r+1}^{n-1} (1+ℓ)^{2d} 2^{-ℓ} b_{n-ℓ} e^{ξ sup_{T_ℓ(x)} H_ℓ}
+ C (1+n)^{2d} 2^{-n} e^{ξ sup_{T_n(x)} X_n}`. -/
theorem s08_chain_bound (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r + 1) (hrn : r < n) :
    ∃ rep : ℕ → Zd d → Zd d,
      (∀ m, r ≤ m → m < n → ∀ z : Zd d,
        rep m z ∈ infCluster (NiceSitesOf {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v}
          {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n (m + 1) v}) ∧
        latPt (rscale m) (rep m z) ∈ cbox (latPt (rscale m) z)
          ((4 : ℝ) * (1 + (m : ℝ)) ^ 2 * rscale m)) ∧
      ∀ {U W : Set (Space d)}, W ⊆ Wplus → ∀ x : Space d,
        (∀ j ∈ Finset.Icc r n, tube (chainTubeConstant Rρ) j {x} ⊆ U ∩ W) →
        weightedDistanceIn ξ (X n ω) U x (latPt (rscale r) (rep r (armCellIndex r x))) ≤
          ENNReal.ofReal (s08ChainConstant d * s08ChainBudget ξ (fun j => H j ω)
            (fun j => X j ω) (pointQuantile P (fun k => X k) ξ q)
            (chainTubeConstant Rρ) {x} r n) := by
  classical
  let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
  have hf : ∀ j, (Good j)ᶜ.Finite :=
    fun j => cutoffGoodLabels_bad_finite P X F ξ q hWplus n j ω
  have hgood : ∀ j, r ≤ j → j < n → SmallClusters (Good j) (2 * (1 + j) ^ 2) := by
    intro j hj hjn
    exact (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).1
  have hnice : ∀ j, r ≤ j → j < n →
      SmallClusters (NiceSitesOf (Good j) (Good (j + 1))) (2 * (1 + j) ^ 2) := by
    intro j hj hjn
    have hh := (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).2
    change SmallClusters {v | ω ∈ meshNice
      (cutoffGoodLabels P X F ξ q Wplus n j)
      (cutoffGoodLabels P X F ξ q Wplus n (j + 1)) v} _ at hh
    rw [meshNice_sites] at hh
    exact hh
  obtain ⟨rep, hrep⟩ := exists_cell_representatives hd 2 Good hf hnice
  refine ⟨rep, fun m hrm hmn z => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hrep m hrm hmn z
    refine ⟨h1, ?_⟩
    convert h2 using 2
    norm_num
  intro U W hW x hfit
  let A := chainTubeConstant Rρ
  let b := pointQuantile P (fun k => X k) ξ q
  let φ := X n ω
  have hA : 0 ≤ A := by dsimp [A, chainTubeConstant]; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hS : Bornology.IsBounded ({x} : Set (Space d)) := Bornology.isBounded_singleton
  have hfit' : ∀ j ∈ Finset.Icc r n, tube A j {x} ⊆ U ∩ Wplus := by
    intro j hj z hz
    exact ⟨(hfit j hj hz).1, hW (hfit j hj hz).2⟩
  have hxU : x ∈ U := (hfit r (by simp [hrn.le]) (subset_tube A hA r {x} rfl)).1
  -- the representative sequence of `x`
  let sx : ℕ → Zd d := fun m => rep m (armCellIndex m x)
  have hsx : MeshRepresentatives 3 Good r n x sx := cellRepresentatives_mesh hrep x
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  let E : ℕ → ℝ := fun j => rscale j * b (n - j) * Real.exp (ξ * tubeSup (H j ω) A j {x})
  have hE : ∀ j, 0 ≤ E j := fun j =>
    mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
  -- paid fine edges at every level `j ∈ (r, n]` near `x`
  have hlevel : ∀ j, r < j → j < n → ∀ a ∈ Good j,
      latPt (rscale j) a ∈ cbox x (((3 * 3 + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
      ∀ v, LAdj a v → D (latPt (rscale j) a) (latPt (rscale j) v) ≤ ENNReal.ofReal (E j) := by
    intro j hrj hjn' a hagood hanear v hav
    have hjn : j ≤ n := hjn'.le
    have hag := hagood
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n j a at hag
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hjn] at hag
    have hsplit : ∀ w, φ w = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont (H j ω)) w +
        F (natCutoffs j n hjn) ω w := regularSplitEvent_split hω.1 j n hjn
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (s08_paid_edge_cost ρ hRρ hρ hjn ξ hξ.le φ (F (natCutoffs j n hjn) ω) (H j ω) hS
        (hfit' j (Finset.mem_Icc.mpr ⟨hrj.le, hjn⟩)) rfl (by simpa using hanear) hag hav hsplit)
  -- the level-`(m+1)` routes and their costs
  have hroute : ∀ m, r ≤ m → m + 1 < n →
      D (latPt (rscale m) (sx m)) (latPt (rscale (m + 1)) (sx (m + 1))) ≤
        ENNReal.ofReal (((10 * 3 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) *
          E (m + 1)) := by
    intro m hrm hmn
    have hsmall : SmallClusters (Good (m + 1)) (3 * (1 + (m + 1)) ^ 2) :=
      smallClusters_mono (hgood (m + 1) (by omega) (by omega))
        (Nat.mul_le_mul_right _ (by norm_num))
    obtain ⟨γ, hγ⟩ := mesh_representatives_successive_route hd 3 Good hrm hmn
      (hf (m + 1)) hsmall hsx
    have hcost := skeletonRoute_cost hγ D (HigherDimLQGMetric.diagPatch_self _)
      (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
      (hE (m + 1)) (fun a ha v _ hav => by
        obtain ⟨hagood, hanear, -⟩ := hγ.2.2.2.2.2 a ha
        exact hlevel (m + 1) (by omega) (by omega) a hagood hanear v hav)
    rwa [show latPt (rscale (m + 1)) (2 • sx m) = latPt (rscale m) (sx m) from
      latPt_two_smul m (sx m)] at hcost
  -- the chain from the level-`r` representative to the level-`(n-1)` one
  have hchain := distance_le_Ico_sum D (HigherDimLQGMetric.diagPatch_self _)
    (diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U))
    (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
    (fun m => latPt (rscale m) (sx m)) (r := r) (n := n - 1) (by omega)
    (fun m => ENNReal.ofReal (((10 * 3 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)))
    (fun m hrm hmn => hroute m hrm (by omega))
  -- the terminal segment
  obtain ⟨hterm1, hterm2⟩ := mesh_representatives_terminal 3 Good hrn hsx
  let T : ℝ := 18 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
    Real.exp (ξ * tubeSup φ A n {x})
  have hT : 0 ≤ T := by dsimp [T]; have := rscale_pos n; positivity
  have hxterm : D x (latPt (rscale (n - 1)) (sx (n - 1))) ≤ ENNReal.ofReal T :=
    (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (s08_terminal_cost (by omega) hRρ ξ hξ.le φ hS
        (fun z hz => (hfit n (by simp [hrn.le]) hz).1) rfl
        (by simpa using hterm1) (by simpa using hterm2))
  have hrecovery : weightedDistanceIn ξ φ U x (latPt (rscale r) (sx r)) ≤
      D x (latPt (rscale r) (sx r)) :=
    HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
  have hsym := diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U)
  have htri := HigherDimLQGMetric.diagPatch_triangle
    (weightedDistanceIn_triangle ξ φ.continuous U)
  have hsum_nonneg : ∀ m ∈ Finset.Ico r (n - 1), 0 ≤ ((10 * 3 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1) := fun m _ => by
    have := hE (m + 1); positivity
  have hmain : D x (latPt (rscale r) (sx r)) ≤ ENNReal.ofReal
      (T + ∑ m ∈ Finset.Ico r (n - 1), ((10 * 3 + 27 : ℕ) : ℝ) ^ d *
        (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) := by
    calc D x (latPt (rscale r) (sx r))
        ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          D (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)) := htri _ _ _
      _ ≤ ENNReal.ofReal T + ∑ m ∈ Finset.Ico r (n - 1), ENNReal.ofReal
          (((10 * 3 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) := by
          exact add_le_add hxterm ((hsym _ _).le.trans hchain)
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg,
            ← ENNReal.ofReal_add hT (Finset.sum_nonneg hsum_nonneg)]
  refine (hrecovery.trans hmain).trans (ENNReal.ofReal_le_ofReal ?_)
  -- reindex the chain sum and compare constants
  have hreindex : (∑ m ∈ Finset.Ico r (n - 1), ((10 * 3 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) =
      (57 : ℝ) ^ d * ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j := by
    rw [Finset.mul_sum]
    have h1 : Finset.Ico (r + 1) n = (Finset.Ico r (n - 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hj; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨by omega, by omega⟩
    rw [h1, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Function.Embedding.coeFn_mk]
    norm_num
    ring
  rw [hreindex]
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hE j)
  have hterminal : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      Real.exp (ξ * tubeSup φ A n {x}) := by have := rscale_pos n; positivity
  have hC1 : (57 : ℝ) ^ d ≤ s08ChainConstant d := by
    unfold s08ChainConstant; nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hC2 : 18 * Real.sqrt d ≤ s08ChainConstant d := by
    unfold s08ChainConstant; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 57) d]
  have hsumEq : (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) =
      ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
        Real.exp (ξ * tubeSup (H j ω) A j {x}) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [E]
    ring
  calc T + (57 : ℝ) ^ d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j)
      = 18 * Real.sqrt d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {x})) +
        (57 : ℝ) ^ d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) := by
        dsimp [T]; ring
    _ ≤ s08ChainConstant d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {x})) +
        s08ChainConstant d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) :=
        add_le_add (mul_le_mul_of_nonneg_right hC2 hterminal)
          (mul_le_mul_of_nonneg_right hC1 hsum)
    _ = _ := by rw [hsumEq]; unfold s08ChainBudget; dsimp [A, b, φ]; ring

end PositiveQMetric

#print axioms PositiveQMetric.s08_chain_bound
