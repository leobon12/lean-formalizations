import PositiveQMetric.S03.SourceLabels
import PositiveQMetric.S03.CoarseCost
import PositiveQMetric.S03.RawDeterministic
import PositiveQMetric.S03.CubeBoundary

/-!
# The simultaneous raw point and cube-boundary bounds (SV-03.11–12)

Proposition 3.3 / (3.5), paper text lines 794–847. The cutoff event is fixed before
endpoints or sets are examined. Paid edges remain in the inspection region, and their
mollifier buffers remain in the displayed literal tubes. Euclidean speeds are retained
on the two terminal segments. The terminal case `r=n`, including `n=0`, is explicit.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Fixed slack for basepoint radius 15, edge radius 2 and the actual mollifier radius. -/
def rawTubeConstant (Rρ : ℝ) : ℝ := 17 + Rρ

/-- A single geometric constant for finite edge counts and Euclidean terminal lengths. -/
def rawChainConstant (d : ℕ) : ℝ := 2 * (47 : ℝ) ^ d + 30 * Real.sqrt d + 1

theorem rawChainConstant_pos (d : ℕ) : 0 < rawChainConstant d := by
  unfold rawChainConstant
  positivity

/-- The exact sum and terminal term of (3.5), with the universal constant factored out. -/
def rawChainBudget (ξ : ℝ) (H X : ℕ → C(Space d, ℝ)) (b : ℕ → ℝ)
    (A : ℝ) (S : Set (Space d)) (r n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
    Real.exp (ξ * tubeSup (H j) A j S)) +
  (1 + (n : ℝ)) ^ (2 * d) * rscale n * Real.exp (ξ * tubeSup (X n) A n S)

/-- The actual scaled mollifier test has maximum-norm support radius `Rρ*r_n`.
The standing support radius is Euclidean, as in the paper's kernel data. -/
theorem mollifierTest_tsupport_subset (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (n : ℕ) (x : Space d) :
    tsupport (mollifierTest ρ (dyadicScale n) x) ⊆ cbox x (Rρ * rscale n) := by
  apply (HigherDimLFPP.DGZ.isClosed_cbox x _).closure_subset_iff.mpr
  intro y hy
  have hn : ρ.1 ((dyadicScale n).1⁻¹ • (x - y)) ≠ 0 := by
    intro hz
    exact hy (by simp only [mollifierTest_apply, hz, mul_zero])
  have hr := hρ (subset_tsupport ρ.1 hn)
  have hnorm : ‖(dyadicScale n).1⁻¹ • (x - y)‖ ≤ Rρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (dyadicScale n).2)] at hnorm
  have hnorm' : ‖x - y‖ ≤ Rρ * (dyadicScale n).1 := by
    have hh := mul_le_mul_of_nonneg_left hnorm (dyadicScale n).2.le
    rw [← mul_assoc, mul_inv_cancel₀ (dyadicScale n).2.ne', one_mul] at hh
    simpa only [mul_comm] using hh
  rw [dyadicScale_nat] at hnorm'
  intro i
  have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (x - y) i
  have hi' : |y i - x i| ≤ ‖x - y‖ := by simpa only [PiLp.sub_apply, abs_sub_comm] using hi
  exact hi'.trans hnorm'

private theorem distance_le_tube_sup (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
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

private lemma polynomial_square_le (hd : 1 ≤ d) (n : ℕ) :
    (1 + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ (2 * d) := by
  exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)

private lemma paid_buffer_point_mem_tube {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    {j n : ℕ} (hjn : j ≤ n) {S : Set (Space d)} {x a z y : Space d}
    (hx : x ∈ S)
    (ha : a ∈ cbox x (15 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hz : z ∈ obox a (2 * rscale j)) (hy : y ∈ cbox z (Rρ * rscale n)) :
    y ∈ tube (rawTubeConstant Rρ) j S := by
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hscale : rscale n ≤ (1 + (j : ℝ)) ^ 2 * rscale j :=
    (rscale_le_of_le hjn).trans (le_mul_of_one_le_left (rscale_pos j).le hp)
  have hshift := mul_le_mul_of_nonneg_left hscale hRρ
  apply cbox_subset_tube (by unfold rawTubeConstant; linarith) hx le_rfl
  intro i
  have h₁ := hy i
  have h₂ := hz i
  have h₃ := ha i
  have htri : |y i - x i| ≤ |y i - z i| + |z i - a i| + |a i - x i| := by
    calc |y i - x i| = |(y i - z i) + (z i - a i) + (a i - x i)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have htwo : 2 * rscale j ≤ 2 * (1 + (j : ℝ)) ^ 2 * rscale j := by
    nlinarith [rscale_pos j]
  unfold rawTubeConstant
  nlinarith

private theorem paid_edge_cost (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {j n : ℕ} (hjn : j ≤ n)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (φ f H : C(Space d, ℝ)) {b : ℝ}
    {S U Wplus : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (rawTubeConstant Rρ) j S ⊆ U ∩ Wplus)
    {x : Space d} (hx : x ∈ S) {a v : Zd d}
    (ha : latPt (rscale j) a ∈ cbox x (15 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hgood : latPt (rscale j) a ∉ Wplus ∨ ∀ v, LAdj a v →
      lfppDistOn ξ f (obox (latPt (rscale j) a) (2 * rscale j))
        (latPt (rscale j) a) (latPt (rscale j) v) ≤ rscale j * b)
    (hav : LAdj a v)
    (hsplit : ∀ x, φ x = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x + f x) :
    weightedDistanceIn ξ φ U (latPt (rscale j) a) (latPt (rscale j) v) ≤
      ENNReal.ofReal (rscale j * b * Real.exp (ξ * tubeSup H (rawTubeConstant Rρ) j S)) := by
  have hA : 0 ≤ rawTubeConstant Rρ := by unfold rawTubeConstant; linarith
  have hself : ∀ z : Space d, z ∈ cbox z (Rρ * rscale n) := by
    intro z i
    simpa only [sub_self, abs_zero] using mul_nonneg hRρ (rscale_pos n).le
  have hedge : obox (latPt (rscale j) a) (2 * rscale j) ⊆ tube (rawTubeConstant Rρ) j S := by
    intro z hz
    exact paid_buffer_point_mem_tube hRρ hjn hx ha hz (hself z)
  have haT : latPt (rscale j) a ∈ tube (rawTubeConstant Rρ) j S :=
    hedge (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
  have hactual := hgood.resolve_left (not_not.mpr (hfit haT).2)
  have hbuffer : edgeMollifierBuffer ρ n (obox (latPt (rscale j) a) (2 * rscale j)) ⊆
      tube (rawTubeConstant Rρ) j S := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨z, hz, hy⟩ := hy
    exact paid_buffer_point_mem_tube hRρ hjn hx ha hz (mollifierTest_tsupport_subset ρ hρ n z hy)
  exact (weightedDistanceIn_anti ξ φ (fun z hz => (hfit (hedge hz)).1) _ _).trans
    (good_edge_full_cost ρ n j φ f H hξ hav hsplit (hactual v hav)
      (isCompact_tube (rawTubeConstant Rρ) j hS) hbuffer)

private theorem terminal_cost (hd : 1 ≤ d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ)) {n : ℕ}
    {S U : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (rawTubeConstant Rρ) n S ⊆ U) {x y : Space d} (hx : x ∈ S)
    (hy : y ∈ cbox x (15 * (1 + (n : ℝ)) ^ 2 * rscale n))
    (hlen : ‖y - x‖ ≤ Real.sqrt d * (15 * (1 + (n : ℝ)) ^ 2 * rscale n)) :
    weightedDistanceIn ξ φ U x y ≤ ENNReal.ofReal
      (15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S)) := by
  have hr := rscale_pos n
  have hVT : cbox x (15 * (1 + (n : ℝ)) ^ 2 * rscale n) ⊆
      tube (rawTubeConstant Rρ) n S := by
    apply cbox_subset_tube (by unfold rawTubeConstant; linarith) hx
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold rawTubeConstant; linarith) (sq_nonneg _)) hr.le
  have hxbox : x ∈ cbox x (15 * (1 + (n : ℝ)) ^ 2 * rscale n) := by
    intro i
    simp only [sub_self, abs_zero]
    positivity
  have hh := distance_le_tube_sup ξ hξ φ hS
    (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) hVT (fun z hz => hfit (hVT hz)) hxbox hy
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpoly := polynomial_square_le hd n
  calc Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S) * ‖y - x‖
      ≤ Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S) *
        (Real.sqrt d * (15 * (1 + (n : ℝ)) ^ 2 * rscale n)) :=
      mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le
    _ = (15 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S)) *
        (1 + (n : ℝ)) ^ 2 := by ring
    _ ≤ (15 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S)) *
        (1 + (n : ℝ)) ^ (2 * d) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

/-- SV-03.11, Proposition 3.3 / (3.5): the raw finite-cutoff bound, simultaneous in
all endpoints and all bounded sets whose displayed tubes fit in the working region.
The constants depend only on dimension and the actual mollifier support radius. -/
theorem raw_successive_mesh_bound (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} (_hMn : M ≤ n) {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r) (hrn : r ≤ n) {S U W : Set (Space d)}
    (_hU : IsOpen U) (_hSn : S.Nonempty) (hS : Bornology.IsBounded S) (hW : W ⊆ Wplus)
    (hfit : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j S ⊆ U ∩ W)
    {x y : Space d} (hx : x ∈ S) (hy : y ∈ S) (hxy : maxDistance x y ≤ rscale r) :
    weightedDistanceIn ξ (X n ω) U x y ≤ ENNReal.ofReal
      (rawChainConstant d * rawChainBudget ξ (fun j => H j ω) (fun j => X j ω)
        (pointQuantile P (fun k => X k) ξ q) (rawTubeConstant Rρ) S r n) := by
  let A := rawTubeConstant Rρ
  let b := pointQuantile P (fun k => X k) ξ q
  let φ := X n ω
  have hA : 0 ≤ A := by dsimp [A, rawTubeConstant]; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hfit' : ∀ j ∈ Finset.Icc r n, tube A j S ⊆ U ∩ Wplus := by
    intro j hj z hz
    exact ⟨(hfit j hj hz).1, hW (hfit j hj hz).2⟩
  have hxU : x ∈ U := (hfit r (by simp [hrn]) (subset_tube A hA r S hx)).1
  have hcoords := (maxDistance_le_iff (rscale_pos r).le).mp hxy
  rcases lt_or_eq_of_le hrn with hrn | heq
  · let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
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
    obtain ⟨sk⟩ := finite_mesh_skeleton hd 2 Good hf hrn hgood hnice hcoords
    let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
    let E : ℕ → ℝ := fun j => rscale j * b (n - j) * Real.exp (ξ * tubeSup (H j ω) A j S)
    let T : ℝ := 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      Real.exp (ξ * tubeSup φ A n S)
    have hE : ∀ j ∈ Finset.Ico r n, 0 ≤ E j := by
      intro j _
      exact mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
    have hT : 0 ≤ T := by dsimp [T]; have := rscale_pos n; positivity
    have hedge : ∀ j ∈ Finset.Ico r n, ∀ z ∈ ({x, y} : Set (Rd d)),
        ∀ a ∈ Good j, latPt (rscale j) a ∈ cbox z
          (((3 * 2 + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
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
      have hsplit : ∀ w, φ w = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont (H j ω)) w +
          F (natCutoffs j n hjn) ω w := regularSplitEvent_split hω.1 j n hjn
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (paid_edge_cost ρ hRρ hρ hjn ξ hξ.le φ (F (natCutoffs j n hjn) ω) (H j ω) hS
          (hfit' j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, hjn⟩)) hzS
          (by simpa using hanear) hag hav hsplit)
    have hxterm : D x (latPt (rscale (n - 1)) (sk.sx (n - 1))) ≤ ENNReal.ofReal T := by
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (terminal_cost (by omega) hRρ ξ hξ.le φ hS
          (fun z hz => (hfit n (by simp [hrn.le]) hz).1) hx
          (by simpa using sk.terminal_x) (by simpa using sk.terminal_x_length))
    have hyterm : D y (latPt (rscale (n - 1)) (sk.sy (n - 1))) ≤ ENNReal.ofReal T := by
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (terminal_cost (by omega) hRρ ξ hξ.le φ hS
          (fun z hz => (hfit n (by simp [hrn.le]) hz).1) hy
          (by simpa using sk.terminal_y) (by simpa using sk.terminal_y_length))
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
    have hCr : 2 * (47 : ℝ) ^ d ≤ rawChainConstant d := by
      unfold rawChainConstant
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hCt : 30 * Real.sqrt d ≤ rawChainConstant d := by
      unfold rawChainConstant
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 47) d]
    have hsumEq : (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) =
        ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          Real.exp (ξ * tubeSup (H j ω) A j S) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [E]
      ring
    change 2 * (47 : ℝ) ^ d * _ + 2 * T ≤ _
    calc 2 * (47 : ℝ) ^ d * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) + 2 * T
        = 2 * (47 : ℝ) ^ d * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) +
          30 * Real.sqrt d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup φ A n S)) := by dsimp [T]; ring
      _ ≤ rawChainConstant d * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) +
          rawChainConstant d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup φ A n S)) :=
        add_le_add (mul_le_mul_of_nonneg_right hCr hsum) (mul_le_mul_of_nonneg_right hCt hterminal)
      _ = _ := by rw [hsumEq]; unfold rawChainBudget; dsimp [A, b, φ]; ring
  · subst r
    have hVT : cbox x (rscale n) ⊆ tube A n S := by
      apply cbox_subset_tube hA hx
      have hp : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hA1 : 1 ≤ A := by dsimp [A, rawTubeConstant]; linarith
      have hprod : 1 ≤ A * (1 + (n : ℝ)) ^ 2 := one_le_mul_of_one_le_of_one_le hA1 hp
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (rscale_pos n).le
    have hxbox : x ∈ cbox x (rscale n) := fun i => by simpa using (rscale_pos n).le
    have hybox : y ∈ cbox x (rscale n) := fun i => by simpa only [abs_sub_comm] using hcoords i
    have hh := distance_le_tube_sup ξ hξ.le φ hS (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _)
      hVT (fun z hz => (hfit n (by simp) (hVT hz)).1) hxbox hybox
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm : ‖y - x‖ ≤ Real.sqrt d * rscale n :=
      HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hybox
    have hCp : Real.sqrt d ≤ rawChainConstant d * (1 + (n : ℝ)) ^ (2 * d) := by
      have hC : Real.sqrt d ≤ rawChainConstant d := by
        unfold rawChainConstant
        nlinarith [Real.sqrt_nonneg (d : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 47) d]
      exact hC.trans (le_mul_of_one_le_right (rawChainConstant_pos d).le
        (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)))
    calc Real.exp (ξ * tubeSup φ A n S) * ‖y - x‖
        ≤ Real.exp (ξ * tubeSup φ A n S) * (Real.sqrt d * rscale n) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ ≤ Real.exp (ξ * tubeSup φ A n S) *
          (rawChainConstant d * (1 + (n : ℝ)) ^ (2 * d) * rscale n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCp (rscale_pos n).le) (Real.exp_pos _).le
      _ = _ := by unfold rawChainBudget; simp only [Finset.Ico_self, Finset.sum_empty, zero_add]; dsimp [φ, A]; ring

/-- The cube-boundary multiplier, with only the allowed dependence on `d,C₀`. -/
def rawBoundaryConstant (d : ℕ) (C₀ : ℝ) : ℝ :=
  ((2 * d * max 1 ⌈C₀⌉₊ : ℕ) : ℝ) * rawChainConstant d

theorem rawBoundaryConstant_pos (hd : 1 ≤ d) (C₀ : ℝ) : 0 < rawBoundaryConstant d C₀ := by
  have hn : 0 < 2 * d * max 1 ⌈C₀⌉₊ := by positivity
  exact mul_pos (Nat.cast_pos.mpr hn) (rawChainConstant_pos d)

/-- SV-03.12, Proposition 3.3: the extended supremum over every pair on the cube
boundary is controlled by the identical tube budget with a fixed larger constant.
This is a finite-cutoff statement and uses the same event as the point bound. -/
theorem raw_cube_boundary_bound (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} (hMn : M ≤ n) {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r) (hrn : r ≤ n) {c : Space d} {a C₀ : ℝ}
    (ha : 0 ≤ a) (hC₀ : 0 < C₀) (hsize : 2 * a ≤ C₀ * rscale r)
    {U W : Set (Space d)} (hU : IsOpen U) (hW : W ⊆ Wplus)
    (hfit : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j (lsph c a) ⊆ U ∩ W) :
    (⨆ x : lsph c a, ⨆ y : lsph c a, weightedDistanceIn ξ (X n ω) U x y) ≤
      ENNReal.ofReal (rawBoundaryConstant d C₀ *
        rawChainBudget ξ (fun j => H j ω) (fun j => X j ω)
          (pointQuantile P (fun k => X k) ξ q) (rawTubeConstant Rρ) (lsph c a) r n) := by
  let S := lsph c a
  let φ := X n ω
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  let B := rawChainConstant d * rawChainBudget ξ (fun j => H j ω) (fun j => X j ω)
    (pointQuantile P (fun k => X k) ξ q) (rawTubeConstant Rρ) S r n
  have hSb : Bornology.IsBounded S := (HigherDimLQGMetric.DGZ.isCompact_cbox c a).isBounded.subset
    (HigherDimLQGMetric.DGZ.lsph_subset_cbox c a)
  have hSn : S.Nonempty := HigherDimLQGMetric.DGZ.lsph_nonempty (by omega) c ha
  have hSU : S ⊆ U := fun x hx =>
    (hfit r (Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩)
      (subset_tube (rawTubeConstant Rρ) (by unfold rawTubeConstant; linarith) r S hx)).1
  have hlocal : ∀ x ∈ S, ∀ y ∈ S, (∀ i, |x i - y i| ≤ rscale r) → D x y ≤ ENNReal.ofReal B := by
    intro x hx y hy hxy
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (raw_successive_mesh_bound hd P ρ H X F hX ξ q hξ hq0 hq1 hRρ hρ hWplus hMn hω
        hMr hrn hU hSn hSb hW hfit hx hy ((maxDistance_le_iff (rscale_pos r).le).mpr hxy))
  have hh := cube_boundary_diameter_bound (by omega) D (HigherDimLQGMetric.diagPatch_self _)
    (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
    ha (rscale_pos r) hC₀ hsize hlocal
  calc (⨆ x : S, ⨆ y : S, weightedDistanceIn ξ φ U x y)
      ≤ ⨆ x : S, ⨆ y : S, D x y := by
        apply iSup_mono
        intro x
        apply iSup_mono
        intro y
        exact HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ (hSU x.2))
    _ ≤ (2 * d * max 1 ⌈C₀⌉₊) • ENNReal.ofReal B := hh
    _ = _ := by
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [B, S, rawBoundaryConstant]
      ring

#print axioms mollifierTest_tsupport_subset
#print axioms raw_successive_mesh_bound
#print axioms raw_cube_boundary_bound

end PositiveQMetric
