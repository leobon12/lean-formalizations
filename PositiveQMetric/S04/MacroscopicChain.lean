import PositiveQMetric.S04.RandomCore
import PositiveQMetric.S03.RawBound
import PositiveQMetric.S03.DistanceLaws

/-!
# SV-04.14/15: the macroscopic chain on the good mesh event

Lemma 4.5, proof of (4.10), paper p. 22, source text lines 1148–1170. On §3's
literal good-mesh event `sourceGoodMeshEvent … r n` (levels `r-1,…,n-1`), the
finite-cutoff distance between two macroscopically separated endpoints of a
buffered geometry is bounded by

* the macroscopic starting core at level `r` (SV-04.14,
  `source_mesh_macroscopic_core`), joining the level-`r` representatives,
* the two successive-representative chains of §3 (SV-03.10), each level-`j`
  edge paid by the fine threshold `2⁻ʲ b_{n-j}` and the coarse supremum on the
  endpoint's own tube (SV-03.9),
* the two terminal segments at the cutoff scale.

This is the deterministic half of the raw-core construction; no probability
appears. Three local helpers are re-proved here because their §3 versions are
`private` in `S03/RawBound.lean` (`s04_paid_edge_cost`, `s04_terminal_cost`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

theorem s04_distance_le_tube_sup (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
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

theorem s04_paid_buffer_point_mem_tube {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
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

theorem s04_paid_edge_cost (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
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
  have hself : ∀ z : Space d, z ∈ cbox z (Rρ * rscale n) := by
    intro z i
    simpa only [sub_self, abs_zero] using mul_nonneg hRρ (rscale_pos n).le
  have hedge : obox (latPt (rscale j) a) (2 * rscale j) ⊆ tube (rawTubeConstant Rρ) j S := by
    intro z hz
    exact s04_paid_buffer_point_mem_tube hRρ hjn hx ha hz (hself z)
  have haT : latPt (rscale j) a ∈ tube (rawTubeConstant Rρ) j S :=
    hedge (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
  have hactual := hgood.resolve_left (not_not.mpr (hfit haT).2)
  have hbuffer : edgeMollifierBuffer ρ n (obox (latPt (rscale j) a) (2 * rscale j)) ⊆
      tube (rawTubeConstant Rρ) j S := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨z, hz, hy⟩ := hy
    exact s04_paid_buffer_point_mem_tube hRρ hjn hx ha hz
      (mollifierTest_tsupport_subset ρ hρ n z hy)
  exact (weightedDistanceIn_anti ξ φ (fun z hz => (hfit (hedge hz)).1) _ _).trans
    (good_edge_full_cost ρ n j φ f H hξ hav hsplit (hactual v hav)
      (isCompact_tube (rawTubeConstant Rρ) j hS) hbuffer)

theorem s04_terminal_cost (hd : 1 ≤ d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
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
  have hh := s04_distance_le_tube_sup ξ hξ φ hS
    (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) hVT (fun z hz => hfit (hVT hz)) hxbox hy
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpoly : (1 + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ (2 * d) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)
  calc Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S) * ‖y - x‖
      ≤ Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S) *
        (Real.sqrt d * (15 * (1 + (n : ℝ)) ^ 2 * rscale n)) :=
      mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le
    _ = (15 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S)) *
        (1 + (n : ℝ)) ^ 2 := by ring
    _ ≤ (15 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ (rawTubeConstant Rρ) n S)) *
        (1 + (n : ℝ)) ^ (2 * d) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

/-- SV-04.14/15, deterministic half: on §3's good mesh event from level `r`, the
distance between the endpoints of a buffered geometry is at most the starting
core plus the two endpoint chains and terminal segments. -/
theorem macroscopic_chain_bound (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {r n : ℕ} (hrn : r < n) {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus r n)
    {x y : Space d} {V U T : Set (Space d)} {R : ℝ}
    (hVo : IsOpen V) (hV : V ⊆ cbox 0 R) (hjoin : JoinedIn V x y)
    (hxV : cbox x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hyV : cbox y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hbuffer : ∀ w ∈ V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ U)
    (hUW : U ⊆ Wplus) (hT : IsCompact T) (hρT : edgeMollifierBuffer ρ n U ⊆ T)
    (hfitx : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j {x} ⊆ U ∩ Wplus)
    (hfity : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j {y} ⊆ U ∩ Wplus) :
    weightedDistanceIn ξ (X n ω) U x y ≤ ENNReal.ofReal (
      (((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
          Real.exp (ξ * sSup ((H r ω) '' T)) *
            (rscale r * pointQuantile P (fun k => X k) ξ q (n - r)) +
      (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
          pointQuantile P (fun k => X k) ξ q (n - j) *
          (Real.exp (ξ * tubeSup (H j ω) (rawTubeConstant Rρ) j {x}) +
           Real.exp (ξ * tubeSup (H j ω) (rawTubeConstant Rρ) j {y})) +
      15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        (Real.exp (ξ * tubeSup (X n ω) (rawTubeConstant Rρ) n {x}) +
         Real.exp (ξ * tubeSup (X n ω) (rawTubeConstant Rρ) n {y}))) := by
  classical
  set φ := X n ω with hφdef
  set b := pointQuantile P (fun k => X k) ξ q with hbdef
  set A := rawTubeConstant Rρ with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; unfold rawTubeConstant; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  obtain ⟨sx, sy, hsx, hsy, hcore⟩ := source_mesh_macroscopic_core hd P ρ H X F hX hξ hq0 hq1
    hWplus le_rfl hrn hω hVo hV hjoin hxV hyV hbuffer hUW hT hρT
  let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
  have hf : ∀ j, (Good j)ᶜ.Finite := fun j => cutoffGoodLabels_bad_finite P X F ξ q hWplus n j ω
  have hgood : ∀ j, r ≤ j → j < n → SmallClusters (Good j) (2 * (1 + j) ^ 2) :=
    fun j hj hjn => (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).1
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  have hzero : ∀ z, D z z = 0 := HigherDimLQGMetric.diagPatch_self _
  have hsym : ∀ z w, D z w = D w z := diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U)
  have htri : ∀ z w v, D z v ≤ D z w + D w v :=
    HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U)
  let Ez : Space d → ℕ → ℝ := fun z j =>
    rscale j * b (n - j) * Real.exp (ξ * tubeSup (H j ω) A j {z})
  have hE : ∀ z j, 0 ≤ Ez z j := fun z j =>
    mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
  have hfit : ∀ z ∈ ({x, y} : Set (Space d)), ∀ j ∈ Finset.Icc r n,
      tube A j {z} ⊆ U ∩ Wplus := by
    intro z hz j hj
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hfitx j hj
    · exact hfity j hj
  have hedge : ∀ z ∈ ({x, y} : Set (Space d)), ∀ j ∈ Finset.Icc r n, ∀ a ∈ Good j,
      latPt (rscale j) a ∈ cbox z (((3 * 2 + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
      ∀ v, LAdj a v → D (latPt (rscale j) a) (latPt (rscale j) v) ≤ ENNReal.ofReal (Ez z j) := by
    intro z hz j hj a hagood hanear v hav
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hag := hagood
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n j a at hag
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hjn] at hag
    have hsplit : ∀ w, φ w = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont (H j ω)) w +
        F (natCutoffs j n hjn) ω w := regularSplitEvent_split hω.1 j n hjn
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (s04_paid_edge_cost ρ hRρ hρ hjn ξ hξ.le φ (F (natCutoffs j n hjn) ω) (H j ω)
        (Bornology.isBounded_singleton) (hfit z hz j hj) (mem_singleton z)
        (by simpa using hanear) hag hav hsplit)
  -- one endpoint chain, from level `r` to level `n-1`
  have hchain : ∀ z ∈ ({x, y} : Set (Space d)), ∀ sz : ℕ → Zd d,
      MeshRepresentatives 2 Good r n z sz →
      D (latPt (rscale r) (sz r)) (latPt (rscale (n - 1)) (sz (n - 1))) ≤
        ∑ j ∈ Finset.Ico r n,
          ENNReal.ofReal ((47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez z j) := by
    intro z hz sz hsz
    let Af : ℕ → ℝ≥0∞ := fun j =>
      ENNReal.ofReal ((47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez z j)
    have hstep : ∀ m, r ≤ m → m < n - 1 →
        D (latPt (rscale m) (sz m)) (latPt (rscale (m + 1)) (sz (m + 1))) ≤ Af (m + 1) := by
      intro m hrm hmn
      obtain ⟨γ, hγ⟩ := mesh_representatives_successive_route hd 2 Good hrm (by omega)
        (hf (m + 1)) (hgood (m + 1) (by omega) (by omega)) hsz
      have hh := skeletonRoute_cost hγ D hzero htri (hE z (m + 1)) (by
        intro a ha c _ hac
        obtain ⟨hagood, hanear, -⟩ := hγ.2.2.2.2.2 a ha
        exact hedge z hz (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) a hagood hanear c hac)
      rw [show latPt (rscale (m + 1)) (2 • sz m) = latPt (rscale m) (sz m) from
        HigherDimLQGMetric.DGZ.latPt_two_smul m (sz m)] at hh
      refine hh.trans (le_of_eq ?_)
      dsimp only [Af]
      congr 1
    have hle := distance_le_Ico_sum D hzero hsym htri (fun m => latPt (rscale m) (sz m))
      (show r ≤ n - 1 by omega) (fun m => Af (m + 1)) hstep
    have hlast : n - 1 + 1 = n := by omega
    rw [Finset.sum_Ico_add', hlast] at hle
    exact hle.trans (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.le_succ r)))
  -- terminal segments
  have hterm : ∀ z ∈ ({x, y} : Set (Space d)), ∀ sz : ℕ → Zd d,
      MeshRepresentatives 2 Good r n z sz →
      D z (latPt (rscale (n - 1)) (sz (n - 1))) ≤ ENNReal.ofReal
        (15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {z})) := by
    intro z hz sz hsz
    obtain ⟨hin, hlen⟩ := mesh_representatives_terminal 2 Good hrn hsz
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (s04_terminal_cost (by omega) hRρ ξ hξ.le φ Bornology.isBounded_singleton
        (fun w hw => (hfit z hz n (by simp [hrn.le]) hw).1) (mem_singleton z)
        (by simpa using hin) (by simpa using hlen))
  -- combine
  have hxU : x ∈ U := (hfitx r (by simp [hrn.le]) (subset_tube A hA r {x} rfl)).1
  have hrec : weightedDistanceIn ξ φ U x y ≤ D x y :=
    HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
  have hcoreD : D (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) ≤ ENNReal.ofReal
      ((((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
        Real.exp (ξ * sSup ((H r ω) '' T)) * (rscale r * b (n - r))) :=
    (HigherDimLQGMetric.diagPatch_le _ _ _).trans hcore
  have hx2 : x ∈ ({x, y} : Set (Space d)) := by simp
  have hy2 : y ∈ ({x, y} : Set (Space d)) := by simp
  have h1 := hterm x hx2 sx hsx
  have h2 := hchain x hx2 sx hsx
  have h3 := hchain y hy2 sy hsy
  have h4 := hterm y hy2 sy hsy
  have hD : D x y ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
      D (latPt (rscale r) (sx r)) (latPt (rscale (n - 1)) (sx (n - 1))) +
      D (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) +
      D (latPt (rscale r) (sy r)) (latPt (rscale (n - 1)) (sy (n - 1))) +
      D y (latPt (rscale (n - 1)) (sy (n - 1))) := by
    calc D x y ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          D (latPt (rscale (n - 1)) (sx (n - 1))) y := htri _ _ _
      _ ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          (D (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)) +
            (D (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) +
              (D (latPt (rscale r) (sy r)) (latPt (rscale (n - 1)) (sy (n - 1))) +
                D (latPt (rscale (n - 1)) (sy (n - 1))) y))) := by
          gcongr
          exact (htri _ _ _).trans (add_le_add le_rfl
            ((htri _ _ _).trans (add_le_add le_rfl (htri _ _ _))))
      _ = _ := by
          rw [hsym (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)),
            hsym (latPt (rscale (n - 1)) (sy (n - 1))) y]
          ring
  -- the right-hand side as one real number
  have hsumx : 0 ≤ ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hE x j)
  have hsumy : 0 ≤ ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez y j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hE y j)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (hE x j))] at h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (hE y j))] at h3
  have htot := hrec.trans (hD.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2)
    hcoreD) h3) h4))
  refine htot.trans (le_of_eq ?_)
  have hcnt : (0 : ℝ) ≤ (((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
      Real.exp (ξ * sSup ((H r ω) '' T)) * (rscale r * b (n - r)) := by
    have := rscale_pos r; have := hb (n - r); positivity
  have ht : ∀ z, (0 : ℝ) ≤ 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      Real.exp (ξ * tubeSup φ A n {z}) := fun z => by have := rscale_pos n; positivity
  rw [← ENNReal.ofReal_add (ht x) hsumx, ← ENNReal.ofReal_add (add_nonneg (ht x) hsumx) hcnt,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (ht x) hsumx) hcnt) hsumy,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (ht x) hsumx) hcnt) hsumy) (ht y)]
  congr 1
  have hsplit : ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez x j +
      ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez y j =
      (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
        (Real.exp (ξ * tubeSup (H j ω) A j {x}) + Real.exp (ξ * tubeSup (H j ω) A j {y})) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [Ez]
    ring
  linear_combination hsplit

/-- A singleton tube is the closed maximum-norm cube of the tube radius. -/
theorem tube_singleton_subset_cbox {A : ℝ} (hA : 0 ≤ A) (m : ℕ) (x : Space d) :
    tube A m {x} ⊆ cbox x (A * (1 + (m : ℝ)) ^ 2 * rscale m) := by
  intro z hz
  have hρ : 0 ≤ A * (1 + (m : ℝ)) ^ 2 * rscale m := by have := rscale_pos m; positivity
  have h := hz.2
  rw [image_singleton, Metric.cthickening_singleton _ hρ, Metric.mem_closedBall] at h
  exact (maxDistance_le_iff hρ).mp h

/-- The tube supremum of a singleton is at most the supremum over the cube. -/
theorem tubeSup_singleton_le (f : C(Space d, ℝ)) {A : ℝ} (hA : 0 ≤ A) (m : ℕ) (x : Space d) :
    tubeSup f A m {x} ≤ ⨆ z : Osc.box x (A * (1 + (m : ℝ)) ^ 2 * rscale m), f z := by
  have hρ : 0 ≤ A * (1 + (m : ℝ)) ^ 2 * rscale m := by have := rscale_pos m; positivity
  haveI : CompactSpace (Osc.box x (A * (1 + (m : ℝ)) ^ 2 * rscale m)) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  have hbdd : BddAbove (range fun z : Osc.box x (A * (1 + (m : ℝ)) ^ 2 * rscale m) => f z) :=
    (isCompact_range (f.continuous.comp continuous_subtype_val)).bddAbove
  apply csSup_le ((Set.nonempty_of_mem (subset_tube A hA m {x} rfl)).image f)
  rintro _ ⟨z, hz, rfl⟩
  exact le_ciSup hbdd ⟨z, tube_singleton_subset_cbox hA m x hz⟩

/-- A buffered point geometry: open bounded route region `V` joining `x,y`, a
cube clearance `β` at both endpoints and around every point of `V` inside `U`. -/
structure BufferedPointGeometry (d : ℕ) where
  x : Space d
  y : Space d
  U : Set (Space d)
  V : Set (Space d)
  isOpen_V : IsOpen V
  joined : JoinedIn V x y
  R : ℝ
  R_pos : 0 < R
  U_sub : U ⊆ cbox 0 R
  V_sub : V ⊆ cbox 0 R
  β : ℝ
  β_pos : 0 < β
  x_box : cbox x β ⊆ V
  y_box : cbox y β ⊆ V
  buffer : ∀ w ∈ V, cbox w β ⊆ U

theorem BufferedPointGeometry.x_mem_V (G : BufferedPointGeometry d) : G.x ∈ G.V :=
  G.x_box (fun i => by simp [G.β_pos.le])

theorem BufferedPointGeometry.y_mem_V (G : BufferedPointGeometry d) : G.y ∈ G.V :=
  G.y_box (fun i => by simp [G.β_pos.le])

/-- From some depth on, every buffer and tube condition of `macroscopic_chain_bound`
holds for a buffered point geometry, with `W⁺ = B̄_R(0)` and the fixed compact
mollifier buffer `T = B̄_{R+Rρ}(0)`. -/
theorem BufferedPointGeometry.eventually_fits (G : BufferedPointGeometry d) {A : ℝ}
    (hA : 0 ≤ A) {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (ρ : Mollifier d)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    ∃ j₀ : ℕ, ∀ r : ℕ, j₀ ≤ r →
      cbox G.x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      cbox G.y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      (∀ w ∈ G.V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ G.U) ∧
      (∀ j, r ≤ j → tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R ∧ tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R) ∧
      (∀ n, edgeMollifierBuffer ρ n G.U ⊆ cbox 0 (G.R + Rρ)) := by
  -- the polynomial-times-dyadic radius tends to zero
  have hlim : Filter.Tendsto (fun m : ℕ => (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (show |(2 : ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num))
    have h2 := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (show |(2 : ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)))
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num))
    have hsum := ((h.add (h2.const_mul 2)).add h0).const_mul (A + 8)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun m => ?_)
    simp only [rscale, pow_one]
    ring
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds G.β_pos))
  refine ⟨j₀, fun r hr => ?_⟩
  have hrad : ∀ m, j₀ ≤ m → (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m < G.β := fun m hm => hj₀ m hm
  have hpow : ∀ m : ℕ, 0 ≤ (1 + (m : ℝ)) ^ 2 * rscale m := fun m => by
    have := rscale_pos m; positivity
  have hone : ∀ m : ℕ, rscale m ≤ (1 + (m : ℝ)) ^ 2 * rscale m := fun m => by
    have := rscale_pos m
    have : (1 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have h4 : 4 * (1 + (r : ℝ)) ^ 2 * rscale r ≤ G.β := by
    have := hrad r hr; have := hpow r; nlinarith
  refine ⟨(HigherDimLQGMetric.DGZ.cbox_mono (h4)).trans G.x_box, (HigherDimLQGMetric.DGZ.cbox_mono h4).trans G.y_box, ?_, ?_, ?_⟩
  · intro w hw z hz
    apply G.buffer w hw
    intro i
    have hzi := (hz i).le
    have hb : ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ≤ G.β := by
      have := hrad r hr; have := hpow r; have := hone r
      push_cast
      nlinarith
    linarith
  · intro j hj
    have hrad' : A * (1 + (j : ℝ)) ^ 2 * rscale j ≤ G.β := by
      have := hrad j (hr.trans hj); have := hpow j; nlinarith
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hz' := HigherDimLQGMetric.DGZ.cbox_mono hrad' (tube_singleton_subset_cbox hA j G.x hz)
      exact ⟨G.buffer G.x G.x_mem_V hz', G.U_sub (G.buffer G.x G.x_mem_V hz')⟩
    · have hz' := HigherDimLQGMetric.DGZ.cbox_mono hrad' (tube_singleton_subset_cbox hA j G.y hz)
      exact ⟨G.buffer G.y G.y_mem_V hz', G.U_sub (G.buffer G.y G.y_mem_V hz')⟩
  · intro n z hz
    simp only [edgeMollifierBuffer, mem_iUnion] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have h1 := mollifierTest_tsupport_subset ρ hρ n u hzu
    have h2 := G.U_sub hu
    have hr1 : rscale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    intro i
    have a1 := h1 i
    have a2 := h2 i
    simp only [PiLp.zero_apply, sub_zero] at a2 ⊢
    have : Rρ * rscale n ≤ Rρ := by nlinarith
    calc |z i| ≤ |z i - u i| + |u i| := by
          have := abs_sub_abs_le_abs_sub (z i) (u i); linarith
      _ ≤ Rρ + G.R := by linarith
      _ = G.R + Rρ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.macroscopic_chain_bound
