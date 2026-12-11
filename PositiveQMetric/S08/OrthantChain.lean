import PositiveQMetric.S08.GoodBranch
import PositiveQMetric.S08.OrthantRoute

/-!
# SV-08.11: the one-sided chain (SV-08.5) in a clipped orthant

Blueprint SV-08.11 ("All constructions in SV-08.4–SV-08.10 apply with uniform changed constants for
each of the finitely many signed orthants; their actual edge paths and attachments remain inside the
ambient domain"), Proposition 8.2, paper lines 1736–1756.

Geometry. A signed orthant code `(clipped, s)`; the closed physical orthant
`s08Orthant clipped s = {x | s_i x_i ≥ 0 for clipped i}`; at every level the inward lattice region
`{z | s_i z_i ≥ 8}` (offset `a = 8` mesh steps, `orthB`), whose fine-edge domains lie in the
orthant (`obox_subset_orthant`).

Construction (with the correction recorded in the packet report, IMPRECISE (SV-08.11)).
* Representatives: an infinite-cluster site of the *reflected* nice configuration near the cell
  corner, folded back (`exists_orthant_representatives`). It is an inward site of the infinite
  cluster of inward nice sites, within `(4(1+m)²+19) 2^{-m}` of every orthant point of the cell
  (the fold moves points near the orthant by at most `16` mesh steps, `latPt_fold_near`).
* Records: the interior §3 event; the reflected labels inherit small clusters (`smallClusters_fold`).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The inward boundary at offset `8` mesh steps. -/
def orthB (s : Fin d → ℤ) : Fin d → ℤ := fun i => s i * 8

/-- The closed physical orthant of the code `(clipped, s)`. -/
def s08Orthant (clipped : Finset (Fin d)) (s : Fin d → ℤ) : Set (Space d) :=
  {x | ∀ i ∈ clipped, 0 ≤ (s i : ℝ) * x i}

theorem sign_mul_self {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    {i : Fin d} (hi : i ∈ clipped) : s i * s i = 1 := by
  rcases hs i hi with h | h <;> rw [h] <;> norm_num

theorem mem_inward_iff {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    {z : Zd d} : z ∈ inwardRegion clipped s (orthB s) ↔ ∀ i ∈ clipped, 8 ≤ s i * z i := by
  unfold inwardRegion orthB
  simp only [mem_setOf_eq]
  refine forall₂_congr fun i hi => ?_
  have e : s i * (z i - s i * 8) = s i * z i - 8 := by
    rw [mul_sub, ← mul_assoc, sign_mul_self hs hi, one_mul]
  rw [e]
  constructor <;> intro h <;> linarith

theorem convex_s08Orthant (clipped : Finset (Fin d)) (s : Fin d → ℤ) :
    Convex ℝ (s08Orthant (d := d) clipped s) := by
  intro x hx y hy a b ha hb _ i hi
  have h1 := hx i hi
  have h2 := hy i hi
  have : (s i : ℝ) * (a • x + b • y) i = a * ((s i : ℝ) * x i) + b * ((s i : ℝ) * y i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]; positivity

/-- Inward lattice points lie in the orthant. -/
theorem latPt_mem_orthant {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    {h : ℝ} (hh : 0 < h) {a : Zd d} (ha : a ∈ inwardRegion clipped s (orthB s)) :
    latPt h a ∈ s08Orthant clipped s := by
  intro i hi
  have h2 := (mem_inward_iff hs).mp ha i hi
  have h2' : (8 : ℝ) ≤ (s i : ℝ) * (a i : ℝ) := by exact_mod_cast h2
  rw [HigherDimLFPP.DGZ.latPt_apply]
  nlinarith

/-- Fine-edge domains of inward sites lie in the orthant. -/
theorem obox_subset_orthant {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    {h : ℝ} (hh : 0 < h) {a : Zd d} (ha : a ∈ inwardRegion clipped s (orthB s)) :
    obox (latPt h a) (2 * h) ⊆ s08Orthant clipped s := by
  intro y hy i hi
  have h1 := abs_lt.mp (hy i)
  have h2 := (mem_inward_iff hs).mp ha i hi
  have h2' : (8 : ℝ) ≤ (s i : ℝ) * (a i : ℝ) := by exact_mod_cast h2
  rw [HigherDimLFPP.DGZ.latPt_apply] at h1
  rcases hs i hi with hsi | hsi <;> rw [hsi] at h2' ⊢ <;> push_cast at h2' ⊢ <;> nlinarith

/-- A coarse inward site's fine neighbourhood is inward (margin `2·8 - 6 ≥ 8`). -/
theorem inward_of_near_double {clipped : Finset (Fin d)} {s : Fin d → ℤ}
    (hs : IsSignVec clipped s) {v w : Zd d} (hv : v ∈ inwardRegion clipped s (orthB s))
    (hw : WithinInf 6 w (2 • v)) : w ∈ inwardRegion clipped s (orthB s) := by
  rw [mem_inward_iff hs] at hv ⊢
  intro i hi
  have h1 := hv i hi
  have h2 := hw i
  rw [two_smul_apply] at h2
  have h3 := abs_le.mp h2
  rcases hs i hi with hsi | hsi <;> rw [hsi] at h1 ⊢ <;> omega

/-- Niceness at an inward site is niceness for the inward configurations. -/
theorem niceSitesOf_inter_inward {clipped : Finset (Fin d)} {s : Fin d → ℤ}
    (hs : IsSignVec clipped s) (G F : Set (Zd d)) :
    NiceSitesOf G F ∩ inwardRegion clipped s (orthB s) ⊆
      NiceSitesOf (G ∩ inwardRegion clipped s (orthB s)) (F ∩ inwardRegion clipped s (orthB s)) := by
  rintro v ⟨⟨hvG, hvF⟩, hvI⟩
  exact ⟨⟨hvG, hvI⟩, fun w hw => ⟨hvF w hw, inward_of_near_double hs hvI hw⟩⟩

/-- Folding moves lattice points near an orthant point by at most `16` mesh steps. -/
theorem latPt_fold_near {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    {h : ℝ} (hh : 0 < h) {x : Space d} (hx : x ∈ s08Orthant clipped s) {R : ℝ} {a : Zd d}
    (ha : latPt h a ∈ cbox x R) :
    latPt h (inwardFold clipped s (orthB s) a) ∈ cbox x (R + 16 * h) := by
  intro i
  have h1 := abs_le.mp (ha i)
  rw [HigherDimLFPP.DGZ.latPt_apply] at h1 ⊢
  rw [abs_le]
  by_cases hi : i ∈ clipped
  · have hxi := hx i hi
    simp only [inwardFold, hi, if_true, orthB]
    rcases hs i hi with hsi | hsi <;> rw [hsi] at hxi ⊢ <;> push_cast at hxi ⊢
    · rcases le_or_gt (8 : ℝ) (a i : ℝ) with ha8 | ha8
      · rw [abs_of_nonneg (by linarith)]; constructor <;> nlinarith
      · rw [abs_of_neg (by linarith)]; constructor <;> nlinarith
    · rcases le_or_gt (-8 : ℝ) (a i : ℝ) with ha8 | ha8
      · rw [abs_of_nonneg (by linarith)]; constructor <;> nlinarith
      · rw [abs_of_neg (by linarith)]; constructor <;> nlinarith
  · simp only [inwardFold, hi, if_false]
    constructor <;> linarith

/-- **Orthant representatives.** For a configuration whose nice sites have small clusters at every
level of `[r,n)`, every level-`m` cell `z` has a representative that is an inward site of the
infinite cluster of inward nice sites, within `(4(1+m)²+19) 2^{-m}` of every orthant point of the
cell. One choice per cell serves every point and every arm. -/
theorem exists_orthant_representatives (hd : 3 ≤ d) {clipped : Finset (Fin d)} {s : Fin d → ℤ}
    (hs : IsSignVec clipped s) (Good : ℕ → Set (Zd d)) (hf : ∀ m, (Good m)ᶜ.Finite) {r n : ℕ}
    (hnice : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (2 * (1 + m) ^ 2)) :
    ∃ rep : ℕ → Zd d → Zd d, ∀ m, r ≤ m → m < n → ∀ z : Zd d,
      rep m z ∈ infCluster (NiceSitesOf (Good m ∩ inwardRegion clipped s (orthB s))
        (Good (m + 1) ∩ inwardRegion clipped s (orthB s))) ∧
      rep m z ∈ inwardRegion clipped s (orthB s) ∧
      ∀ x ∈ s08Orthant clipped s, armCellIndex m x = z →
        latPt (rscale m) (rep m z) ∈ cbox x ((4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m) := by
  classical
  have hex : ∀ (m : ℕ) (z : Zd d), ∃ v : Zd d, r ≤ m → m < n →
      v ∈ infCluster (NiceSitesOf (Good m ∩ inwardRegion clipped s (orthB s))
        (Good (m + 1) ∩ inwardRegion clipped s (orthB s))) ∧
      v ∈ inwardRegion clipped s (orthB s) ∧
      ∀ x ∈ s08Orthant clipped s, armCellIndex m x = z →
        latPt (rscale m) v ∈ cbox x ((4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m) := by
    intro m z
    by_cases hm : r ≤ m ∧ m < n
    · let O' := inwardFold clipped s (orthB s) ⁻¹' NiceSitesOf (Good m) (Good (m + 1))
      have hf' : O'ᶜ.Finite := fold_bad_finite hs (niceSitesOf_compl_finite (hf m) (hf (m + 1)))
      have hs' : SmallClusters O' (2 * (2 * (1 + m) ^ 2)) :=
        smallClusters_fold hs (hnice m hm.1 hm.2)
      obtain ⟨v', hv', hnear⟩ := exists_infCluster_near_point hd hf' hs' (rscale_pos m)
        (latPt (rscale m) z)
      have hvin := fold_infCluster hs (NiceSitesOf (Good m) (Good (m + 1))) hv'
      refine ⟨inwardFold clipped s (orthB s) v', fun _ _ => ⟨infCluster_mono
        (niceSitesOf_inter_inward hs _ _) hvin, hvin.1.2, fun x hx hxz => ?_⟩⟩
      have hr0 := rscale_pos m
      have hcorner := mem_cbox_cellCorner m x
      rw [hxz] at hcorner
      have hv'x : latPt (rscale m) v' ∈ cbox x ((4 * (1 + (m : ℝ)) ^ 2 + 3) * rscale m) := by
        intro i
        have h1 := hnear i
        have h2 := hcorner i
        have h3 := abs_sub_le (latPt (rscale m) v' i) (latPt (rscale m) z i) (x i)
        rw [abs_sub_comm (latPt (rscale m) z i) (x i)] at h3
        push_cast at h1
        nlinarith
      have := latPt_fold_near hs hr0 hx hv'x
      intro i
      have h4 := this i
      nlinarith
    · exact ⟨0, fun h1 h2 => False.elim (hm ⟨h1, h2⟩)⟩
  choose rep hrep using hex
  exact ⟨rep, fun m hr hn z => hrep m z hr hn⟩


/-- The tube constant of the orthant chain. -/
def orthTubeConstant (Rρ : ℝ) : ℝ := 50 + Rρ

/-- The universal constant of the orthant chain. -/
def orthChainConstant (d : ℕ) : ℝ := (67 : ℝ) ^ d + 46 * Real.sqrt d + 1

theorem orthChainConstant_pos (d : ℕ) : 0 < orthChainConstant d := by
  unfold orthChainConstant; positivity

/-- Fine-edge domains and their mollifier buffers near `x` lie in the orthant chain tube. -/
theorem orth_buffer_mem_tube {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {j n : ℕ} (hjn : j ≤ n) {x a z y : Space d}
    (ha : a ∈ cbox x (40 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hz : z ∈ obox a (2 * rscale j)) (hy : y ∈ cbox z (Rρ * rscale n)) :
    y ∈ tube (orthTubeConstant Rρ) j {x} := by
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hs := rscale_pos j
  have hsn : rscale n ≤ rscale j := rscale_le_of_le hjn
  refine cbox_subset_tube (R := (40 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) * rscale j)
    (by unfold orthTubeConstant; linarith) (Set.mem_singleton x) ?_ ?_
  · unfold orthTubeConstant
    have h1 : (40 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) ≤ (50 + Rρ) * (1 + (j : ℝ)) ^ 2 := by
      have : Rρ ≤ Rρ * (1 + (j : ℝ)) ^ 2 := le_mul_of_one_le_right hRρ hp
      linarith
    calc (40 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) * rscale j
        ≤ (50 + Rρ) * (1 + (j : ℝ)) ^ 2 * rscale j := mul_le_mul_of_nonneg_right h1 hs.le
      _ = _ := rfl
  · intro i
    have h1 := ha i
    have h2 := (hz i).le
    have h3 := hy i
    have t1 := abs_sub_le (y i) (z i) (x i)
    have t2 := abs_sub_le (z i) (a i) (x i)
    have h4 : Rρ * rscale n ≤ Rρ * rscale j := mul_le_mul_of_nonneg_left hsn hRρ
    have e : (40 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) * rscale j =
        40 * (1 + (j : ℝ)) ^ 2 * rscale j + 2 * rscale j + Rρ * rscale j := by ring
    rw [e]
    linarith

theorem rscale_eq_two_mul_succ (m : ℕ) : rscale m = 2 * rscale (m + 1) := by
  unfold rscale; rw [pow_succ]; ring

set_option maxHeartbeats 1600000 in
/-- **SV-08.5 in a clipped orthant (SV-08.11).** On the interior §3 source event from depth `M`, for
every depth `r ∈ [M, n)` there are cell representatives `rep` (chosen once per outcome), inward
sites of the infinite cluster of inward good sites, such that every orthant point `x` whose chain
tubes lie in `W` and whose tube parts inside the orthant lie in `U` is joined inside `U` to the
eligible vertex `rep r (z_r(x))`, at constrained LFPP cost at most the chain budget. The chain uses
only good fine edges whose domains lie in the orthant and a straight terminal link inside
`cbox x R ∩ orthant`; its routes are found for the reflected labels and folded back. -/
theorem orthant_chain_bound (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    {Oc : Set (Space d)} (hOcc : Convex ℝ Oc) (hOcO : Oc ⊆ s08Orthant clipped s)
    (hOcin : ∀ h : ℝ, 0 < h → ∀ a ∈ inwardRegion clipped s (orthB s),
      obox (latPt h a) (2 * h) ⊆ Oc ∧ latPt h a ∈ Oc)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r + 1) (hrn : r < n) :
    ∃ rep : ℕ → Zd d → Zd d,
      (∀ m, r ≤ m → m < n → ∀ z : Zd d,
        rep m z ∈ infCluster ({v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v} ∩
          inwardRegion clipped s (orthB s)) ∧
        rep m z ∈ inwardRegion clipped s (orthB s) ∧
        ∀ x ∈ s08Orthant clipped s, armCellIndex m x = z →
          latPt (rscale m) (rep m z) ∈ cbox x ((4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m)) ∧
      ∀ {U W : Set (Space d)}, W ⊆ Wplus → ∀ x ∈ Oc,
        (∀ j ∈ Finset.Icc r n, tube (orthTubeConstant Rρ) j {x} ⊆ W) →
        (∀ j ∈ Finset.Icc r n, tube (orthTubeConstant Rρ) j {x} ∩ Oc ⊆ U) →
        weightedDistanceIn ξ (X n ω) U x (latPt (rscale r) (rep r (armCellIndex r x))) ≤
          ENNReal.ofReal (orthChainConstant d * s08ChainBudget ξ (fun j => H j ω)
            (fun j => X j ω) (pointQuantile P (fun k => X k) ξ q)
            (orthTubeConstant Rρ) {x} r n) := by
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
  obtain ⟨rep, hrep⟩ := exists_orthant_representatives hd hs Good hf
    (fun j h1 h2 => hnice j h1 h2)
  refine ⟨rep, fun m hrm hmn z => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrep m hrm hmn z
    exact ⟨infCluster_mono (niceSitesOf_subset _ _) h1, h2, h3⟩
  intro U W hW x hxOc hfitW hfitU
  have hxO : x ∈ s08Orthant clipped s := hOcO hxOc
  let A := orthTubeConstant Rρ
  let b := pointQuantile P (fun k => X k) ξ q
  let φ := X n ω
  have hA : 0 ≤ A := by dsimp [A, orthTubeConstant]; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hS : Bornology.IsBounded ({x} : Set (Space d)) := Bornology.isBounded_singleton
  have hxU : x ∈ U := hfitU r (by simp [hrn.le]) ⟨subset_tube A hA r {x} rfl, hxOc⟩
  let sx : ℕ → Zd d := fun m => rep m (armCellIndex m x)
  have hsxI : ∀ m, r ≤ m → m < n → sx m ∈ inwardRegion clipped s (orthB s) :=
    fun m h1 h2 => (hrep m h1 h2 _).2.1
  have hsxnear : ∀ m, r ≤ m → m < n → latPt (rscale m) (sx m) ∈
      cbox x ((4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m) :=
    fun m h1 h2 => (hrep m h1 h2 _).2.2 x hxO rfl
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  let E : ℕ → ℝ := fun j => rscale j * b (n - j) * Real.exp (ξ * tubeSup (H j ω) A j {x})
  have hE : ∀ j, 0 ≤ E j := fun j =>
    mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
  -- paid fine edges with domains in the orthant
  have hlevel : ∀ j, r < j → j < n → ∀ a ∈ Good j, a ∈ inwardRegion clipped s (orthB s) →
      latPt (rscale j) a ∈ cbox x (40 * (1 + (j : ℝ)) ^ 2 * rscale j) →
      ∀ v, LAdj a v → D (latPt (rscale j) a) (latPt (rscale j) v) ≤ ENNReal.ofReal (E j) := by
    intro j hrj hjn' a hagood haI hanear v hav
    have hjn : j ≤ n := hjn'.le
    have hjI : j ∈ Finset.Icc r n := Finset.mem_Icc.mpr ⟨hrj.le, hjn⟩
    have hag := hagood
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n j a at hag
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hjn] at hag
    have hsplit : ∀ w, φ w = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont (H j ω)) w +
        F (natCutoffs j n hjn) ω w := regularSplitEvent_split hω.1 j n hjn
    have hself : ∀ z : Space d, z ∈ cbox z (Rρ * rscale n) := by
      intro z i
      simpa only [sub_self, abs_zero] using mul_nonneg hRρ (rscale_pos n).le
    have hedgeT : obox (latPt (rscale j) a) (2 * rscale j) ⊆ tube A j {x} := fun z hz =>
      orth_buffer_mem_tube hRρ hjn hanear hz (hself z)
    have hedgeU : obox (latPt (rscale j) a) (2 * rscale j) ⊆ U := fun z hz =>
      hfitU j hjI ⟨hedgeT hz, (hOcin _ (rscale_pos j) a haI).1 hz⟩
    have haT : latPt (rscale j) a ∈ tube A j {x} :=
      hedgeT (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
    have hactual := hag.resolve_left (not_not.mpr (hW (hfitW j hjI haT)))
    have hbuffer : edgeMollifierBuffer ρ n (obox (latPt (rscale j) a) (2 * rscale j)) ⊆
        tube A j {x} := by
      intro y hy
      simp only [edgeMollifierBuffer, mem_iUnion] at hy
      obtain ⟨z, hz, hy⟩ := hy
      exact orth_buffer_mem_tube hRρ hjn hanear hz (mollifierTest_tsupport_subset ρ hρ n z hy)
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      ((weightedDistanceIn_anti ξ φ hedgeU _ _).trans
        (good_edge_full_cost ρ n j φ (F (natCutoffs j n hjn) ω) (H j ω) hξ.le hav hsplit
          (hactual v hav) (isCompact_tube A j hS) hbuffer))
  -- the level-`(m+1)` routes: reflected labels, folded back
  have hroute : ∀ m, r ≤ m → m + 1 < n →
      D (latPt (rscale m) (sx m)) (latPt (rscale (m + 1)) (sx (m + 1))) ≤
        ENNReal.ofReal (((10 * 4 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) *
          E (m + 1)) := by
    intro m hrm hmn
    let G' : Set (Zd d) := inwardFold clipped s (orthB s) ⁻¹' Good (m + 1)
    have hf' : G'ᶜ.Finite := fold_bad_finite hs (hf (m + 1))
    have hs' : SmallClusters G' (4 * (1 + (m + 1)) ^ 2) :=
      smallClusters_mono (smallClusters_fold hs (hgood (m + 1) (by omega) (by omega)))
        (le_of_eq (by ring))
    have hu : 2 • sx m ∈ infCluster (Good (m + 1) ∩ inwardRegion clipped s (orthB s)) :=
      nice_infCluster_fine (hrep m hrm (by omega) _).1
    have hv : sx (m + 1) ∈ infCluster (Good (m + 1) ∩ inwardRegion clipped s (orthB s)) :=
      nice_infCluster_coarse _ _ (hrep (m + 1) (by omega) hmn _).1
    have hu' := infCluster_inward_subset hs (Good (m + 1)) hu
    have hv' := infCluster_inward_subset hs (Good (m + 1)) hv
    have hr0 := rscale_pos (m + 1)
    have hsc := rscale_eq_two_mul_succ m
    have hp : (1 : ℝ) ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hux : latPt (rscale (m + 1)) (2 • sx m) ∈ cbox x
        (((2 * 4 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1)) := by
      rw [show latPt (rscale (m + 1)) (2 • sx m) = latPt (rscale m) (sx m) from
        latPt_two_smul m (sx m)]
      intro i
      have h1 := hsxnear m hrm (by omega) i
      have hm0 := Nat.cast_nonneg (α := ℝ) m
      have key : (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m ≤
          ((2 * 4 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) := by
        have : (4 * (1 + (m : ℝ)) ^ 2 + 19) * 2 ≤
            ((2 * 4 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
        rw [hsc]
        nlinarith
      linarith
    have hvx : latPt (rscale (m + 1)) (sx (m + 1)) ∈ cbox x
        (((2 * 4 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1)) := by
      intro i
      have h1 := hsxnear (m + 1) (by omega) hmn i
      have hm0 := Nat.cast_nonneg (α := ℝ) m
      have key : (4 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 19) * rscale (m + 1) ≤
          ((2 * 4 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) := by
        have : (4 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 19) ≤
            ((2 * 4 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
        exact mul_le_mul_of_nonneg_right this hr0.le
      linarith
    obtain ⟨γ, hγ⟩ := polynomial_mesh_route hd 4 (fun _ => G') (m + 1) hf' hs' hu' hv' hux hvx
    obtain ⟨-, hch, hhead, hlast, hlen, hsites⟩ := hγ
    cases γ with
    | nil => simp at hhead
    | cons y₀ t =>
      have hy₀ : y₀ = 2 • sx m := by simpa using hhead
      obtain ⟨γ', hch', hh', hl', hlen', hg'⟩ := fold_route hs (Good (m + 1)) y₀ t hch
        (fun z hz => (hsites z hz).1)
      have hfu : inwardFold clipped s (orthB s) (2 • sx m) = 2 • sx m :=
        inwardFold_of_mem hs hu.1.2
      have hfv : inwardFold clipped s (orthB s) (sx (m + 1)) = sx (m + 1) :=
        inwardFold_of_mem hs hv.1.2
      have hlastv : (y₀ :: t).getLast (List.cons_ne_nil y₀ t) = sx (m + 1) := by
        rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _)] at hlast
        exact Option.some.inj hlast
      have hcost := distance_le_of_chain D (HigherDimLQGMetric.diagPatch_self _)
        (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
        (latPt (rscale (m + 1))) LAdj (ENNReal.ofReal (E (m + 1))) γ' (2 • sx m) (sx (m + 1))
        hch' (by rw [hh', hy₀, hfu]) (by rw [hl', hlastv, hfv]) (fun a ha w _ haw => by
          obtain ⟨hag, haI, y, hy, rfl⟩ := hg' a ha
          have hyn := (hsites y hy).2.1
          have hnear := latPt_fold_near hs hr0 hxO hyn
          refine hlevel (m + 1) (by omega) hmn _ hag haI (fun i => (hnear i).trans ?_) w haw
          have : (((3 * 4 + 9 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2) + 16 ≤
              40 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast at hp ⊢; nlinarith
          have e : ((3 * 4 + 9 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) +
              16 * rscale (m + 1) = ((((3 * 4 + 9 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2) + 16) *
              rscale (m + 1) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right this hr0.le)
      rw [show latPt (rscale (m + 1)) (2 • sx m) = latPt (rscale m) (sx m) from
        latPt_two_smul m (sx m)] at hcost
      refine hcost.trans ?_
      have hlenR : ((γ'.length - 1 : ℕ) : ℝ) ≤
          ((10 * 4 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) := by
        have h1 : ((γ'.length - 1 : ℕ) : ℝ) ≤ ((y₀ :: t).length : ℝ) := by
          exact_mod_cast (Nat.sub_le _ _).trans hlen'
        exact h1.trans hlen
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlenR (hE _))
  -- the chain from the level-`r` representative to the level-`(n-1)` one
  have hchain := distance_le_Ico_sum D (HigherDimLQGMetric.diagPatch_self _)
    (diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U))
    (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
    (fun m => latPt (rscale m) (sx m)) (r := r) (n := n - 1) (by omega)
    (fun m => ENNReal.ofReal (((10 * 4 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)))
    (fun m hrm hmn => hroute m hrm (by omega))
  -- the terminal segment inside `cbox x R ∩ orthant`
  have hn1 : r ≤ n - 1 := by omega
  have hT1 := hsxnear (n - 1) hn1 (by omega)
  set RT : ℝ := 46 * (1 + (n : ℝ)) ^ 2 * rscale n with hRT
  have hsc : rscale (n - 1) = 2 * rscale n := by
    have := rscale_eq_two_mul_succ (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  have hyT : latPt (rscale (n - 1)) (sx (n - 1)) ∈ cbox x RT := by
    intro i
    have h1 := hT1 i
    have hrn' := rscale_pos n
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hc0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq : (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith
    have hp1 : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have key : (4 * (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 + 19) * rscale (n - 1) ≤ RT := by
      rw [hRT, hsc]
      have : (4 * (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 + 19) * 2 ≤ 46 * (1 + (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hVc : Convex ℝ (cbox x RT ∩ Oc) := (cmp_convex_cbox x RT).inter hOcc
  have hRTA : RT ≤ A * (1 + (n : ℝ)) ^ 2 * rscale n := by
    rw [hRT]; dsimp [A, orthTubeConstant]
    have := rscale_pos n
    have : (0 : ℝ) ≤ (1 + (n : ℝ)) ^ 2 * rscale n := by positivity
    nlinarith
  have hVT : cbox x RT ∩ Oc ⊆ tube A n {x} := fun z hz =>
    cbox_subset_tube hA (Set.mem_singleton x) hRTA hz.1
  have hVU : cbox x RT ∩ Oc ⊆ U := fun z hz =>
    hfitU n (by simp [hrn.le]) ⟨hVT hz, hz.2⟩
  have hxV : x ∈ cbox x RT ∩ Oc := ⟨fun i => by
    simp only [sub_self, abs_zero]; rw [hRT]; have := rscale_pos n; positivity, hxOc⟩
  have hyV : latPt (rscale (n - 1)) (sx (n - 1)) ∈ cbox x RT ∩ Oc :=
    ⟨hyT, (hOcin _ (rscale_pos _) _ (hsxI (n - 1) hn1 (by omega))).2⟩
  let T : ℝ := 46 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
    Real.exp (ξ * tubeSup φ A n {x})
  have hT : 0 ≤ T := by dsimp [T]; have := rscale_pos n; positivity
  have hxterm : D x (latPt (rscale (n - 1)) (sx (n - 1))) ≤ ENNReal.ofReal T := by
    refine (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      ((s08_distance_le_tube_sup ξ hξ.le φ hS hVc hVT hVU hxV hyV).trans
        (ENNReal.ofReal_le_ofReal ?_))
    have hnorm : ‖latPt (rscale (n - 1)) (sx (n - 1)) - x‖ ≤ Real.sqrt d * RT :=
      HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le fun i => hyT i
    have hpoly : (1 + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ (2 * d) :=
      pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)
    have he := Real.exp_pos (ξ * tubeSup φ A n {x})
    have hr := rscale_pos n
    calc Real.exp (ξ * tubeSup φ A n {x}) * ‖latPt (rscale (n - 1)) (sx (n - 1)) - x‖
        ≤ Real.exp (ξ * tubeSup φ A n {x}) * (Real.sqrt d * RT) :=
          mul_le_mul_of_nonneg_left hnorm he.le
      _ = (46 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ A n {x})) *
            (1 + (n : ℝ)) ^ 2 := by rw [hRT]; ring
      _ ≤ (46 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ A n {x})) *
            (1 + (n : ℝ)) ^ (2 * d) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = T := by dsimp [T]; ring
  have hrecovery : weightedDistanceIn ξ φ U x (latPt (rscale r) (sx r)) ≤
      D x (latPt (rscale r) (sx r)) :=
    HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
  have hsym := diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U)
  have htri := HigherDimLQGMetric.diagPatch_triangle
    (weightedDistanceIn_triangle ξ φ.continuous U)
  have hsum_nonneg : ∀ m ∈ Finset.Ico r (n - 1), 0 ≤ ((10 * 4 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1) := fun m _ => by
    have := hE (m + 1); positivity
  have hmain : D x (latPt (rscale r) (sx r)) ≤ ENNReal.ofReal
      (T + ∑ m ∈ Finset.Ico r (n - 1), ((10 * 4 + 27 : ℕ) : ℝ) ^ d *
        (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) := by
    calc D x (latPt (rscale r) (sx r))
        ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          D (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)) := htri _ _ _
      _ ≤ ENNReal.ofReal T + ∑ m ∈ Finset.Ico r (n - 1), ENNReal.ofReal
          (((10 * 4 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) := by
          exact add_le_add hxterm ((hsym _ _).le.trans hchain)
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg,
            ← ENNReal.ofReal_add hT (Finset.sum_nonneg hsum_nonneg)]
  refine (hrecovery.trans hmain).trans (ENNReal.ofReal_le_ofReal ?_)
  -- reindex the chain sum and compare constants
  have hreindex : (∑ m ∈ Finset.Ico r (n - 1), ((10 * 4 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) =
      (67 : ℝ) ^ d * ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j := by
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
  have hC1 : (67 : ℝ) ^ d ≤ orthChainConstant d := by
    unfold orthChainConstant; nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hC2 : 46 * Real.sqrt d ≤ orthChainConstant d := by
    unfold orthChainConstant; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 67) d]
  have hsumEq : (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) =
      ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
        Real.exp (ξ * tubeSup (H j ω) A j {x}) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [E]
    ring
  calc T + (67 : ℝ) ^ d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j)
      = 46 * Real.sqrt d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {x})) +
        (67 : ℝ) ^ d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) := by
        dsimp [T]; ring
    _ ≤ orthChainConstant d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {x})) +
        orthChainConstant d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) :=
        add_le_add (mul_le_mul_of_nonneg_right hC2 hterminal)
          (mul_le_mul_of_nonneg_right hC1 hsum)
    _ = _ := by rw [hsumEq]; unfold s08ChainBudget; dsimp [A, b, φ]; ring

end PositiveQMetric

#print axioms PositiveQMetric.latPt_fold_near
#print axioms PositiveQMetric.exists_orthant_representatives
#print axioms PositiveQMetric.orthant_chain_bound
