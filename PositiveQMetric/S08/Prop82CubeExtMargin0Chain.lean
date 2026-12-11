import PositiveQMetric.S08.Prop82CubeExteriorGeom

/-!
# P2b0-Margin0: the one-sided chain (SV-08.5) clipped to a half-space at an arbitrary position

QAUDIT-9 §F1.2(1): an arm of the clipped exterior of a cube may run along a face of the cube, so its
attachment must stay inside the closed half-space `s08HalfSpace i σ c = {y | c ≤ σ y_i}` beyond that
face. The landed orthant chain (`orthant_chain_bound`) clips to an orthant at `0` with one inward lattice
boundary for all levels. Here the boundary is a half-space at a **real** position `c`, so the inward
boundary moves with the level: at level `m` the inward sites are `{a | ⌈c/2^{-m}⌉ + K_m ≤ σ a_i}`, with the
depth `K_m = 4(1+m)² + 10` (`s08HalfBase`).

* `half_inward_double`: a coarse inward site's fine neighbourhood is inward at the next level (`m ≥ 1`):
  `2⌈y⌉ ≥ ⌈2y⌉` and `K_{m+1} ≤ 2K_m - 6`.
* `half_fold_near`: the reflection across the level-`m` boundary moves a lattice point near the
  half-space by at most `(8(1+m)² + 22) 2^{-m}`.
* `half_inward_obox`: fine-edge domains of inward sites lie in the half-space, at depth `K_m - 2`.
* **`half_chain_bound`**: `orthant_chain_bound` with the moving boundary; representatives within
  `(12(1+m)² + 25) 2^{-m}` of every half-space point of their cell, routes of `polynomial_mesh_route` with
  parameter `34`, tube constant `150 + Rρ`.

The depth `K_m` is chosen so that the representatives are deep enough in the half-space for the core's
routes (which wander `4(1+m)² + 4` mesh steps) to stay outside the cube.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The depth (in mesh steps) of the level-`m` inward boundary of a half-space. -/
def s08HalfK (m : ℕ) : ℤ := 4 * (1 + (m : ℤ)) ^ 2 + 10

/-- The level-`m` inward lattice boundary of the half-space `{c ≤ σ y_i}` (used in coordinate `i` only). -/
def s08HalfBase (σ : ℤ) (c : ℝ) (m : ℕ) : Fin d → ℤ :=
  fun _ => σ * (⌈c / rscale m⌉ + s08HalfK m)

/-- The closed half-space `{y | c ≤ σ y_i}`. -/
def s08HalfSpace (i : Fin d) (σ : ℤ) (c : ℝ) : Set (Space d) := {y | c ≤ (σ : ℝ) * y i}

theorem isSignVec_single (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    IsSignVec {i} (fun _ => σ) := fun _ _ => hσ

theorem sigma_mul_self {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem convex_s08HalfSpace (i : Fin d) (σ : ℤ) (c : ℝ) :
    Convex ℝ (s08HalfSpace (d := d) i σ c) := by
  intro x hx y hy a b ha hb hab
  show c ≤ (σ : ℝ) * (a • x + b • y) i
  have h1 : c ≤ (σ : ℝ) * x i := hx
  have h2 : c ≤ (σ : ℝ) * y i := hy
  have : (σ : ℝ) * (a • x + b • y) i = a * ((σ : ℝ) * x i) + b * ((σ : ℝ) * y i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem s08HalfK_ge (m : ℕ) : (14 : ℤ) ≤ s08HalfK m := by
  unfold s08HalfK
  have : (0 : ℤ) ≤ m := by positivity
  nlinarith

theorem mem_halfInward_iff (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (m : ℕ) {a : Zd d} :
    a ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c m) ↔
      ⌈c / rscale m⌉ + s08HalfK m ≤ σ * a i := by
  unfold inwardRegion s08HalfBase
  simp only [Finset.mem_singleton, forall_eq, mem_setOf_eq]
  have e : σ * (a i - σ * (⌈c / rscale m⌉ + s08HalfK m)) =
      σ * a i - (⌈c / rscale m⌉ + s08HalfK m) := by
    rw [mul_sub, ← mul_assoc, sigma_mul_self hσ, one_mul]
  rw [e]
  constructor <;> intro h <;> linarith

/-- Fine-edge domains of inward sites lie in the half-space, `K_m - 2` mesh steps deep. -/
theorem half_inward_obox (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (m : ℕ) {a : Zd d}
    (ha : a ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c m)) :
    (∀ y ∈ obox (latPt (rscale m) a) (2 * rscale m),
      c + ((s08HalfK m : ℝ) - 2) * rscale m ≤ (σ : ℝ) * y i) ∧
      c + (s08HalfK m : ℝ) * rscale m ≤ (σ : ℝ) * latPt (rscale m) a i := by
  have h := (mem_halfInward_iff i hσ c m).mp ha
  have hh := rscale_pos m
  have hceil : c / rscale m ≤ (⌈c / rscale m⌉ : ℝ) := Int.le_ceil _
  have hc : c ≤ rscale m * (⌈c / rscale m⌉ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hceil hh.le
    rwa [mul_div_cancel₀ c hh.ne'] at this
  have h' : ((⌈c / rscale m⌉ : ℤ) : ℝ) + (s08HalfK m : ℝ) ≤ (σ : ℝ) * (a i : ℝ) := by
    exact_mod_cast h
  have hpt : c + (s08HalfK m : ℝ) * rscale m ≤ (σ : ℝ) * latPt (rscale m) a i := by
    rw [HigherDimLFPP.DGZ.latPt_apply]
    have : rscale m * ((⌈c / rscale m⌉ : ℝ) + (s08HalfK m : ℝ)) ≤
        rscale m * ((σ : ℝ) * (a i : ℝ)) := mul_le_mul_of_nonneg_left h' hh.le
    nlinarith
  refine ⟨fun y hy => ?_, hpt⟩
  have h1 := abs_lt.mp (hy i)
  rcases hσ with rfl | rfl
  · push_cast at hpt ⊢; linarith [h1.1]
  · push_cast at hpt ⊢; linarith [h1.2]

/-- **The moving boundary is compatible with doubling** (`m ≥ 1`). -/
theorem half_inward_double (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {v w : Zd d} (hv : v ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c m))
    (hw : WithinInf 6 w (2 • v)) :
    w ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m + 1)) := by
  rw [mem_halfInward_iff i hσ c] at hv ⊢
  have h2 := hw i
  rw [two_smul_apply] at h2
  have h3 := abs_le.mp h2
  have hceil : ⌈c / rscale (m + 1)⌉ ≤ 2 * ⌈c / rscale m⌉ := by
    apply Int.ceil_le.mpr
    have e : c / rscale (m + 1) = 2 * (c / rscale m) := by
      rw [rscale_eq_two_mul_succ m]; field_simp
    rw [e]; push_cast
    have := Int.le_ceil (c / rscale m)
    linarith
  have hK : s08HalfK (m + 1) ≤ 2 * s08HalfK m - 6 := by
    unfold s08HalfK; push_cast
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  rcases hσ with rfl | rfl
  · linarith [h3.1]
  · linarith [h3.2]

/-- **The reflection moves lattice points near the half-space by at most `(8(1+m)²+22) 2^{-m}`.** -/
theorem half_fold_near (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (m : ℕ) {x : Space d}
    (hx : x ∈ s08HalfSpace i σ c) {R : ℝ} {a : Zd d} (ha : latPt (rscale m) a ∈ cbox x R) :
    latPt (rscale m) (inwardFold {i} (fun _ => σ) (s08HalfBase σ c m) a) ∈
      cbox x (R + (8 * (1 + (m : ℝ)) ^ 2 + 22) * rscale m) := by
  intro j
  have hh := rscale_pos m
  have hp : (0 : ℝ) ≤ (8 * (1 + (m : ℝ)) ^ 2 + 22) * rscale m := by positivity
  by_cases hji : j = i
  · subst hji
    have hxj : c ≤ (σ : ℝ) * x j := hx
    set β : ℤ := ⌈c / rscale m⌉ + s08HalfK m with hβ
    have hceil1 : (⌈c / rscale m⌉ : ℝ) < c / rscale m + 1 := Int.ceil_lt_add_one _
    have hK : (s08HalfK m : ℝ) = 4 * (1 + (m : ℝ)) ^ 2 + 10 := by unfold s08HalfK; push_cast; ring
    set u : ℝ := (1 + (m : ℝ)) ^ 2 * rscale m with hu
    have hβr : rscale m * (β : ℝ) < c + rscale m + (4 * u + 10 * rscale m) := by
      rw [hβ]; push_cast
      have := mul_lt_mul_of_pos_left hceil1 hh
      rw [mul_add, mul_div_cancel₀ c hh.ne'] at this
      have e : rscale m * (s08HalfK m : ℝ) = 4 * u + 10 * rscale m := by rw [hK, hu]; ring
      nlinarith
    have hfold : inwardFold {j} (fun _ => σ) (s08HalfBase σ c m) a j =
        σ * (β + |σ * a j - β|) := by
      simp only [inwardFold, Finset.mem_singleton, if_true, s08HalfBase]
      rw [← hβ]
      have e : a j - σ * β = σ * (σ * a j - β) := by
        rw [mul_sub, ← mul_assoc, sigma_mul_self hσ, one_mul]
      rw [e, abs_mul]
      rcases hσ with rfl | rfl <;> norm_num <;> ring
    have hσR : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσσ : (σ : ℝ) * σ = 1 := by exact_mod_cast sigma_mul_self hσ
    have key : ∀ v : ℝ, |v| = |(σ : ℝ) * v| := fun v => by rw [abs_mul, hσR, one_mul]
    have hty : |rscale m * ((σ * a j : ℤ) : ℝ) - (σ : ℝ) * x j| ≤ R := by
      have h0 := ha j
      rw [HigherDimLFPP.DGZ.latPt_apply, key] at h0
      have e : (σ : ℝ) * (rscale m * (a j : ℝ) - x j) =
          rscale m * ((σ * a j : ℤ) : ℝ) - (σ : ℝ) * x j := by push_cast; ring
      rwa [e] at h0
    have e8 : (8 * (1 + (m : ℝ)) ^ 2 + 22) * rscale m = 8 * u + 22 * rscale m := by rw [hu]; ring
    rw [HigherDimLFPP.DGZ.latPt_apply, e8]
    rcases le_or_gt β (σ * a j) with hab | hab
    · have hf : inwardFold {j} (fun _ => σ) (s08HalfBase σ c m) a j = a j := by
        rw [hfold, abs_of_nonneg (sub_nonneg.mpr hab),
          show σ * (β + (σ * a j - β)) = (σ * σ) * a j by ring, sigma_mul_self hσ, one_mul]
      rw [hf]
      have h0 := ha j
      rw [HigherDimLFPP.DGZ.latPt_apply] at h0
      have : 0 ≤ u := by rw [hu]; positivity
      linarith
    · have hf : inwardFold {j} (fun _ => σ) (s08HalfBase σ c m) a j = σ * (2 * β) - a j := by
        rw [hfold, abs_of_neg (sub_neg.mpr hab),
          show σ * (β + -(σ * a j - β)) = σ * (2 * β) - (σ * σ) * a j by ring,
          sigma_mul_self hσ, one_mul]
      rw [hf, key]
      have e : (σ : ℝ) * (rscale m * ((σ * (2 * β) - a j : ℤ) : ℝ) - x j) =
          2 * (rscale m * (β : ℝ)) - rscale m * ((σ * a j : ℤ) : ℝ) - (σ : ℝ) * x j := by
        push_cast
        linear_combination (2 * rscale m * (β : ℝ)) * hσσ
      rw [e]
      set t : ℝ := ((σ * a j : ℤ) : ℝ) with ht
      have hab' : t + 1 ≤ (β : ℝ) := by
        have : σ * a j + 1 ≤ β := by omega
        rw [ht]; exact_mod_cast this
      have hhb : rscale m * t + rscale m ≤ rscale m * (β : ℝ) := by
        have := mul_le_mul_of_nonneg_left hab' hh.le
        linarith [mul_add (rscale m) t 1]
      have h2 := abs_le.mp hty
      have : 0 ≤ u := by rw [hu]; positivity
      rw [abs_le]
      constructor <;> linarith
  · have : inwardFold {i} (fun _ => σ) (s08HalfBase σ c m) a j = a j := by
      simp [inwardFold, Finset.mem_singleton, hji]
    rw [HigherDimLFPP.DGZ.latPt_apply, this]
    have := ha j
    rw [HigherDimLFPP.DGZ.latPt_apply] at this
    linarith


/-- Fine-edge domains of inward sites, and the sites, lie in the half-space. -/
theorem half_obox_mem (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (m : ℕ) {a : Zd d}
    (ha : a ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c m)) :
    obox (latPt (rscale m) a) (2 * rscale m) ⊆ s08HalfSpace i σ c ∧
      latPt (rscale m) a ∈ s08HalfSpace i σ c := by
  obtain ⟨h1, h2⟩ := half_inward_obox i hσ c m ha
  have hK : (14 : ℝ) ≤ s08HalfK m := by exact_mod_cast s08HalfK_ge m
  have hh := rscale_pos m
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y hy
    show c ≤ _
    nlinarith
  · show c ≤ _
    nlinarith

/-- Niceness at an inward site is niceness for the inward configurations of two consecutive levels. -/
theorem niceSitesOf_inter_half (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (G F : Set (Zd d)) :
    NiceSitesOf G F ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c m) ⊆
      NiceSitesOf (G ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c m))
        (F ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m + 1))) := by
  rintro v ⟨⟨hvG, hvF⟩, hvI⟩
  exact ⟨⟨hvG, hvI⟩, fun w hw => ⟨hvF w hw, half_inward_double i hσ c hm hvI hw⟩⟩

/-- **Orthant representatives.** For a configuration whose nice sites have small clusters at every
level of `[r,n)`, every level-`m` cell `z` has a representative that is an inward site of the
infinite cluster of inward nice sites, within `(4(1+m)²+19) 2^{-m}` of every orthant point of the
cell. One choice per cell serves every point and every arm. -/
theorem exists_half_representatives (hd : 3 ≤ d) (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (c : ℝ) (Good : ℕ → Set (Zd d)) (hf : ∀ m, (Good m)ᶜ.Finite) {r n : ℕ} (hr1 : 1 ≤ r)
    (hnice : ∀ m, r ≤ m → m < n →
      SmallClusters (NiceSitesOf (Good m) (Good (m + 1))) (2 * (1 + m) ^ 2)) :
    ∃ rep : ℕ → Zd d → Zd d, ∀ m, r ≤ m → m < n → ∀ z : Zd d,
      rep m z ∈ infCluster (NiceSitesOf (Good m ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m)))
        (Good (m + 1) ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m + 1)))) ∧
      rep m z ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m)) ∧
      ∀ x ∈ s08HalfSpace i σ c, armCellIndex m x = z →
        latPt (rscale m) (rep m z) ∈ cbox x ((12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m) := by
  classical
  have hs : IsSignVec {i} (fun _ => σ) := isSignVec_single i hσ
  have hex : ∀ (m : ℕ) (z : Zd d), ∃ v : Zd d, r ≤ m → m < n →
      v ∈ infCluster (NiceSitesOf (Good m ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m)))
        (Good (m + 1) ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m + 1)))) ∧
      v ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m)) ∧
      ∀ x ∈ s08HalfSpace i σ c, armCellIndex m x = z →
        latPt (rscale m) v ∈ cbox x ((12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m) := by
    intro m z
    by_cases hm : r ≤ m ∧ m < n
    · let O' := inwardFold {i} (fun _ => σ) (s08HalfBase σ c m) ⁻¹' NiceSitesOf (Good m) (Good (m + 1))
      have hf' : O'ᶜ.Finite := fold_bad_finite hs (niceSitesOf_compl_finite (hf m) (hf (m + 1)))
      have hs' : SmallClusters O' (2 * (2 * (1 + m) ^ 2)) :=
        smallClusters_fold hs (hnice m hm.1 hm.2)
      obtain ⟨v', hv', hnear⟩ := exists_infCluster_near_point hd hf' hs' (rscale_pos m)
        (latPt (rscale m) z)
      have hvin := fold_infCluster hs (NiceSitesOf (Good m) (Good (m + 1))) hv'
      refine ⟨inwardFold {i} (fun _ => σ) (s08HalfBase σ c m) v', fun _ _ => ⟨infCluster_mono
        (niceSitesOf_inter_half i hσ c (hr1.trans hm.1) _ _) hvin, hvin.1.2, fun x hx hxz => ?_⟩⟩
      have hr0 := rscale_pos m
      have hcorner := mem_cbox_cellCorner m x
      rw [hxz] at hcorner
      have hv'x : latPt (rscale m) v' ∈ cbox x ((4 * (1 + (m : ℝ)) ^ 2 + 3) * rscale m) := by
        intro j
        have h1 := hnear j
        have h2 := hcorner j
        have h3 := abs_sub_le (latPt (rscale m) v' j) (latPt (rscale m) z j) (x j)
        rw [abs_sub_comm (latPt (rscale m) z j) (x j)] at h3
        push_cast at h1
        nlinarith
      have := half_fold_near i hσ c m hx hv'x
      intro j
      have h4 := this j
      nlinarith
    · exact ⟨0, fun h1 h2 => False.elim (hm ⟨h1, h2⟩)⟩
  choose rep hrep using hex
  exact ⟨rep, fun m hr hn z => hrep m z hr hn⟩


/-- The tube constant of the orthant chain. -/
def halfTubeConstant (Rρ : ℝ) : ℝ := 150 + Rρ

/-- The universal constant of the orthant chain. -/
def halfChainConstant (d : ℕ) : ℝ := (367 : ℝ) ^ d + 74 * Real.sqrt d + 1

theorem halfChainConstant_pos (d : ℕ) : 0 < halfChainConstant d := by
  unfold halfChainConstant; positivity

/-- Fine-edge domains and their mollifier buffers near `x` lie in the orthant chain tube. -/
theorem half_buffer_mem_tube {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {j n : ℕ} (hjn : j ≤ n) {x a z y : Space d}
    (ha : a ∈ cbox x (141 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hz : z ∈ obox a (2 * rscale j)) (hy : y ∈ cbox z (Rρ * rscale n)) :
    y ∈ tube (halfTubeConstant Rρ) j {x} := by
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hs := rscale_pos j
  have hsn : rscale n ≤ rscale j := rscale_le_of_le hjn
  refine cbox_subset_tube (R := (141 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) * rscale j)
    (by unfold halfTubeConstant; linarith) (Set.mem_singleton x) ?_ ?_
  · unfold halfTubeConstant
    have h1 : (141 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) ≤ (150 + Rρ) * (1 + (j : ℝ)) ^ 2 := by
      have : Rρ ≤ Rρ * (1 + (j : ℝ)) ^ 2 := le_mul_of_one_le_right hRρ hp
      linarith
    calc (141 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) * rscale j
        ≤ (150 + Rρ) * (1 + (j : ℝ)) ^ 2 * rscale j := mul_le_mul_of_nonneg_right h1 hs.le
      _ = _ := rfl
  · intro i
    have h1 := ha i
    have h2 := (hz i).le
    have h3 := hy i
    have t1 := abs_sub_le (y i) (z i) (x i)
    have t2 := abs_sub_le (z i) (a i) (x i)
    have h4 : Rρ * rscale n ≤ Rρ * rscale j := mul_le_mul_of_nonneg_left hsn hRρ
    have e : (141 * (1 + (j : ℝ)) ^ 2 + 2 + Rρ) * rscale j =
        141 * (1 + (j : ℝ)) ^ 2 * rscale j + 2 * rscale j + Rρ * rscale j := by ring
    rw [e]
    linarith


set_option maxHeartbeats 1600000 in
/-- **SV-08.5 in a clipped orthant (SV-08.11).** On the interior §3 source event from depth `M`, for
every depth `r ∈ [M, n)` there are cell representatives `rep` (chosen once per outcome), inward
sites of the infinite cluster of inward good sites, such that every orthant point `x` whose chain
tubes lie in `W` and whose tube parts inside the orthant lie in `U` is joined inside `U` to the
eligible vertex `rep r (z_r(x))`, at constrained LFPP cost at most the chain budget. The chain uses
only good fine edges whose domains lie in the orthant and a straight terminal link inside
`cbox x R ∩ orthant`; its routes are found for the reflected labels and folded back. -/
theorem half_chain_bound (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (hX : ∀ t, Measurable (X t)) (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} {ω : Ω}
    (hω : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n)
    {r : ℕ} (hr1 : 1 ≤ r) (hMr : M ≤ r + 1) (hrn : r < n) :
    ∃ rep : ℕ → Zd d → Zd d,
      (∀ m, r ≤ m → m < n → ∀ z : Zd d,
        rep m z ∈ infCluster ({v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v} ∩
          inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m))) ∧
        rep m z ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m)) ∧
        ∀ x ∈ s08HalfSpace i σ c, armCellIndex m x = z →
          latPt (rscale m) (rep m z) ∈ cbox x ((12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m)) ∧
      ∀ {U W : Set (Space d)}, W ⊆ Wplus → ∀ x ∈ s08HalfSpace i σ c,
        (∀ j ∈ Finset.Icc r n, tube (halfTubeConstant Rρ) j {x} ⊆ W) →
        (∀ j ∈ Finset.Icc r n, tube (halfTubeConstant Rρ) j {x} ∩ s08HalfSpace i σ c ⊆ U) →
        weightedDistanceIn ξ (X n ω) U x (latPt (rscale r) (rep r (armCellIndex r x))) ≤
          ENNReal.ofReal (halfChainConstant d * s08ChainBudget ξ (fun j => H j ω)
            (fun j => X j ω) (pointQuantile P (fun k => X k) ξ q)
            (halfTubeConstant Rρ) {x} r n) := by
  classical
  have hs : IsSignVec {i} (fun _ => σ) := isSignVec_single i hσ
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
  obtain ⟨rep, hrep⟩ := exists_half_representatives hd i hσ c Good hf hr1
    (fun j h1 h2 => hnice j h1 h2)
  refine ⟨rep, fun m hrm hmn z => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrep m hrm hmn z
    exact ⟨infCluster_mono (niceSitesOf_subset _ _) h1, h2, h3⟩
  intro U W hW x hxOc hfitW hfitU
  have hxO : x ∈ s08HalfSpace i σ c := hxOc
  let A := halfTubeConstant Rρ
  let b := pointQuantile P (fun k => X k) ξ q
  let φ := X n ω
  have hA : 0 ≤ A := by dsimp [A, halfTubeConstant]; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hS : Bornology.IsBounded ({x} : Set (Space d)) := Bornology.isBounded_singleton
  have hxU : x ∈ U := hfitU r (by simp [hrn.le]) ⟨subset_tube A hA r {x} rfl, hxOc⟩
  let sx : ℕ → Zd d := fun m => rep m (armCellIndex m x)
  have hsxI : ∀ m, r ≤ m → m < n → sx m ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m)) :=
    fun m h1 h2 => (hrep m h1 h2 _).2.1
  have hsxnear : ∀ m, r ≤ m → m < n → latPt (rscale m) (sx m) ∈
      cbox x ((12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m) :=
    fun m h1 h2 => (hrep m h1 h2 _).2.2 x hxO rfl
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  let E : ℕ → ℝ := fun j => rscale j * b (n - j) * Real.exp (ξ * tubeSup (H j ω) A j {x})
  have hE : ∀ j, 0 ≤ E j := fun j =>
    mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
  -- paid fine edges with domains in the orthant
  have hlevel : ∀ j, r < j → j < n → ∀ a ∈ Good j, a ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (j)) →
      latPt (rscale j) a ∈ cbox x (141 * (1 + (j : ℝ)) ^ 2 * rscale j) →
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
      half_buffer_mem_tube hRρ hjn hanear hz (hself z)
    have hedgeU : obox (latPt (rscale j) a) (2 * rscale j) ⊆ U := fun z hz =>
      hfitU j hjI ⟨hedgeT hz, (half_obox_mem i hσ c j haI).1 hz⟩
    have haT : latPt (rscale j) a ∈ tube A j {x} :=
      hedgeT (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
    have hactual := hag.resolve_left (not_not.mpr (hW (hfitW j hjI haT)))
    have hbuffer : edgeMollifierBuffer ρ n (obox (latPt (rscale j) a) (2 * rscale j)) ⊆
        tube A j {x} := by
      intro y hy
      simp only [edgeMollifierBuffer, mem_iUnion] at hy
      obtain ⟨z, hz, hy⟩ := hy
      exact half_buffer_mem_tube hRρ hjn hanear hz (mollifierTest_tsupport_subset ρ hρ n z hy)
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      ((weightedDistanceIn_anti ξ φ hedgeU _ _).trans
        (good_edge_full_cost ρ n j φ (F (natCutoffs j n hjn) ω) (H j ω) hξ.le hav hsplit
          (hactual v hav) (isCompact_tube A j hS) hbuffer))
  -- the level-`(m+1)` routes: reflected labels, folded back
  have hroute : ∀ m, r ≤ m → m + 1 < n →
      D (latPt (rscale m) (sx m)) (latPt (rscale (m + 1)) (sx (m + 1))) ≤
        ENNReal.ofReal (((10 * 34 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) *
          E (m + 1)) := by
    intro m hrm hmn
    let G' : Set (Zd d) := inwardFold {i} (fun _ => σ) (s08HalfBase σ c (m + 1)) ⁻¹' Good (m + 1)
    have hf' : G'ᶜ.Finite := fold_bad_finite hs (hf (m + 1))
    have hs' : SmallClusters G' (34 * (1 + (m + 1)) ^ 2) :=
      smallClusters_mono (smallClusters_fold hs (hgood (m + 1) (by omega) (by omega)))
        (by nlinarith [Nat.zero_le ((1 + (m + 1)) ^ 2)])
    have hu : 2 • sx m ∈ infCluster (Good (m + 1) ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m + 1))) :=
      nice_infCluster_fine (hrep m hrm (by omega) _).1
    have hv : sx (m + 1) ∈ infCluster (Good (m + 1) ∩ inwardRegion {i} (fun _ => σ) (s08HalfBase σ c (m + 1))) :=
      nice_infCluster_coarse _ _ (hrep (m + 1) (by omega) hmn _).1
    have hu' := infCluster_inward_subset hs (Good (m + 1)) hu
    have hv' := infCluster_inward_subset hs (Good (m + 1)) hv
    have hr0 := rscale_pos (m + 1)
    have hsc := rscale_eq_two_mul_succ m
    have hp : (1 : ℝ) ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hux : latPt (rscale (m + 1)) (2 • sx m) ∈ cbox x
        (((2 * 34 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1)) := by
      rw [show latPt (rscale (m + 1)) (2 • sx m) = latPt (rscale m) (sx m) from
        latPt_two_smul m (sx m)]
      intro i
      have h1 := hsxnear m hrm (by omega) i
      have hm0 := Nat.cast_nonneg (α := ℝ) m
      have key : (12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m ≤
          ((2 * 34 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) := by
        have : (12 * (1 + (m : ℝ)) ^ 2 + 25) * 2 ≤
            ((2 * 34 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
        rw [hsc]
        nlinarith
      linarith
    have hvx : latPt (rscale (m + 1)) (sx (m + 1)) ∈ cbox x
        (((2 * 34 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1)) := by
      intro i
      have h1 := hsxnear (m + 1) (by omega) hmn i
      have hm0 := Nat.cast_nonneg (α := ℝ) m
      have key : (12 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 25) * rscale (m + 1) ≤
          ((2 * 34 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) := by
        have : (12 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 25) ≤
            ((2 * 34 + 6 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
        exact mul_le_mul_of_nonneg_right this hr0.le
      linarith
    obtain ⟨γ, hγ⟩ := polynomial_mesh_route hd 34 (fun _ => G') (m + 1) hf' hs' hu' hv' hux hvx
    obtain ⟨-, hch, hhead, hlast, hlen, hsites⟩ := hγ
    cases γ with
    | nil => simp at hhead
    | cons y₀ t =>
      have hy₀ : y₀ = 2 • sx m := by simpa using hhead
      obtain ⟨γ', hch', hh', hl', hlen', hg'⟩ := fold_route hs (Good (m + 1)) y₀ t hch
        (fun z hz => (hsites z hz).1)
      have hfu : inwardFold {i} (fun _ => σ) (s08HalfBase σ c (m + 1)) (2 • sx m) = 2 • sx m :=
        inwardFold_of_mem hs hu.1.2
      have hfv : inwardFold {i} (fun _ => σ) (s08HalfBase σ c (m + 1)) (sx (m + 1)) = sx (m + 1) :=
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
          have hnear := half_fold_near i hσ c (m + 1) hxO hyn
          refine hlevel (m + 1) (by omega) hmn _ hag haI (fun j => (hnear j).trans ?_) w haw
          have : (((3 * 34 + 9 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2) +
              (8 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 22) ≤
              141 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast at hp ⊢; nlinarith
          have e : ((3 * 34 + 9 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) +
              (8 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 22) * rscale (m + 1) =
              ((((3 * 34 + 9 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2) +
                (8 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 22)) * rscale (m + 1) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right this hr0.le)
      rw [show latPt (rscale (m + 1)) (2 • sx m) = latPt (rscale m) (sx m) from
        latPt_two_smul m (sx m)] at hcost
      refine hcost.trans ?_
      have hlenR : ((γ'.length - 1 : ℕ) : ℝ) ≤
          ((10 * 34 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) := by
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
    (fun m => ENNReal.ofReal (((10 * 34 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)))
    (fun m hrm hmn => hroute m hrm (by omega))
  -- the terminal segment inside `cbox x R ∩ orthant`
  have hn1 : r ≤ n - 1 := by omega
  have hT1 := hsxnear (n - 1) hn1 (by omega)
  set RT : ℝ := 74 * (1 + (n : ℝ)) ^ 2 * rscale n with hRT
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
    have key : (12 * (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 + 25) * rscale (n - 1) ≤ RT := by
      rw [hRT, hsc]
      have : (12 * (1 + ((n - 1 : ℕ) : ℝ)) ^ 2 + 25) * 2 ≤ 74 * (1 + (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hVc : Convex ℝ (cbox x RT ∩ s08HalfSpace i σ c) := (cmp_convex_cbox x RT).inter (convex_s08HalfSpace i σ c)
  have hRTA : RT ≤ A * (1 + (n : ℝ)) ^ 2 * rscale n := by
    rw [hRT]; dsimp [A, halfTubeConstant]
    have := rscale_pos n
    have : (0 : ℝ) ≤ (1 + (n : ℝ)) ^ 2 * rscale n := by positivity
    nlinarith
  have hVT : cbox x RT ∩ s08HalfSpace i σ c ⊆ tube A n {x} := fun z hz =>
    cbox_subset_tube hA (Set.mem_singleton x) hRTA hz.1
  have hVU : cbox x RT ∩ s08HalfSpace i σ c ⊆ U := fun z hz =>
    hfitU n (by simp [hrn.le]) ⟨hVT hz, hz.2⟩
  have hxV : x ∈ cbox x RT ∩ s08HalfSpace i σ c := ⟨fun i => by
    simp only [sub_self, abs_zero]; rw [hRT]; have := rscale_pos n; positivity, hxOc⟩
  have hyV : latPt (rscale (n - 1)) (sx (n - 1)) ∈ cbox x RT ∩ s08HalfSpace i σ c :=
    ⟨hyT, (half_obox_mem i hσ c (n - 1) (hsxI (n - 1) hn1 (by omega))).2⟩
  let T : ℝ := 74 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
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
      _ = (74 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ A n {x})) *
            (1 + (n : ℝ)) ^ 2 := by rw [hRT]; ring
      _ ≤ (74 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ A n {x})) *
            (1 + (n : ℝ)) ^ (2 * d) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = T := by dsimp [T]; ring
  have hrecovery : weightedDistanceIn ξ φ U x (latPt (rscale r) (sx r)) ≤
      D x (latPt (rscale r) (sx r)) :=
    HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
  have hsym := diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U)
  have htri := HigherDimLQGMetric.diagPatch_triangle
    (weightedDistanceIn_triangle ξ φ.continuous U)
  have hsum_nonneg : ∀ m ∈ Finset.Ico r (n - 1), 0 ≤ ((10 * 34 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1) := fun m _ => by
    have := hE (m + 1); positivity
  have hmain : D x (latPt (rscale r) (sx r)) ≤ ENNReal.ofReal
      (T + ∑ m ∈ Finset.Ico r (n - 1), ((10 * 34 + 27 : ℕ) : ℝ) ^ d *
        (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) := by
    calc D x (latPt (rscale r) (sx r))
        ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          D (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)) := htri _ _ _
      _ ≤ ENNReal.ofReal T + ∑ m ∈ Finset.Ico r (n - 1), ENNReal.ofReal
          (((10 * 34 + 27 : ℕ) : ℝ) ^ d * (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) := by
          exact add_le_add hxterm ((hsym _ _).le.trans hchain)
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg,
            ← ENNReal.ofReal_add hT (Finset.sum_nonneg hsum_nonneg)]
  refine (hrecovery.trans hmain).trans (ENNReal.ofReal_le_ofReal ?_)
  -- reindex the chain sum and compare constants
  have hreindex : (∑ m ∈ Finset.Ico r (n - 1), ((10 * 34 + 27 : ℕ) : ℝ) ^ d *
      (1 + ((m + 1 : ℕ) : ℝ)) ^ (2 * d) * E (m + 1)) =
      (367 : ℝ) ^ d * ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j := by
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
  have hC1 : (367 : ℝ) ^ d ≤ halfChainConstant d := by
    unfold halfChainConstant; nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hC2 : 74 * Real.sqrt d ≤ halfChainConstant d := by
    unfold halfChainConstant; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 367) d]
  have hsumEq : (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) =
      ∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
        Real.exp (ξ * tubeSup (H j ω) A j {x}) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [E]
    ring
  calc T + (367 : ℝ) ^ d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j)
      = 74 * Real.sqrt d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {x})) +
        (367 : ℝ) ^ d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) := by
        dsimp [T]; ring
    _ ≤ halfChainConstant d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {x})) +
        halfChainConstant d * (∑ j ∈ Finset.Ico (r + 1) n, (1 + (j : ℝ)) ^ (2 * d) * E j) :=
        add_le_add (mul_le_mul_of_nonneg_right hC2 hterminal)
          (mul_le_mul_of_nonneg_right hC1 hsum)
    _ = _ := by rw [hsumEq]; unfold s08ChainBudget; dsimp [A, b, φ]; ring

/-! ### Half-spaces of the closed exterior of a cube -/

theorem halfTubeConstant_eq (Rρ : ℝ) : halfTubeConstant Rρ = chainTubeConstant (Rρ + 129) := by
  unfold halfTubeConstant chainTubeConstant; ring

theorem s08HalfK_cast (m : ℕ) : ((s08HalfK m : ℤ) : ℝ) = 4 * (1 + (m : ℝ)) ^ 2 + 10 := by
  unfold s08HalfK; push_cast; ring

/-- **QAUDIT-9 §F1.2(1).** The closed exterior of a cube is the union of the `2d` closed half-spaces
beyond its faces. -/
theorem exists_halfSpace_of_mem_ext {z' x : Space d} {ρ' : ℝ} (hx : x ∈ s08CubeExterior z' ρ') :
    ∃ i : Fin d, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ x ∈ s08HalfSpace i σ ((σ : ℝ) * z' i + ρ') := by
  obtain ⟨i, hi⟩ := mem_s08CubeExterior.mp hx
  by_cases h : 0 ≤ x i - z' i
  · refine ⟨i, 1, Or.inl rfl, ?_⟩
    show ((1 : ℤ) : ℝ) * z' i + ρ' ≤ ((1 : ℤ) : ℝ) * x i
    rw [abs_of_nonneg h] at hi
    push_cast; linarith
  · refine ⟨i, -1, Or.inr rfl, ?_⟩
    show ((-1 : ℤ) : ℝ) * z' i + ρ' ≤ ((-1 : ℤ) : ℝ) * x i
    rw [abs_of_neg (not_le.mp h)] at hi
    push_cast; linarith

/-- The half-spaces beyond the faces lie in the closed exterior. -/
theorem halfSpace_subset_ext (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (z' : Space d) (ρ' : ℝ) :
    s08HalfSpace i σ ((σ : ℝ) * z' i + ρ') ⊆ s08CubeExterior z' ρ' := by
  intro y hy
  refine mem_s08CubeExterior.mpr ⟨i, ?_⟩
  have hy' : (σ : ℝ) * z' i + ρ' ≤ (σ : ℝ) * y i := hy
  rcases hσ with rfl | rfl
  · push_cast at hy'
    exact (by linarith : ρ' ≤ y i - z' i).trans (le_abs_self _)
  · push_cast at hy'
    exact (by linarith : ρ' ≤ -(y i - z' i)).trans (neg_le_abs _)

/-- A point at depth `b > a` beyond a face is outside the closed cube of margin `a`. -/
theorem not_mem_cbox_of_half {z' y : Space d} {ρ' a b : ℝ} (i : Fin d) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hy : (σ : ℝ) * z' i + ρ' + b ≤ (σ : ℝ) * y i) (hab : a < b) :
    y ∉ cbox z' (ρ' + a) := by
  intro hc
  have h1 := abs_le.mp (hc i)
  rcases hσ with rfl | rfl
  · push_cast at hy; linarith [h1.2]
  · push_cast at hy; linarith [h1.1]

/-- Open boxes near a point outside the closed cube of margin `a` lie in the closed exterior. -/
theorem obox_subset_ext_of_near {z' w y : Space d} {ρ' a r t : ℝ}
    (hw : w ∉ cbox z' (ρ' + a)) (hy : y ∈ obox w r) (hra : r + t ≤ a) :
    obox y t ⊆ s08CubeExterior z' ρ' := by
  intro x hx
  apply cbox_subset_s08CubeExterior (compl_cbox_subset_s08CubeExterior _ _ hw)
  intro i
  have h1 := (hx i).le
  have h2 := (hy i).le
  have := abs_sub_le (x i) (y i) (w i)
  linarith

theorem inwardFold_empty (s b : Fin d → ℤ) (y : Zd d) : inwardFold ∅ s b y = y := by
  funext i; simp [inwardFold]

theorem mem_s08Orthant_empty (sg : Fin d → ℤ) (x : Space d) : x ∈ s08Orthant ∅ sg :=
  fun i hi => by simp at hi

theorem mem_s08OrthantOpen_empty (sg : Fin d → ℤ) (κ : ℝ) (x : Space d) :
    x ∈ s08OrthantOpen ∅ sg κ :=
  fun i hi => by simp at hi

theorem mem_inwardRegion_empty (s b : Fin d → ℤ) (x : Zd d) : x ∈ inwardRegion ∅ s b :=
  fun i hi => by simp at hi

end PositiveQMetric

#print axioms PositiveQMetric.half_inward_obox
#print axioms PositiveQMetric.half_inward_double
#print axioms PositiveQMetric.half_fold_near
#print axioms PositiveQMetric.exists_half_representatives
#print axioms PositiveQMetric.half_chain_bound
#print axioms PositiveQMetric.exists_halfSpace_of_mem_ext
#print axioms PositiveQMetric.obox_subset_ext_of_near
