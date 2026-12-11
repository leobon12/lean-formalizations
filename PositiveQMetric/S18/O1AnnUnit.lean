import PositiveQMetric.S18.O1AnnCode
import PositiveQMetric.S18.T18ShellConn

/-!
# O1-Ann, part 4: the unit geometry of one annulus

The annulus `(0, 1)` (band `1 ≤ |·|_∞ ≤ 2`, working set `o1Work 0 1 = {1/2 < |·|_∞ < 3}`, middle sphere
`|·|_∞ = 3/2`). Its middle sphere is covered by the inner holes of the **site shells**: standard templates
`(q_k, m = 5)` at the points `q_k = k/32`, `k ∈ ℤ^d`, `47 ≤ |k|_∞ ≤ 49` (`o1annSites`):

* `o1ann_site_cover`: every point of the middle sphere lies in the open hole `dcube q_k 5 aI` of a site;
* `o1ann_site_far`: the two boundary levels `|·|_∞ ∈ {1, 2}` avoid every outer cube `dcube q_k 5 aO`;
* `o1ann_site_work`: every site working set `stdWork q_k 5` lies in `o1Work 0 1`;
* `o1ann_hub_far`, `o1ann_hub_work`, `o1ann_sitePt_work`: the hub `(3/4, …, 3/4)` avoids every outer cube;
  hub and site centres lie in `o1Work 0 1`;
* `o1ann_work_open`, `o1ann_work_connected`: `o1Work 0 1` is open and connected (`d ≥ 2`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces T12LS

variable {d : ℕ}

/-! ## §1. Coordinates -/

theorem o1ann_ratPt_apply (q : Fin d → ℚ) (i : Fin d) : HigherDimLFPP.ratPt q i = (q i : ℝ) := rfl

theorem o1ann_cr_lt {v : Space d} {r : ℝ} (hr : 0 < r) (h : ∀ i, |v i| < r) :
    cubicalRadius v < r := by
  unfold cubicalRadius
  exact (pi_norm_lt_iff hr).2 fun i => by simpa only [Real.norm_eq_abs] using h i

theorem o1ann_cr_le {v : Space d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) :
    cubicalRadius v ≤ r := by
  unfold cubicalRadius
  exact (pi_norm_le_iff_of_nonneg hr).2 fun i => by simpa only [Real.norm_eq_abs] using h i

/-! ## §2. Sites and hub -/

/-- The site indices: `k ∈ ℤ^d` with `|k|_∞ ≤ 49` and some `|k_i| ≥ 47`. -/
def o1annSites (d : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-49 : ℤ) 49).filter fun k => ∃ i, 47 ≤ |k i|

/-- The site centre `k/32` (rational coordinates). -/
def o1annSiteQ (k : Fin d → ℤ) : Fin d → ℚ := fun i => (k i : ℚ) / 32

/-- The hub `(3/4, …, 3/4)`. -/
def o1annHub (d : ℕ) : Space d := HigherDimLFPP.ratPt (fun _ : Fin d => (3 / 4 : ℚ))

theorem o1ann_mem_sites {k : Fin d → ℤ} :
    k ∈ o1annSites d ↔ (∀ i, -49 ≤ k i ∧ k i ≤ 49) ∧ ∃ i, 47 ≤ |k i| := by
  simp only [o1annSites, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

theorem o1ann_siteQ_apply (k : Fin d → ℤ) (i : Fin d) :
    HigherDimLFPP.ratPt (o1annSiteQ k) i = (k i : ℝ) / 32 := by
  rw [o1ann_ratPt_apply, o1annSiteQ]
  push_cast
  ring

theorem o1ann_hub_apply (i : Fin d) : o1annHub d i = 3 / 4 := by
  rw [o1annHub, o1ann_ratPt_apply]
  norm_num

theorem o1ann_mem_obox_site {k : Fin d → ℤ} {r : ℝ} {x : Space d} :
    x ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt (o1annSiteQ k)) r ↔
      ∀ i, |x i - (k i : ℝ) / 32| < r := by
  simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, o1ann_siteQ_apply]

/-- The two dyadic radii at level `5`. -/
theorem o1ann_aI_rad : ((aI.1 : ℚ) : ℝ) * (1 / 2 : ℝ) ^ 5 = 7 / 128 := by
  norm_num [aI]

theorem o1ann_aO_rad : ((aO.1 : ℚ) : ℝ) * (1 / 2 : ℝ) ^ 5 = 7 / 64 := by
  norm_num [aO]

/-- **The middle sphere is covered by the site holes.** -/
theorem o1ann_site_cover {x : Space d} (hx : cubicalRadius x = 3 / 2) :
    ∃ k ∈ o1annSites d, x ∈ (dcube (o1annSiteQ k) 5 aI).openSet := by
  set k : Fin d → ℤ := fun i => round (32 * x i) with hk
  have hr : ∀ i, |32 * x i - (k i : ℝ)| ≤ 1 / 2 := fun i => abs_sub_round (32 * x i)
  have hxi : ∀ i, |x i| ≤ 3 / 2 := fun i => hx ▸ abs_apply_le_cubicalRadius x i
  refine ⟨k, o1ann_mem_sites.2 ⟨fun i => ?_, ?_⟩, ?_⟩
  · have h1 := hr i
    have h2 := hxi i
    rw [abs_le] at h1 h2
    constructor
    · have : (-49 : ℝ) < k i := by linarith
      exact_mod_cast this.le
    · have : (k i : ℝ) < 49 := by linarith
      exact_mod_cast this.le
  · by_contra hno
    simp only [not_exists, not_le] at hno
    have hlt : cubicalRadius x < 3 / 2 := by
      refine o1ann_cr_lt (by norm_num) fun i => ?_
      have h1 := hr i
      have h2 : |k i| ≤ 46 := by have := hno i; omega
      have h3 : |(k i : ℝ)| ≤ 46 := by exact_mod_cast h2
      rw [abs_le] at h1 h3
      rw [abs_lt]
      constructor <;> linarith
    linarith
  · rw [dcube_openSet, o1ann_aI_rad, o1ann_mem_obox_site]
    intro i
    have h1 := hr i
    rw [abs_le] at h1
    rw [abs_lt]
    constructor <;> linarith

/-- A site's distinguished coordinate: `|k_{i₀}| ≥ 47`. -/
theorem o1ann_site_big {k : Fin d → ℤ} (hk : k ∈ o1annSites d) :
    ∃ i, (47 : ℝ) ≤ |(k i : ℝ)| := by
  obtain ⟨-, i, hi⟩ := o1ann_mem_sites.1 hk
  exact ⟨i, by exact_mod_cast hi⟩

theorem o1ann_site_small {k : Fin d → ℤ} (hk : k ∈ o1annSites d) (i : Fin d) :
    |(k i : ℝ)| ≤ 49 := by
  obtain ⟨h, -⟩ := o1ann_mem_sites.1 hk
  have := h i
  have h2 : |k i| ≤ 49 := abs_le.2 this
  exact_mod_cast h2

/-- **The boundary levels avoid every outer cube.** -/
theorem o1ann_site_far {k : Fin d → ℤ} (hk : k ∈ o1annSites d) {x : Space d}
    (hx : cubicalRadius x = 1 ∨ cubicalRadius x = 2) :
    x ∉ (dcube (o1annSiteQ k) 5 aO).openSet := by
  rw [dcube_openSet, o1ann_aO_rad, o1ann_mem_obox_site]
  intro hin
  obtain ⟨i₀, hi₀⟩ := o1ann_site_big hk
  have hbig : 1 < cubicalRadius x := by
    have h1 := hin i₀
    have h2 := abs_apply_le_cubicalRadius x i₀
    have h3 : |(k i₀ : ℝ) / 32| ≤ |x i₀| + |x i₀ - (k i₀ : ℝ) / 32| := by
      have := abs_sub_abs_le_abs_sub ((k i₀ : ℝ) / 32) (x i₀)
      rw [abs_sub_comm (x i₀)]
      linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h3
    linarith
  have hsmall : cubicalRadius x < 2 := by
    refine o1ann_cr_lt (by norm_num) fun i => ?_
    have h1 := hin i
    have h2 := o1ann_site_small hk i
    rw [abs_lt] at h1
    rw [abs_le] at h2
    rw [abs_lt]
    constructor <;> linarith
  rcases hx with hx | hx <;> linarith

/-- **Every site working set lies in `o1Work 0 1`.** -/
theorem o1ann_site_work {k : Fin d → ℤ} (hk : k ∈ o1annSites d) :
    stdWork (o1annSiteQ k) 5 ⊆ o1Work 0 1 := by
  rw [stdWork_eq]
  rintro v ⟨hv, -⟩
  have hv' : ∀ i, |v i - (k i : ℝ) / 32| ≤ 6 * (1 / 2) ^ 5 := fun i => by
    have := hv i
    rwa [o1ann_siteQ_apply] at this
  obtain ⟨i₀, hi₀⟩ := o1ann_site_big hk
  simp only [o1Work, mem_ofPred_eq, sub_zero]
  constructor
  · have h1 := hv' i₀
    have h2 := abs_apply_le_cubicalRadius v i₀
    have h3 : |(k i₀ : ℝ) / 32| ≤ |v i₀| + |v i₀ - (k i₀ : ℝ) / 32| := by
      have := abs_sub_abs_le_abs_sub ((k i₀ : ℝ) / 32) (v i₀)
      rw [abs_sub_comm (v i₀)]
      linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h3
    norm_num at h1
    linarith
  · refine o1ann_cr_lt (by norm_num) fun i => ?_
    have h1 := hv' i
    have h2 := o1ann_site_small hk i
    rw [abs_le] at h1 h2
    rw [abs_lt]
    norm_num at h1
    constructor <;> linarith

/-- **The hub avoids every outer cube.** -/
theorem o1ann_hub_far {k : Fin d → ℤ} (hk : k ∈ o1annSites d) :
    o1annHub d ∉ (dcube (o1annSiteQ k) 5 aO).openSet := by
  rw [dcube_openSet, o1ann_aO_rad, o1ann_mem_obox_site]
  intro hin
  obtain ⟨i₀, hi₀⟩ := o1ann_site_big hk
  have h1 := hin i₀
  rw [o1ann_hub_apply] at h1
  have h3 : |(k i₀ : ℝ) / 32| ≤ |(3 / 4 : ℝ)| + |3 / 4 - (k i₀ : ℝ) / 32| := by
    have := abs_sub_abs_le_abs_sub ((k i₀ : ℝ) / 32) (3 / 4)
    rw [abs_sub_comm (3 / 4 : ℝ)]
    linarith
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h3
  norm_num at h3
  linarith

theorem o1ann_hub_work (hd : 0 < d) : o1annHub d ∈ o1Work 0 1 := by
  simp only [o1Work, mem_ofPred_eq, sub_zero]
  constructor
  · have := abs_apply_le_cubicalRadius (o1annHub d) ⟨0, hd⟩
    rw [o1ann_hub_apply] at this
    norm_num at this ⊢
    linarith
  · refine o1ann_cr_lt (by norm_num) fun i => ?_
    rw [o1ann_hub_apply]
    norm_num

theorem o1ann_sitePt_work {k : Fin d → ℤ} (hk : k ∈ o1annSites d) :
    HigherDimLFPP.ratPt (o1annSiteQ k) ∈ o1Work 0 1 := by
  obtain ⟨i₀, hi₀⟩ := o1ann_site_big hk
  simp only [o1Work, mem_ofPred_eq, sub_zero]
  constructor
  · have := abs_apply_le_cubicalRadius (HigherDimLFPP.ratPt (o1annSiteQ k)) i₀
    rw [o1ann_siteQ_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at this
    linarith
  · refine o1ann_cr_lt (by norm_num) fun i => ?_
    rw [o1ann_siteQ_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    have := o1ann_site_small hk i
    linarith

theorem o1ann_sitePt_hole (k : Fin d → ℤ) :
    HigherDimLFPP.ratPt (o1annSiteQ k) ∈ (dcube (o1annSiteQ k) 5 aI).openSet := by
  rw [dcube_openSet, o1ann_aI_rad]
  intro i
  simp only [sub_self, abs_zero]
  norm_num

theorem o1ann_work_open : IsOpen (o1Work (0 : Space d) 1) := by
  have hc : Continuous fun v : Space d => cubicalRadius (v - 0) :=
    t18o3_continuous_cr (0 : Space d)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem o1ann_work_connected (hd : 2 ≤ d) : IsConnected (o1Work (0 : Space d) 1) := by
  have h := cubical_open_shell_isConnected hd (c := (0 : Space d)) (r₁ := 1 / 2) (r₂ := 3)
    (by norm_num) (by norm_num)
  have e : o1Work (0 : Space d) 1 =
      {x | 1 / 2 < cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) < 3} := by
    ext x
    simp only [o1Work, mem_ofPred_eq, mul_one]
  rw [e]
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_site_cover
#print axioms PositiveQMetric.o1ann_site_far
#print axioms PositiveQMetric.o1ann_site_work
#print axioms PositiveQMetric.o1ann_work_connected
