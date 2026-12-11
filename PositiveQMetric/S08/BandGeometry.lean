import PositiveQMetric.S03.Tubes
import PositiveQMetric.S03.MeshSkeleton
import PositiveQMetric.S08.Cells
import Mathlib.Analysis.Convex.PathConnected
import HigherDimLFPP.Perc.Clusters

/-!
# Cubical annular bands for the common core

SV-08.1, SV-08.7 and SV-08.9 (fixed geometry), Proposition 8.2, paper text lines 1674–1690:
"Fix an annular band and a larger buffered annular region `V`."

* `s08Band α β = {‖x‖_∞ < β, ‖x‖_∞ > α}` (open cubical annulus centred at `0`) and the closed test band
  `s08TestBand r₀ r₁ = {r₀ ≤ ‖x‖_∞ ≤ r₁}`;
* the open band is path connected when `d ≥ 2` (held-coordinate segments, the continuum version of
  the lattice argument of SV-08.9);
* a cube of radius `r < η` around a test-band point lies in the band enlarged by `η`;
* closed cubes `cbox (s z) (R s)` around the cell corners have bounded multiplicity `(2R+3)^d`;
* the max-norm tube around a point is the closed cube of the same radius;
* `(1+ℓ)² 2^{-ℓ}` is nonincreasing for `ℓ ≥ 2`.
-/

noncomputable section
open Set HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The open cubical annulus `α < ‖x‖_∞ < β`. -/
def s08Band (α β : ℝ) : Set (Space d) := {x | (∀ i, |x i| < β) ∧ ∃ i, α < |x i|}

/-- The closed test band `r₀ ≤ ‖x‖_∞ ≤ r₁`. -/
def s08TestBand (r₀ r₁ : ℝ) : Set (Space d) := {x | (∀ i, |x i| ≤ r₁) ∧ ∃ i, r₀ ≤ |x i|}

theorem isOpen_s08Band (α β : ℝ) : IsOpen (s08Band (d := d) α β) := by
  have h1 : IsOpen {x : Space d | ∀ i, |x i| < β} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp (by fun_prop)) continuous_const
  have h2 : IsOpen {x : Space d | ∃ i, α < |x i|} := by
    rw [setOf_exists]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_abs.comp (by fun_prop))
  exact h1.inter h2

theorem s08Band_subset_cbox (α β : ℝ) : s08Band (d := d) α β ⊆ cbox 0 β := by
  intro x hx i
  simpa using (hx.1 i).le

/-- The open cubical annulus is path connected in dimension at least two. -/
theorem isPathConnected_s08Band (hd : 2 ≤ d) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    IsPathConnected (s08Band (d := d) α β) := by
  classical
  set κ : ℝ := (α + β) / 2 with hκ
  have hκα : α < κ := by rw [hκ]; linarith
  have hκβ : κ < β := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  let a : Space d := WithLp.toLp 2 (fun _ => κ)
  have ha : ∀ i, a i = κ := fun i => rfl
  let i₀ : Fin d := ⟨0, by omega⟩
  have haS : a ∈ s08Band α β := ⟨fun i => by rw [ha, abs_of_pos hκ0]; exact hκβ,
    ⟨i₀, by rw [ha, abs_of_pos hκ0]; exact hκα⟩⟩
  refine ⟨a, haS, fun {x} hx => ?_⟩
  obtain ⟨hxβ, i, hi⟩ := hx
  have : Nontrivial (Fin d) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨j, hji⟩ := exists_ne i
  -- the intermediate point: coordinate `j` set to `κ`
  let y : Space d := WithLp.toLp 2 (Function.update (fun k => x k) j κ)
  have hyj : y j = κ := by simp [y]
  have hyk : ∀ k, k ≠ j → y k = x k := fun k hk => by simp [y, Function.update_of_ne hk]
  -- a segment stays in the band if one fixed coordinate is large and all coordinates convex
  have hconv : ∀ (u v : Space d) (k : Fin d), u k = v k → α < |u k| → (∀ l, |u l| < β) →
      (∀ l, |v l| < β) → segment ℝ u v ⊆ s08Band α β := by
    intro u v k huvk hk hu hv z hz
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    have hcoord : ∀ l, (s • u + t • v) l = s * u l + t * v l := fun l => by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun l => ?_, k, ?_⟩
    · rw [hcoord]
      calc |s * u l + t * v l| ≤ s * |u l| + t * |v l| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ < s * β + t * β := by
            rcases (eq_or_lt_of_le hs) with hs0 | hs0
            · rw [← hs0] at hst ⊢
              have : t = 1 := by linarith
              rw [this]; simpa using hv l
            · have := mul_lt_mul_of_pos_left (hu l) hs0
              have := mul_le_mul_of_nonneg_left (hv l).le ht
              linarith
        _ = β := by rw [← add_mul, hst, one_mul]
    · rw [hcoord, huvk, ← add_mul, hst, one_mul]
      rw [← huvk]; exact hk
  have hyβ : ∀ l, |y l| < β := by
    intro l
    by_cases hl : l = j
    · rw [hl, hyj, abs_of_pos hκ0]; exact hκβ
    · rw [hyk l hl]; exact hxβ l
  have haβ : ∀ l, |a l| < β := fun l => by rw [ha, abs_of_pos hκ0]; exact hκβ
  have h1 : JoinedIn (s08Band α β) x y := JoinedIn.of_segment_subset
    (hconv x y i (hyk i hji.symm).symm hi hxβ hyβ)
  have h2 : JoinedIn (s08Band α β) y a := JoinedIn.of_segment_subset
    (hconv y a j (by rw [hyj, ha]) (by rw [hyj, abs_of_pos hκ0]; exact hκα) hyβ haβ)
  exact (h1.trans h2).symm

/-- A cube of radius `r < η` around a test-band point lies in the band enlarged by `η`. -/
theorem cbox_subset_s08Band {r₀ r₁ r η : ℝ} (hr : r < η) {x : Space d}
    (hx : x ∈ s08TestBand r₀ r₁) : cbox x r ⊆ s08Band (r₀ - η) (r₁ + η) := by
  obtain ⟨hx1, i, hi⟩ := hx
  intro y hy
  refine ⟨fun l => ?_, i, ?_⟩
  · have h1 := hy l
    have h2 := hx1 l
    have := abs_sub_abs_le_abs_sub (y l) (x l)
    linarith
  · have h1 := hy i
    have := abs_sub_abs_le_abs_sub (x i) (y i)
    rw [abs_sub_comm] at h1
    linarith

/-- Closed cubes of radius `R s` around the level cell corners have multiplicity at most
`(2R+3)^d`. -/
theorem cornerCube_mult_le (s : ℝ) (hs : 0 < s) (R : ℕ) (F : Finset (Zd d)) (y : Space d) :
    (∑ z ∈ F, (cbox (latPt s z) (R * s)).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤
      ((2 * R + 3) ^ d : ℕ) := by
  classical
  let c : Zd d := fun i => ⌊y i / s⌋
  have hsub : F.filter (fun z => y ∈ cbox (latPt s z) (R * s)) ⊆ boxF c (R + 1) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    apply mem_boxF.mpr
    intro i
    have h1 := hz' i
    rw [HigherDimLFPP.DGZ.latPt_apply, abs_le] at h1
    have hfl : ((⌊y i / s⌋ : ℤ) : ℝ) ≤ y i / s := Int.floor_le _
    have hfl2 : y i / s < ((⌊y i / s⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hy1 : (z i : ℝ) ≤ y i / s + R := by
      have : s * (z i : ℝ) ≤ s * (y i / s + R) := by
        rw [mul_add, mul_div_cancel₀ _ hs.ne']; nlinarith [h1.1]
      exact le_of_mul_le_mul_left this hs
    have hy2 : y i / s - R ≤ (z i : ℝ) := by
      have : s * (y i / s - R) ≤ s * (z i : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hs.ne']; nlinarith [h1.2]
      exact le_of_mul_le_mul_left this hs
    have hci : c i = ⌊y i / s⌋ := rfl
    rw [abs_le, hci]
    constructor
    · have : ((⌊y i / s⌋ : ℤ) : ℝ) - ((R : ℝ) + 1) ≤ (z i : ℝ) := by linarith
      have h' : (⌊y i / s⌋ : ℤ) - ((R : ℤ) + 1) ≤ z i := by exact_mod_cast this
      push_cast
      linarith
    · have : (z i : ℝ) < ((⌊y i / s⌋ : ℤ) : ℝ) + ((R : ℝ) + 1) := by linarith
      have h' : z i < (⌊y i / s⌋ : ℤ) + ((R : ℤ) + 1) := by exact_mod_cast this
      push_cast
      linarith
  calc (∑ z ∈ F, (cbox (latPt s z) (R * s)).indicator (fun _ => (1 : ℝ≥0∞)) y)
      = ((F.filter (fun z => y ∈ cbox (latPt s z) (R * s))).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : y ∈ cbox (latPt s z) (R * s) <;> simp [h]
    _ ≤ ((boxF c (R + 1)).card : ℝ≥0∞) := by exact_mod_cast Finset.card_le_card hsub
    _ = ((2 * R + 3) ^ d : ℕ) := by rw [card_boxF]; push_cast; ring_nf

/-- The max-norm tube around a single point is contained in the closed cube of the same radius. -/
theorem s08_tube_singleton_subset_cbox (A : ℝ) (m : ℕ) (x : Space d) :
    tube A m {x} ⊆ cbox x (A * (1 + m : ℝ) ^ 2 * rscale m) := by
  intro y hy
  obtain ⟨hA, hthick⟩ := hy
  rw [image_singleton, Metric.cthickening_singleton _ (by
    have := rscale_pos m; positivity)] at hthick
  rw [Metric.mem_closedBall] at hthick
  have h := (maxDistance_le_iff (by have := rscale_pos m; positivity)).mp hthick
  intro i
  exact h i

/-- `(1+ℓ)² 2^{-ℓ}` is nonincreasing from `ℓ = 2` on. -/
theorem poly_rscale_anti {m ℓ : ℕ} (hm : 2 ≤ m) (hmℓ : m ≤ ℓ) :
    (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ (1 + (m : ℝ)) ^ 2 * rscale m := by
  induction ℓ, hmℓ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (hm.trans hk)
    rw [show rscale k = 2 * rscale (k + 1) from rscale_double_succ k]
    have hr := rscale_pos (k + 1)
    push_cast
    have : (1 + ((k : ℝ) + 1)) ^ 2 ≤ 2 * (1 + (k : ℝ)) ^ 2 := by nlinarith
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.isPathConnected_s08Band
#print axioms PositiveQMetric.cornerCube_mult_le
