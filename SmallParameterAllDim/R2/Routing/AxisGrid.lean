import HigherDimLQGContinuity.Routing.Grid
import Mathlib.Analysis.Convex.Segment

/-!
# Axis-parallel segments with grid endpoints (packet RB-LEAD2, lemma (R1))

`planning/reports/RB-LEAD2.md` §2.6 (R1): in the plane, two **disjoint** axis-parallel segments whose endpoints lie on
the grid `o + νℤ²` are at distance `≥ ν`. Applied with the fine grid this turns the `sep` field of `IsLead` and the
cross-lead separation of `LeadsInput 2` (`gpC1 4 · ν³ ≤ ν`) into plain disjointness; applied with a coarse lattice
`o' + Hℤ²` it says that disjoint rook edges are `≥ H` apart (lemma (R2)), which is what makes thin tubes of rook paths
non-separating.

* `AxisSeg a b` — `a` and `b` differ in at most one coordinate;
* `mem_segment_of_coord_bounds` — an axis-parallel segment is its coordinate box;
* `le_dist_of_disjoint_axisSeg` — **(R1)**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid)

namespace SmallParameterAllDim.R2.Routing

/-- `a` and `b` differ in at most one coordinate. -/
def AxisSeg (a b : Rd 2) : Prop := a 0 = b 0 ∨ a 1 = b 1

lemma AxisSeg.symm {a b : Rd 2} (h : AxisSeg a b) : AxisSeg b a := h.imp Eq.symm Eq.symm

/-- Points of a segment lie in its coordinate box. -/
lemma coord_bounds_of_mem_segment {a b x : Rd 2} (hx : x ∈ segment ℝ a b) (k : Fin 2) :
    min (a k) (b k) ≤ x k ∧ x k ≤ max (a k) (b k) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · have h1 : s * min (a k) (b k) ≤ s * a k := mul_le_mul_of_nonneg_left (min_le_left _ _) hs
    have h2 : t * min (a k) (b k) ≤ t * b k := mul_le_mul_of_nonneg_left (min_le_right _ _) ht
    have e : s * min (a k) (b k) + t * min (a k) (b k) = min (a k) (b k) := by
      rw [← add_mul, hst, one_mul]
    linarith
  · have h1 : s * a k ≤ s * max (a k) (b k) := mul_le_mul_of_nonneg_left (le_max_left _ _) hs
    have h2 : t * b k ≤ t * max (a k) (b k) := mul_le_mul_of_nonneg_left (le_max_right _ _) ht
    have e : s * max (a k) (b k) + t * max (a k) (b k) = max (a k) (b k) := by
      rw [← add_mul, hst, one_mul]
    linarith

/-- One-coordinate version: if `a, b` agree in coordinate `k'` and `x` agrees with them there, and `x k` lies between
`a k` and `b k` (`k ≠ k'`), then `x ∈ [a, b]`. -/
lemma mem_segment_of_coord_bounds_aux {a b x : Rd 2} {k k' : Fin 2} (hkk' : k ≠ k')
    (hab : a k' = b k') (hx' : x k' = a k') (hx : min (a k) (b k) ≤ x k ∧ x k ≤ max (a k) (b k)) :
    x ∈ segment ℝ a b := by
  have hcoord : ∀ z : Rd 2, z = WithLp.toLp 2 (fun i => z i) := fun z => rfl
  have hk'k : ∀ i : Fin 2, i = k ∨ i = k' := by
    intro i
    fin_cases i <;> fin_cases k <;> fin_cases k' <;> simp_all
  rcases eq_or_ne (a k) (b k) with he | hne
  · -- degenerate segment: `x = a`
    have hxa : x = a := by
      ext i
      rcases hk'k i with rfl | rfl
      · have h1 := hx.1
        have h2 := hx.2
        rw [← he, min_self] at h1
        rw [← he, max_self] at h2
        linarith
      · exact hx'
    rw [hxa]
    exact left_mem_segment ℝ a b
  · set t := (x k - a k) / (b k - a k) with ht
    have hden : b k - a k ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have ht0 : 0 ≤ t := by
      rw [ht]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : a k ≤ x k := by rw [min_eq_left hlt.le] at hx; exact hx.1
        exact div_nonneg (by linarith) (by linarith)
      · have : x k ≤ a k := by rw [max_eq_left hlt.le] at hx; exact hx.2
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      rw [ht]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : x k ≤ b k := by rw [max_eq_right hlt.le] at hx; exact hx.2
        rw [div_le_one (by linarith)]
        linarith
      · have : b k ≤ x k := by rw [min_eq_right hlt.le] at hx; exact hx.1
        rw [div_le_one_of_neg (by linarith)]
        linarith
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hk'k i with rfl | rfl
    · rw [ht]
      field_simp
      ring
    · rw [hx', ← hab]
      ring

/-- An axis-parallel segment is its coordinate box. -/
lemma mem_segment_of_coord_bounds {a b x : Rd 2} (hab : AxisSeg a b)
    (hx : ∀ k, min (a k) (b k) ≤ x k ∧ x k ≤ max (a k) (b k)) : x ∈ segment ℝ a b := by
  rcases hab with h | h
  · have hx0 : x 0 = a 0 := by
      have := hx 0
      rw [← h, min_self, max_self] at this
      linarith [this.1, this.2]
    exact mem_segment_of_coord_bounds_aux (k := 1) (k' := 0) (by decide) h hx0 (hx 1)
  · have hx1 : x 1 = a 1 := by
      have := hx 1
      rw [← h, min_self, max_self] at this
      linarith [this.1, this.2]
    exact mem_segment_of_coord_bounds_aux (k := 0) (k' := 1) (by decide) h hx1 (hx 0)

/-- Grid values in one coordinate: if `u = c + ν p`, `v = c + ν q` (`p, q ∈ ℤ`) and `u < v`, then `u + ν ≤ v`. -/
lemma add_le_of_grid_lt {ν c u v : ℝ} (hν : 0 < ν) {p q : ℤ} (hu : u = c + ν * p)
    (hv : v = c + ν * q) (huv : u < v) : u + ν ≤ v := by
  have hpq : p < q := by
    have : ν * (p : ℝ) < ν * q := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left this hν.le
  have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  nlinarith

/-- The minimum and maximum of two grid values are grid values. -/
lemma grid_min_max {ν : ℝ} {o z w : Rd 2} (hz : OnGrid ν o z) (hw : OnGrid ν o w) (k : Fin 2) :
    (∃ p : ℤ, min (z k) (w k) = o k + ν * p) ∧ (∃ q : ℤ, max (z k) (w k) = o k + ν * q) := by
  obtain ⟨kz, hkz⟩ := hz
  obtain ⟨kw, hkw⟩ := hw
  rcases le_total (z k) (w k) with h | h
  · exact ⟨⟨kz k, by rw [min_eq_left h, hkz]⟩, ⟨kw k, by rw [max_eq_right h, hkw]⟩⟩
  · exact ⟨⟨kw k, by rw [min_eq_right h, hkw]⟩, ⟨kz k, by rw [max_eq_left h, hkz]⟩⟩

/-- **(R1) Grid separation.** Two disjoint axis-parallel segments with endpoints on `o + νℤ²` are at distance
`≥ ν`. -/
theorem le_dist_of_disjoint_axisSeg {ν : ℝ} (hν : 0 < ν) {o a b c e : Rd 2}
    (ha : OnGrid ν o a) (hb : OnGrid ν o b) (hc : OnGrid ν o c) (he : OnGrid ν o e)
    (hab : AxisSeg a b) (hce : AxisSeg c e) (hdisj : Disjoint (segment ℝ a b) (segment ℝ c e))
    {x x' : Rd 2} (hx : x ∈ segment ℝ a b) (hx' : x' ∈ segment ℝ c e) : ν ≤ dist x x' := by
  by_contra hlt
  push Not at hlt
  -- in every coordinate the two coordinate intervals meet
  have hmeet : ∀ k : Fin 2, ∃ z : ℝ, (min (a k) (b k) ≤ z ∧ z ≤ max (a k) (b k)) ∧
      (min (c k) (e k) ≤ z ∧ z ≤ max (c k) (e k)) := by
    intro k
    have hxk := coord_bounds_of_mem_segment hx k
    have hx'k := coord_bounds_of_mem_segment hx' k
    have hclose : |x k - x' k| < ν := by
      have := PiLp.norm_apply_le (x - x') k
      rw [Real.norm_eq_abs] at this
      have h2 : |x k - x' k| ≤ dist x x' := by
        rw [dist_eq_norm]
        simpa using this
      linarith
    obtain ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ := grid_min_max ha hb k
    obtain ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ := grid_min_max hc he k
    by_cases h1 : max (a k) (b k) < min (c k) (e k)
    · exfalso
      have := add_le_of_grid_lt hν hq₁ hp₂ h1
      have : ν ≤ x' k - x k := by linarith [hxk.2, hx'k.1]
      rw [abs_lt] at hclose
      linarith
    by_cases h2 : max (c k) (e k) < min (a k) (b k)
    · exfalso
      have := add_le_of_grid_lt hν hq₂ hp₁ h2
      have : ν ≤ x k - x' k := by linarith [hxk.1, hx'k.2]
      rw [abs_lt] at hclose
      linarith
    push Not at h1 h2
    refine ⟨max (min (a k) (b k)) (min (c k) (e k)), ⟨le_max_left _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩⟩
    · exact max_le min_le_max h1
    · exact max_le h2 min_le_max
  choose z hz using hmeet
  set w : Rd 2 := WithLp.toLp 2 z with hw
  have hw1 : w ∈ segment ℝ a b := mem_segment_of_coord_bounds hab fun k => (hz k).1
  have hw2 : w ∈ segment ℝ c e := mem_segment_of_coord_bounds hce fun k => (hz k).2
  exact Set.disjoint_left.1 hdisj hw1 hw2

end SmallParameterAllDim.R2.Routing
