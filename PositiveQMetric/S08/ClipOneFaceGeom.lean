import PositiveQMetric.S08.ClipOneFaceCore
import PositiveQMetric.S08.ClipNearFaceReflex
import PositiveQMetric.S08.ClipT131MNoArm

/-!
# One near face: the geometry (P2a-OneFace, finishing plan, field 2)

A near-face clip `K_{z,R}` (`s08NearFaceClip`) has **exactly one near face** when one coordinate
`i` of `z` puts a face of the capped cube within the near window of the origin and every other
coordinate keeps its faces at least `11/4` away (the window of `s08NearFaceClip` itself):

* type (O), outer face: `4R − 11/4 < |z_i| ≤ 4R + 1` and `|z_k| ≤ 4R − 11/4` for `k ≠ i`;
* type (I), inner face: `R/4 − 1 ≤ |z_i| < R/4 + 11/4`, `247/4 < |z_i| + R/4` and
  `|z_k| ≤ R/4 − 11/4` for `k ≠ i`.

(`s08OneFaceClip`; `s08_oneFace_nearFace`: these are near-face clips.) Clips where a second face is
within `11/4` of the origin (rounded edges, reflex corners such as `s08_nearFace_reflex`) are not
covered here.

For such a clip and a buffer `δ ≤ 1/8` the centre `c` (`s08Centre`: coordinate `i` on the buffered
face, the others at `±23/8` pushed away from `z`) makes the translated working set
`{x | c + x ∈ K^δ}` agree, on the band `4 ≤ |x|_∞ ≤ 5`, with the half-space `{sg_i x_i ≥ 0}`:

* **`s08_oneFace_template`**: the four hypotheses of `s08_core_le_orth` for the template
  `s08BandK 4 5 (1/8) ∩ s08Orthant {i} (s08SgB b)`, the buffered working set, hole and outer set,
  all pulled back by `x ↦ c + x`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-! ### Definitions -/

/-- **Exactly one near face.** One coordinate `i` puts a face of the capped cube `K_{z,R}` in the near
window of the origin (outer face, type (O), or inner face, type (I)), and every other coordinate keeps
its faces at least `11/4` away. -/
def s08OneFaceClip (z : Space d) (R : ℝ) : Prop :=
  ∃ i : Fin d,
    (4 * R - 11 / 4 < |z i| ∧ |z i| ≤ 4 * R + 1 ∧ ∀ k, k ≠ i → |z k| ≤ 4 * R - 11 / 4) ∨
    (R / 4 - 1 ≤ |z i| ∧ |z i| < R / 4 + 11 / 4 ∧ 247 / 4 < |z i| + R / 4 ∧
      ∀ k, k ≠ i → |z k| ≤ R / 4 - 11 / 4)

/-- The push `±23/8`, with the sign of `t`. -/
def s08Push (t : ℝ) : ℝ := if 0 ≤ t then 23 / 8 else -(23 / 8)

/-- The centre: coordinate `i` is `a`, every other coordinate `k` is `±23/8` with the sign of `z_k`. -/
def s08Centre (z : Space d) (i : Fin d) (a : ℝ) : Space d :=
  WithLp.toLp 2 (fun k : Fin d => if k = i then a else s08Push (z k))

/-- The constant sign vector `±1`. -/
def s08SgB (b : Bool) : Fin d → ℤ := fun _ => if b then 1 else -1

theorem s08Centre_apply (z : Space d) (i : Fin d) (a : ℝ) (k : Fin d) :
    (s08Centre z i a) k = if k = i then a else s08Push (z k) := rfl

theorem abs_s08Push (t : ℝ) : |s08Push t| = 23 / 8 := by
  unfold s08Push; split_ifs <;> norm_num

theorem s08SgB_isSignVec (S : Finset (Fin d)) (b : Bool) : IsSignVec S (s08SgB b) := by
  intro i _
  unfold s08SgB
  cases b <;> simp

theorem s08Centre_abs_le (z : Space d) (i : Fin d) {a : ℝ} (ha : |a| ≤ 23 / 8) (k : Fin d) :
    |(s08Centre z i a) k| ≤ 23 / 8 := by
  rw [s08Centre_apply]
  split_ifs
  · exact ha
  · exact (abs_s08Push _).le

/-- Moving `±23/8` away from `t` changes the distance to `t` by at most the window. -/
theorem s08_push_abs_le (t u B : ℝ) (hu : |u| ≤ B) :
    |s08Push t + u - t| ≤ max (|t| + B - 23 / 8) (23 / 8 + B) := by
  unfold s08Push
  rw [abs_le] at hu ⊢
  split_ifs with h
  · rw [abs_of_nonneg h]
    have h1 := le_max_left (t + B - 23 / 8) (23 / 8 + B)
    have h2 := le_max_right (t + B - 23 / 8) (23 / 8 + B)
    constructor <;> linarith
  · rw [abs_of_neg (not_le.mp h)]
    have h1 := le_max_left (-t + B - 23 / 8) (23 / 8 + B)
    have h2 := le_max_right (-t + B - 23 / 8) (23 / 8 + B)
    constructor <;> linarith

theorem s08_push_add_abs_ge (t u : ℝ) : |u| - 23 / 8 ≤ |s08Push t + u| := by
  have h := abs_sub_abs_le_abs_sub u (-(s08Push t))
  rw [abs_neg, abs_s08Push, sub_neg_eq_add, add_comm] at h
  exact h

/-! ### Membership in the clipped unit annulus -/

theorem s08_mem_unitRegion_of {w z : Space d} {R : ℝ} (hR : 0 < R) (h64 : ∀ k, |w k| ≤ 64)
    (h1 : ∃ k, 1 ≤ |w k|) (hin : ∃ k, R / 4 ≤ |w k - z k|) (hout : ∀ k, |w k - z k| ≤ 4 * R) :
    w ∈ t21r4UnitRegion z R := by
  refine ⟨⟨fun k => ?_, fun h => ?_⟩, ?_, ?_⟩
  · simp only [PiLp.zero_apply, sub_zero]
    exact h64 k
  · obtain ⟨k, hk⟩ := h1
    have := h k
    simp only [PiLp.zero_apply, sub_zero] at this
    linarith
  · obtain ⟨k, hk⟩ := hin
    have := s08_abs_le_cubicalRadius (w - z) k
    simp only [PiLp.sub_apply] at this
    linarith
  · refine s08_cubicalRadius_le_of (by linarith) fun k => ?_
    simp only [PiLp.sub_apply]
    exact hout k

theorem s08_of_mem_unitRegion {w z : Space d} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ t21r4UnitRegion z R) :
    (∀ k, |w k - z k| ≤ 4 * R) ∧ ∃ k, R / 4 ≤ |w k - z k| := by
  obtain ⟨_, hlo, hhi⟩ := hw
  refine ⟨fun k => ?_, ?_⟩
  · have := s08_abs_le_cubicalRadius (w - z) k
    simp only [PiLp.sub_apply] at this
    linarith
  · by_contra hne
    push Not at hne
    have := s08_cubicalRadius_lt_of (x := w - z) (M := R / 4) (by positivity) fun k => by
      simp only [PiLp.sub_apply]; exact hne k
    linarith

/-! ### Hole and outer set (any centre with `|c|_∞ ≤ 23/8`) -/

theorem s08_oneFace_hole {c : Space d} (hc : ∀ k, |c k| ≤ 23 / 8) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) {x : Space d} (hx : c + x ∈ cthickening δ (cbox (0 : Space d) 1)) :
    x ∈ cbox (0 : Space d) 4 := by
  intro k
  have h := cthickening_cbox_subset hδ0 hx k
  have hck := hc k
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply] at h ⊢
  rw [abs_le] at h hck ⊢
  constructor <;> linarith

theorem s08_oneFace_outer {c : Space d} (hc : ∀ k, |c k| ≤ 23 / 8) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) {x : Space d}
    (hx : c + x ∉ (cthickening δ (obox (0 : Space d) 64)ᶜ)ᶜ) : x ∉ obox (0 : Space d) 5 := by
  intro hx5
  apply hx
  refine obox_subset_compl_cthickening (r₁ := 63 / 8) hδ0 (by linarith) fun k => ?_
  have h5 := hx5 k
  have hck := hc k
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply] at h5 ⊢
  calc |c k + x k| ≤ |c k| + |x k| := abs_add_le _ _
    _ < 63 / 8 := by linarith

/-! ### The band and orthant conditions -/

private theorem s08_band_facts {y : Space d} (hy : y ∈ s08BandK (4 : ℝ) 5 (1 / 8)) :
    (∀ k, |y k| ≤ 41 / 8) ∧ ∃ k, 31 / 8 ≤ |y k| := by
  obtain ⟨hyc, hyo⟩ := hy
  refine ⟨fun k => ?_, ?_⟩
  · have := hyc k
    simp only [PiLp.zero_apply, sub_zero] at this
    linarith
  · by_contra h
    push Not at h
    exact hyo fun k => by
      simp only [PiLp.zero_apply, sub_zero]
      linarith [h k]

private theorem s08_orthant_iff {x : Space d} {i : Fin d} {sg : Fin d → ℤ} :
    x ∈ s08Orthant {i} sg ↔ 0 ≤ (sg i : ℝ) * x i := by
  constructor
  · intro h
    exact h i (Finset.mem_singleton_self i)
  · intro h j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    exact h

/-- **Type (O): the template conditions.** -/
theorem s08_oneFaceO_geom {z : Space d} {R δ σ : ℝ} {i : Fin d} {sg : Fin d → ℤ}
    (hR : 63 ≤ 8 * R) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hσ : σ = 1 ∨ σ = -1)
    (hσz : |z i| = σ * z i) (hsg : ∀ k, (sg k : ℝ) = σ)
    (h1 : 4 * R - 11 / 4 < |z i|) (h2 : |z i| ≤ 4 * R + 1)
    (hk : ∀ k, k ≠ i → |z k| ≤ 4 * R - 11 / 4) :
    (s08BandK (4 : ℝ) 5 (1 / 8) ∩ s08Orthant {i} sg ⊆
      (Homeomorph.addLeft (s08Centre z i (σ * (|z i| - 4 * R - δ)))) ⁻¹'
        cthickening δ (t21r4UnitRegion z R)) ∧
    (∀ x ∈ (Homeomorph.addLeft (s08Centre z i (σ * (|z i| - 4 * R - δ)))) ⁻¹'
        cthickening δ (t21r4UnitRegion z R), x ∈ s08TestBand (4 : ℝ) 5 →
          x ∈ s08Orthant {i} sg) := by
  set c := s08Centre z i (σ * (|z i| - 4 * R - δ)) with hcdef
  have hRpos : 0 < R := by linarith
  have hci : c i = σ * (|z i| - 4 * R - δ) := by rw [hcdef, s08Centre_apply, if_pos rfl]
  have hck : ∀ k, k ≠ i → c k = s08Push (z k) := fun k hki => by
    rw [hcdef, s08Centre_apply, if_neg hki]
  refine ⟨fun y hy => ?_, fun x hx _ => ?_⟩
  · obtain ⟨hyB, hyO⟩ := hy
    obtain ⟨hyb, hyl⟩ := s08_band_facts hyB
    have hyi : 0 ≤ σ * y i := by rw [s08_orthant_iff, hsg] at hyO; exact hyO
    show c + y ∈ cthickening δ (t21r4UnitRegion z R)
    set w := c + y + PiLp.single 2 i (σ * δ) with hwdef
    have hwi : w i = σ * (|z i| - 4 * R) + y i := by
      rw [hwdef, PiLp.add_apply, PiLp.add_apply, hci, PiLp.single_apply, if_pos rfl]; ring
    have hwk : ∀ k, k ≠ i → w k = s08Push (z k) + y k := fun k hki => by
      rw [hwdef, PiLp.add_apply, PiLp.add_apply, hck k hki, PiLp.single_apply, if_neg hki,
        add_zero]
    refine mem_cthickening_of_dist_le _ w δ _ ?_ ?_
    · refine s08_mem_unitRegion_of hRpos (fun k => ?_) ?_ ⟨i, ?_⟩ (fun k => ?_)
      · by_cases hki : k = i
        · subst hki
          rw [hwi]
          have := hyb k
          rw [abs_le] at this ⊢
          rcases hσ with rfl | rfl <;> constructor <;> linarith
        · rw [hwk k hki]
          linarith [abs_add_le (s08Push (z k)) (y k), abs_s08Push (z k), hyb k]
      · obtain ⟨k, hkl⟩ := hyl
        by_cases hki : k = i
        · subst hki
          refine ⟨k, ?_⟩
          rw [hwi, le_abs]
          rcases hσ with rfl | rfl
          · rw [abs_of_nonneg (by linarith)] at hkl
            left; linarith
          · rw [abs_of_nonpos (by linarith)] at hkl
            right; linarith
        · refine ⟨k, ?_⟩
          rw [hwk k hki]
          linarith [s08_push_add_abs_ge (z k) (y k)]
      · rw [hwi, le_abs]
        have := hyb i
        rw [abs_le] at this
        rcases hσ with rfl | rfl
        · right; linarith
        · left; linarith
      · by_cases hki : k = i
        · subst hki
          rw [hwi, abs_le]
          have := hyb k
          rw [abs_le] at this
          rcases hσ with rfl | rfl <;> constructor <;> linarith
        · rw [hwk k hki]
          refine (s08_push_abs_le (z k) (y k) (41 / 8) (hyb k)).trans (max_le ?_ ?_)
          · linarith [hk k hki]
          · linarith
    · rw [hwdef, dist_self_add_right, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
        abs_of_pos hδ0]
      rcases hσ with rfl | rfl <;> norm_num
  · rw [s08_orthant_iff, hsg]
    have hx' : c + x ∈ cthickening δ (t21r4UnitRegion z R) := hx
    by_contra hneg
    push Not at hneg
    obtain ⟨k', hk'K, hdist⟩ :=
      s08_exists_near_of_mem_cthickening hδ0.le (neg_pos.mpr hneg) hx'
    have hzk' := (s08_of_mem_unitRegion hRpos hk'K).1 i
    have hdi := (s08_abs_sub_le_dist (c + x) k' i).trans_lt hdist
    rw [PiLp.add_apply, hci] at hdi
    rw [abs_le] at hzk'
    rw [abs_lt] at hdi
    obtain ⟨hz1, hz2⟩ := hzk'
    obtain ⟨hd1, hd2⟩ := hdi
    rcases hσ with rfl | rfl <;> linarith

/-- **Type (I): the template conditions.** -/
theorem s08_oneFaceI_geom {z : Space d} {R δ σ : ℝ} {i : Fin d} {sg : Fin d → ℤ}
    (hR : 63 ≤ 8 * R) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hσ : σ = 1 ∨ σ = -1)
    (hσz : |z i| = σ * z i) (hsg : ∀ k, (sg k : ℝ) = -σ)
    (h1 : R / 4 - 1 ≤ |z i|) (h2 : |z i| < R / 4 + 11 / 4) (h3 : 247 / 4 < |z i| + R / 4)
    (hk : ∀ k, k ≠ i → |z k| ≤ R / 4 - 11 / 4) :
    (s08BandK (4 : ℝ) 5 (1 / 8) ∩ s08Orthant {i} sg ⊆
      (Homeomorph.addLeft (s08Centre z i (σ * (|z i| - R / 4 + δ)))) ⁻¹'
        cthickening δ (t21r4UnitRegion z R)) ∧
    (∀ x ∈ (Homeomorph.addLeft (s08Centre z i (σ * (|z i| - R / 4 + δ)))) ⁻¹'
        cthickening δ (t21r4UnitRegion z R), x ∈ s08TestBand (4 : ℝ) 5 →
          x ∈ s08Orthant {i} sg) := by
  set c := s08Centre z i (σ * (|z i| - R / 4 + δ)) with hcdef
  have hRpos : 0 < R := by linarith
  have hRbig : 118 < R := by linarith
  have hci : c i = σ * (|z i| - R / 4 + δ) := by rw [hcdef, s08Centre_apply, if_pos rfl]
  have hck : ∀ k, k ≠ i → c k = s08Push (z k) := fun k hki => by
    rw [hcdef, s08Centre_apply, if_neg hki]
  refine ⟨fun y hy => ?_, fun x hx hxB => ?_⟩
  · obtain ⟨hyB, hyO⟩ := hy
    obtain ⟨hyb, hyl⟩ := s08_band_facts hyB
    have hyi : 0 ≤ -σ * y i := by rw [s08_orthant_iff, hsg] at hyO; exact hyO
    show c + y ∈ cthickening δ (t21r4UnitRegion z R)
    set w := c + y + PiLp.single 2 i (-σ * δ) with hwdef
    have hwi : w i = σ * (|z i| - R / 4) + y i := by
      rw [hwdef, PiLp.add_apply, PiLp.add_apply, hci, PiLp.single_apply, if_pos rfl]; ring
    have hwk : ∀ k, k ≠ i → w k = s08Push (z k) + y k := fun k hki => by
      rw [hwdef, PiLp.add_apply, PiLp.add_apply, hck k hki, PiLp.single_apply, if_neg hki,
        add_zero]
    refine mem_cthickening_of_dist_le _ w δ _ ?_ ?_
    · refine s08_mem_unitRegion_of hRpos (fun k => ?_) ?_ ⟨i, ?_⟩ (fun k => ?_)
      · by_cases hki : k = i
        · subst hki
          rw [hwi]
          have := hyb k
          rw [abs_le] at this ⊢
          rcases hσ with rfl | rfl <;> constructor <;> linarith
        · rw [hwk k hki]
          linarith [abs_add_le (s08Push (z k)) (y k), abs_s08Push (z k), hyb k]
      · obtain ⟨k, hkl⟩ := hyl
        by_cases hki : k = i
        · subst hki
          refine ⟨k, ?_⟩
          rw [hwi, le_abs]
          rcases hσ with rfl | rfl
          · rw [abs_of_nonpos (by linarith)] at hkl
            right; linarith
          · rw [abs_of_nonneg (by linarith)] at hkl
            left; linarith
        · refine ⟨k, ?_⟩
          rw [hwk k hki]
          linarith [s08_push_add_abs_ge (z k) (y k)]
      · rw [hwi, le_abs]
        rcases hσ with rfl | rfl
        · right; linarith
        · left; linarith
      · by_cases hki : k = i
        · subst hki
          rw [hwi, abs_le]
          have := hyb k
          rw [abs_le] at this
          rcases hσ with rfl | rfl <;> constructor <;> linarith
        · rw [hwk k hki]
          refine (s08_push_abs_le (z k) (y k) (41 / 8) (hyb k)).trans (max_le ?_ ?_)
          · linarith [hk k hki]
          · linarith
    · rw [hwdef, dist_self_add_right, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
        abs_of_pos hδ0]
      rcases hσ with rfl | rfl <;> norm_num
  · rw [s08_orthant_iff, hsg]
    have hx' : c + x ∈ cthickening δ (t21r4UnitRegion z R) := hx
    have hxb : ∀ k, |x k| ≤ 5 := hxB.1
    by_contra hneg
    push Not at hneg
    set e := min (σ * x i) (1 / 8) with hedef
    have he1 : e ≤ σ * x i := min_le_left _ _
    have he2 : e ≤ 1 / 8 := min_le_right _ _
    have he : 0 < e := lt_min (by linarith) (by norm_num)
    obtain ⟨k', hk'K, hdist⟩ := s08_exists_near_of_mem_cthickening hδ0.le he hx'
    obtain ⟨-, m, hm⟩ := s08_of_mem_unitRegion hRpos hk'K
    have hdm := (s08_abs_sub_le_dist (c + x) k' m).trans_lt hdist
    rw [PiLp.add_apply] at hdm
    by_cases hmi : m = i
    · subst hmi
      rw [hci] at hdm
      rw [abs_lt] at hdm
      obtain ⟨hd1, hd2⟩ := hdm
      have hxm := hxb m
      rw [abs_le] at hxm
      rw [le_abs] at hm
      rcases hσ with rfl | rfl
      · rcases hm with hm | hm <;> linarith
      · rcases hm with hm | hm <;> linarith
    · rw [hck m hmi] at hdm
      have hu : |k' m - s08Push (z m)| ≤ 21 / 4 := by
        have hxm := hxb m
        rw [abs_lt] at hdm
        rw [abs_le] at hxm ⊢
        constructor <;> linarith
      have hb := s08_push_abs_le (z m) (k' m - s08Push (z m)) (21 / 4) hu
      rw [show s08Push (z m) + (k' m - s08Push (z m)) - z m = k' m - z m by ring] at hb
      have hlt : max (|z m| + 21 / 4 - 23 / 8) (23 / 8 + 21 / 4) < R / 4 :=
        max_lt (by linarith [hk m hmi]) (by linarith)
      linarith

/-! ### The combined statement -/

/-- One-face clips are near-face clips. -/
theorem s08_oneFace_nearFace {z : Space d} {R : ℝ} (h : s08OneFaceClip z R) :
    s08NearFaceClip z R := by
  obtain ⟨i, hO | hI⟩ := h
  · obtain ⟨h1, h2, hk⟩ := hO
    have hr : cubicalRadius z = |z i| := by
      refine le_antisymm (s08_cubicalRadius_le_of (abs_nonneg _) fun k => ?_)
        (s08_abs_le_cubicalRadius z i)
      by_cases hki : k = i
      · rw [hki]
      · linarith [hk k hki]
    left
    rw [hr]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, h3, hk⟩ := hI
    have hr : cubicalRadius z = |z i| := by
      refine le_antisymm (s08_cubicalRadius_le_of (abs_nonneg _) fun k => ?_)
        (s08_abs_le_cubicalRadius z i)
      by_cases hki : k = i
      · rw [hki]
      · linarith [hk k hki]
    right
    rw [hr]
    exact ⟨h1, h2, h3⟩

/-- **One near face: the template.** For a one-face clip with `8R ≥ 63` and a buffer `0 < δ ≤ 1/8`
there are a centre `c` with `|c|_∞ ≤ 23/8`, a coordinate `i` and a sign `b` such that, pulled back by
`x ↦ c + x`, the buffered working set, hole and outer set of the clip satisfy the four hypotheses of
`s08_core_le_orth` for the template `s08BandK 4 5 (1/8) ∩ s08Orthant {i} (s08SgB b)`. -/
theorem s08_oneFace_template {z : Space d} {R δ : ℝ} (hR : 63 ≤ 8 * R)
    (h : s08OneFaceClip z R) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    ∃ (c : Space d) (i : Fin d) (b : Bool),
      (s08BandK (4 : ℝ) 5 (1 / 8) ∩ s08Orthant {i} (s08SgB b) ⊆
        (Homeomorph.addLeft c) ⁻¹' cthickening δ (t21r4UnitRegion z R)) ∧
      (∀ x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (t21r4UnitRegion z R),
        x ∈ s08TestBand (4 : ℝ) 5 → x ∈ s08Orthant {i} (s08SgB b)) ∧
      (∀ x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (t21r4UnitRegion z R),
        x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (cbox (0 : Space d) 1) →
          x ∈ cbox (0 : Space d) 4) ∧
      (∀ x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (t21r4UnitRegion z R),
        x ∉ (Homeomorph.addLeft c) ⁻¹' (cthickening δ (obox (0 : Space d) 64)ᶜ)ᶜ →
          x ∉ obox (0 : Space d) 5) := by
  obtain ⟨i, hc⟩ := h
  set σ : ℝ := if 0 ≤ z i then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσdef]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσz : |z i| = σ * z i := by
    rw [hσdef]; split_ifs with hz
    · rw [abs_of_nonneg hz, one_mul]
    · rw [abs_of_neg (not_le.mp hz)]; ring
  have habs : ∀ t : ℝ, |σ * t| = |t| := fun t => by
    rw [abs_mul]; rcases hσ with h | h <;> rw [h] <;> norm_num
  have hhole : ∀ {c : Space d}, (∀ k, |c k| ≤ 23 / 8) →
      ∀ x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (t21r4UnitRegion z R),
        x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (cbox (0 : Space d) 1) →
          x ∈ cbox (0 : Space d) 4 :=
    fun hc' x _ hx => s08_oneFace_hole hc' hδ0.le hδ hx
  have houter : ∀ {c : Space d}, (∀ k, |c k| ≤ 23 / 8) →
      ∀ x ∈ (Homeomorph.addLeft c) ⁻¹' cthickening δ (t21r4UnitRegion z R),
        x ∉ (Homeomorph.addLeft c) ⁻¹' (cthickening δ (obox (0 : Space d) 64)ᶜ)ᶜ →
          x ∉ obox (0 : Space d) 5 :=
    fun hc' x _ hx => s08_oneFace_outer hc' hδ0.le hδ hx
  rcases hc with ⟨h1, h2, hk⟩ | ⟨h1, h2, h3, hk⟩
  · have hsg : ∀ k : Fin d, ((s08SgB (d := d) (decide (0 ≤ z i)) k : ℤ) : ℝ) = σ := fun k => by
      unfold s08SgB
      rw [hσdef]
      by_cases hz : 0 ≤ z i <;> simp [hz]
    have hcen : ∀ k, |(s08Centre z i (σ * (|z i| - 4 * R - δ))) k| ≤ 23 / 8 :=
      s08Centre_abs_le z i (by rw [habs, abs_le]; constructor <;> linarith)
    obtain ⟨hT, hB⟩ := s08_oneFaceO_geom hR hδ0 hδ hσ hσz hsg h1 h2 hk
    exact ⟨_, i, _, hT, hB, hhole hcen, houter hcen⟩
  · have hsg : ∀ k : Fin d, ((s08SgB (d := d) (!decide (0 ≤ z i)) k : ℤ) : ℝ) = -σ := fun k => by
      unfold s08SgB
      rw [hσdef]
      by_cases hz : 0 ≤ z i <;> simp [hz]
    have hcen : ∀ k, |(s08Centre z i (σ * (|z i| - R / 4 + δ))) k| ≤ 23 / 8 :=
      s08Centre_abs_le z i (by rw [habs, abs_le]; constructor <;> linarith)
    obtain ⟨hT, hB⟩ := s08_oneFaceI_geom hR hδ0 hδ hσ hσz hsg h1 h2 h3 hk
    exact ⟨_, i, _, hT, hB, hhole hcen, houter hcen⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08_oneFaceO_geom
#print axioms PositiveQMetric.s08_oneFaceI_geom
#print axioms PositiveQMetric.s08_oneFace_nearFace
#print axioms PositiveQMetric.s08_oneFace_template
