import PositiveQMetric.S08.ClipT131MAllClips

/-!
# A reflex near-face clip (P2-NearFace, finishing plan; evidence, no new input)

The near-face family `s08NearFaceClip` of S08/ClipT131MAllClips contains clips of type (I) — the inner
cube `obox z (R/4)` of the capped constraint `K_{z,R}` nearly touches the hole — whose working set is
**not convex near a point of the annulus**: two faces of the inner cube pass near the origin, and the
clipped annulus there is the exterior of a cube near an edge (a reflex region).

Every landed form of Proposition 8.2 has a template `s08BandK r₀ r₁ η ∩ s08Orthant S sg` (band, or band
∩ closed orthant with apex at the band's centre); near any point interior to the band such a template is
a closed orthant intersected with a small box, hence convex. A template that transfers a core bound to
a working set must contain the set's crossing arms and lie inside the set, i.e. coincide with it on the
crossing zone (`s08_regionCoreExcess_actual`, `s08_orthCoreExcess_actual`). So no landed template
(and no translate of one) applies to this clip:

* **`s08_nearFace_reflex`**: for `d ≥ 3`, the clip `z = (81/2, 81/2, 0, …)`, `R = 160` (so `8R ≥ 63`)
  is a near-face clip, and at the point `e = (1/2, 1/2, 3, 0, …)` (cubical radius `3`, inside the
  annulus `1 < |e|_∞ < 64`) the working set `t21r4UnitRegion z R` meets every box `cbox e (2s)`,
  `0 < s < 1`, in a NON-convex set.

The paper asserts (13.1) "in the closed exterior of a cube … uniform near faces and corners" (text
2768–2770); its Proposition 8.2 treats only orthant clippings (folding, text 1736–1752).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- The point with first three coordinates `a, b, c` and all others `0`. -/
def s08v3 (a b c : ℝ) : Space d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else if (i : ℕ) = 2 then c else 0)

theorem s08v3_apply (a b c : ℝ) (i : Fin d) :
    (s08v3 a b c : Space d) i =
      if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else if (i : ℕ) = 2 then c else 0 := rfl

theorem s08_cubicalRadius_le_of {x : Space d} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |x i| ≤ M) :
    cubicalRadius x ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).mpr fun i => by rw [Real.norm_eq_abs]; exact h i

theorem s08_cubicalRadius_lt_of {x : Space d} {M : ℝ} (hM : 0 < M) (h : ∀ i, |x i| < M) :
    cubicalRadius x < M :=
  (pi_norm_lt_iff hM).mpr fun i => by rw [Real.norm_eq_abs]; exact h i

/-- Membership of `s08v3 a b c` in the clipped unit annulus of the clip `z = (81/2, 81/2, 0, …)`,
`R = 160`, from coordinate conditions. -/
theorem s08v3_mem_region {a b c : ℝ} (ha : |a| ≤ 64) (hb : |b| ≤ 64) (hc : |c| ≤ 64)
    (hc1 : 1 ≤ |c|) (hfar : 40 ≤ |b - 81 / 2|) (ha' : |a - 81 / 2| ≤ 640) (hb' : |b - 81 / 2| ≤ 640)
    (hd : 3 ≤ d) :
    (s08v3 a b c : Space d) ∈ t21r4UnitRegion (s08v3 (81 / 2) (81 / 2) 0) 160 := by
  refine ⟨⟨fun i => ?_, fun h => ?_⟩, ?_, ?_⟩
  · simp only [PiLp.zero_apply, sub_zero, s08v3_apply]
    split_ifs <;> simp_all
  · have h2 := h ⟨2, by omega⟩
    simp only [PiLp.zero_apply, sub_zero, s08v3_apply] at h2
    norm_num at h2
    linarith
  · have h1 := s08_abs_le_cubicalRadius
      ((s08v3 a b c : Space d) - s08v3 (81 / 2) (81 / 2) 0) ⟨1, by omega⟩
    simp only [PiLp.sub_apply, s08v3_apply] at h1
    norm_num at h1
    linarith
  · refine s08_cubicalRadius_le_of (by norm_num) fun i => ?_
    simp only [PiLp.sub_apply, s08v3_apply]
    split_ifs <;> norm_num <;> first | assumption | linarith [abs_nonneg c]

/-- **A reflex near-face clip.** For `d ≥ 3` there is a near-face clip with `8R ≥ 63` and a point `e`
of the open annulus `1 < |e|_∞ < 64` such that the clipped unit annulus meets every box `cbox e (2s)`,
`0 < s < 1`, in a non-convex set. -/
theorem s08_nearFace_reflex (hd : 3 ≤ d) :
    ∃ (z : Space d) (R : ℝ), 63 ≤ 8 * R ∧ s08NearFaceClip z R ∧
      ∃ e : Space d, 1 < cubicalRadius e ∧ cubicalRadius e < 64 ∧
        ∀ s : ℝ, 0 < s → s < 1 → ¬ Convex ℝ (t21r4UnitRegion z R ∩ cbox e (2 * s)) := by
  refine ⟨s08v3 (81 / 2) (81 / 2) 0, 160, by norm_num, ?_, s08v3 (1 / 2) (1 / 2) 3, ?_, ?_, ?_⟩
  · -- type (I): `R/4 - 1 ≤ |z|_∞ < R/4 + 11/4` and `|z|_∞ + R/4 > 247/4`
    have hlo := s08_abs_le_cubicalRadius (s08v3 (81 / 2) (81 / 2) 0 : Space d) ⟨0, by omega⟩
    simp only [s08v3_apply] at hlo
    norm_num at hlo
    have hhi : cubicalRadius (s08v3 (81 / 2) (81 / 2) 0 : Space d) < 160 / 4 + 11 / 4 :=
      s08_cubicalRadius_lt_of (by norm_num) fun i => by
        simp only [s08v3_apply]; split_ifs <;> norm_num
    right
    refine ⟨by linarith, hhi, by linarith⟩
  · have h2 := s08_abs_le_cubicalRadius (s08v3 (1 / 2) (1 / 2) 3 : Space d) ⟨2, by omega⟩
    simp only [s08v3_apply] at h2
    norm_num at h2
    linarith
  · exact s08_cubicalRadius_lt_of (by norm_num) fun i => by
      simp only [s08v3_apply]; split_ifs <;> norm_num
  · intro s hs hs1 hconv
    have hmemA : (s08v3 (1 / 2 + 2 * s) (1 / 2 - s) 3 : Space d) ∈
        t21r4UnitRegion (s08v3 (81 / 2) (81 / 2) 0) 160 ∩ cbox (s08v3 (1 / 2) (1 / 2) 3) (2 * s) := by
      refine ⟨s08v3_mem_region ?_ ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ hd, fun i => ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [show (1 / 2 - s - 81 / 2 : ℝ) = -(40 + s) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · simp only [s08v3_apply]
        split_ifs
        · rw [show (1 / 2 + 2 * s - 1 / 2 : ℝ) = 2 * s by ring, abs_of_pos (by linarith)]
        · rw [show (1 / 2 - s - 1 / 2 : ℝ) = -s by ring, abs_neg, abs_of_pos hs]; linarith
        · norm_num; linarith
        · norm_num; linarith
    have hmemB : (s08v3 (1 / 2 - s) (1 / 2 + 2 * s) 3 : Space d) ∈
        t21r4UnitRegion (s08v3 (81 / 2) (81 / 2) 0) 160 ∩ cbox (s08v3 (1 / 2) (1 / 2) 3) (2 * s) := by
      -- the same point with the first two coordinates exchanged: use the first coordinate's face
      refine ⟨⟨⟨fun i => ?_, fun h => ?_⟩, ?_, ?_⟩, fun i => ?_⟩
      · simp only [PiLp.zero_apply, sub_zero, s08v3_apply]
        split_ifs
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · norm_num
        · norm_num
      · have h2 := h ⟨2, by omega⟩
        simp only [PiLp.zero_apply, sub_zero, s08v3_apply] at h2
        norm_num at h2
      · have h0 := s08_abs_le_cubicalRadius
          ((s08v3 (1 / 2 - s) (1 / 2 + 2 * s) 3 : Space d) - s08v3 (81 / 2) (81 / 2) 0) ⟨0, by omega⟩
        simp only [PiLp.sub_apply, s08v3_apply] at h0
        norm_num at h0
        rw [show (1 / 2 - s - 81 / 2 : ℝ) = -(40 + s) by ring, abs_neg,
          abs_of_pos (by linarith)] at h0
        linarith
      · refine s08_cubicalRadius_le_of (by norm_num) fun i => ?_
        simp only [PiLp.sub_apply, s08v3_apply]
        split_ifs
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · norm_num
        · norm_num
      · simp only [s08v3_apply]
        split_ifs
        · rw [show (1 / 2 - s - 1 / 2 : ℝ) = -s by ring, abs_neg, abs_of_pos hs]; linarith
        · rw [show (1 / 2 + 2 * s - 1 / 2 : ℝ) = 2 * s by ring, abs_of_pos (by linarith)]
        · norm_num; linarith
        · norm_num; linarith
    have hmid := hconv hmemA hmemB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    obtain ⟨⟨-, hcap, -⟩, -⟩ := hmid
    -- the midpoint `(1/2 + s/2, 1/2 + s/2, 3, 0, …)` lies in the open inner cube
    have hlt : cubicalRadius (((1 / 2 : ℝ) • (s08v3 (1 / 2 + 2 * s) (1 / 2 - s) 3 : Space d) +
        (1 / 2 : ℝ) • s08v3 (1 / 2 - s) (1 / 2 + 2 * s) 3) - s08v3 (81 / 2) (81 / 2) 0) < 40 := by
      refine s08_cubicalRadius_lt_of (by norm_num) fun i => ?_
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s08v3_apply]
      split_ifs
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
      · norm_num
      · norm_num
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.s08_nearFace_reflex
