import PositiveQMetric.S09.BridgedOrthReduction

/-!
# Round 7: the face reduction for a **closed** box (target faces)

`face_reduction_near` selects, for a point near an **open** box (the ambient), a stage `k ≤ d`, a clipped
set with signs and a centre `v` moved onto the nearby faces, so that the stage-`k` band in the open orthant
at `v` lies in the box and the box lies in the open orthant at `v`. The targets `T.target i = Osc.box` are
**closed** boxes and the marks live in them; the mark nets of §8 live in the **closed** orthant
(`s08_cell_nets_orth_unif_win`). `cface_reduction_near` is the closed version: the stage-`k` band in the
closed orthant at `v` lies in the closed box, and the closed box lies in the closed orthant at `v`. It also
records that `v` moves only in the clipped coordinates and that clipped coordinates are those whose
nearest face is closer than `r S k` (used for the mark window: at a face perpendicular to the mark's
coordinate the window misses `[left, right]`).
-/

noncomputable section

open Set

namespace PositiveQMetric

variable {d : ℕ}

/-- The closed box `∏ [a i, b i]`. -/
def closedBox (a b : Fin d → ℝ) : Set (Space d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- `Osc.box c h` is the closed box `∏ [c i - h, c i + h]`. -/
theorem osc_box_eq_closedBox (c : Space d) (h : ℝ) :
    HigherDimLFPP.Osc.box c h = closedBox (fun i => c i - h) (fun i => c i + h) := by
  ext x
  simp only [closedBox, Set.mem_ofPred_eq]
  change (∀ i, |x i - c i| ≤ h) ↔ _
  refine forall_congr' fun i => ?_
  rw [abs_le]
  constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]

/-- **The face reduction near a closed box.** -/
theorem cface_reduction_near {a b : Fin d → ℝ} {c : Space d} {r : ℝ} (hr : 0 < r)
    (S : ℕ → ℝ) (hS0 : 0 ≤ S 0) (hS : Monotone S) (hbox : ∀ i, r * S (d + 1) < b i - a i)
    (hc : c ∈ closedBox (fun i => a i - r * S 0) (fun i => b i + r * S 0)) :
    ∃ k : ℕ, k ≤ d ∧ ∃ (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (v : Space d),
      IsSignVec clipped sg ∧ (∀ i, |v i - c i| ≤ r * S k) ∧
      (∀ i, i ∉ clipped → v i = c i) ∧
      (∀ i, i ∈ clipped → min (c i - a i) (b i - c i) < r * S k) ∧
      (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
          (s08Band α (S (k + 1)) ∩ s08Orthant clipped sg)) ⊆ closedBox a b) ∧
      closedBox a b ⊆ blockHomothety v r '' ((fun x => v + x) '' s08Orthant clipped sg) := by
  classical
  set D : Fin d → ℝ := fun i => min (c i - a i) (b i - c i) with hD
  obtain ⟨k, hkd, hgap⟩ := exists_stage_gap (fun i => D i / r) S hS
  have hgap' : ∀ i, D i < r * S k ∨ r * S (k + 1) ≤ D i := by
    intro i
    rcases hgap i with h | h
    · left; rwa [div_lt_iff₀ hr, mul_comm] at h
    · right; rwa [le_div_iff₀ hr, mul_comm] at h
  have hSk : S (k + 1) ≤ S (d + 1) := hS (Nat.succ_le_succ hkd)
  let clipped : Finset (Fin d) := Finset.univ.filter fun i => D i < r * S k
  let lowFace : Fin d → Prop := fun i => c i - a i ≤ b i - c i
  let sg : Fin d → ℤ := fun i => if lowFace i then 1 else -1
  let v : Space d := WithLp.toLp 2 (fun i =>
    if i ∈ clipped then (if lowFace i then a i else b i) else c i)
  have hv : ∀ i, v i = if i ∈ clipped then (if lowFace i then a i else b i) else c i :=
    fun i => rfl
  have hDle1 : ∀ i, D i ≤ c i - a i := fun i => min_le_left _ _
  have hDle2 : ∀ i, D i ≤ b i - c i := fun i => min_le_right _ _
  have hmemc : ∀ i, i ∈ clipped ↔ D i < r * S k := fun i => by simp [clipped]
  refine ⟨k, hkd, clipped, sg, v, fun i _ => ?_, fun i => ?_, fun i hi => ?_,
    fun i hi => (hmemc i).1 hi, fun α => ?_, ?_⟩
  · by_cases h : lowFace i <;> simp [sg, h]
  · rw [hv]
    by_cases hi : i ∈ clipped
    · have hDi := (hmemc i).1 hi
      have hSk0 : r * S 0 ≤ r * S k := mul_le_mul_of_nonneg_left (hS (Nat.zero_le k)) hr.le
      have hci := hc i
      simp only at hci
      by_cases hl : lowFace i
      · rw [ite_eq_left hi, ite_eq_left hl, abs_le]
        have : D i = c i - a i := min_eq_left hl
        constructor <;> linarith [hci.1]
      · rw [ite_eq_left hi, ite_eq_right hl, abs_le]
        have : D i = b i - c i := min_eq_right (le_of_lt (not_le.mp hl))
        constructor <;> linarith [hci.2]
    · rw [ite_eq_right hi, sub_self, abs_zero]
      exact mul_nonneg hr.le (hS0.trans (hS (Nat.zero_le k)))
  · rw [hv, ite_eq_right hi]
  · rintro _ ⟨_, ⟨u, ⟨hub, huo⟩, rfl⟩, rfl⟩ i
    have hx : blockHomothety v r (v + u) i = r * u i + v i := by
      rw [blockHomothety_apply]
      simp only [PiLp.add_apply, add_sub_cancel_left]
    rw [hx]
    have hu : |u i| < S (k + 1) := hub.1 i
    have hru : |r * u i| < r * S (k + 1) := by
      rw [abs_mul, abs_of_pos hr]; exact mul_lt_mul_of_pos_left hu hr
    have hru' := abs_lt.mp hru
    have hbi := hbox i
    have hrS : r * S (k + 1) ≤ r * S (d + 1) := mul_le_mul_of_nonneg_left hSk hr.le
    rw [hv]
    by_cases hi : i ∈ clipped
    · have hpos := huo i hi
      by_cases hl : lowFace i
      · rw [ite_eq_left hi, ite_eq_left hl]
        have hsg : (sg i : ℝ) = 1 := by simp [sg, hl]
        rw [hsg, one_mul] at hpos
        constructor <;> nlinarith
      · rw [ite_eq_left hi, ite_eq_right hl]
        have hsg : (sg i : ℝ) = -1 := by simp [sg, hl]
        rw [hsg] at hpos
        constructor <;> nlinarith
    · rw [ite_eq_right hi]
      rcases hgap' i with h | h
      · exact absurd ((hmemc i).2 h) hi
      · constructor <;> linarith [hDle1 i, hDle2 i]
  · intro x hx
    refine ⟨v + WithLp.toLp 2 (fun i => (x i - v i) / r), ⟨_, fun i hi => ?_, rfl⟩, ?_⟩
    · change 0 ≤ (sg i : ℝ) * ((x i - v i) / r)
      rw [hv, ite_eq_left hi]
      by_cases hl : lowFace i
      · rw [ite_eq_left hl]
        have hsg : (sg i : ℝ) = 1 := by simp [sg, hl]
        rw [hsg, one_mul]
        exact div_nonneg (by linarith [(hx i).1]) hr.le
      · rw [ite_eq_right hl]
        have hsg : (sg i : ℝ) = -1 := by simp [sg, hl]
        rw [hsg, neg_one_mul, ← neg_div]
        exact div_nonneg (by linarith [(hx i).2]) hr.le
    · ext i
      rw [blockHomothety_apply]
      simp only [PiLp.add_apply, add_sub_cancel_left]
      change r * ((x i - v i) / r) + v i = x i
      field_simp
      ring

/-- **The face reduction at any point, for a closed box.** For every point `c` (near the box or not) there
is a stage `k ≤ d`, a clipped set with signs and a centre `v` moved by `≤ r S k`, only in clipped
coordinates and onto face coordinates there, such that either the box misses `obox v (r S (k+1))`, or the
stage-`k` band in the closed orthant at `v` lies in the box and the box lies in the closed orthant. -/
theorem cface_reduction_any {a b : Fin d → ℝ} (c : Space d) {r : ℝ} (hr : 0 < r)
    (S : ℕ → ℝ) (hS0 : 0 ≤ S 0) (hS : Monotone S) (hbox : ∀ i, r * S (d + 1) < b i - a i) :
    ∃ k : ℕ, k ≤ d ∧ ∃ (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (v : Space d),
      IsSignVec clipped sg ∧ (∀ i, |v i - c i| ≤ r * S k) ∧
      (∀ i, i ∉ clipped → v i = c i) ∧ (∀ i, i ∈ clipped → v i = a i ∨ v i = b i) ∧
      (closedBox a b ∩ HigherDimLFPP.DGZ.obox v (r * S (k + 1)) = ∅ ∨
        ((∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
            (s08Band α (S (k + 1)) ∩ s08Orthant clipped sg)) ⊆ closedBox a b) ∧
          closedBox a b ⊆ blockHomothety v r '' ((fun x => v + x) '' s08Orthant clipped sg))) := by
  classical
  set D : Fin d → ℝ := fun i => min (c i - a i) (b i - c i) with hD
  obtain ⟨k, hkd, hgap⟩ := exists_stage_gap (fun i => |D i| / r) S hS
  have hgap' : ∀ i, |D i| < r * S k ∨ r * S (k + 1) ≤ |D i| := by
    intro i
    rcases hgap i with h | h
    · left; rwa [div_lt_iff₀ hr, mul_comm] at h
    · right; rwa [le_div_iff₀ hr, mul_comm] at h
  have hSk : S (k + 1) ≤ S (d + 1) := hS (Nat.succ_le_succ hkd)
  have hrSk0 : 0 ≤ r * S k := mul_nonneg hr.le (hS0.trans (hS (Nat.zero_le k)))
  let clipped : Finset (Fin d) := Finset.univ.filter fun i => |D i| < r * S k
  let lowFace : Fin d → Prop := fun i => c i - a i ≤ b i - c i
  let sg : Fin d → ℤ := fun i => if lowFace i then 1 else -1
  let v : Space d := WithLp.toLp 2 (fun i =>
    if i ∈ clipped then (if lowFace i then a i else b i) else c i)
  have hv : ∀ i, v i = if i ∈ clipped then (if lowFace i then a i else b i) else c i :=
    fun i => rfl
  have hmemc : ∀ i, i ∈ clipped ↔ |D i| < r * S k := fun i => by simp [clipped]
  have hvc : ∀ i, |v i - c i| ≤ r * S k := by
    intro i
    rw [hv]
    by_cases hi : i ∈ clipped
    · have hDi := (hmemc i).1 hi
      by_cases hl : lowFace i
      · rw [ite_eq_left hi, ite_eq_left hl]
        have : D i = c i - a i := min_eq_left hl
        rw [abs_sub_comm]; rw [this] at hDi; exact hDi.le
      · rw [ite_eq_left hi, ite_eq_right hl]
        have : D i = b i - c i := min_eq_right (le_of_lt (not_le.mp hl))
        rw [this] at hDi; exact hDi.le
    · rw [ite_eq_right hi, sub_self, abs_zero]
      exact hrSk0
  refine ⟨k, hkd, clipped, sg, v, fun i _ => ?_, hvc, fun i hi => by rw [hv, ite_eq_right hi],
    fun i hi => ?_, ?_⟩
  · by_cases h : lowFace i <;> simp [sg, h]
  · rw [hv, ite_eq_left hi]
    by_cases hl : lowFace i
    · left; rw [ite_eq_left hl]
    · right; rw [ite_eq_right hl]
  by_cases hfar : ∃ i, i ∉ clipped ∧ D i ≤ -(r * S (k + 1))
  · -- far: the box misses the outer box at `v`
    left
    obtain ⟨i, hi, hDi⟩ := hfar
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hxo
    have h1 := abs_lt.mp (hxo i)
    rw [hv, ite_eq_right hi] at h1
    have hxi := hx i
    rcases le_total (c i - a i) (b i - c i) with hl | hl
    · have : D i = c i - a i := min_eq_left hl
      linarith [h1.1, h1.2, hxi.1, hxi.2]
    · have : D i = b i - c i := min_eq_right hl
      linarith [h1.1, h1.2, hxi.1, hxi.2]
  · right
    push Not at hfar
    have hdeep : ∀ i, i ∉ clipped → r * S (k + 1) ≤ D i := by
      intro i hi
      rcases hgap' i with h | h
      · exact absurd ((hmemc i).2 h) hi
      · have h2 := hfar i hi
        rcases le_or_gt 0 (D i) with h0 | h0
        · rwa [abs_of_nonneg h0] at h
        · rw [abs_of_neg h0] at h
          linarith
    have hDle1 : ∀ i, D i ≤ c i - a i := fun i => min_le_left _ _
    have hDle2 : ∀ i, D i ≤ b i - c i := fun i => min_le_right _ _
    refine ⟨fun α => ?_, ?_⟩
    · rintro _ ⟨_, ⟨u, ⟨hub, huo⟩, rfl⟩, rfl⟩ i
      have hx : blockHomothety v r (v + u) i = r * u i + v i := by
        rw [blockHomothety_apply]
        simp only [PiLp.add_apply, add_sub_cancel_left]
      rw [hx]
      have hu : |u i| < S (k + 1) := hub.1 i
      have hru : |r * u i| < r * S (k + 1) := by
        rw [abs_mul, abs_of_pos hr]; exact mul_lt_mul_of_pos_left hu hr
      have hru' := abs_lt.mp hru
      have hbi := hbox i
      have hrS : r * S (k + 1) ≤ r * S (d + 1) := mul_le_mul_of_nonneg_left hSk hr.le
      rw [hv]
      by_cases hi : i ∈ clipped
      · have hpos := huo i hi
        by_cases hl : lowFace i
        · rw [ite_eq_left hi, ite_eq_left hl]
          have hsg : (sg i : ℝ) = 1 := by simp [sg, hl]
          rw [hsg, one_mul] at hpos
          constructor <;> nlinarith
        · rw [ite_eq_left hi, ite_eq_right hl]
          have hsg : (sg i : ℝ) = -1 := by simp [sg, hl]
          rw [hsg] at hpos
          constructor <;> nlinarith
      · rw [ite_eq_right hi]
        have := hdeep i hi
        constructor <;> linarith [hDle1 i, hDle2 i]
    · intro x hx
      refine ⟨v + WithLp.toLp 2 (fun i => (x i - v i) / r), ⟨_, fun i hi => ?_, rfl⟩, ?_⟩
      · change 0 ≤ (sg i : ℝ) * ((x i - v i) / r)
        rw [hv, ite_eq_left hi]
        by_cases hl : lowFace i
        · rw [ite_eq_left hl]
          have hsg : (sg i : ℝ) = 1 := by simp [sg, hl]
          rw [hsg, one_mul]
          exact div_nonneg (by linarith [(hx i).1]) hr.le
        · rw [ite_eq_right hl]
          have hsg : (sg i : ℝ) = -1 := by simp [sg, hl]
          rw [hsg, neg_one_mul, ← neg_div]
          exact div_nonneg (by linarith [(hx i).2]) hr.le
      · ext i
        rw [blockHomothety_apply]
        simp only [PiLp.add_apply, add_sub_cancel_left]
        change r * ((x i - v i) / r) + v i = x i
        field_simp
        ring

end PositiveQMetric

#print axioms PositiveQMetric.osc_box_eq_closedBox
#print axioms PositiveQMetric.cface_reduction_near
#print axioms PositiveQMetric.cface_reduction_any
