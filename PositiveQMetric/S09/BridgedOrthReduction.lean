import PositiveQMetric.S09.BridgedOrthFace

/-!
# The ambient-face reduction for an open box (bridged, item 3; SV-08.11, last paragraph)

`face_reduction`: for an open box `{x | ∀ i, a i < x i < b i}`, nested template radii
`0 ≤ S 0 ≤ S 1 ≤ … ≤ S (d+1)` with `r S (d+1)` below every side length ("no opposite faces"), and any
point `c` of the box, there is a stage `k ≤ d`, a clipped set with signs and a centre `v` such that
`|v − c| ≤ r S k` coordinatewise, the stage-`k` band of outer radius `S (k+1)` in the **open** orthant at
`v` lies in the box, and the whole box lies in the open orthant at `v`. These are exactly the geometric
hypotheses of `conv_active_increment_s08_face` (template `k`: shift bound `sh = S k`, outer radius
`r₁ + η + τ ≤ S (k+1)`). The stage is found by pigeonhole: the `d` distances to the nearest face miss
one of the `d + 1` disjoint intervals `[r S k, r S (k+1))` (the paper's "at most `d` fixed-factor
enlargements").
-/

noncomputable section

open Set

namespace PositiveQMetric

variable {d : ℕ}

/-- The open box `∏ (a i, b i)`. -/
def openBox (a b : Fin d → ℝ) : Set (Space d) := {x | ∀ i, a i < x i ∧ x i < b i}

/-- The reference cube of §10 (`S10B2LocalizedInput`) is an open box. -/
theorem cube_eq_openBox : HigherDimLFPP.cube d = openBox (fun _ => -2) (fun _ => 2) := by
  ext x
  simp [HigherDimLFPP.cube, openBox, abs_lt]

/-- Pigeonhole: `d` reals miss one of `d + 1` disjoint consecutive intervals. -/
theorem exists_stage_gap (D : Fin d → ℝ) (S : ℕ → ℝ) (hS : Monotone S) :
    ∃ k : ℕ, k ≤ d ∧ ∀ i, D i < S k ∨ S (k + 1) ≤ D i := by
  classical
  let g : Fin d → Fin (d + 1) := fun i =>
    if h : ∃ k : Fin (d + 1), S k ≤ D i ∧ D i < S (k + 1) then Classical.choose h else 0
  have hcard : (Finset.univ.image g).card < (Finset.univ : Finset (Fin (d + 1))).card := by
    calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
      _ < d + 1 := Nat.lt_succ_self d
      _ = _ := by simp
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨k, Nat.lt_succ_iff.mp k.2, fun i => ?_⟩
  by_contra hcon
  rw [not_or, not_lt, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hex : ∃ k : Fin (d + 1), S k ≤ D i ∧ D i < S (k + 1) := ⟨k, h1, h2⟩
  apply hk
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  simp only [g, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  set k' := Classical.choose hex
  -- the intervals are disjoint
  rcases lt_trichotomy (k' : ℕ) (k : ℕ) with hlt | heq | hgt
  · exfalso
    have : S ((k' : ℕ) + 1) ≤ S k := hS (Nat.succ_le_of_lt hlt)
    linarith [hspec.2]
  · exact Fin.ext heq
  · exfalso
    have : S ((k : ℕ) + 1) ≤ S k' := hS (Nat.succ_le_of_lt hgt)
    linarith [hspec.1]

/-- **The ambient-face reduction for an open box.** -/
theorem face_reduction {a b : Fin d → ℝ} {c : Space d} (hc : c ∈ openBox a b) {r : ℝ} (hr : 0 < r)
    (S : ℕ → ℝ) (hS0 : 0 ≤ S 0) (hS : Monotone S) (hbox : ∀ i, r * S (d + 1) < b i - a i) :
    ∃ k : ℕ, k ≤ d ∧ ∃ (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (v : Space d),
      IsSignVec clipped sg ∧ (∀ i, |v i - c i| ≤ r * S k) ∧
      (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
          (s08Band α (S (k + 1)) ∩ s08OrthantInt clipped sg)) ⊆ openBox a b) ∧
      openBox a b ⊆ blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clipped sg) := by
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
  refine ⟨k, hkd, clipped, sg, v, fun i _ => ?_, fun i => ?_, fun α => ?_, ?_⟩
  · by_cases h : lowFace i <;> simp [sg, h]
  · rw [hv]
    by_cases hi : i ∈ clipped
    · have hDi := (hmemc i).1 hi
      by_cases hl : lowFace i
      · rw [ite_eq_left hi, ite_eq_left hl, abs_sub_comm, abs_of_nonneg (by linarith [(hc i).1])]
        have : D i = c i - a i := min_eq_left hl
        linarith
      · rw [ite_eq_left hi, ite_eq_right hl, abs_of_nonneg (by linarith [(hc i).2])]
        have : D i = b i - c i := min_eq_right (le_of_lt (not_le.mp hl))
        linarith
    · rw [ite_eq_right hi, sub_self, abs_zero]
      exact mul_nonneg hr.le (hS0.trans (hS (Nat.zero_le k)))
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
    · change 0 < (sg i : ℝ) * ((x i - v i) / r)
      rw [hv, ite_eq_left hi]
      by_cases hl : lowFace i
      · rw [ite_eq_left hl]
        have hsg : (sg i : ℝ) = 1 := by simp [sg, hl]
        rw [hsg, one_mul]
        exact div_pos (by linarith [(hx i).1]) hr
      · rw [ite_eq_right hl]
        have hsg : (sg i : ℝ) = -1 := by simp [sg, hl]
        rw [hsg, neg_one_mul, ← neg_div]
        exact div_pos (by linarith [(hx i).2]) hr
    · ext i
      rw [blockHomothety_apply]
      simp only [PiLp.add_apply, add_sub_cancel_left]
      change r * ((x i - v i) / r) + v i = x i
      field_simp
      ring

/-- **The ambient-face reduction, centres near the box.** As `face_reduction`, for every point `c` within
`r S 0` of the box (e.g. every cell centre whose refresh footprint, of radius `≤ r S 0`, meets the box). -/
theorem face_reduction_near {a b : Fin d → ℝ} {c : Space d} {r : ℝ} (hr : 0 < r)
    (S : ℕ → ℝ) (hS0 : 0 ≤ S 0) (hS : Monotone S) (hbox : ∀ i, r * S (d + 1) < b i - a i)
    (hc : c ∈ openBox (fun i => a i - r * S 0) (fun i => b i + r * S 0)) :
    ∃ k : ℕ, k ≤ d ∧ ∃ (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (v : Space d),
      IsSignVec clipped sg ∧ (∀ i, |v i - c i| ≤ r * S k) ∧
      (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
          (s08Band α (S (k + 1)) ∩ s08OrthantInt clipped sg)) ⊆ openBox a b) ∧
      openBox a b ⊆ blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clipped sg) := by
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
  refine ⟨k, hkd, clipped, sg, v, fun i _ => ?_, fun i => ?_, fun α => ?_, ?_⟩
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
    · change 0 < (sg i : ℝ) * ((x i - v i) / r)
      rw [hv, ite_eq_left hi]
      by_cases hl : lowFace i
      · rw [ite_eq_left hl]
        have hsg : (sg i : ℝ) = 1 := by simp [sg, hl]
        rw [hsg, one_mul]
        exact div_pos (by linarith [(hx i).1]) hr
      · rw [ite_eq_right hl]
        have hsg : (sg i : ℝ) = -1 := by simp [sg, hl]
        rw [hsg, neg_one_mul, ← neg_div]
        exact div_pos (by linarith [(hx i).2]) hr
    · ext i
      rw [blockHomothety_apply]
      simp only [PiLp.add_apply, add_sub_cancel_left]
      change r * ((x i - v i) / r) + v i = x i
      field_simp
      ring

end PositiveQMetric

#print axioms PositiveQMetric.cube_eq_openBox
#print axioms PositiveQMetric.exists_stage_gap
#print axioms PositiveQMetric.face_reduction
#print axioms PositiveQMetric.face_reduction_near
