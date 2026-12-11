import PositiveQMetric.S09.R7TargetSelect

/-!
# Round 7: one selection per cell for the cube ambient and two separated closed targets

`r7_select`: for the ambient `openBox (-2) 2` (`= HigherDimLFPP.cube d`), targets inside `cbox 0 (3/2)` that
are `1/4` apart in some coordinate, scales with `r S (d+1) ≤ 1/32` and target sides `> r S (d+1)`, every
cell centre `c` near the ambient gets one stage `k ≤ d` and one moved centre `v` (`|v − c| ≤ r S k`) with
* the graph's open orthant at `v` (the hypotheses of `conv_active_increment_s08_face_unif_win`), and
* for each target either "the target misses `obox v (r S (k+1))`" (the marks are not touched) or the
  closed orthant at `v` adapted to the target's faces (the hypotheses of `mark_surgery_target`), with `v`
  moved only in the clipped coordinates and onto face coordinates there.
Near the ambient faces the ambient decides (`face_reduction_near`; targets are far); elsewhere the nearest
target decides (`cface_reduction_any`; the graph orthant is the whole space).
-/

noncomputable section

open Set
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

variable {d : ℕ}

theorem s08OrthantInt_empty (sg : Fin d → ℤ) : s08OrthantInt (∅ : Finset (Fin d)) sg = univ := by
  ext x; simp [s08OrthantInt]

theorem image_univ_homothety (v : Space d) {r : ℝ} (hr : 0 < r) :
    blockHomothety v r '' ((fun x => v + x) '' (univ : Set (Space d))) = univ := by
  refine eq_univ_of_forall fun x => ⟨v + WithLp.toLp 2 (fun i => (x i - v i) / r),
    ⟨_, mem_univ _, rfl⟩, ?_⟩
  ext i
  rw [blockHomothety_apply]
  simp only [PiLp.add_apply, add_sub_cancel_left]
  change r * ((x i - v i) / r) + v i = x i
  field_simp
  ring

/-- A point within `1/8` of a closed box (coordinatewise) has a box point within `1/8`. -/
theorem exists_near_in_box {ctr c : Space d} {h : ℝ} (hh : 0 ≤ h)
    (hc : ∀ j, |c j - ctr j| < h + 1 / 8) :
    ∃ y ∈ HigherDimLFPP.Osc.box ctr h, ∀ j, |y j - c j| < 1 / 8 := by
  refine ⟨WithLp.toLp 2 (fun j => max (ctr j - h) (min (c j) (ctr j + h))), fun j => ?_, fun j => ?_⟩
  · change |max (ctr j - h) (min (c j) (ctr j + h)) - ctr j| ≤ h
    rw [abs_le]
    constructor
    · linarith [le_max_left (ctr j - h) (min (c j) (ctr j + h))]
    · have : max (ctr j - h) (min (c j) (ctr j + h)) ≤ ctr j + h :=
        max_le (by linarith) (min_le_right _ _)
      linarith
  · change |max (ctr j - h) (min (c j) (ctr j + h)) - c j| < 1 / 8
    have h1 := abs_lt.mp (hc j)
    rw [abs_lt]
    constructor
    · have := le_max_right (ctr j - h) (min (c j) (ctr j + h))
      have : c j - 1 / 8 < min (c j) (ctr j + h) := lt_min (by linarith) (by linarith [h1.2])
      linarith
    · rcases le_total (c j) (ctr j - h) with hle | hle
      · have : max (ctr j - h) (min (c j) (ctr j + h)) = ctr j - h :=
          max_eq_left ((min_le_left _ _).trans hle)
        rw [this]; linarith
      · have : max (ctr j - h) (min (c j) (ctr j + h)) ≤ c j :=
          max_le hle (min_le_left _ _)
        linarith

/-- The graph's orthant data of a centre deep in the cube: the whole space. -/
theorem r7_graph_deep {v : Space d} {r : ℝ} (hr : 0 < r) {S1 : ℝ}
    (hv : ∀ j, |v j| + r * S1 < 2) :
    (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
        (s08Band α S1 ∩ s08OrthantInt (∅ : Finset (Fin d)) (fun _ => 1))) ⊆
      openBox (fun _ => -2) (fun _ => 2)) ∧
    openBox (fun _ => -2) (fun _ => 2) ⊆ blockHomothety v r '' ((fun x => v + x) ''
      s08OrthantInt (∅ : Finset (Fin d)) (fun _ => 1)) := by
  rw [s08OrthantInt_empty, image_univ_homothety v hr]
  simp only [inter_univ]
  refine ⟨fun α => ?_, subset_univ _⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ i
  rw [blockHomothety_apply]
  simp only [PiLp.add_apply, add_sub_cancel_left]
  have h1 : |u i| < S1 := hu.1 i
  have h2 : |r * u i| < r * S1 := by
    rw [abs_mul, abs_of_pos hr]; exact mul_lt_mul_of_pos_left h1 hr
  have h3 := abs_lt.mp h2
  have h4 := hv i
  constructor <;> linarith [neg_abs_le (v i), le_abs_self (v i), h3.1, h3.2]

theorem r7_far_of_coord {X : Set (Space d)} {v : Space d} {ρ : ℝ} (j : Fin d)
    (h : ∀ x ∈ X, ρ ≤ |x j - v j|) : X ∩ obox v ρ = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hxo
  have h1 : |x j - v j| < ρ := hxo j
  linarith [h x hx]

/-- A box not within `1/8` of `c` misses every small box around a point close to `c`. -/
theorem r7_far_notnear {ctr c v : Space d} {h ρ : ℝ}
    (hnear : ¬ ∀ j, |c j - ctr j| < h + 1 / 8) (hvc : ∀ j, |v j - c j| ≤ 1 / 32) (hρ : ρ ≤ 1 / 32) :
    HigherDimLFPP.Osc.box ctr h ∩ obox v ρ = ∅ := by
  push Not at hnear
  obtain ⟨j, hj⟩ := hnear
  refine r7_far_of_coord j fun x hx => ?_
  have h1 : |x j - ctr j| ≤ h := hx j
  have h2 := hvc j
  have e1 : |c j - ctr j| ≤ |c j - x j| + |x j - ctr j| := abs_sub_le _ _ _
  have e2 : |c j - x j| ≤ |c j - v j| + |v j - x j| := abs_sub_le _ _ _
  rw [abs_sub_comm (c j) (v j)] at e2
  rw [abs_sub_comm (v j) (x j)] at e2
  linarith

/-- Near one of two separated boxes, the other box misses every small box around a point close to `c`. -/
theorem r7_far_other {A B : Set (Space d)} {ctr c v : Space d} {h ρ : ℝ} (hh : 0 ≤ h)
    (hA : A = HigherDimLFPP.Osc.box ctr h) (hnear : ∀ j, |c j - ctr j| < h + 1 / 8)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, ∃ j, 1 / 4 ≤ |x j - y j|)
    (hvc : ∀ j, |v j - c j| ≤ 1 / 32) (hρ : ρ ≤ 1 / 32) : B ∩ obox v ρ = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hxo
  obtain ⟨y, hy, hyc⟩ := exists_near_in_box hh hnear
  rw [← hA] at hy
  obtain ⟨j, hj⟩ := hsep y hy x hx
  have h1 : |x j - v j| < ρ := hxo j
  have e1 : |y j - x j| ≤ |y j - c j| + |c j - x j| := abs_sub_le _ _ _
  have e2 : |c j - x j| ≤ |c j - v j| + |v j - x j| := abs_sub_le _ _ _
  rw [abs_sub_comm (c j) (v j)] at e2
  rw [abs_sub_comm (v j) (x j)] at e2
  linarith [hyc j, hvc j]

/-- **One selection per cell** for the cube and two separated closed targets. -/
theorem r7_select (T : NetworkGeometry d) {r : ℝ} (hr : 0 < r) (S : ℕ → ℝ) (hS0 : 0 ≤ S 0)
    (hS : Monotone S) (hsmall : r * S (d + 1) ≤ 1 / 32)
    (hG1 : ∀ i, T.target i ⊆ cbox (0 : Space d) (3 / 2))
    (hG2 : ∀ x ∈ T.target 0, ∀ y ∈ T.target 1, ∃ j, 1 / 4 ≤ |x j - y j|)
    (hside : ∀ i, r * S (d + 1) < 2 * T.halfSide i)
    (c : Space d) (hc : c ∈ openBox (fun _ => -2 - r * S 0) (fun _ => 2 + r * S 0)) :
    ∃ k : ℕ, k ≤ d ∧ ∃ (clG : Finset (Fin d)) (sgG : Fin d → ℤ) (v : Space d),
      IsSignVec clG sgG ∧ (∀ j, |v j - c j| ≤ r * S k) ∧
      (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
          (s08Band α (S (k + 1)) ∩ s08OrthantInt clG sgG)) ⊆ openBox (fun _ => -2) (fun _ => 2)) ∧
      openBox (fun _ => -2) (fun _ => 2) ⊆
        blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clG sgG) ∧
      ∀ i : Fin 2, (T.target i ∩ obox v (r * S (k + 1)) = ∅ ∨
        ∃ (clM : Finset (Fin d)) (sgM : Fin d → ℤ), IsSignVec clM sgM ∧
          (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
            (s08Band α (S (k + 1)) ∩ s08Orthant clM sgM)) ⊆ T.target i) ∧
          T.target i ⊆ blockHomothety v r '' ((fun x => v + x) '' s08Orthant clM sgM) ∧
          (∀ j, j ∉ clM → v j = c j) ∧
          (∀ j, j ∈ clM → v j = T.center i j - T.halfSide i ∨ v j = T.center i j + T.halfSide i)) := by
  classical
  have hrS0 : ∀ k, 0 ≤ r * S k := fun k => mul_nonneg hr.le (hS0.trans (hS (Nat.zero_le k)))
  have hrS : ∀ k, k ≤ d + 1 → r * S k ≤ 1 / 32 := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_left (hS hk) hr.le) hsmall
  have hT : ∀ i, T.target i = closedBox (fun j => T.center i j - T.halfSide i)
      (fun j => T.center i j + T.halfSide i) := fun i => osc_box_eq_closedBox _ _
  have hsideb : ∀ i, ∀ j : Fin d, r * S (d + 1) <
      (fun j => T.center i j + T.halfSide i) j - (fun j => T.center i j - T.halfSide i) j := by
    intro i j; simp only; linarith [hside i]
  by_cases hA : ∃ j, 7 / 4 ≤ |c j|
  · -- near the ambient faces: the ambient decides, the targets are far
    obtain ⟨k, hkd, clG, sgG, v, hsg, hvc, hband, hamb⟩ := face_reduction_near hr S hS0 hS
      (fun i => by have := hrS (d + 1) le_rfl; linarith) hc
    obtain ⟨j, hj⟩ := hA
    refine ⟨k, hkd, clG, sgG, v, hsg, hvc, hband, hamb, fun i => Or.inl (r7_far_of_coord j
      fun x hx => ?_)⟩
    have hx' : |x j - (0 : Space d) j| ≤ 3 / 2 := hG1 i hx j
    have h0 : (0 : Space d) j = 0 := rfl
    rw [h0, sub_zero] at hx'
    have h1 := hvc j
    have h2 := hrS k (by omega)
    have h3 := hrS (k + 1) (by omega)
    have e1 : |c j| ≤ |c j - v j| + |v j - x j| + |x j| := by
      have := abs_sub_le (c j) (v j) (x j)
      have := abs_add_le (c j - x j) (x j)
      simp only [sub_add_cancel] at this
      linarith
    rw [abs_sub_comm (c j) (v j), abs_sub_comm (v j) (x j)] at e1
    linarith
  · push Not at hA
    have hdeep : ∀ (v : Space d) (k : ℕ), k ≤ d → (∀ j, |v j - c j| ≤ r * S k) →
        ∀ j, |v j| + r * S (k + 1) < 2 := by
      intro v k hk hvc j
      have h1 := hvc j
      have h2 := hrS k (by omega)
      have h3 := hrS (k + 1) (by omega)
      have e : |v j| ≤ |v j - c j| + |c j| := by
        have := abs_add_le (v j - c j) (c j)
        simpa using this
      linarith [hA j]
    have hsmallv : ∀ (v : Space d) (k : ℕ), k ≤ d → (∀ j, |v j - c j| ≤ r * S k) →
        ∀ j, |v j - c j| ≤ 1 / 32 := fun v k hk hvc j => (hvc j).trans (hrS k (by omega))
    by_cases hn0 : ∀ j, |c j - T.center 0 j| < T.halfSide 0 + 1 / 8
    · -- target 0 decides
      obtain ⟨k, hkd, clM, sgM, v, hsgM, hvc, hvnc, hvface, hor⟩ :=
        cface_reduction_any c hr S hS0 hS (hsideb 0)
      obtain ⟨hg1, hg2⟩ := r7_graph_deep (S1 := S (k + 1)) hr (hdeep v k hkd hvc)
      refine ⟨k, hkd, ∅, fun _ => 1, v, fun j hj => absurd hj (Finset.notMem_empty j), hvc, hg1, hg2,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · rw [hT 0]
        rcases hor with h | h
        · exact Or.inl h
        · exact Or.inr ⟨clM, sgM, hsgM, h.1, h.2, hvnc, hvface⟩
      · exact Or.inl (r7_far_other (T.halfSide_pos 0).le rfl hn0 hG2 (hsmallv v k hkd hvc)
          (hrS (k + 1) (by omega)))
    · by_cases hn1 : ∀ j, |c j - T.center 1 j| < T.halfSide 1 + 1 / 8
      · -- target 1 decides
        obtain ⟨k, hkd, clM, sgM, v, hsgM, hvc, hvnc, hvface, hor⟩ :=
          cface_reduction_any c hr S hS0 hS (hsideb 1)
        obtain ⟨hg1, hg2⟩ := r7_graph_deep (S1 := S (k + 1)) hr (hdeep v k hkd hvc)
        refine ⟨k, hkd, ∅, fun _ => 1, v, fun j hj => absurd hj (Finset.notMem_empty j), hvc, hg1,
          hg2, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
        · exact Or.inl (r7_far_notnear hn0 (hsmallv v k hkd hvc) (hrS (k + 1) (by omega)))
        · rw [hT 1]
          rcases hor with h | h
          · exact Or.inl h
          · exact Or.inr ⟨clM, sgM, hsgM, h.1, h.2, hvnc, hvface⟩
      · -- neither: no move
        have hvc : ∀ j, |c j - c j| ≤ r * S 0 := fun j => by rw [sub_self, abs_zero]; exact hrS0 0
        obtain ⟨hg1, hg2⟩ := r7_graph_deep (S1 := S (0 + 1)) hr (hdeep c 0 (Nat.zero_le d) hvc)
        refine ⟨0, Nat.zero_le d, ∅, fun _ => 1, c, fun j hj => absurd hj (Finset.notMem_empty j),
          hvc, hg1, hg2, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
        · exact Or.inl (r7_far_notnear hn0 (hsmallv c 0 (Nat.zero_le d) hvc) (hrS 1 (by omega)))
        · exact Or.inl (r7_far_notnear hn1 (hsmallv c 0 (Nat.zero_le d) hvc) (hrS 1 (by omega)))

end PositiveQMetric

#print axioms PositiveQMetric.r7_graph_deep
#print axioms PositiveQMetric.r7_far_other
#print axioms PositiveQMetric.r7_select
