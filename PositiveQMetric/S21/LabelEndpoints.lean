import PositiveQMetric.S21.LabelCover
import PositiveQMetric.S18.CappedToBuffered

/-!
# SV-21.9: visited labels avoid the path endpoints

Variant of `s21_visited_mass_of_working_labels`: if the good central times are at
cubical distance `≥ 7·64^j` from both endpoints at every window level `j` (a
modulus-type property of the constrained geodesic, `hfar`), every visited working
label's cube `{ρ(· − z) ≤ 3·64^j}` excludes both endpoints — the hypothesis of the
upper unit range `s21_unit_upper_of_occupation`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

theorem s21_cubicalRadius_sub_le' {d : ℕ} (a b : Space d) :
    cubicalRadius (a - b) ≤ cubicalRadius a + cubicalRadius b := by
  unfold cubicalRadius
  have h2 : (fun i : Fin d => (a - b) i) = (fun i : Fin d => a i) - (fun i : Fin d => b i) := by
    funext i; simp
  rw [h2]
  exact norm_sub_le _ _

/-- **Visited working labels away from the endpoints.** -/
theorem s21_visited_mass_of_working_labels_far {d : ℕ} (K : Set (Space d))
    (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) {AH L : ℝ} (hAH : 0 < AH) (hL : 0 < L)
    (P : ℝ → Space d) (hP : ContinuousOn P (Icc 0 L)) (hPK : ∀ t, P t ∈ K)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal (L / 32))
    (W J : Set ℤ) (hWfin : W.Finite) (hJW : J ⊆ W) (hJcard : (1 / 4 : ℝ) * W.ncard < J.ncard)
    (hwork : ∀ x ∈ K, J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}.ncard)
    (hspan : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad →
      16 * {j ∈ W | ¬ SpanGood s AH P L (P t) ((64 : ℝ) ^ j)}.ncard ≤ W.ncard)
    (hfar : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∀ j ∈ W,
      7 * (64 : ℝ) ^ j ≤ cubicalRadius (P t - P 0) ∧ 7 * (64 : ℝ) ^ j ≤ cubicalRadius (P t - P L)) :
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, 3 * (64 : ℝ) ^ i.1 < cubicalRadius (P 0 - i.2) ∧
        3 * (64 : ℝ) ^ i.1 < cubicalRadius (P L - i.2)) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 := by
  classical
  let V : ℤ × Space d → Set ℝ := fun i => s21VisitSet P L ((64 : ℝ) ^ i.1) i.2
  let ι := {i : ℤ × Space d // i.1 ∈ J ∧ Work i.2 i.1 ∧
    sSup (V i) - sInf (V i) ≤ AH * s ((64 : ℝ) ^ i.1) i.2 ∧ sInf (V i) < sSup (V i) ∧
    3 * (64 : ℝ) ^ i.1 < cubicalRadius (P 0 - i.2) ∧ 3 * (64 : ℝ) ^ i.1 < cubicalRadius (P L - i.2)}
  let α : ι → ℝ := fun i => sInf (V i.1)
  let β : ι → ℝ := fun i => sSup (V i.1)
  have hαβ : ∀ i : ι, α i < β i := fun i => i.2.2.2.2.1
  have hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∃ i : ι, α i < t ∧ t < β i := by
    intro t ht hb
    obtain ⟨j, hjJ, z, hz, hw, hgood⟩ := s21_working_label_at_goodTime s Work P (P t) W J
      hWfin hJW hJcard (hwork (P t) (hPK t)) (hspan t ht hb)
    have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    have hzt : cubicalRadius (P t - z) < 3 * (64 : ℝ) ^ j := by linarith
    have ht0 : 0 < t := by linarith [ht.1]
    have htL : t < L := by linarith [ht.2]
    have hint := s21_visit_interior (r := (64 : ℝ) ^ j) (z := z) hP ht0 htL hzt
    have htV : t ∈ V (j, z) := ⟨⟨ht0.le, htL.le⟩, hzt.le⟩
    have hspanz := s21_visit_span_le (m := AH * s ((64 : ℝ) ^ j) z) ⟨t, htV⟩
      fun t₁ h₁ t₂ h₂ => hgood z hz t₁ h₁.1 t₂ h₂.1 h₁.2 h₂.2
    obtain ⟨hf0, hfL⟩ := hfar t ht hb j (hJW hjJ)
    have hz' : cubicalRadius (P t - z) < (64 : ℝ) ^ j / 2 := hz
    have hA : 3 * (64 : ℝ) ^ j < cubicalRadius (P 0 - z) := by
      have := s21_cubicalRadius_sub_le' (P t - z) (P 0 - z)
      rw [show P t - z - (P 0 - z) = P t - P 0 by abel] at this
      linarith
    have hB : 3 * (64 : ℝ) ^ j < cubicalRadius (P L - z) := by
      have := s21_cubicalRadius_sub_le' (P t - z) (P L - z)
      rw [show P t - z - (P L - z) = P t - P L by abel] at this
      linarith
    exact ⟨⟨(j, z), hjJ, hw, hspanz, hint.1.trans hint.2, hA, hB⟩, hint.1, hint.2⟩
  obtain ⟨F, hdisj, hsum⟩ := s21_visited_mass_of_goodTime_cover hL Bad hBad α β hαβ hcover
  refine ⟨F.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨i'.2.1, i'.2.2.1⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact i'.2.2.2.2.2
  · intro i hi i' hi' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hi'
    exact hdisj k hk k' hk' fun h => hne (by rw [h])
  · rw [Finset.sum_map]
    have hle : ∑ i ∈ F, (β i - α i) ≤ ∑ i ∈ F, AH * s ((64 : ℝ) ^ i.1.1) i.1.2 :=
      Finset.sum_le_sum fun i _ => i.2.2.2.1
    rw [← Finset.mul_sum] at hle
    rw [div_lt_iff₀ (by positivity)]
    change 7 * L < (∑ i ∈ F, s ((64 : ℝ) ^ i.1.1) i.1.2) * (48 * AH)
    nlinarith

theorem s21_cubicalRadius_neg {d : ℕ} (v : Space d) : cubicalRadius (-v) = cubicalRadius v := by
  unfold cubicalRadius
  have : (fun i : Fin d => (-v) i) = -(fun i : Fin d => v i) := by funext i; simp
  rw [this, norm_neg]

/-- **Central times are far from the endpoints on a modulus event**: on the event that
`K`-internal distances between points at cubical distance `≤ δ` are `< ℓ`, a
unit-speed constrained geodesic of length `L ≥ 4ℓ` has its central points
(`t ∈ [L/4, 3L/4]`) at cubical distance `> δ` from both endpoints. -/
theorem s21_far_of_modulus {d : ℕ} (D : ExtMetric (Space d)) (K : Set (Space d))
    (Q : ℝ → K) {L δ ℓ : ℝ} (hgeo : ConstrainedGeodesic D K Q 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (Q t : Space d)) (Icc 0 L)) (hℓ : ℓ ≤ L / 4)
    (hmod : ∀ x y : K, cubicalRadius ((x : Space d) - (y : Space d)) ≤ δ →
      D.internal K (x, y) < ENNReal.ofReal ℓ) :
    ∀ t ∈ Icc (L / 4) (3 * L / 4), δ < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
      δ < cubicalRadius ((Q t : Space d) - (Q L : Space d)) := by
  intro t ht
  have hL : 0 ≤ L := by linarith [ht.1, ht.2]
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htL : t ≤ L := by linarith [ht.2]
  have hlenfin : D.len (fun t => (Q t : Space d)) 0 L ≠ ⊤ := by
    rw [ExtMetric.len, curveLength_of_hasUnitSpeedOn_Icc hunit ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL]
    exact ENNReal.ofReal_ne_top
  have hfin : D.internal K (Q 0, Q L) ≠ ⊤ := by rw [← hgeo.2]; exact hlenfin
  have hsub1 : ConstrainedGeodesic D K Q 0 t :=
    constrained_geodesic_subconstraint D (subset_refl K) Q hgeo hfin le_rfl ht0 htL
  have hsub2 : ConstrainedGeodesic D K Q t L :=
    constrained_geodesic_subconstraint D (subset_refl K) Q hgeo hfin ht0 htL le_rfl
  have hi1 : D.internal K (Q 0, Q t) = ENNReal.ofReal t := by
    rw [← hsub1.2, ExtMetric.len,
      curveLength_of_hasUnitSpeedOn_Icc hunit ⟨le_rfl, hL⟩ ⟨ht0, htL⟩ ht0, sub_zero]
  have hi2 : D.internal K (Q t, Q L) = ENNReal.ofReal (L - t) := by
    rw [← hsub2.2, ExtMetric.len,
      curveLength_of_hasUnitSpeedOn_Icc hunit ⟨ht0, htL⟩ ⟨hL, le_rfl⟩ htL]
  constructor
  · by_contra hle
    push_neg at hle
    have hle' : cubicalRadius ((Q 0 : Space d) - (Q t : Space d)) ≤ δ := by
      rw [show (Q 0 : Space d) - (Q t : Space d) = -((Q t : Space d) - (Q 0 : Space d)) by abel,
        s21_cubicalRadius_neg]
      exact hle
    have h := hmod (Q 0) (Q t) hle'
    rw [hi1] at h
    have : ENNReal.ofReal ℓ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (by linarith [ht.1])
    exact absurd h (not_lt.mpr this)
  · by_contra hle
    push_neg at hle
    have h := hmod (Q t) (Q L) hle
    rw [hi2] at h
    have : ENNReal.ofReal ℓ ≤ ENNReal.ofReal (L - t) :=
      ENNReal.ofReal_le_ofReal (by linarith [ht.2])
    exact absurd h (not_lt.mpr this)

/-- **Visited labels with their witnessing good central times** (variant of
`s21_visited_mass_of_working_labels_far` that records, for each label, a good central
time whose point lies within `64^j/2` of the site — the `τ` of the upper unit range). -/
theorem s21_visited_mass_of_working_labels_goodTime {d : ℕ} (K : Set (Space d))
    (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) {AH L : ℝ} (hAH : 0 < AH) (hL : 0 < L)
    (P : ℝ → Space d) (hP : ContinuousOn P (Icc 0 L)) (hPK : ∀ t, P t ∈ K)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal (L / 32))
    (W J : Set ℤ) (hWfin : W.Finite) (hJW : J ⊆ W) (hJcard : (1 / 4 : ℝ) * W.ncard < J.ncard)
    (hwork : ∀ x ∈ K, J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}.ncard)
    (hspan : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad →
      16 * {j ∈ W | ¬ SpanGood s AH P L (P t) ((64 : ℝ) ^ j)}.ncard ≤ W.ncard)
    (hfar : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∀ j ∈ W,
      7 * (64 : ℝ) ^ j ≤ cubicalRadius (P t - P 0) ∧ 7 * (64 : ℝ) ^ j ≤ cubicalRadius (P t - P L)) :
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, 3 * (64 : ℝ) ^ i.1 < cubicalRadius (P 0 - i.2) ∧
        3 * (64 : ℝ) ^ i.1 < cubicalRadius (P L - i.2)) ∧
      (∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad ∧
        cubicalRadius (P t - i.2) < (64 : ℝ) ^ i.1 / 2) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 := by
  classical
  let V : ℤ × Space d → Set ℝ := fun i => s21VisitSet P L ((64 : ℝ) ^ i.1) i.2
  let ι := {i : ℤ × Space d // i.1 ∈ J ∧ Work i.2 i.1 ∧
    sSup (V i) - sInf (V i) ≤ AH * s ((64 : ℝ) ^ i.1) i.2 ∧ sInf (V i) < sSup (V i) ∧
    3 * (64 : ℝ) ^ i.1 < cubicalRadius (P 0 - i.2) ∧ 3 * (64 : ℝ) ^ i.1 < cubicalRadius (P L - i.2) ∧
    ∃ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad ∧ cubicalRadius (P t - i.2) < (64 : ℝ) ^ i.1 / 2}
  let α : ι → ℝ := fun i => sInf (V i.1)
  let β : ι → ℝ := fun i => sSup (V i.1)
  have hαβ : ∀ i : ι, α i < β i := fun i => i.2.2.2.2.1
  have hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∃ i : ι, α i < t ∧ t < β i := by
    intro t ht hb
    obtain ⟨j, hjJ, z, hz, hw, hgood⟩ := s21_working_label_at_goodTime s Work P (P t) W J
      hWfin hJW hJcard (hwork (P t) (hPK t)) (hspan t ht hb)
    have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    have hzt : cubicalRadius (P t - z) < 3 * (64 : ℝ) ^ j := by linarith
    have ht0 : 0 < t := by linarith [ht.1]
    have htL : t < L := by linarith [ht.2]
    have hint := s21_visit_interior (r := (64 : ℝ) ^ j) (z := z) hP ht0 htL hzt
    have htV : t ∈ V (j, z) := ⟨⟨ht0.le, htL.le⟩, hzt.le⟩
    have hspanz := s21_visit_span_le (m := AH * s ((64 : ℝ) ^ j) z) ⟨t, htV⟩
      fun t₁ h₁ t₂ h₂ => hgood z hz t₁ h₁.1 t₂ h₂.1 h₁.2 h₂.2
    obtain ⟨hf0, hfL⟩ := hfar t ht hb j (hJW hjJ)
    have hz' : cubicalRadius (P t - z) < (64 : ℝ) ^ j / 2 := hz
    have hA : 3 * (64 : ℝ) ^ j < cubicalRadius (P 0 - z) := by
      have := s21_cubicalRadius_sub_le' (P t - z) (P 0 - z)
      rw [show P t - z - (P 0 - z) = P t - P 0 by abel] at this
      linarith
    have hB : 3 * (64 : ℝ) ^ j < cubicalRadius (P L - z) := by
      have := s21_cubicalRadius_sub_le' (P t - z) (P L - z)
      rw [show P t - z - (P L - z) = P t - P L by abel] at this
      linarith
    exact ⟨⟨(j, z), hjJ, hw, hspanz, hint.1.trans hint.2, hA, hB, t, ht, hb, hz'⟩, hint.1, hint.2⟩
  obtain ⟨F, hdisj, hsum⟩ := s21_visited_mass_of_goodTime_cover hL Bad hBad α β hαβ hcover
  refine ⟨F.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨i'.2.1, i'.2.2.1⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨i'.2.2.2.2.2.1, i'.2.2.2.2.2.2.1⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact i'.2.2.2.2.2.2.2
  · intro i hi i' hi' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hi'
    exact hdisj k hk k' hk' fun h => hne (by rw [h])
  · rw [Finset.sum_map]
    have hle : ∑ i ∈ F, (β i - α i) ≤ ∑ i ∈ F, AH * s ((64 : ℝ) ^ i.1.1) i.1.2 :=
      Finset.sum_le_sum fun i _ => i.2.2.2.1
    rw [← Finset.mul_sum] at hle
    rw [div_lt_iff₀ (by positivity)]
    change 7 * L < (∑ i ∈ F, s ((64 : ℝ) ^ i.1.1) i.1.2) * (48 * AH)
    nlinarith

/-- `s21_visited_mass_of_working_labels` recording, for each label, a good central time
whose point lies within `64^j/2` of the site. -/
theorem s21_visited_mass_of_working_labels_gt {d : ℕ} (K : Set (Space d))
    (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) {AH L : ℝ} (hAH : 0 < AH) (hL : 0 < L)
    (P : ℝ → Space d) (hP : ContinuousOn P (Icc 0 L)) (hPK : ∀ t, P t ∈ K)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal (L / 32))
    (W J : Set ℤ) (hWfin : W.Finite) (hJW : J ⊆ W) (hJcard : (1 / 4 : ℝ) * W.ncard < J.ncard)
    (hwork : ∀ x ∈ K, J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}.ncard)
    (hspan : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad →
      16 * {j ∈ W | ¬ SpanGood s AH P L (P t) ((64 : ℝ) ^ j)}.ncard ≤ W.ncard) :
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad ∧
        cubicalRadius (P t - i.2) < (64 : ℝ) ^ i.1 / 2) := by
  classical
  let V : ℤ × Space d → Set ℝ := fun i => s21VisitSet P L ((64 : ℝ) ^ i.1) i.2
  let ι := {i : ℤ × Space d // i.1 ∈ J ∧ Work i.2 i.1 ∧
    sSup (V i) - sInf (V i) ≤ AH * s ((64 : ℝ) ^ i.1) i.2 ∧ sInf (V i) < sSup (V i) ∧
    ∃ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad ∧ cubicalRadius (P t - i.2) < (64 : ℝ) ^ i.1 / 2}
  let α : ι → ℝ := fun i => sInf (V i.1)
  let β : ι → ℝ := fun i => sSup (V i.1)
  have hαβ : ∀ i : ι, α i < β i := fun i => i.2.2.2.2.1
  have hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∃ i : ι, α i < t ∧ t < β i := by
    intro t ht hb
    obtain ⟨j, hjJ, z, hz, hw, hgood⟩ := s21_working_label_at_goodTime s Work P (P t) W J
      hWfin hJW hJcard (hwork (P t) (hPK t)) (hspan t ht hb)
    have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    have hzt : cubicalRadius (P t - z) < 3 * (64 : ℝ) ^ j := by linarith
    have ht0 : 0 < t := by linarith [ht.1]
    have htL : t < L := by linarith [ht.2]
    have hint := s21_visit_interior (r := (64 : ℝ) ^ j) (z := z) hP ht0 htL hzt
    have htV : t ∈ V (j, z) := ⟨⟨ht0.le, htL.le⟩, hzt.le⟩
    have hspanz := s21_visit_span_le (m := AH * s ((64 : ℝ) ^ j) z) ⟨t, htV⟩
      fun t₁ h₁ t₂ h₂ => hgood z hz t₁ h₁.1 t₂ h₂.1 h₁.2 h₂.2
    exact ⟨⟨(j, z), hjJ, hw, hspanz, hint.1.trans hint.2, t, ht, hb, hz⟩, hint.1, hint.2⟩
  obtain ⟨F, hdisj, hsum⟩ := s21_visited_mass_of_goodTime_cover hL Bad hBad α β hαβ hcover
  refine ⟨F.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨i'.2.1, i'.2.2.1⟩
  · intro i hi i' hi' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hi'
    exact hdisj k hk k' hk' fun h => hne (by rw [h])
  · rw [Finset.sum_map]
    have hle : ∑ i ∈ F, (β i - α i) ≤ ∑ i ∈ F, AH * s ((64 : ℝ) ^ i.1.1) i.1.2 :=
      Finset.sum_le_sum fun i _ => i.2.2.2.1
    rw [← Finset.mul_sum] at hle
    rw [div_lt_iff₀ (by positivity)]
    change 7 * L < (∑ i ∈ F, s ((64 : ℝ) ^ i.1.1) i.1.2) * (48 * AH)
    nlinarith
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact i'.2.2.2.2.2

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_mass_of_working_labels_far
#print axioms PositiveQMetric.s21_far_of_modulus
#print axioms PositiveQMetric.s21_visited_mass_of_working_labels_goodTime
#print axioms PositiveQMetric.s21_visited_mass_of_working_labels_gt
