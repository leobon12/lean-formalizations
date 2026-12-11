import PositiveQMetric.S21.VisitedMass
import PositiveQMetric.S21.UniformWitness
import PositiveQMetric.S18.NormalizedExit

/-!
# SV-21.9: working labels cover the good central times

Theorem 13.46, paper p. 96 (blueprint SV-21.9, "Intersect the local
profile-success levels, crossing lower bounds and the good-time span-envelope
levels. The common 2.9 environment supplies enough nested annuli at every good
point … Sum covering interval lengths bounded by `A s_i`"). Deterministic part:

* `s21VisitSet`: the visit times of the closed cube of radius `3r` about `z`;
* `s21_visit_span_le`: a pairwise span bound gives `sup − inf ≤ m`;
* `s21_visit_interior`: a visit strictly inside the cube at an interior time
  lies strictly between the first and the last visit;
* `s21_working_label_at_goodTime`: Lemma 2.9's half-density of working levels at
  the point `P t` and SV-21.3's `15/16` span-envelope density at the good time
  `t` give a level `j` and a working site `z` near `P t` whose `3·64^j`-cube has
  visit span `≤ A_H s_{64^j}(z)`;
* `s21_visited_mass_of_working_labels`: hence (with the bad set of SV-21.2 of
  measure `≤ L/32`) a finite family of working labels with pairwise disjoint
  visit intervals and total unit mass `> 7L/(48 A_H)`.

The working predicate `Work` is arbitrary: it is the local profile-success event
whose Lemma 2.9 concentration is S18's `S18WorkingLabelConcentrationInput`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The visit times of the closed cube `{ρ(· - z) ≤ 3r}` on `[0, L]`. -/
def s21VisitSet {d : ℕ} (P : ℝ → Space d) (L r : ℝ) (z : Space d) : Set ℝ :=
  {τ | τ ∈ Icc 0 L ∧ cubicalRadius (P τ - z) ≤ 3 * r}

theorem s21_visit_span_le {d : ℕ} {P : ℝ → Space d} {L r m : ℝ} {z : Space d}
    (hne : (s21VisitSet P L r z).Nonempty)
    (hspan : ∀ t₁ ∈ s21VisitSet P L r z, ∀ t₂ ∈ s21VisitSet P L r z, t₂ - t₁ ≤ m) :
    sSup (s21VisitSet P L r z) - sInf (s21VisitSet P L r z) ≤ m := by
  have h : sSup (s21VisitSet P L r z) ≤ sInf (s21VisitSet P L r z) + m := by
    refine csSup_le hne fun t₂ h₂ => ?_
    have : t₂ - m ≤ sInf (s21VisitSet P L r z) :=
      le_csInf hne fun t₁ h₁ => by linarith [hspan t₁ h₁ t₂ h₂]
    linarith
  linarith

theorem s21_visit_interior {d : ℕ} {P : ℝ → Space d} {L r t : ℝ} {z : Space d}
    (hP : ContinuousOn P (Icc 0 L)) (ht0 : 0 < t) (htL : t < L)
    (hin : cubicalRadius (P t - z) < 3 * r) :
    sInf (s21VisitSet P L r z) < t ∧ t < sSup (s21VisitSet P L r z) := by
  have hbddA : BddAbove (s21VisitSet P L r z) := ⟨L, fun τ h => h.1.2⟩
  have hbddB : BddBelow (s21VisitSet P L r z) := ⟨0, fun τ h => h.1.1⟩
  have hf : ContinuousWithinAt (fun τ => cubicalRadius (P τ - z)) (Icc 0 L) t :=
    ((continuous_cubicalRadius.comp (continuous_sub_right z)).comp_continuousOn hP)
      t ⟨ht0.le, htL.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf
    (3 * r - cubicalRadius (P t - z)) (by linarith)
  have hvis (τ : ℝ) (hτ : τ ∈ Icc 0 L) (hd : |τ - t| < δ) : τ ∈ s21VisitSet P L r z := by
    refine ⟨hτ, ?_⟩
    have h := hball hτ (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).2
    linarith
  set ε := min (δ / 2) (min (t / 2) ((L - t) / 2)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (L - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · have hm : t - ε ∈ s21VisitSet P L r z :=
      hvis _ ⟨by linarith, by linarith⟩ (by rw [abs_lt]; constructor <;> linarith)
    exact (csInf_le hbddB hm).trans_lt (by linarith)
  · have hm : t + ε ∈ s21VisitSet P L r z :=
      hvis _ ⟨by linarith, by linarith⟩ (by rw [abs_lt]; constructor <;> linarith)
    exact (by linarith : t < t + ε).trans_le (le_csSup hbddA hm)

/-- **A working label at a good time** (the counting step of SV-21.5/SV-21.9). -/
theorem s21_working_label_at_goodTime {d : ℕ} (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) {AH L : ℝ} (P : ℝ → Space d) (x : Space d)
    (W J : Set ℤ) (hWfin : W.Finite) (hJW : J ⊆ W) (hJcard : (1 / 4 : ℝ) * W.ncard < J.ncard)
    (hwork : J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
      Work z j}.ncard)
    (hspan : 16 * {j ∈ W | ¬ SpanGood s AH P L x ((64 : ℝ) ^ j)}.ncard ≤ W.ncard) :
    ∃ j ∈ J, ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j ∧
      SpanGood s AH P L x ((64 : ℝ) ^ j) := by
  set G₁ := {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}
  set G₂ := {j ∈ W | ¬ SpanGood s AH P L x ((64 : ℝ) ^ j)}
  have hG₂fin : G₂.Finite := hWfin.subset fun j hj => hj.1
  have hlt : G₂.ncard < G₁.ncard := by
    have h1 : (J.ncard : ℝ) ≤ 2 * (G₁.ncard : ℝ) := by exact_mod_cast hwork
    have h2 : 16 * (G₂.ncard : ℝ) ≤ (W.ncard : ℝ) := by exact_mod_cast hspan
    have h3 : (0 : ℝ) ≤ W.ncard := Nat.cast_nonneg _
    have : (G₂.ncard : ℝ) < (G₁.ncard : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨j, hj₁, hj₂⟩ := Set.not_subset.mp fun hsub =>
    absurd (Set.ncard_le_ncard hsub hG₂fin) (not_le.mpr hlt)
  obtain ⟨hjJ, z, hz, hw⟩ := hj₁
  refine ⟨j, hjJ, z, hz, hw, ?_⟩
  by_contra hbad
  exact hj₂ ⟨hJW hjJ, hbad⟩

/-- **SV-21.9, visited mass from the working-label environment.** -/
theorem s21_visited_mass_of_working_labels {d : ℕ} (K : Set (Space d))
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
      7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 := by
  classical
  let V : ℤ × Space d → Set ℝ := fun i => s21VisitSet P L ((64 : ℝ) ^ i.1) i.2
  let ι := {i : ℤ × Space d // i.1 ∈ J ∧ Work i.2 i.1 ∧
    sSup (V i) - sInf (V i) ≤ AH * s ((64 : ℝ) ^ i.1) i.2 ∧ sInf (V i) < sSup (V i)}
  let α : ι → ℝ := fun i => sInf (V i.1)
  let β : ι → ℝ := fun i => sSup (V i.1)
  have hαβ : ∀ i : ι, α i < β i := fun i => i.2.2.2.2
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
    exact ⟨⟨(j, z), hjJ, hw, hspanz, hint.1.trans hint.2⟩, hint.1, hint.2⟩
  obtain ⟨F, hdisj, hsum⟩ := s21_visited_mass_of_goodTime_cover hL Bad hBad α β hαβ hcover
  refine ⟨F.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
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

/-- SV-21.9's visited-mass property of one realization at radius `R`: every
unit-speed, Euclidean-continuous constrained competitor geodesic in `K_{0,R}`
whose non-good times (SV-21.2, `α = C/2`) have measure `≤ L/32` carries a finite
family of working labels with pairwise disjoint visit intervals and total unit
mass `> 7L/(48 A_H)`. -/
def S21VisitedMassProperty {d : ℕ} (A B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C AH : ℝ) (J : Set ℤ) : Prop :=
  ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), 0 < L →
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
    volume {t | ¬ S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t} ≤
      ENNReal.ofReal (L / 32) →
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2

/-- **SV-21.9's environment event**: Lemma 2.9's working-label concentration
(S18's named input `S18WorkingLabelConcentrationInput`, applied to the local
profile-success events `Work`) and SV-21.3's good-time span envelope give the
visited-mass property outside probability `Cw e^{-aw|J|} + Cs e^{-as|Win|}`, for
every set `J` of admissible window levels of density `> 1/4`. -/
theorem s21_visited_mass_environment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) {C AH : ℝ} (hAH : 0 < AH)
    (hworkI : S18WorkingLabelConcentrationInput P Work G)
    (hspanI : S21GoodTimeSpanEnvelope P D E s C AH) :
    ∃ Cw aw Cs as : ℝ, 0 < aw ∧ 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
      ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
        P {ω | ¬ S21VisitedMassProperty (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J} ≤
          ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard)) +
            ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)) := by
  obtain ⟨Cw, aw, haw, hW⟩ := hworkI
  obtain ⟨Cs, as, has, hS⟩ := hspanI
  refine ⟨Cw, aw, Cs, as, haw, has, ?_⟩
  intro R hR ε hε0 hε1 J hJW hJG hJcard
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 hR
  set F₁ := {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
    J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
      Work ω z j}.ncard}
  set F₂ := {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc 0 L, S21GoodTime (E ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
        16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard}
  have hsub : {ω | ¬ S21VisitedMassProperty (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J}
      ⊆ F₁ ∪ F₂ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨h₁, h₂⟩ := hnot
    have hwork : ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          Work ω z j}.ncard := by
      by_contra h; exact h₁ h
    have hspan : ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, S21GoodTime (E ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
          16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
            ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
              ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := by
      by_contra h; exact h₂ h
    apply hω
    intro L Q hL hgeo hunit hcont hBad
    exact s21_visited_mass_of_working_labels (cappedConstraint (0 : Space d) R)
      (fun r z => s r z ω) (Work ω) hAH hL (fun t => (Q t : Space d)) hcont (fun t => (Q t).2)
      _ hBad (HigherDimLQGMetric.scaleWin ε R) J hWfin hJW hJcard hwork
      (fun t ht hgood => hspan L Q hgeo hunit t
        ⟨by linarith [ht.1, hL], by linarith [ht.2, hL]⟩ (not_not.mp hgood))
  calc P {ω | ¬ S21VisitedMassProperty (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J}
      ≤ P (F₁ ∪ F₂) := measure_mono hsub
    _ ≤ P F₁ + P F₂ := measure_union_le _ _
    _ ≤ _ := add_le_add (hW R hR ε hε0 hε1 J hJW hJG) (hS R hR ε hε0 hε1)

end PositiveQMetric

#print axioms PositiveQMetric.s21_visit_span_le
#print axioms PositiveQMetric.s21_visit_interior
#print axioms PositiveQMetric.s21_working_label_at_goodTime
#print axioms PositiveQMetric.s21_visited_mass_of_working_labels
#print axioms PositiveQMetric.s21_visited_mass_environment
