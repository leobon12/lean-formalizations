import QuantumZipper.Proofs.Complex.JSPorousHit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# SV-19.18: chronological first/last visits and untouched shell arms

Lemma 13.37, paper p. 88, text lines 4657–4685. The radial coordinate here
is the coordinate maximum norm of a Euclidean-continuous chronological path.
The lemmas are stated for an arbitrary continuous real radial function, so
the time measure is never confused with spatial occupation measure.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-19.18: the first-to-last collector interval. The endpoints are true
boundary hits and every collector visit belongs to this interval. -/
theorem s19_exists_collector_interval {f : ℝ → ℝ} {T R : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (h0 : R < f 0) (hEnd : R < f T)
    (hvisit : ∃ t ∈ Icc 0 T, f t ≤ R) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < T ∧ f a = R ∧ f b = R ∧
      ∀ t ∈ Icc 0 T, f t ≤ R → t ∈ Icc a b := by
  obtain ⟨a, ha, hae, _, hafirst⟩ := QuantumZipper.JS.exists_firstHit hT hf.neg
    (show -f 0 < -R by linarith)
    (by obtain ⟨t, ht, hft⟩ := hvisit; exact ⟨t, ht, neg_le_neg hft⟩)
  have hrev : ContinuousOn (fun t => -f (T - t)) (Icc 0 T) :=
    hf.neg.comp (continuous_const.sub continuous_id).continuousOn
      (by intro t ht; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨b', hb', hbe, _, hbfirst⟩ := QuantumZipper.JS.exists_firstHit hT hrev
    (show -f (T - 0) < -R by simpa using neg_lt_neg hEnd)
    (by
      obtain ⟨t, ht, hft⟩ := hvisit
      refine ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simpa using neg_le_neg hft)
  let b := T - b'
  have hb : b ∈ Icc 0 T := ⟨by dsimp [b]; linarith [hb'.2], by dsimp [b]; linarith [hb'.1]⟩
  have hfa : f a = R := by change -f a = -R at hae; linarith
  have hfb : f b = R := by dsimp [b]; linarith [hbe]
  have hat : 0 < a := lt_of_le_of_ne ha.1 (by intro he; rw [← he] at hfa; linarith)
  have hbt : b < T := lt_of_le_of_ne hb.2 (by intro he; rw [he] at hfb; linarith)
  have hab : a ≤ b := hafirst b hb (by change -R ≤ -f b; rw [hfb])
  refine ⟨a, b, hat, hab, hbt, hfa, hfb, ?_⟩
  intro t ht hft
  refine ⟨hafirst t ht (neg_le_neg hft), ?_⟩
  have h := hbfirst (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (by simpa using neg_le_neg hft)
  dsimp [b]
  linarith

/-- SV-19.18: use the last outer hit before the first inner visit and the
first outer hit after the last inner visit. The interiors of both arms lie
strictly in the hollow shell, including when the path revisits its boundary. -/
theorem s19_exists_untouched_shell_arms {f : ℝ → ℝ} {T R S a b : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hRS : R < S)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (hfa : f a = R) (hfb : f b = R)
    (h0 : S < f 0) (hEnd : S < f T)
    (hcollector : ∀ t ∈ Icc 0 T, f t ≤ R → t ∈ Icc a b) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < a ∧ b < v ∧ v ≤ T ∧ f u = S ∧ f v = S ∧
      (∀ t ∈ Ioo u a, R < f t ∧ f t < S) ∧
      (∀ t ∈ Ioo b v, R < f t ∧ f t < S) := by
  have haT : a ≤ T := hab.trans hb.le
  obtain ⟨u, hu, hue, huafter⟩ := QuantumZipper.JS.exists_lastHit ha.le
    (hf.neg.mono (Icc_subset_Icc le_rfl haT))
    (show -f 0 < -S by linarith) (show -S < -f a by rw [hfa]; linarith)
  have hfu : f u = S := by change -f u = -S at hue; linarith
  have hua : u < a := lt_of_le_of_ne hu.2 (by intro he; rw [he, hfa] at hfu; linarith)
  have hrev : ContinuousOn (fun t => -f (T - t)) (Icc 0 (T - b)) :=
    hf.neg.comp (continuous_const.sub continuous_id).continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2])
  obtain ⟨v', hv', hve, hvafter⟩ := QuantumZipper.JS.exists_lastHit
    (show 0 ≤ T - b by linarith) hrev
    (show -f (T - 0) < -S by simpa using neg_lt_neg hEnd)
    (show -S < -f (T - (T - b)) by simpa [hfb] using neg_lt_neg hRS)
  let v := T - v'
  have hfv : f v = S := by dsimp [v]; linarith [hve]
  have hvT : v ≤ T := by dsimp [v]; linarith [hv'.1]
  have hbv : b < v := by
    have hle : b ≤ v := by dsimp [v]; linarith [hv'.2]
    apply lt_of_le_of_ne hle
    intro he
    rw [← he, hfb] at hfv
    linarith
  refine ⟨u, v, hu.1, hua, hbv, hvT, hfu, hfv, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 ≤ t := hu.1.trans ht.1.le
    have htT : t ≤ T := ht.2.le.trans haT
    constructor
    · by_contra hn
      have hh := (hcollector t ⟨ht0, htT⟩ (not_lt.mp hn)).1
      linarith [ht.2]
    · have hh := huafter t ⟨ht0, ht.2.le⟩ ht.1
      change -S < -f t at hh
      linarith
  · intro t ht
    have ht0 : 0 ≤ t := (ha.le.trans hab).trans ht.1.le
    have htT : t ≤ T := ht.2.le.trans hvT
    constructor
    · by_contra hn
      have hh := (hcollector t ⟨ht0, htT⟩ (not_lt.mp hn)).2
      linarith [ht.1]
    · have hh := hvafter (T - t) ⟨by linarith, by linarith [ht.1]⟩
        (by dsimp [v] at ht; linarith [ht.2])
      simp only [sub_sub_cancel] at hh
      linarith

/-- Selected contacts on the two untouched arms bracket every collector
visit. The resulting mass inequality holds for any chronological measure. -/
theorem s19_selected_contacts_bracket_collector
    (μ : Measure ℝ) {f : ℝ → ℝ} {T R a b u v tminus tplus : ℝ}
    (hcollector : ∀ t ∈ Icc 0 T, f t ≤ R → t ∈ Icc a b)
    (hminus : tminus ∈ Icc u a) (hplus : tplus ∈ Icc b v) :
    μ (Icc a b) ≤ μ (Icc tminus tplus) ∧
      ∀ t ∈ Icc 0 T, f t ≤ R → t ∈ Icc tminus tplus := by
  have hsub : Icc a b ⊆ Icc tminus tplus := Icc_subset_Icc hminus.2 hplus.1
  exact ⟨measure_mono hsub, fun t ht hft => hsub (hcollector t ht hft)⟩

private theorem atomless_measure_Icc_add (μ : Measure ℝ) [NullSingletonClass μ]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    μ (Icc a b) + μ (Icc b c) = μ (Icc a c) := by
  have hd : Disjoint (Icc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1
  rw [← Icc_union_Ioc_eq_Icc hab hbc, measure_union hd measurableSet_Ioc,
    measure_congr (Ioc_ae_eq_Icc (μ := μ))]

/-- SV-19.18: the two untouched arm masses plus the inner collector span
are bounded by the outer span. This avoids subtraction of infinite values
and only uses the absence of atoms at chronological contact times. -/
theorem s19_shell_arm_mass_bound (μ : Measure ℝ) [NullSingletonClass μ]
    {a' u a b v b' : ℝ}
    (ha'u : a' ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hvb' : v ≤ b') :
    μ (Icc u a) + μ (Icc b v) + μ (Icc a b) ≤ μ (Icc a' b') := by
  have hsplit : μ (Icc a' a) + μ (Icc a b) + μ (Icc b b') = μ (Icc a' b') := by
    rw [atomless_measure_Icc_add μ (ha'u.trans hua) hab,
      atomless_measure_Icc_add μ ((ha'u.trans hua).trans hab) (hbv.trans hvb')]
  calc
    μ (Icc u a) + μ (Icc b v) + μ (Icc a b) ≤
        μ (Icc a' a) + μ (Icc b b') + μ (Icc a b) :=
      add_le_add (add_le_add
        (measure_mono (Icc_subset_Icc ha'u le_rfl))
        (measure_mono (Icc_subset_Icc le_rfl hvb'))) le_rfl
    _ = μ (Icc a' a) + μ (Icc a b) + μ (Icc b b') := by ac_rfl
    _ = μ (Icc a' b') := hsplit

/-- SV-19.18: construct all chronological collectors and untouched shell
arms on the same path. Selected contacts are quantified after this construction.
The source's D-arclength condition then substitutes actual D lengths for
the two displayed arm masses, without imposing any D length on the rest of
the hybrid curve. -/
theorem s19_exists_nested_collector_shells
    (μ : Measure ℝ) [NullSingletonClass μ]
    {f : ℝ → ℝ} {T rinf : ℝ} (r : ℕ → ℝ)
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hr : StrictMono r) (hrinf : ∀ j, r j < rinf)
    (h0 : rinf < f 0) (hEnd : rinf < f T)
    (hvisit : ∃ t ∈ Icc 0 T, f t ≤ r 0) :
    ∃ a b u v : ℕ → ℝ,
      (∀ j, 0 ≤ u j ∧ u j < a j ∧ a j ≤ b j ∧ b j < v j ∧ v j ≤ T ∧
        f (a j) = r j ∧ f (b j) = r j ∧
        f (u j) = r (j + 1) ∧ f (v j) = r (j + 1) ∧
        (∀ t ∈ Ioo (u j) (a j), r j < f t ∧ f t < r (j + 1)) ∧
        (∀ t ∈ Ioo (b j) (v j), r j < f t ∧ f t < r (j + 1)) ∧
        ∀ t ∈ Icc 0 T, f t ≤ r j → t ∈ Icc (a j) (b j)) ∧
      (∀ j, Icc (a j) (b j) ⊆ Icc (a (j + 1)) (b (j + 1))) ∧
      (∀ j, μ (Icc (u j) (a j)) + μ (Icc (b j) (v j)) + μ (Icc (a j) (b j)) ≤
        μ (Icc (a (j + 1)) (b (j + 1)))) ∧
      (∀ j, μ (Icc (a j) (b j)) ≤ μ (Icc 0 T)) ∧
      ∀ j tminus tplus, tminus ∈ Icc (u j) (a j) → tplus ∈ Icc (b j) (v j) →
        μ (Icc (a j) (b j)) ≤ μ (Icc tminus tplus) ∧
        ∀ t ∈ Icc 0 T, f t ≤ r 0 → t ∈ Icc tminus tplus := by
  have hinner (j : ℕ) : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < T ∧
      f a = r j ∧ f b = r j ∧ ∀ t ∈ Icc 0 T, f t ≤ r j → t ∈ Icc a b := by
    apply s19_exists_collector_interval hT hf ((hrinf j).trans h0) ((hrinf j).trans hEnd)
    obtain ⟨t, ht, hft⟩ := hvisit
    exact ⟨t, ht, hft.trans (hr.monotone (Nat.zero_le j))⟩
  choose a b ha hab hb hfa hfb hcollector using hinner
  have harma (j : ℕ) := s19_exists_untouched_shell_arms hf (hr (Nat.lt_succ_self j))
    (ha j) (hab j) (hb j) (hfa j) (hfb j)
    ((hrinf (j + 1)).trans h0) ((hrinf (j + 1)).trans hEnd) (hcollector j)
  choose u v hu hua hbv hv hfu hfv hin hout using harma
  have haT (j : ℕ) : a j ≤ T := (hab j).trans (hb j).le
  have hb0 (j : ℕ) : 0 ≤ b j := (ha j).le.trans (hab j)
  have hnest (j : ℕ) : a (j + 1) ≤ a j ∧ b j ≤ b (j + 1) := by
    constructor
    · exact (hcollector (j + 1) (a j) ⟨(ha j).le, haT j⟩
        (by rw [hfa j]; exact (hr (Nat.lt_succ_self j)).le)).1
    · exact (hcollector (j + 1) (b j) ⟨hb0 j, (hb j).le⟩
        (by rw [hfb j]; exact (hr (Nat.lt_succ_self j)).le)).2
  have huouter (j : ℕ) : a (j + 1) ≤ u j :=
    (hcollector (j + 1) (u j) ⟨hu j, (hua j).le.trans (haT j)⟩ (by rw [hfu j])).1
  have hvouter (j : ℕ) : v j ≤ b (j + 1) :=
    (hcollector (j + 1) (v j) ⟨(hb0 j).trans (hbv j).le, hv j⟩ (by rw [hfv j])).2
  refine ⟨a, b, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hu j, hua j, hab j, hbv j, hv j, hfa j, hfb j, hfu j, hfv j,
      hin j, hout j, hcollector j⟩
  · intro j
    exact Icc_subset_Icc (hnest j).1 (hnest j).2
  · intro j
    exact s19_shell_arm_mass_bound μ (huouter j) (hua j).le (hab j) (hbv j).le (hvouter j)
  · intro j
    exact measure_mono (Icc_subset_Icc (ha j).le (hb j).le)
  · intro j tminus tplus hminus hplus
    have hh := s19_selected_contacts_bracket_collector μ (hcollector j) hminus hplus
    exact ⟨hh.1, fun t ht hft => hh.2 t ht (hft.trans (hr.monotone (Nat.zero_le j)))⟩

#print axioms s19_exists_collector_interval
#print axioms s19_exists_untouched_shell_arms
#print axioms s19_selected_contacts_bracket_collector
#print axioms s19_shell_arm_mass_bound
#print axioms s19_exists_nested_collector_shells

end PositiveQMetric
