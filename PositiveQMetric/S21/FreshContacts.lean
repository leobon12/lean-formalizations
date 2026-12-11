import PositiveQMetric.S20.B_Inputs
import PositiveQMetric.S18.Constrained
import HigherDimLQGMetric.Metric.WeightedLength

/-!
# SV-21.11: fresh inactive contacts after earlier surgery

Theorem 13.46, paper p. 96–97, text lines 5094–5100 (SV-21.11 of the blueprint;
cross-blueprint finding XR-F14).

After finitely many replacements in other (disjoint) working regions, the
surviving target-support visits of the hybrid lie on unmodified chunks of the
original path `P`. Let `σ_in` be the original start time of the chunk containing
the first surviving visit and `σ_out` the end time of the chunk containing the
last one. Each is a global endpoint or an endpoint of an insertion in *another*
working region, so `P σ_in, P σ_out ∉ W` (the target working region).

XR-F14 asked for the gate implications of Proposition 13.42 for *any* fresh pair
of surviving arms. They follow from the **universal** chronological contract of
13.42 (`S20.ChronologicalContract`, quantified over every admissible path with
endpoints outside `W`) applied to the original path **restricted to
`[σ_in, σ_out]` and reparametrized on `[0,1]`**:

* the restriction is admissible for the pulled-back chronological measure
  (`s21_restrict_admissible`);
* a charged active interval of the restriction is one of the original path
  (`s21_restrict_active`), so the original inactive classification excludes it;
* hence the restriction satisfies the inactive alternative, which gives two
  actual original contacts in `[σ_in, σ_out]` bracketing every support visit
  there, with original canonical connection cost `< ε` in `W`
  (`s21_fresh_inactive_contacts`). Since they bracket the first and last
  support visits of `[σ_in, σ_out]`, they lie on the two surviving chunks.

No rectifiability of the hybrid and no inactive classification of the hybrid
is used. The only input is Proposition 13.42's contract (other section).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The affine map of `[0,1]` onto `[σ, σ']`. -/
def s21Affine (σ σ' u : ℝ) : ℝ := σ + u * (σ' - σ)

/-- Its inverse. -/
def s21AffineInv (σ σ' t : ℝ) : ℝ := (t - σ) / (σ' - σ)

/-- The pulled-back chronological measure of the restriction. -/
def s21RestrictMeasure (μ : Measure ℝ) (σ σ' : ℝ) : Measure ℝ :=
  (μ.restrict (Icc σ σ')).map (s21AffineInv σ σ')

section Affine
variable {σ σ' : ℝ}

theorem s21Affine_inv (h : σ < σ') (t : ℝ) : s21Affine σ σ' (s21AffineInv σ σ' t) = t := by
  unfold s21Affine s21AffineInv
  have hne : σ' - σ ≠ 0 := (sub_pos.mpr h).ne'
  rw [div_mul_cancel₀ _ hne]
  ring

theorem s21AffineInv_affine (h : σ < σ') (u : ℝ) : s21AffineInv σ σ' (s21Affine σ σ' u) = u := by
  unfold s21Affine s21AffineInv
  have : σ' - σ ≠ 0 := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem s21Affine_mono (h : σ < σ') {u v : ℝ} (huv : u ≤ v) :
    s21Affine σ σ' u ≤ s21Affine σ σ' v := by
  unfold s21Affine; nlinarith [sub_pos.mpr h]

theorem s21Affine_strictMono (h : σ < σ') {u v : ℝ} (huv : u < v) :
    s21Affine σ σ' u < s21Affine σ σ' v := by
  unfold s21Affine; nlinarith [sub_pos.mpr h]

theorem s21Affine_mem (h : σ < σ') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    s21Affine σ σ' u ∈ Icc σ σ' := by
  unfold s21Affine
  constructor <;> nlinarith [sub_pos.mpr h, hu.1, hu.2]

theorem s21AffineInv_mem (h : σ < σ') {t : ℝ} (ht : t ∈ Icc σ σ') :
    s21AffineInv σ σ' t ∈ Icc (0 : ℝ) 1 := by
  unfold s21AffineInv
  have hd : 0 < σ' - σ := sub_pos.mpr h
  constructor
  · exact div_nonneg (by linarith [ht.1]) hd.le
  · rw [div_le_one hd]; linarith [ht.2]

/-- Preimages of closed intervals under the inverse map. -/
theorem s21AffineInv_preimage_Icc (h : σ < σ') (a b : ℝ) :
    s21AffineInv σ σ' ⁻¹' Icc a b = Icc (s21Affine σ σ' a) (s21Affine σ σ' b) := by
  have hd : 0 < σ' - σ := sub_pos.mpr h
  ext t
  simp only [mem_preimage, mem_Icc, s21AffineInv, s21Affine]
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem s21Affine_image_Icc (h : σ < σ') {a b : ℝ} :
    s21Affine σ σ' '' Icc a b = Icc (s21Affine σ σ' a) (s21Affine σ σ' b) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s21Affine_mono h hu.1, s21Affine_mono h hu.2⟩
  · intro ht
    refine ⟨s21AffineInv σ σ' t, ?_, s21Affine_inv h t⟩
    rw [← mem_preimage, s21AffineInv_preimage_Icc h]
    exact ht

theorem s21AffineInv_measurable : Measurable (s21AffineInv σ σ') := by
  unfold s21AffineInv; fun_prop

/-- Intervals of the pulled-back measure are the original intervals. -/
theorem s21RestrictMeasure_Icc (μ : Measure ℝ) (h : σ < σ') {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    s21RestrictMeasure μ σ σ' (Icc a b) = μ (Icc (s21Affine σ σ' a) (s21Affine σ σ' b)) := by
  unfold s21RestrictMeasure
  rw [Measure.map_apply s21AffineInv_measurable measurableSet_Icc,
    Measure.restrict_apply (measurableSet_Icc.preimage s21AffineInv_measurable),
    s21AffineInv_preimage_Icc h]
  congr 1
  apply inter_eq_left.mpr
  apply Icc_subset_Icc
  · unfold s21Affine; nlinarith [sub_pos.mpr h]
  · unfold s21Affine; nlinarith [sub_pos.mpr h]

end Affine

/-- **Restriction preserves admissibility** (local weighted-length domination
by the chronological measure, finiteness, no atoms, support in `[0,1]`). -/
theorem s21_restrict_admissible {X : Type*} (D : ExtMetric X) (w : X → ℝ) (U : Set X)
    (P : ℝ → X) (μ : Measure ℝ) (hadm : S20.ChronologicalAdmissible D w U P μ)
    {σ σ' : ℝ} (hσ : 0 ≤ σ) (h : σ < σ') (hσ' : σ' ≤ 1) :
    S20.ChronologicalAdmissible D w U (P ∘ s21Affine σ σ') (s21RestrictMeasure μ σ σ') := by
  obtain ⟨hfin, hnull, hsupp, hdom⟩ := hadm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s21RestrictMeasure; infer_instance
  · refine ⟨fun u => ?_⟩
    unfold s21RestrictMeasure
    rw [Measure.map_apply s21AffineInv_measurable (measurableSet_singleton u)]
    have hpre : s21AffineInv σ σ' ⁻¹' {u} = {s21Affine σ σ' u} := by
      ext t
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · rintro rfl; exact (s21Affine_inv h t).symm
      · rintro rfl; exact s21AffineInv_affine h u
    rw [hpre]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton _).le) bot_le
  · unfold s21RestrictMeasure
    rw [Measure.map_apply s21AffineInv_measurable measurableSet_Icc.compl,
      Measure.restrict_apply (measurableSet_Icc.compl.preimage s21AffineInv_measurable),
      preimage_compl, s21AffineInv_preimage_Icc h]
    have h0 : s21Affine σ σ' 0 = σ := by simp [s21Affine]
    have h1 : s21Affine σ σ' 1 = σ' := by simp [s21Affine]
    rw [h0, h1, compl_inter_self, measure_empty]
  · intro a b ha hab hb hmaps
    have hφa : 0 ≤ s21Affine σ σ' a := hσ.trans (s21Affine_mem h ⟨ha, hab.trans hb⟩).1
    have hφb : s21Affine σ σ' b ≤ 1 := (s21Affine_mem h ⟨ha.trans hab, hb⟩).2.trans hσ'
    have hmaps' : MapsTo P (Icc (s21Affine σ σ' a) (s21Affine σ σ' b)) U := by
      intro t ht
      rw [← s21Affine_image_Icc h] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact hmaps hu
    have hlen : D.weightedLen w (P ∘ s21Affine σ σ') a b =
        D.weightedLen w P (s21Affine σ σ' a) (s21Affine σ σ' b) := by
      unfold ExtMetric.weightedLen
      exact HigherDimLQGMetric.weightedLength_comp_monotoneOn hab
        (by unfold s21Affine; fun_prop) (fun x _ y _ hxy => s21Affine_mono h hxy)
    rw [hlen, s21RestrictMeasure_Icc μ h ha hb]
    exact hdom _ _ hφa (s21Affine_mono h hab) hφb hmaps'

/-- **A charged active interval of the restriction is one of the original path.** -/
theorem s21_restrict_active {X : Type*} (E : ExtMetric X) (w : X → ℝ) (W : Set X)
    {c b : ℝ} (P : ℝ → X) (μ : Measure ℝ) {σ σ' : ℝ} (hσ : 0 ≤ σ) (h : σ < σ')
    (hσ' : σ' ≤ 1)
    (hact : S20.ActiveWithOwnCharge E w W c b (P ∘ s21Affine σ σ') (s21RestrictMeasure μ σ σ')) :
    S20.ActiveWithOwnCharge E w W c b P μ := by
  obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hshort, u, v, hau, huv, hvt, hmaps, hmass'⟩ := hact
  have hφ : ∀ x ∈ Icc (0 : ℝ) 1, s21Affine σ σ' x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨hσ.trans (s21Affine_mem h hx).1, (s21Affine_mem h hx).2.trans hσ'⟩
  rw [s21RestrictMeasure_Icc μ h ha ht] at hmass hshort
  rw [s21RestrictMeasure_Icc μ h (ha.trans hau) (hvt.trans ht)] at hmass'
  refine ⟨s21Affine σ σ' a, s21Affine σ σ' t, (hφ a ⟨ha, hat.le.trans ht⟩).1,
    s21Affine_strictMono h hat, (hφ t ⟨ha.trans hat.le, ht⟩).2, haW, htW, hmass, hshort,
    s21Affine σ σ' u, s21Affine σ σ' v, s21Affine_mono h hau, s21Affine_mono h huv,
    s21Affine_mono h hvt, ?_, hmass'⟩
  intro x hx
  rw [← s21Affine_image_Icc h] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hmaps hy

/-- **SV-21.11 (fresh inactive contacts).** Let `P` be the original discounted
competitor path (admissible for its chronological measure `μ`) on which the
target label is inactive, i.e. has no charged active interval. Let
`[σ, σ']` be the original time span from the start of the surviving chunk
containing the first surviving support visit to the end of the chunk
containing the last one, with `P σ, P σ' ∉ W`. Then there are two actual
original contacts `σ ≤ α < β ≤ σ'` in `W`, bracketing every support visit of
`P` in `[σ, σ']`, with original canonical connection cost `E(P α, P β; W) < ε`.
The only input is the universal contract of Proposition 13.42. -/
theorem s21_fresh_inactive_contacts {X : Type*} [TopologicalSpace X]
    (E D : ExtMetric X) (w f : X → ℝ) (U W : Set X) {c b ε : ℝ}
    (hcontract : S20.ChronologicalContract E D w f U W c b ε)
    (P : ℝ → X) (μ : Measure ℝ) (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible D w U P μ)
    (hinactive : ¬ S20.ActiveWithOwnCharge E w W c b P μ)
    {σ σ' : ℝ} (hσ : 0 ≤ σ) (h : σ < σ') (hσ' : σ' ≤ 1)
    (hσW : P σ ∉ W) (hσ'W : P σ' ∉ W) (hvis : ∃ s ∈ Icc σ σ', 0 < f (P s)) :
    ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧ ∃ hα : P α ∈ W, ∃ hβ : P β ∈ W,
      (∀ s ∈ Icc σ σ', 0 < f (P s) → s ∈ Icc α β) ∧
      E.internal W (⟨P α, hα⟩, ⟨P β, hβ⟩) < ENNReal.ofReal ε := by
  set Q := P ∘ s21Affine σ σ' with hQ
  have hQc : ContinuousOn Q (Icc 0 1) :=
    hP.comp (by unfold s21Affine; fun_prop) (fun u hu =>
      ⟨hσ.trans (s21Affine_mem h hu).1, (s21Affine_mem h hu).2.trans hσ'⟩)
  have h0 : s21Affine σ σ' 0 = σ := by simp [s21Affine]
  have h1 : s21Affine σ σ' 1 = σ' := by simp [s21Affine]
  have hQ0 : Q 0 ∉ W := by simp only [hQ, Function.comp, h0]; exact hσW
  have hQ1 : Q 1 ∉ W := by simp only [hQ, Function.comp, h1]; exact hσ'W
  have hQvis : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (Q s) := by
    obtain ⟨s, hs, hfs⟩ := hvis
    refine ⟨s21AffineInv σ σ' s, s21AffineInv_mem h hs, ?_⟩
    simp only [hQ, Function.comp, s21Affine_inv h]
    exact hfs
  rcases hcontract Q (s21RestrictMeasure μ σ σ') hQc (s21_restrict_admissible D w U P μ hadm hσ h hσ')
      hQ0 hQ1 hQvis with hact | hinact
  · exact absurd (s21_restrict_active E w W P μ hσ h hσ' hact) hinactive
  · obtain ⟨a, t, ha, hat, ht, haW, htW, hbr, hcost⟩ := hinact
    refine ⟨s21Affine σ σ' a, s21Affine σ σ' t, ?_, s21Affine_strictMono h hat, ?_,
      haW, htW, ?_, hcost⟩
    · exact (s21Affine_mem h ⟨ha, hat.le.trans ht⟩).1
    · exact (s21Affine_mem h ⟨ha.trans hat.le, ht⟩).2
    · intro s hs hfs
      have hs' := s21AffineInv_mem h hs
      have hfs' : 0 < f (Q (s21AffineInv σ σ' s)) := by
        simp only [hQ, Function.comp, s21Affine_inv h]; exact hfs
      have hin := hbr _ hs' hfs'
      rw [← s21Affine_inv h s]
      exact ⟨s21Affine_mono h hin.1, s21Affine_mono h hin.2⟩

/-- **SV-21.11, the replacement curve.** In the situation of
`s21_fresh_inactive_contacts`, there is an actual canonical curve `γ` inside
`W` from `P α` to `P β` with `E`-length `< ε`; if finite canonical curves are
ambient-continuous (Lemma 13.1 for the canonical metric, `hcont`), `γ` is
also ambient-continuous. This is the curve inserted when the current hybrid
interval between the two surviving contacts is deleted. -/
theorem s21_fresh_inactive_curve {X : Type*} [TopologicalSpace X]
    (E D : ExtMetric X) (w f : X → ℝ) (U W : Set X) {c b ε : ℝ}
    (hcontract : S20.ChronologicalContract E D w f U W c b ε)
    (P : ℝ → X) (μ : Measure ℝ) (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible D w U P μ)
    (hinactive : ¬ S20.ActiveWithOwnCharge E w W c b P μ)
    (hcont : ∀ (γ : ℝ → X) (a e : ℝ), E.IsCurve γ a e → E.len γ a e < ⊤ →
      ContinuousOn γ (Icc a e))
    {σ σ' : ℝ} (hσ : 0 ≤ σ) (h : σ < σ') (hσ' : σ' ≤ 1)
    (hσW : P σ ∉ W) (hσ'W : P σ' ∉ W) (hvis : ∃ s ∈ Icc σ σ', 0 < f (P s)) :
    ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧
      (∀ s ∈ Icc σ σ', 0 < f (P s) → s ∈ Icc α β) ∧
      ∃ (γ : ℝ → X) (a e : ℝ), E.IsCurve γ a e ∧ ContinuousOn γ (Icc a e) ∧
        MapsTo γ (Icc a e) W ∧ γ a = P α ∧ γ e = P β ∧ E.len γ a e < ENNReal.ofReal ε := by
  obtain ⟨α, β, hσα, hαβ, hβσ', hα, hβ, hbr, hcost⟩ :=
    s21_fresh_inactive_contacts E D w f U W hcontract P μ hP hadm hinactive hσ h hσ' hσW hσ'W hvis
  obtain ⟨γ, a, e, hγ, hγW, hγa, hγe, hlen⟩ :=
    exists_constrained_curve_lt E W (⟨P α, hα⟩, ⟨P β, hβ⟩) hcost
  exact ⟨α, β, hσα, hαβ, hβσ', hbr, γ, a, e, hγ,
    hcont γ a e hγ (hlen.trans ENNReal.ofReal_lt_top), hγW, hγa, hγe, hlen⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21RestrictMeasure_Icc
#print axioms PositiveQMetric.s21_restrict_admissible
#print axioms PositiveQMetric.s21_restrict_active
#print axioms PositiveQMetric.s21_fresh_inactive_contacts
#print axioms PositiveQMetric.s21_fresh_inactive_curve
