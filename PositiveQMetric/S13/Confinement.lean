import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Appendix.B1

/-!
# Confinement from sparse escape barriers

Blueprint SV-13.8, paper Lemma 13.1, text lines 2797–2807. The radial
coordinate may be any continuous nonnegative compact exhaustion, in particular
the cubical radius. The argument uses closed compact preimages and Lemma B.1
before asserting ambient continuity of curves. The planar proof template is
`SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped ENNReal

namespace PositiveQMetric.S13
variable {X : Type*} [MetricSpace X]

theorem isClosed_pt_image (D : LSCMetric X) {K : Set X} (hK : IsCompact K) :
    IsClosed (D.toExtMetric.pt '' K) := by
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  have hxK : ∀ n, D.toExtMetric.val (x n) ∈ K := by
    intro n
    obtain ⟨z, hz, hzx⟩ := hx n
    rw [← hzx]
    exact hz
  obtain ⟨y, hyK, φ, hφ, hyφ⟩ := hK.tendsto_subseq hxK
  have hpφ : Tendsto (fun n => D.toExtMetric.pt (D.toExtMetric.val (x (φ n)))) atTop (𝓝 (D.toExtMetric.pt (D.toExtMetric.val p))) :=
    hp.comp hφ.tendsto_atTop
  have hyp : y = D.toExtMetric.val p := D.eq_of_ambient_and_metric_limits hyφ hpφ
  exact ⟨y, hyK, hyp⟩

/-- On an ambient compact set, the map from metric points to ambient points is continuous. -/
theorem continuousOn_forget (D : LSCMetric X) {K : Set X} (hK : IsCompact K) :
    ContinuousOn (D.toExtMetric.val) (D.toExtMetric.pt '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨D.toExtMetric.pt '' (t ∩ K), isClosed_pt_image D (hK.inter_left ht), ?_⟩
  ext z
  constructor
  · rintro ⟨hzt, w, hwK, rfl⟩
    exact ⟨⟨w, ⟨hzt, hwK⟩, rfl⟩, ⟨w, hwK, rfl⟩⟩
  · rintro ⟨⟨w, ⟨hwt, hwK⟩, rfl⟩, -⟩
    exact ⟨hwt, ⟨w, hwK, rfl⟩⟩

/-- **T0.** A `D`-curve whose trace lies in a Euclidean-compact set is Euclidean-continuous. -/
theorem continuousOn_of_mapsTo_compact (D : LSCMetric X) {P : ℝ → X} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) {K : Set X} (hK : IsCompact K) (hPK : ∀ t ∈ Icc a b, P t ∈ K) :
    ContinuousOn P (Icc a b) := by
  have hmaps : MapsTo (D.toExtMetric.pt ∘ P) (Icc a b) (D.toExtMetric.pt '' K) := fun t ht => ⟨P t, hPK t ht, rfl⟩
  exact (continuousOn_forget D hK).comp hP.2 hmaps

theorem exists_radius_of_not_isBounded (D : LSCMetric X) {P : ℝ → X} {a b : ℝ}
    (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hcompact : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (hP : D.toExtMetric.IsCurve P a b) (hunb : ¬ Bornology.IsBounded (P '' Icc a b)) :
    ∃ R₀ : ℝ, ∀ ρ : ℝ, R₀ ≤ ρ → ∃ t ∈ Icc a b, f (P t) = ρ := by
  by_contra hcon
  push Not at hcon
  choose rad hrad homit using hcon
  let ρ : ℕ → ℝ := fun k => Nat.rec (rad 0) (fun _ r => rad (r + 1)) k
  have hρ0 : ρ 0 = rad 0 := rfl
  have hρs : ∀ k, ρ (k + 1) = rad (ρ k + 1) := fun k => rfl
  have hρ_succ : ∀ k, ρ k + 1 ≤ ρ (k + 1) := fun k => by rw [hρs]; exact hrad _
  have hρ_ge : ∀ k : ℕ, (k : ℝ) ≤ ρ k := by
    intro k
    induction k with
    | zero => simpa [hρ0] using hrad 0
    | succ k ih => push_cast; linarith [hρ_succ k]
  have hρ_mono : StrictMono ρ := strictMono_nat_of_lt_succ fun k => by linarith [hρ_succ k]
  have hρ_omit : ∀ k, ∀ t ∈ Icc a b, f (P t) ≠ ρ k := by
    intro k
    cases k with
    | zero => exact homit 0
    | succ k => rw [hρs]; exact homit _
  let lo : ℕ → ℝ := fun k => Nat.casesOn k (-1) (fun j => ρ j)
  have hlo0 : lo 0 = -1 := rfl
  have hlos : ∀ j, lo (j + 1) = ρ j := fun j => rfl
  let band : ℕ → Set X := fun k => {z | lo k ≤ f z ∧ f z ≤ ρ k}
  have hband_compact : ∀ k, IsCompact (band k) := by
    intro k
    convert (hcompact (ρ k)).inter_left (isClosed_le (continuous_const (y := lo k)) hf) using 1
    ext x
    simp only [band, mem_ofPred_eq, mem_inter_iff]
  let F : ℕ → Set ℝ := fun k => Icc a b ∩ (D.toExtMetric.pt ∘ P) ⁻¹' (D.toExtMetric.pt '' band k)
  have hF_eq : ∀ k t, t ∈ F k ↔ t ∈ Icc a b ∧ P t ∈ band k := by
    intro k t
    constructor
    · rintro ⟨ht, z, hz, hzt⟩
      have hz' : z = P t := hzt
      exact ⟨ht, hz' ▸ hz⟩
    · rintro ⟨ht, hb⟩
      exact ⟨ht, P t, hb, rfl⟩
  have hFc : ∀ k, IsClosed (F k) := fun k =>
    hP.2.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_pt_image D (hband_compact k))
  have hdisj : Pairwise (Disjoint on F) := by
    have key : ∀ i j, i < j → Disjoint (F i) (F j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro t hti htj
      rw [hF_eq] at hti htj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 : ρ i ≤ ρ j' := hρ_mono.monotone (by omega)
      have h2 : lo (j' + 1) ≤ f (P t) := htj.2.1
      rw [hlos] at h2
      exact hρ_omit i t hti.1 (le_antisymm hti.2.2 (h1.trans h2))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hcovF : Icc a b ⊆ ⋃ k, F k := by
    intro t ht
    have hex : ∃ k, f (P t) ≤ ρ k := by
      obtain ⟨k, hk⟩ := exists_nat_ge (f (P t))
      exact ⟨k, hk.trans (hρ_ge k)⟩
    obtain ⟨k, hk, hkmin'⟩ := (wellFounded_lt (α := ℕ)).has_min {k | f (P t) ≤ ρ k} hex
    have hkmin : ∀ j < k, ¬ f (P t) ≤ ρ j := fun j hj hle => hkmin' j hle hj
    refine mem_iUnion.2 ⟨k, (hF_eq k t).2 ⟨ht, ?_, hk⟩⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, hlo0]
      linarith [hf0 (P t)]
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hmin := hkmin j (by omega)
      push Not at hmin
      rw [hj, hlos]
      exact hmin.le
  obtain ⟨k, hk⟩ := Appendix.sierpinski_Icc F hFc hdisj hcovF
  apply hunb
  refine (hcompact (ρ k)).isBounded.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ((hF_eq k t).1 (hk ht)).2.2

/-- SV-13.7's literal deterministic barrier property, for a radial exhaustion.
It is a sequence of ambient boundary infima, without path assumptions. -/
def SparseEscapeBarriers (D : LSCMetric X) (f : X → ℝ) : Prop :=
  ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
    (∀ j, 0 < R j ∧ 4 * R j < R (j + 1)) ∧
    ∀ᶠ j : ℕ in atTop, (j : ℝ≥0∞) <
      ⨅ (x : {x // f x = R j}) (y : {y // f y = 2 * R j}), D (x, y)

/-- SV-13.8: finite metric curves are confined before any ambient exit argument. -/
theorem finiteCurve_isBounded (D : LSCMetric X) (f : X → ℝ)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hcompact : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (hbar : SparseEscapeBarriers D f) {P : ℝ → X} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) (hlen : D.toExtMetric.len P a b < ⊤) :
    Bornology.IsBounded (P '' Icc a b) := by
  by_contra hunb
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_not_isBounded D f hf hf0 hcompact hP hunb
  obtain ⟨R, hR, hpos, hcross⟩ := hbar
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlen.ne
  obtain ⟨j, hjR, hjcost, hjM⟩ :=
    ((hR.eventually (eventually_ge_atTop R₀)).and (hcross.and (eventually_ge_atTop M))).exists
  obtain ⟨s, hs, hPs⟩ := hR₀ (R j) hjR
  obtain ⟨t, ht, hPt⟩ := hR₀ (2 * R j) (by linarith [(hpos j).1])
  have hcost : (⨅ (x : {x // f x = R j}) (y : {y // f y = 2 * R j}), D (x, y)) ≤
      D (P s, P t) :=
    iInf_le_of_le (⟨P s, hPs⟩ : {x // f x = R j})
      (iInf_le (fun y : {y // f y = 2 * R j} => D (P s, y)) ⟨P t, hPt⟩)
  have hends : D (P s, P t) ≤ D.toExtMetric.len P a b :=
    eVariationOn.edist_le (D.toExtMetric.pt ∘ P) hs ht
  have hMj : (M : ℝ≥0∞) ≤ (j : ℝ≥0∞) := by exact_mod_cast hjM
  exact (not_lt_of_ge (hcost.trans hends)) (hM.trans_le hMj |>.trans hjcost)

/-- SV-13.8: on one barrier realization the assertion quantifies over every
finite metric curve. Ambient continuity is a consequence of confinement. -/
theorem finiteCurve_euclideanContinuous [ProperSpace X]
    (D : LSCMetric X) (f : X → ℝ)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hcompact : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (hbar : SparseEscapeBarriers D f) {P : ℝ → X} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) (hlen : D.toExtMetric.len P a b < ⊤) :
    Bornology.IsBounded (P '' Icc a b) ∧ ContinuousOn P (Icc a b) := by
  have hb := finiteCurve_isBounded D f hf hf0 hcompact hbar hP hlen
  exact ⟨hb, continuousOn_of_mapsTo_compact D hP hb.isCompact_closure
    (fun t ht => subset_closure ⟨t, ht, rfl⟩)⟩

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.isClosed_pt_image
#print axioms PositiveQMetric.S13.exists_radius_of_not_isBounded
#print axioms PositiveQMetric.S13.finiteCurve_isBounded
#print axioms PositiveQMetric.S13.finiteCurve_euclideanContinuous
