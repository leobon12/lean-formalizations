import PositiveQMetric.S21.B_16Ledger
import PositiveQMetric.S21.B_Inputs
import PositiveQMetric.S21.EndpointProblems
import PositiveQMetric.S21.Ledger

/-!
# SV-21.12: the restoration ledger of an output, on the actual hybrid curve

Theorem 13.46, paper pp. 96–97, text lines 5088–5104 (SV-21.12 of the blueprint): "Restore active
labels using the hybrid ledger following Lemma 13.37. Restore inactive labels using their cheap
canonical contacts from Proposition 13.42. […] The resulting upper ledger is
`C L_discounted + 2A∗ a_Z qS + 2ϵ₀ (|Z| − a_Z) qS`."

The original path is the selected minimizer of the discounted competitor `D_{h-f_Z}` (unit
`D_{h-f_Z}`-speed, duration `L_Z`); `E` is the unperturbed canonical metric `E_h`. Labels of `Z`
are restored chronologically on the hybrid of `S19/B_20.lean`:

* an **active** label by Lemma 13.37 (`S19.HybridCurve.hybrid_restoration_ledger`, consuming the
  SV-19.19 conclusion `SV19_19RestorationInput` for the current hybrid when it still visits the
  support — `S21BRestorationAvail`; an unvisited support is skipped) — ledger `+ A∗ s_i`;
* an **inactive** label by its fresh contacts (SV-21.11, stated as `S21_11FreshContactsInput`,
  claimed by the forward prover) — ledger `+ ε₀ s_i`.

Each step deletes every visit of the current curve to the label's support, so the retained
original pieces of the final hybrid avoid all supports of `Z`; there the discounted competitor is
the unperturbed `D_h`, so `E_h ≤ C D_h` bounds them by `C` times original time (`hpiece`,
`s21B_discounted_piece_bound`). The final hybrid is an admissible canonical curve in `K`
(`s21B_hybrid_isCurve`) and its length is at most its ledger (`s21B_hybrid_len_le_ledger`).

Exports: `s21B_restore_output_ledger` (blueprint name `restore_output_ledger`),
`s21B_restore_output_ledger_units` (with `s_i ≤ 2qS`), `s21B_survival_of_restoration`
(SV-21.12's fractions, through the forward prover's `s21_survival_from_ledger`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19 S19.HybridCurve

variable {X : Type*} [TopologicalSpace X] {D E : ExtMetric X} {O : OriginalPath D}

/-- One restoration step from `hy` to `hy'` at a label with working region `R` and support
`supp`: the ledger rises by at most `cost`, deletions only grow, every retained original time
avoids `supp`, new insertions lie in `R`, endpoints are kept, and the curve changes only in `R`. -/
def S21BRestored (C cost : ℝ) (R supp : Set X) (hy hy' : HybridCurve O E) : Prop :=
  hy'.ledger C ≤ hy.ledger C + cost ∧
  retainedTimes 0 O.duration hy'.original_deleted ⊆
    retainedTimes 0 O.duration hy.original_deleted ∧
  (∀ t ∈ retainedTimes 0 O.duration hy'.original_deleted, O.curve t ∉ supp) ∧
  (∀ p ∈ hy'.insertions, (∃ p' ∈ hy.insertions, p.region = p'.region) ∨ p.region = R) ∧
  hy'.curve 0 = hy.curve 0 ∧ hy'.curve O.duration = hy.curve O.duration ∧
  (∀ t, hy'.curve t = hy.curve t ∨ hy'.curve t ∈ R)

/-- The structural part of a restoration step for a splice whose interval strictly brackets
every current visit to the support. -/
theorem s21B_splice_props (hy : HybridCurve O E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ O.duration) (γ : ℝ → X) (hγ : E.IsCurve γ a b)
    (hγcont : ContinuousOn γ (Icc a b)) (hγfin : E.len γ a b < ∞)
    (hγa : γ a = hy.curve a) (hγb : γ b = hy.curve b)
    (U : Set X) (hγU : MapsTo γ (Icc a b) U) (hf : hy.Fresh U) {supp : Set X}
    (hbr : ∀ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∈ supp → t ∈ Ioo a b) :
    retainedTimes 0 O.duration
        (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).original_deleted ⊆
      retainedTimes 0 O.duration hy.original_deleted ∧
    (∀ t ∈ retainedTimes 0 O.duration
        (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).original_deleted,
      O.curve t ∉ supp) ∧
    (∀ p ∈ (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).insertions,
      (∃ p' ∈ hy.insertions, p.region = p'.region) ∨ p.region = U) ∧
    (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).curve 0 = hy.curve 0 ∧
    (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).curve O.duration =
      hy.curve O.duration ∧
    (∀ t, (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).curve t = hy.curve t ∨
      (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).curve t ∈ U) := by
  have hdel : retainedTimes 0 O.duration
      (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).original_deleted =
      retainedTimes 0 O.duration hy.original_deleted \ Ioo a b := by
    change retainedTimes 0 O.duration ((a, b) :: hy.original_deleted) = _
    exact retainedTimes_erase _ _ _ _ _
  have hcurve : ∀ t, (hy.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).curve t =
      spliceCurve hy.curve γ a b t := fun t => rfl
  refine ⟨?_, ?_, s21B_splice_regions hy ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf,
    ?_, ?_, ?_⟩
  · rw [hdel]; exact sdiff_subset
  · intro t ht hts
    rw [hdel] at ht
    have hcur : hy.curve t = O.curve t := hy.original_eq ht.1
    exact ht.2 (hbr t ht.1.1 (hcur ▸ hts))
  · rw [hcurve, spliceCurve_off hγa hγb (fun h0' => (not_lt.mpr ha) h0'.1)]
  · rw [hcurve, spliceCurve_off hγa hγb (fun hT' => (not_lt.mpr hb) hT'.2)]
  · intro t
    rw [hcurve]
    exact s21B_spliceCurve_cases hγU

/-- **Active step** (Lemma 13.37 through `hybrid_restoration_ledger`): ledger `+ A∗ s`. -/
theorem s21B_restored_of_SV19 (hy : HybridCurve O E) {U supp : Set X} (hf : hy.Fresh U)
    {c C qR Hr s : ℝ} (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hs : 0 < s)
    (hinput : SV19_19RestorationInput E hy.curve (hy.chronology c) O.duration c qR Hr s U supp) :
    ∃ hy' : HybridCurve O E, S21BRestored C ((1 + (1 - qR) * Hr) * s) U supp hy hy' := by
  obtain ⟨r, -, -, hled, -, -⟩ := hy.hybrid_restoration_ledger hf hc hcC hqR hHr hs hinput
  have hbr : ∀ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∈ supp → t ∈ Ioo r.left r.right := by
    intro t ht hts
    have hin := r.covers_visits t ht hts
    refine ⟨lt_of_le_of_ne hin.1 ?_, lt_of_le_of_ne hin.2 ?_⟩
    · rintro rfl
      exact r.avoids _ (left_mem_Icc.mpr r.ordered.le) (r.match_left ▸ hts)
    · rintro rfl
      exact r.avoids _ (right_mem_Icc.mpr r.ordered.le) (r.match_right ▸ hts)
  exact ⟨r.apply hf, hled, s21B_splice_props hy r.left_nonneg r.ordered r.right_le r.connector
    r.metric_curve r.continuous r.finite_length r.match_left r.match_right U r.inside hf hbr⟩

/-- **Active step from the restated SV-19.19 input** (`S21BRestorationAvail`): if the current
hybrid still visits the support, Lemma 13.37 restores it (ledger `+ A∗ s`); otherwise nothing needs
restoring and the hybrid is kept (PR-SV-19-B2's finding). -/
theorem s21B_restored_of_avail (hy : HybridCurve O E) {U supp : Set X} (hf : hy.Fresh U)
    (h0 : hy.curve 0 = O.curve 0) (hT : hy.curve O.duration = O.curve O.duration)
    {c C qR Hr s : ℝ} (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hs : 0 < s)
    (havail : S21BRestorationAvail O E c qR Hr s U supp) :
    ∃ hy' : HybridCurve O E, S21BRestored C ((1 + (1 - qR) * Hr) * s) U supp hy hy' := by
  by_cases hvis : ∃ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∈ supp
  · exact s21B_restored_of_SV19 hy hf hc hcC hqR hHr hs (havail hy hf h0 hT hvis)
  · push Not at hvis
    have hcost : 0 ≤ (1 + (1 - qR) * Hr) * s := by
      have : 0 ≤ (1 - qR) * Hr := mul_nonneg (by linarith) hHr
      exact mul_nonneg (by linarith) hs.le
    refine ⟨hy, by linarith, subset_rfl, fun t ht hts => ?_, fun p hp => Or.inl ⟨p, hp, rfl⟩,
      rfl, rfl, fun t => Or.inl rfl⟩
    exact hvis t ht.1 (hy.original_eq ht ▸ hts)

/-- **Inactive step** (SV-21.11's fresh contacts): ledger `+ ε₀ s`. -/
theorem s21B_restored_of_fresh (hy : HybridCurve O E) {U supp : Set X} (hf : hy.Fresh U)
    {C ε₀ s : ℝ} (hC : 0 ≤ C) (hcost : 0 ≤ ε₀ * s)
    (hinput : S21_11FreshContactsInput E hy.curve O.duration ε₀ s U supp) :
    ∃ hy' : HybridCurve O E, S21BRestored C (ε₀ * s) U supp hy hy' := by
  by_cases hvis : ∃ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∈ supp
  · obtain ⟨a, b, ha, hab, hb, hbr, γ, hγcont, hγ, hγa, hγb, hγU, hlen⟩ := hinput hvis
    have hfin : E.len γ a b < ∞ := hlen.trans ENNReal.ofReal_lt_top
    refine ⟨hy.splice ha hab hb γ hγ hγcont hfin hγa hγb U hγU hf, ?_,
      s21B_splice_props hy ha hab hb γ hγ hγcont hfin hγa hγb U hγU hf hbr⟩
    rw [hy.splice_ledger ha hab hb γ hγ hγcont hfin hγa hγb U hγU hf C]
    have h1 : 0 ≤ C * (hy.originalTime (Ioo a b)).toReal := mul_nonneg hC ENNReal.toReal_nonneg
    have h2 : 0 ≤ (hy.canonicalCost (Ioo a b)).toReal := ENNReal.toReal_nonneg
    have h3 : (E.len γ a b).toReal ≤ ε₀ * s := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen.le
      rwa [ENNReal.toReal_ofReal hcost] at this
    linarith
  · push Not at hvis
    refine ⟨hy, by linarith, subset_rfl, fun t ht hts => ?_, fun p hp => Or.inl ⟨p, hp, rfl⟩,
      rfl, rfl, fun t => Or.inl rfl⟩
    exact hvis t ht.1 (hy.original_eq ht ▸ hts)

/-- **The chronological restoration phase**: restoring the labels of a list one at a time, each
by a step satisfying `S21BRestored` at a fresh region. -/
theorem s21B_restoration_phase (O : OriginalPath D) (E : ExtMetric X) (C : ℝ)
    {ι : Type*} (R supp : ι → Set X) (cost : ι → ℝ) (L : List ι)
    (hdisj : L.Pairwise (fun i j => Disjoint (R i) (R j)))
    (hy0 : HybridCurve O E) (hfresh0 : ∀ j ∈ L, hy0.Fresh (R j))
    (h00 : hy0.curve 0 = O.curve 0) (h0T : hy0.curve O.duration = O.curve O.duration)
    (hprov : ∀ j ∈ L, ∀ hy : HybridCurve O E, hy.Fresh (R j) → hy.curve 0 = O.curve 0 →
      hy.curve O.duration = O.curve O.duration →
      ∃ hy' : HybridCurve O E, S21BRestored C (cost j) (R j) (supp j) hy hy') :
    ∃ hy : HybridCurve O E,
      hy.ledger C ≤ hy0.ledger C + (L.map cost).sum ∧
      retainedTimes 0 O.duration hy.original_deleted ⊆
        retainedTimes 0 O.duration hy0.original_deleted ∧
      (∀ j ∈ L, ∀ t ∈ retainedTimes 0 O.duration hy.original_deleted, O.curve t ∉ supp j) ∧
      (∀ p ∈ hy.insertions, (∃ p' ∈ hy0.insertions, p.region = p'.region) ∨
        ∃ j ∈ L, p.region = R j) ∧
      hy.curve 0 = hy0.curve 0 ∧ hy.curve O.duration = hy0.curve O.duration ∧
      (∀ t, hy.curve t = hy0.curve t ∨ ∃ j ∈ L, hy.curve t ∈ R j) := by
  induction L with
  | nil =>
    exact ⟨hy0, by simp, subset_rfl, by simp, fun p hp => Or.inl ⟨p, hp, rfl⟩, rfl, rfl,
      fun t => Or.inl rfl⟩
  | cons j L ih =>
    have hmemj : j ∈ j :: L := List.mem_cons_self
    have hsub : ∀ i ∈ L, i ∈ j :: L := fun i hi => List.mem_cons_of_mem j hi
    obtain ⟨hpair_j, hdisj'⟩ := List.pairwise_cons.mp hdisj
    obtain ⟨hy, hled, hret, havoid, hreg, h0, hT, hpt⟩ := ih hdisj'
      (fun i hi => hfresh0 i (hsub i hi)) (fun i hi => hprov i (hsub i hi))
    have hfresh : hy.Fresh (R j) := by
      intro p hp
      rcases hreg p hp with ⟨p', hp', hpp'⟩ | ⟨i, hi, hpi⟩
      · rw [hpp']; exact hfresh0 j hmemj p' hp'
      · rw [hpi]; exact (hpair_j i hi).symm
    obtain ⟨hy', hled', hret', havoid', hreg', h0', hT', hpt'⟩ :=
      hprov j hmemj hy hfresh (h0.trans h00) (hT.trans h0T)
    refine ⟨hy', ?_, hret'.trans hret, ?_, ?_, h0'.trans h0, hT'.trans hT, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; linarith
    · intro i hi t ht
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact havoid' t ht
      · exact havoid i hi' t (hret' ht)
    · intro p hp
      rcases hreg' p hp with ⟨p', hp', hpp'⟩ | hpR
      · rcases hreg p' hp' with ⟨p'', hp'', h''⟩ | ⟨i, hi, hpi⟩
        · exact Or.inl ⟨p'', hp'', hpp'.trans h''⟩
        · exact Or.inr ⟨i, hsub i hi, hpp'.trans hpi⟩
      · exact Or.inr ⟨j, hmemj, hpR⟩
    · intro t
      rcases hpt' t with he | hR
      · rw [he]
        rcases hpt t with ho | ⟨i, hi, hiR⟩
        · exact Or.inl ho
        · exact Or.inr ⟨i, hsub i hi, hiR⟩
      · exact Or.inr ⟨j, hmemj, hR⟩

/-- Retained original pieces of the discounted minimizer that avoid every support of `Z` cost at
most `C` times their original time: off the supports the discount weight is one, so the
discounted length is the unperturbed `D_h` length, and `E_h ≤ C D_h`. -/
theorem s21B_discounted_piece_bound (Dh : ExtMetric X) (w : X → ℝ)
    (hw : Continuous (w ∘ Dh.val)) (hpos : ∀ x, 0 < w x) {V : Set X}
    (hw1 : ∀ x ∉ V, w x = 1) (O' : OriginalPath (Dh.weighted w hw hpos)) {C : ℝ}
    (hC : 0 ≤ C) (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * Dh (x, y)) :
    ∀ u v, 0 ≤ u → u ≤ v → v ≤ O'.duration → (∀ t ∈ Icc u v, O'.curve t ∉ V) →
      E.len O'.curve u v ≤ ENNReal.ofReal (C * (v - u)) := by
  intro u v hu huv hv hout
  have hcont : ContinuousOn (Dh.pt ∘ O'.curve) (Icc u v) :=
    ((Dh.continuous_from_weighted w hw hpos).comp_continuousOn
      (O'.metric_curve.2.mono (Icc_subset_Icc hu hv)))
  have hlen : Dh.len O'.curve u v = ENNReal.ofReal (v - u) := by
    rw [← O'.arclength u v hu huv hv, Dh.len_weighted w hw hpos hcont,
      s16_weightedLen_eq_len_outside_collector Dh w V hw1 O'.curve huv hout]
  rw [ENNReal.ofReal_mul hC, ← hlen]
  exact ExtMetric.len_le_mul_of_dist_le hCE O'.curve u v

/-- **SV-21.12, `restore_output_ledger`.** Chronological restoration of the output `Z` on the
selected discounted minimizer `O` (in `K`, from `K₁` to `K₂`): active labels (`act ⊆ Z`) by
Lemma 13.37, inactive labels by SV-21.11. Retained original pieces avoiding all supports of `Z`
cost at most `C` times original time (`hpiece`). Then
`E_h[K](K₁,K₂) ≤ C L_Z + Σ_{act} A∗ s_i + Σ_{Z∖act} ε₀ s_i`, `A∗ = 1 + (1 - q_R) H`. -/
theorem s21B_restore_output_ledger (O : OriginalPath D) (E : ExtMetric X) (K K₁ K₂ : Set X)
    {C c qR Hr ε₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hε₀ : 0 ≤ ε₀)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} [DecidableEq ι] (Z act : Finset ι) (hact : act ⊆ Z)
    (R supp : ι → Set X) (s : ι → ℝ) (hs : ∀ j ∈ Z, 0 < s j)
    (hRdisj : (↑Z : Set ι).PairwiseDisjoint R) (hRK : ∀ j ∈ Z, R j ⊆ K)
    (hpiece : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z, O.curve t ∉ supp j) →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)))
    (hactive : ∀ j ∈ act, S21BRestorationAvail O E c qR Hr (s j) (R j) (supp j))
    (hinactive : ∀ j ∈ Z \ act, ∀ hy : HybridCurve O E, hy.Fresh (R j) →
      S21_11FreshContactsInput E hy.curve O.duration ε₀ (s j) (R j) (supp j)) :
    s21SetDist E K K₁ K₂ ≤ ENNReal.ofReal (C * O.duration +
      ∑ j ∈ act, (1 + (1 - qR) * Hr) * s j + ∑ j ∈ Z \ act, ε₀ * s j) := by
  classical
  set A : ℝ := 1 + (1 - qR) * Hr with hA_def
  let cost : ι → ℝ := fun j => if j ∈ act then A * s j else ε₀ * s j
  have hmemZ : ∀ j ∈ Z.toList, j ∈ Z := fun j hj => Finset.mem_toList.mp hj
  obtain ⟨hy, hled, -, havoid, hreg, h0, hT, hpt⟩ :=
    s21B_restoration_phase O E C R supp cost Z.toList
      ((Finset.nodup_toList Z).pairwise_of_forall_ne fun i hi j hj hij =>
        hRdisj (Finset.mem_coe.mpr (hmemZ i hi)) (Finset.mem_coe.mpr (hmemZ j hj)) hij)
      (HybridCurve.initial O E) (fun j _ p hp => by simp [HybridCurve.initial] at hp) rfl rfl
      (fun j hj hy hf hy0 hyT => by
        by_cases hja : j ∈ act
        · simp only [cost, hja, ite_true]
          exact s21B_restored_of_avail hy hf hy0 hyT hc hcC hqR hHr (hs j (hmemZ j hj))
            (hactive j hja)
        · simp only [cost, hja, ite_false]
          exact s21B_restored_of_fresh hy hf hC (mul_nonneg hε₀ (hs j (hmemZ j hj)).le)
            (hinactive j (Finset.mem_sdiff.mpr ⟨hmemZ j hj, hja⟩) hy hf))
  have horig : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration hy.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)) :=
    fun u v hu huv hv hsub => hpiece u v hu huv hv fun t ht j hj =>
      havoid j (Finset.mem_toList.mpr hj) t (hsub ht)
  have hcurve := s21B_hybrid_isCurve hy hC horig
  have hlen := s21B_hybrid_len_le_ledger hy hC horig
  have hK : MapsTo hy.curve (Icc 0 O.duration) K := by
    intro t ht
    rcases hpt t with he | ⟨j, hj, hjR⟩
    · rw [he]; exact hOK t ht
    · exact hRK j (hmemZ j hj) hjR
  have hsplit : (Z.toList.map cost).sum =
      ∑ j ∈ act, A * s j + ∑ j ∈ Z \ act, ε₀ * s j := by
    rw [Finset.sum_map_toList, ← Finset.sum_filter_add_sum_filter_not Z (· ∈ act)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hact]
      exact Finset.sum_congr rfl fun j hj => by simp only [hj, ite_true]
    · rw [Finset.filter_notMem_eq_sdiff]
      exact Finset.sum_congr rfl fun j hj => by simp only [(Finset.mem_sdiff.mp hj).2, ite_false]
  have hinit := s21B_initial_ledger O E C
  have h0' : hy.curve 0 ∈ K₁ := by rw [h0]; exact hO₁
  have hT' : hy.curve O.duration ∈ K₂ := by rw [hT]; exact hO₂
  calc s21SetDist E K K₁ K₂
      ≤ internalEDist (E.pt '' K) (E.pt (hy.curve 0)) (E.pt (hy.curve O.duration)) :=
        (iInf₂_le _ h0').trans (iInf₂_le _ hT')
    _ ≤ E.len hy.curve 0 O.duration :=
        internalEDist_le_curveLength hcurve.1 hcurve.2 fun t ht => ⟨hy.curve t, hK ht, rfl⟩
    _ ≤ ENNReal.ofReal (hy.ledger C) := hlen
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have := hled
        rw [hinit, hsplit] at this
        linarith)

/-- **SV-21.12, the displayed ledger** with the unit bounds `0 < s_i ≤ 2qS`:
`E_h[K](K₁,K₂) ≤ C L_Z + 2A∗ a_Z qS + 2ε₀ (|Z| - a_Z) qS`. -/
theorem s21B_restore_output_ledger_units (O : OriginalPath D) (E : ExtMetric X)
    (K K₁ K₂ : Set X) {C c qR Hr ε₀ q S : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hcC : c < C)
    (hqR : qR < 1) (hHr : 0 ≤ Hr) (hε₀ : 0 ≤ ε₀)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} [DecidableEq ι] (Z act : Finset ι) (hact : act ⊆ Z)
    (R supp : ι → Set X) (s : ι → ℝ) (hs : ∀ j ∈ Z, 0 < s j)
    (hs2 : ∀ j ∈ Z, s j ≤ 2 * q * S)
    (hRdisj : (↑Z : Set ι).PairwiseDisjoint R) (hRK : ∀ j ∈ Z, R j ⊆ K)
    (hpiece : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z, O.curve t ∉ supp j) →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)))
    (hactive : ∀ j ∈ act, S21BRestorationAvail O E c qR Hr (s j) (R j) (supp j))
    (hinactive : ∀ j ∈ Z \ act, ∀ hy : HybridCurve O E, hy.Fresh (R j) →
      S21_11FreshContactsInput E hy.curve O.duration ε₀ (s j) (R j) (supp j)) :
    s21SetDist E K K₁ K₂ ≤ ENNReal.ofReal (C * O.duration +
      2 * (1 + (1 - qR) * Hr) * act.card * q * S +
      2 * ε₀ * ((Z.card : ℝ) - act.card) * q * S) := by
  refine (s21B_restore_output_ledger O E K K₁ K₂ hC hc hcC hqR hHr hε₀ hOK hO₁ hO₂ Z act hact
    R supp s hs hRdisj hRK hpiece hactive hinactive).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA : 0 ≤ 1 + (1 - qR) * Hr := by
    have : 0 ≤ (1 - qR) * Hr := mul_nonneg (by linarith) hHr
    linarith
  have h1 : ∑ j ∈ act, (1 + (1 - qR) * Hr) * s j ≤
      act.card * ((1 + (1 - qR) * Hr) * (2 * q * S)) := by
    calc _ ≤ ∑ _j ∈ act, (1 + (1 - qR) * Hr) * (2 * q * S) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hs2 j (hact hj)) hA
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ j ∈ Z \ act, ε₀ * s j ≤ (Z \ act).card * (ε₀ * (2 * q * S)) := by
    calc _ ≤ ∑ _j ∈ Z \ act, ε₀ * (2 * q * S) :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hs2 j (Finset.mem_sdiff.mp hj).1) hε₀
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Z \ act).card : ℝ) = (Z.card : ℝ) - act.card := by
    rw [Finset.card_sdiff_of_subset hact, Nat.cast_sub (Finset.card_le_card hact)]
  rw [hcard] at h2
  nlinarith

/-- **SV-21.12, the surviving and active fractions** from the actual restoration ledger:
with (13.38) `C L - δS ≤ E_h[K](K₁,K₂)`, the insertion gain `L_Z ≤ L - g k q S` (SV-21.10),
`δ/q ≤ Cg/4`, `2ε₀ < Cg/8` and `A∗ ≥ Cg`, the fixed `κ = Cg/(4A∗)` gives `|Z| ≥ κk` and
`a_Z ≥ κ|Z|` (through the forward prover's algebra `s21_survival_from_ledger`). -/
theorem s21B_survival_of_restoration (O : OriginalPath D) (E : ExtMetric X)
    (K K₁ K₂ : Set X) {C c qR Hr ε₀ q S g δ L : ℝ} {k : ℕ} (hC : 0 < C) (hc : 0 < c)
    (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hε₀0 : 0 ≤ ε₀) (hg : 0 < g)
    (hA : C * g ≤ 1 + (1 - qR) * Hr) (hε₀ : ε₀ < C * g / 16) (hq : 0 < q) (hS : 0 < S)
    (hk : 1 ≤ k) (herror : δ / q ≤ C * g / 4)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} [DecidableEq ι] (Z act : Finset ι) (hact : act ⊆ Z) (hZk : Z.card ≤ k)
    (R supp : ι → Set X) (s : ι → ℝ) (hs : ∀ j ∈ Z, 0 < s j)
    (hs2 : ∀ j ∈ Z, s j ≤ 2 * q * S)
    (hRdisj : (↑Z : Set ι).PairwiseDisjoint R) (hRK : ∀ j ∈ Z, R j ⊆ K)
    (hpiece : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z, O.curve t ∉ supp j) →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)))
    (hactive : ∀ j ∈ act, S21BRestorationAvail O E c qR Hr (s j) (R j) (supp j))
    (hinactive : ∀ j ∈ Z \ act, ∀ hy : HybridCurve O E, hy.Fresh (R j) →
      S21_11FreshContactsInput E hy.curve O.duration ε₀ (s j) (R j) (supp j))
    (hlower : ENNReal.ofReal (C * L - δ * S) ≤ s21SetDist E K K₁ K₂)
    (hgain : O.duration ≤ L - g * k * q * S) :
    let κ : ℝ := C * g / (4 * (1 + (1 - qR) * Hr))
    0 < κ ∧ κ ≤ 1 / 4 ∧ κ * k ≤ Z.card ∧ κ * Z.card ≤ act.card := by
  have hled := s21B_restore_output_ledger_units O E K K₁ K₂ hC.le hc hcC hqR hHr hε₀0 hOK hO₁
    hO₂ Z act hact R supp s hs hs2 hRdisj hRK hpiece hactive hinactive
  have hfin : s21SetDist E K K₁ K₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hled
  have hnonneg : 0 ≤ C * O.duration + 2 * (1 + (1 - qR) * Hr) * act.card * q * S +
      2 * ε₀ * ((Z.card : ℝ) - act.card) * q * S := by
    have hA0 : 0 ≤ 1 + (1 - qR) * Hr := (mul_pos hC hg).le.trans hA
    have hZa : (act.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hact
    have : 0 ≤ (Z.card : ℝ) - act.card := by linarith
    have := O.duration_nonneg
    positivity
  have hup := ENNReal.toReal_le_of_le_ofReal hnonneg hled
  have hlow : C * L - δ * S ≤ (s21SetDist E K K₁ K₂).toReal := by
    have := ENNReal.toReal_mono hfin hlower
    exact (le_max_left _ _).trans (by rwa [ENNReal.toReal_ofReal'] at this)
  exact s21_survival_from_ledger hC hg hA hε₀ hq hS hk hZk (Finset.card_le_card hact) herror
    hlow hgain hup

end PositiveQMetric

#print axioms PositiveQMetric.s21B_splice_props
#print axioms PositiveQMetric.s21B_restored_of_SV19
#print axioms PositiveQMetric.s21B_restored_of_avail
#print axioms PositiveQMetric.s21B_restored_of_fresh
#print axioms PositiveQMetric.s21B_restoration_phase
#print axioms PositiveQMetric.s21B_discounted_piece_bound
#print axioms PositiveQMetric.s21B_restore_output_ledger
#print axioms PositiveQMetric.s21B_restore_output_ledger_units
#print axioms PositiveQMetric.s21B_survival_of_restoration
