import PositiveQMetric.S21.B_HybridLength
import PositiveQMetric.S16.Insertion

/-!
# SV-21.16: the surgery/restoration ledger of the active-universe bound

Theorem 13.46, paper p. 97, text lines 5116–5124: "Fix one shifted target output `Z₀`, of size
at most `k`. If `n` other labels are active in any shifted output, insert the disjoint shortcuts
just selected. Their images avoid target working regions and save at least `(C − c₁) n b q S / 5`
in the comparison ledger. Restore the targets by the hybrid thin-shell lemma. This adds at most
`2A∗ k q S` and preserves all prior savings, even if inserted paths have infinite competitor
length." (SV-21.16 of the blueprint, third paragraph.)

Deterministic content proved here, on the chronological hybrid of `S19/B_20.lean`:

* `s21B_shortcut_phase`: splicing canonical shortcuts along disjoint-interior intervals of the
  common original path, each of canonical cost `≤ c₁ (b - a)` inside its own working region,
  gives a hybrid with ledger `≤ C T - (C - c₁) Σ (b - a)`;
* `s21B_target_phase`: restoring the targets one at a time with the hybrid restoration of
  Lemma 13.37 (`S19.HybridCurve.hybrid_restoration_ledger`, whose only hypothesis is the SV-19.19
  restoration conclusion `SV19_19RestorationInput`, required only for fresh hybrids with the
  original endpoints that still visit the support — `S21BRestorationAvail`; unvisited targets are
  skipped) raises the ledger by at most `A∗ s_j` per target, and the final curve avoids every
  target support;
* `s21B_active_surgery_cost`: the final hybrid is an admissible canonical curve in `K` between
  the endpoint sets (SV-21 `s21B_hybrid_isCurve`, `s21B_hybrid_len_le_ledger`) whose weight is one
  (it avoids the target supports), so the target-field constrained endpoint-set cost satisfies
  `E_{H₀}[K](K₁,K₂) ≤ C T - (C - c₁) Σ (b - a) + Σ_j A∗ s_j`.

The canonical cost of the target field is stated through Definition 1.1(iii) as the weighted
constrained distance `E.weightedDistOn w K` with `w = exp(ξ f_{Z₀})`, i.e. any weight equal to
one off the target supports.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19 S19.HybridCurve

variable {X : Type*} [TopologicalSpace X] {D E : ExtMetric X} {O : OriginalPath D}

theorem s21B_initial_ledger (O : OriginalPath D) (E : ExtMetric X) (C : ℝ) :
    (HybridCurve.initial O E).ledger C = C * O.duration := by
  simp [HybridCurve.ledger, HybridCurve.originalTime, HybridCurve.canonicalCost,
    HybridCurve.initial, retainedTimes, insertionCost, Real.volume_Icc,
    ENNReal.toReal_ofReal O.duration_nonneg]

/-- The regions of the insertions after one splice: old regions, or the new one. -/
theorem s21B_splice_regions (h : HybridCurve O E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ O.duration) (γ : ℝ → X) (hγ : E.IsCurve γ a b)
    (hγcont : ContinuousOn γ (Icc a b)) (hγfin : E.len γ a b < ∞)
    (hγa : γ a = h.curve a) (hγb : γ b = h.curve b)
    (U : Set X) (hγU : MapsTo γ (Icc a b) U) (hf : h.Fresh U) :
    ∀ p ∈ (h.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).insertions,
      (∃ p' ∈ h.insertions, p.region = p'.region) ∨ p.region = U := by
  intro p hp
  change p ∈ h.insertions.map (fun p => p.erase a b) ++
    [⟨a, b, γ, hγ, hγcont, hγfin, U, hγU, []⟩] at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hp
    exact Or.inl ⟨old, hold, rfl⟩
  · have : p = ⟨a, b, γ, hγ, hγcont, hγfin, U, hγU, []⟩ := by simpa using hp
    subst this
    exact Or.inr rfl

omit [TopologicalSpace X] in
/-- Pointwise description of a spliced curve on `[0,T]`. -/
theorem s21B_spliceCurve_cases {P γ : ℝ → X} {a b t : ℝ} {U : Set X}
    (hγU : MapsTo γ (Icc a b) U) :
    spliceCurve P γ a b t = P t ∨ spliceCurve P γ a b t ∈ U := by
  by_cases ht : t ∈ Icc a b
  · exact Or.inr ((spliceCurve_on ht).symm ▸ hγU ht)
  · exact Or.inl (Set.piecewise_eq_of_notMem _ _ _ ht)

/-- **Shortcut phase.** Canonical shortcuts `γ i` on disjoint-interior intervals `[a i, b i]`
of the common original path, with original endpoints, images in pairwise disjoint working
regions `W i`, and canonical cost `≤ c₁ (b i - a i)`, are spliced in; the resulting hybrid has
ledger at most `C T - (C - c₁) Σ (b i - a i)`. -/
theorem s21B_shortcut_phase (O : OriginalPath D) (E : ExtMetric X) (C : ℝ) {c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) {ι : Type*} (a b : ι → ℝ) (γ : ι → ℝ → X) (W : ι → Set X) (L : List ι)
    (hint : ∀ i ∈ L, 0 ≤ a i ∧ a i < b i ∧ b i ≤ O.duration)
    (hcurve : ∀ i ∈ L, E.IsCurve (γ i) (a i) (b i) ∧ ContinuousOn (γ i) (Icc (a i) (b i)))
    (hmatch : ∀ i ∈ L, γ i (a i) = O.curve (a i) ∧ γ i (b i) = O.curve (b i))
    (hinside : ∀ i ∈ L, MapsTo (γ i) (Icc (a i) (b i)) (W i))
    (hcost : ∀ i ∈ L, E.len (γ i) (a i) (b i) ≤ ENNReal.ofReal (c₁ * (b i - a i)))
    (hdisjI : L.Pairwise (fun i j => b i ≤ a j ∨ b j ≤ a i))
    (hdisjW : L.Pairwise (fun i j => Disjoint (W i) (W j))) :
    ∃ hy : HybridCurve O E,
      hy.ledger C ≤ C * O.duration - (C - c₁) * (L.map (fun i => b i - a i)).sum ∧
      hy.original_deleted = L.map (fun i => (a i, b i)) ∧
      (∀ p ∈ hy.insertions, ∃ i ∈ L, p.region = W i) ∧
      hy.curve 0 = O.curve 0 ∧ hy.curve O.duration = O.curve O.duration ∧
      (∀ t, hy.curve t = O.curve t ∨ ∃ i ∈ L, hy.curve t ∈ W i) := by
  induction L with
  | nil =>
    refine ⟨HybridCurve.initial O E, ?_, rfl, by simp [HybridCurve.initial], rfl, rfl,
      fun t => Or.inl rfl⟩
    rw [s21B_initial_ledger]
    simp
  | cons i L ih =>
    have hmemi : i ∈ i :: L := List.mem_cons_self
    have hsub : ∀ j ∈ L, j ∈ i :: L := fun j hj => List.mem_cons_of_mem i hj
    obtain ⟨hpair_i, hdisjI'⟩ := List.pairwise_cons.mp hdisjI
    obtain ⟨hpairW_i, hdisjW'⟩ := List.pairwise_cons.mp hdisjW
    obtain ⟨hy, hled, hdel, hreg, h0, hT, hpt⟩ := ih (fun j hj => hint j (hsub j hj))
      (fun j hj => hcurve j (hsub j hj)) (fun j hj => hmatch j (hsub j hj))
      (fun j hj => hinside j (hsub j hj)) (fun j hj => hcost j (hsub j hj)) hdisjI' hdisjW'
    obtain ⟨ha, hab, hb⟩ := hint i hmemi
    obtain ⟨hγ, hγcont⟩ := hcurve i hmemi
    have hfin : E.len (γ i) (a i) (b i) < ∞ := (hcost i hmemi).trans_lt ENNReal.ofReal_lt_top
    -- the new interval is untouched by earlier deletions
    have hret : Icc (a i) (b i) ⊆ retainedTimes 0 O.duration hy.original_deleted := by
      intro x hx
      refine ⟨⟨ha.trans hx.1, hx.2.trans hb⟩, ?_⟩
      rw [hdel]
      intro hxU
      obtain ⟨J, hJ, h1, h2⟩ : ∃ J ∈ L.map (fun j => (a j, b j)), J.1 < x ∧ x < J.2 := by
        simpa only [mem_iUnion, mem_Ioo, exists_prop] using hxU
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hJ
      rcases hpair_i j hj with h | h
      · -- b i ≤ a j, so x ≤ b i ≤ a j < x
        exact absurd (lt_of_le_of_lt (hx.2.trans h) h1) (lt_irrefl x)
      · -- b j ≤ a i, so x < b j ≤ a i ≤ x
        exact absurd (lt_of_lt_of_le h2 (h.trans hx.1)) (lt_irrefl x)
    have hγa : γ i (a i) = hy.curve (a i) := by
      rw [hy.original_eq (hret (left_mem_Icc.mpr hab.le))]
      exact (hmatch i hmemi).1
    have hγb : γ i (b i) = hy.curve (b i) := by
      rw [hy.original_eq (hret (right_mem_Icc.mpr hab.le))]
      exact (hmatch i hmemi).2
    have hfresh : hy.Fresh (W i) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := hreg p hp
      rw [hpj]
      exact (hpairW_i j hj).symm
    set hy' := hy.splice ha hab hb (γ i) hγ hγcont hfin hγa hγb (W i) (hinside i hmemi) hfresh
      with hy'_def
    refine ⟨hy', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hl := hy.splice_ledger ha hab hb (γ i) hγ hγcont hfin hγa hγb (W i)
        (hinside i hmemi) hfresh C
      have htime : (hy.originalTime (Ioo (a i) (b i))).toReal = b i - a i := by
        rw [HybridCurve.originalTime, Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Icc_self.trans hret), Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      have hcc : 0 ≤ (hy.canonicalCost (Ioo (a i) (b i))).toReal := ENNReal.toReal_nonneg
      have hlen : (E.len (γ i) (a i) (b i)).toReal ≤ c₁ * (b i - a i) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcost i hmemi)
        rwa [ENNReal.toReal_ofReal (mul_nonneg hc₁ (sub_nonneg.mpr hab.le))] at this
      rw [hl, htime]
      simp only [List.map_cons, List.sum_cons]
      nlinarith
    · change (a i, b i) :: hy.original_deleted = _
      rw [hdel]
      rfl
    · intro p hp
      rcases s21B_splice_regions hy ha hab hb (γ i) hγ hγcont hfin hγa hγb (W i)
        (hinside i hmemi) hfresh p hp with ⟨p', hp', hpp'⟩ | hpW
      · obtain ⟨j, hj, hpj⟩ := hreg p' hp'
        exact ⟨j, hsub j hj, hpp'.trans hpj⟩
      · exact ⟨i, hmemi, hpW⟩
    · change spliceCurve hy.curve (γ i) (a i) (b i) 0 = _
      rw [spliceCurve_off hγa hγb (fun h0' => (not_lt.mpr ha) h0'.1)]
      exact h0
    · change spliceCurve hy.curve (γ i) (a i) (b i) O.duration = _
      rw [spliceCurve_off hγa hγb (fun hT' => (not_lt.mpr hb) hT'.2)]
      exact hT
    · intro t
      change spliceCurve hy.curve (γ i) (a i) (b i) t = O.curve t ∨
        ∃ j ∈ i :: L, spliceCurve hy.curve (γ i) (a i) (b i) t ∈ W j
      rcases s21B_spliceCurve_cases (P := hy.curve) (t := t) (hinside i hmemi) with he | hW
      · rw [he]
        rcases hpt t with ho | ⟨j, hj, hjW⟩
        · exact Or.inl ho
        · exact Or.inr ⟨j, hsub j hj, hjW⟩
      · exact Or.inr ⟨i, hmemi, hW⟩

/-- **The SV-19.19 restoration as consumed by SV-21.12/16** (Lemma 13.37's first conclusion). For
one target with working region `work` and positive support `support`: for every hybrid of the
original path `O` that is fresh in `work`, still has the original endpoints, and **still visits the
support**, the SV-19.19 restoration conclusion holds. Targets whose support is no longer visited need
no restoration and are skipped by the phases below (PR-SV-19-B2's finding: without a visit no
restoration in B_20's form exists). This is the form delivered by
`S19.b2_restoration_input` / `S19.B2RestorationAt` (see `B_19Discharge.lean`). -/
def S21BRestorationAvail (O : OriginalPath D) (E : ExtMetric X) (c q H s : ℝ)
    (work support : Set X) : Prop :=
  ∀ hy : HybridCurve O E, hy.Fresh work → hy.curve 0 = O.curve 0 →
    hy.curve O.duration = O.curve O.duration →
    (∃ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∈ support) →
    SV19_19RestorationInput E hy.curve (hy.chronology c) O.duration c q H s work support

/-- **Target phase.** Starting from a hybrid that is fresh at every target region and has the
original endpoints, the targets are restored one at a time by the hybrid restoration of Lemma 13.37
(`hybrid_restoration_ledger`, consuming the SV-19.19 conclusion for the current hybrid whenever it
still visits the target's support; a target no longer visited is skipped). Each step raises the
ledger by at most `A∗ s_j`, `A∗ = 1 + (1 - q) H`; the final curve avoids every target support,
keeps both endpoints, and differs from the start only inside target regions. -/
theorem s21B_target_phase (O : OriginalPath D) (E : ExtMetric X) {C c q H : ℝ}
    (hc : 0 < c) (hcC : c < C) (hq : q < 1) (hH : 0 ≤ H)
    {κ : Type*} (U supp : κ → Set X) (s : κ → ℝ) (Z : List κ)
    (hs : ∀ j ∈ Z, 0 < s j) (hsupp : ∀ j ∈ Z, supp j ⊆ U j)
    (hdisjU : Z.Pairwise (fun i j => Disjoint (U i) (U j)))
    (hy0 : HybridCurve O E) (hfresh0 : ∀ j ∈ Z, hy0.Fresh (U j))
    (h00 : hy0.curve 0 = O.curve 0) (h0T : hy0.curve O.duration = O.curve O.duration)
    (hinput : ∀ j ∈ Z, S21BRestorationAvail O E c q H (s j) (U j) (supp j)) :
    ∃ hy : HybridCurve O E,
      hy.ledger C ≤ hy0.ledger C + (Z.map (fun j => (1 + (1 - q) * H) * s j)).sum ∧
      (∀ j ∈ Z, ∀ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∉ supp j) ∧
      (∀ p ∈ hy.insertions, (∃ p' ∈ hy0.insertions, p.region = p'.region) ∨
        ∃ j ∈ Z, p.region = U j) ∧
      hy.curve 0 = hy0.curve 0 ∧ hy.curve O.duration = hy0.curve O.duration ∧
      (∀ t, hy.curve t = hy0.curve t ∨ ∃ j ∈ Z, hy.curve t ∈ U j) := by
  induction Z with
  | nil =>
    exact ⟨hy0, by simp, by simp, fun p hp => Or.inl ⟨p, hp, rfl⟩, rfl, rfl,
      fun t => Or.inl rfl⟩
  | cons j Z ih =>
    have hmemj : j ∈ j :: Z := List.mem_cons_self
    have hsub : ∀ i ∈ Z, i ∈ j :: Z := fun i hi => List.mem_cons_of_mem j hi
    obtain ⟨hpair_j, hdisjU'⟩ := List.pairwise_cons.mp hdisjU
    obtain ⟨hy, hled, havoid, hreg, h0, hT, hpt⟩ := ih (fun i hi => hs i (hsub i hi))
      (fun i hi => hsupp i (hsub i hi)) hdisjU' (fun i hi => hfresh0 i (hsub i hi))
      (fun i hi => hinput i (hsub i hi))
    have hfresh : hy.Fresh (U j) := by
      intro p hp
      rcases hreg p hp with ⟨p', hp', hpp'⟩ | ⟨i, hi, hpi⟩
      · rw [hpp']
        exact hfresh0 j hmemj p' hp'
      · rw [hpi]
        exact (hpair_j i hi).symm
    have hAs : 0 ≤ (1 + (1 - q) * H) * s j := by
      have : 0 ≤ (1 - q) * H := mul_nonneg (by linarith) hH
      exact mul_nonneg (by linarith) (hs j hmemj).le
    by_cases hvis : ∃ t ∈ Icc (0 : ℝ) O.duration, hy.curve t ∈ supp j
    swap
    · -- the support is no longer visited: nothing to restore
      push Not at hvis
      refine ⟨hy, ?_, ?_, ?_, h0, hT, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · intro i hi t ht
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hvis t ht
        · exact havoid i hi' t ht
      · intro p hp
        rcases hreg p hp with h | ⟨i, hi, hpi⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hsub i hi, hpi⟩
      · intro t
        rcases hpt t with ho | ⟨i, hi, hiU⟩
        · exact Or.inl ho
        · exact Or.inr ⟨i, hsub i hi, hiU⟩
    obtain ⟨r, -, -, hled', hrem, hoff⟩ := hy.hybrid_restoration_ledger hfresh hc hcC hq hH
      (hs j hmemj) (hinput j hmemj hy hfresh (h0.trans h00) (hT.trans h0T) hvis)
    set hy' := r.apply hfresh with hy'_def
    have hcurve' : ∀ t, hy'.curve t = spliceCurve hy.curve r.connector r.left r.right t :=
      fun t => rfl
    refine ⟨hy', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      linarith
    · intro i hi t ht
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact hrem t ht
      · rw [hcurve' t]
        rcases s21B_spliceCurve_cases (P := hy.curve) (t := t) r.inside with he | hU
        · rw [he]
          exact havoid i hi' t ht
        · intro hsi
          exact Set.disjoint_left.mp (hpair_j i hi') hU (hsupp i (hsub i hi') hsi)
    · intro p hp
      rcases s21B_splice_regions hy r.left_nonneg r.ordered r.right_le r.connector
        r.metric_curve r.continuous r.finite_length r.match_left r.match_right (U j) r.inside
        hfresh p hp with ⟨p', hp', hpp'⟩ | hpU
      · rcases hreg p' hp' with ⟨p'', hp'', h''⟩ | ⟨i, hi, hpi⟩
        · exact Or.inl ⟨p'', hp'', hpp'.trans h''⟩
        · exact Or.inr ⟨i, hsub i hi, hpp'.trans hpi⟩
      · exact Or.inr ⟨j, hmemj, hpU⟩
    · rw [hoff (fun h0' => (not_lt.mpr r.left_nonneg) h0'.1)]
      exact h0
    · rw [hoff (fun hT' => (not_lt.mpr r.right_le) hT'.2)]
      exact hT
    · intro t
      rw [hcurve' t]
      rcases s21B_spliceCurve_cases (P := hy.curve) (t := t) r.inside with he | hU
      · rw [he]
        rcases hpt t with ho | ⟨i, hi, hiU⟩
        · exact Or.inl ho
        · exact Or.inr ⟨i, hsub i hi, hiU⟩
      · exact Or.inr ⟨j, hmemj, hU⟩

/-- **SV-21.16, the surgery/restoration cost bound.** On the common original `D`-path `O`
(unit `D`-speed, duration `T`, inside the macro constraint `K`, from `K₁` to `K₂`) with the
upper comparison `E ≤ C D`: splice the disjoint canonical shortcuts of the labels in `L`
(each of cost `≤ c₁` times its interval, image in its own working region `W i ⊆ K`), then
restore the targets `j ∈ Z` (regions `U j ⊆ K` disjoint from every `W i` and from each other,
supports `supp j ⊆ U j`) by Lemma 13.37. The target-field canonical constrained endpoint-set
cost, with any weight `w` equal to one off the target supports, satisfies
`E_{H₀}[K](K₁,K₂) ≤ C T - (C - c₁) Σ_L (b - a) + Σ_Z A∗ s_j`. -/
theorem s21B_active_surgery_cost (O : OriginalPath D) (E : ExtMetric X) (K K₁ K₂ : Set X)
    {C c₁ c q H : ℝ} (hC : 0 ≤ C) (hc₁ : 0 ≤ c₁) (hc : 0 < c) (hcC : c < C) (hq : q < 1) (hH : 0 ≤ H)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} (a b : ι → ℝ) (γ : ι → ℝ → X) (W : ι → Set X) (L : List ι)
    (hint : ∀ i ∈ L, 0 ≤ a i ∧ a i < b i ∧ b i ≤ O.duration)
    (hcurve : ∀ i ∈ L, E.IsCurve (γ i) (a i) (b i) ∧ ContinuousOn (γ i) (Icc (a i) (b i)))
    (hmatch : ∀ i ∈ L, γ i (a i) = O.curve (a i) ∧ γ i (b i) = O.curve (b i))
    (hinside : ∀ i ∈ L, MapsTo (γ i) (Icc (a i) (b i)) (W i))
    (hcost : ∀ i ∈ L, E.len (γ i) (a i) (b i) ≤ ENNReal.ofReal (c₁ * (b i - a i)))
    (hdisjI : L.Pairwise (fun i j => b i ≤ a j ∨ b j ≤ a i))
    (hdisjW : L.Pairwise (fun i j => Disjoint (W i) (W j)))
    (hWK : ∀ i ∈ L, W i ⊆ K)
    {κ : Type*} (U supp : κ → Set X) (s : κ → ℝ) (Z : List κ)
    (hs : ∀ j ∈ Z, 0 < s j) (hsupp : ∀ j ∈ Z, supp j ⊆ U j)
    (hdisjU : Z.Pairwise (fun i j => Disjoint (U i) (U j)))
    (hWU : ∀ i ∈ L, ∀ j ∈ Z, Disjoint (W i) (U j)) (hUK : ∀ j ∈ Z, U j ⊆ K)
    (hinput : ∀ j ∈ Z, S21BRestorationAvail O E c q H (s j) (U j) (supp j))
    (w : X → ℝ) (hw : ∀ x, (∀ j ∈ Z, x ∉ supp j) → w x = 1) :
    (⨅ x ∈ K₁, ⨅ y ∈ K₂, E.weightedDistOn w K (x, y)) ≤
      ENNReal.ofReal (C * O.duration - (C - c₁) * (L.map (fun i => b i - a i)).sum +
        (Z.map (fun j => (1 + (1 - q) * H) * s j)).sum) := by
  obtain ⟨hy1, hled1, -, hreg1, h01, hT1, hpt1⟩ :=
    s21B_shortcut_phase O E C hc₁ a b γ W L hint hcurve hmatch hinside hcost hdisjI hdisjW
  have hfresh0 : ∀ j ∈ Z, hy1.Fresh (U j) := by
    intro j hj p hp
    obtain ⟨i, hi, hpi⟩ := hreg1 p hp
    rw [hpi]
    exact hWU i hi j hj
  obtain ⟨hy2, hled2, havoid, -, h02, hT2, hpt2⟩ :=
    s21B_target_phase O E hc hcC hq hH U supp s Z hs hsupp hdisjU hy1 hfresh0 h01 hT1 hinput
  have horig := s21B_horig_of_comparison hy2 hC hCE
  have hcurve2 := s21B_hybrid_isCurve hy2 hC horig
  have hlen2 := s21B_hybrid_len_le_ledger hy2 hC horig
  have hK : MapsTo hy2.curve (Icc 0 O.duration) K := by
    intro t ht
    rcases hpt2 t with he | ⟨j, hj, hjU⟩
    · rw [he]
      rcases hpt1 t with he1 | ⟨i, hi, hiW⟩
      · rw [he1]; exact hOK t ht
      · exact hWK i hi hiW
    · exact hUK j hj hjU
  have hweight : E.weightedLen w hy2.curve 0 O.duration = E.len hy2.curve 0 O.duration :=
    s16_weightedLen_eq_len_outside_collector E w (⋃ j ∈ Z, supp j)
      (fun x hx => hw x (fun j hj hxj => hx (mem_iUnion₂.mpr ⟨j, hj, hxj⟩))) hy2.curve
      O.duration_nonneg (fun u hu hxu => by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxu
        exact havoid j hj u hu hxj)
  have h0 : hy2.curve 0 ∈ K₁ := by rw [h02, h01]; exact hO₁
  have hT : hy2.curve O.duration ∈ K₂ := by rw [hT2, hT1]; exact hO₂
  calc (⨅ x ∈ K₁, ⨅ y ∈ K₂, E.weightedDistOn w K (x, y))
      ≤ E.weightedDistOn w K (hy2.curve 0, hy2.curve O.duration) :=
        (iInf₂_le _ h0).trans (iInf₂_le _ hT)
    _ ≤ E.weightedLen w hy2.curve 0 O.duration :=
        E.weightedDistOn_le_weightedLen w K hcurve2 hK
    _ = E.len hy2.curve 0 O.duration := hweight
    _ ≤ ENNReal.ofReal (hy2.ledger C) := hlen2
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.s21B_initial_ledger
#print axioms PositiveQMetric.s21B_shortcut_phase
#print axioms PositiveQMetric.s21B_target_phase
#print axioms PositiveQMetric.s21B_active_surgery_cost
