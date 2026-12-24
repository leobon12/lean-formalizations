import AllChargeCovariance.PlaneCompact

/-!
# Borel versions of glued metrics (every dimension)

`Y : Ω → S` is a random variable. A random function `m ω : X → [0, ∞]` which is lower semicontinuous, and whose infima over open sets are almost surely Borel
functions of `Y`, is almost surely, at ALL points of `X` simultaneously, a jointly Borel function `M (Y ω) x` (`exists_version`). A glued metric need not be lower
semicontinuous, but it is a countable infimum of such functions, one for each finite word of indices (`exists_version_glue`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AllChargeCovariance.Plane

/-- A lower semicontinuous random function is a Borel function of `Y` if its infima over open sets are. -/
theorem exists_version {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure Ω} {Y : Ω → S} {m : Ω → X → ℝ≥0∞} (hl : ∀ᵐ ω ∂P, LowerSemicontinuous (m ω))
    (h : ∀ O : Set X, IsOpen O → ∃ G : S → ℝ≥0∞, Measurable G ∧ ∀ᵐ ω ∂P, (⨅ x ∈ O, m ω x) = G (Y ω)) :
    ∃ M : S → X → ℝ≥0∞, Measurable (fun q : S × X => M q.1 q.2) ∧ ∀ᵐ ω ∂P, ∀ x, M (Y ω) x = m ω x := by
  classical
  have hb := isBasis_countableBasis X
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  choose G hG hGe using fun O : countableBasis X => h O (hb.isOpen O.2)
  refine ⟨fun s x => ⨆ O : countableBasis X, if x ∈ (O : Set X) then G O s else 0, Measurable.iSup fun O => ?_, ?_⟩
  · exact Measurable.ite (measurable_snd (hb.isOpen O.2).measurableSet) ((hG O).comp measurable_fst) measurable_const
  · filter_upwards [hl, ae_all_iff.2 hGe] with ω h1 h2 x
    apply le_antisymm
    · refine iSup_le fun O => ?_
      split_ifs with hx
      · rw [← h2 O]; exact iInf₂_le x hx
      · exact bot_le
    · refine le_of_forall_lt fun c hc => ?_
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      obtain ⟨O, hO, hxO, hOs⟩ := hb.mem_nhds_iff.1 (h1 x c' hc2)
      refine hc1.trans_le ?_
      refine le_trans ?_ (le_iSup (fun O : countableBasis X => if x ∈ (O : Set X) then G O (Y ω) else 0) ⟨O, hO⟩)
      rw [ite_eq_left hxO, ← h2 ⟨O, hO⟩]
      exact le_iInf₂ fun z hz => (hOs hz).le

/-- A function on a standard Borel space with universally measurable sublevel sets agrees almost surely with a Borel function. -/
theorem exists_borel_of_um' {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → S)
    {f : S → ℝ≥0∞} (hf : ∀ a, LQGMetric.UMeasurableSet {s | f s < a}) : ∃ G : S → ℝ≥0∞, Measurable G ∧ ∀ᵐ s ∂(P.map Y), f s = G s := by
  have h1 : NullMeasurable f (P.map Y) := by
    exact measurable_of_Iio (δ := NullMeasurableSpace S (P.map Y)) fun a => hf a (P.map Y) inferInstance
  have h2 : AEMeasurable f (P.map Y) := h1.aemeasurable
  exact ⟨h2.mk f, h2.measurable_mk, h2.ae_eq_mk⟩

theorem exists_borel_of_um {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → S} (hY : Measurable Y)
    {f : S → ℝ≥0∞} (hf : ∀ a, LQGMetric.UMeasurableSet {s | f s < a}) : ∃ G : S → ℝ≥0∞, Measurable G ∧ ∀ᵐ ω ∂P, f (Y ω) = G (Y ω) := by
  obtain ⟨G, hG, h⟩ := exists_borel_of_um' P Y hf
  exact ⟨G, hG, ae_of_ae_map hY.aemeasurable h⟩

section Comp
variable {E : Type*} [MetricSpace E]

/-- Cheapest passage through an intermediate point. -/
def compMet (m m' : E → E → ℝ≥0∞) (x y : E) : ℝ≥0∞ := ⨅ z, m x z + m' z y

/-- `m` is lower semicontinuous and finite only for first arguments in `K`. -/
def LscOn (K : Set E) (m : E → E → ℝ≥0∞) : Prop := (LowerSemicontinuous fun p : E × E => m p.1 p.2) ∧ ∀ x y, m x y ≠ ∞ → x ∈ K

theorem LscOn.comp {K K' : Set E} {m m' : E → E → ℝ≥0∞} (h : LscOn K m) (hK' : IsCompact K') (h' : LscOn K' m') : LscOn K (compMet m m') := by
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_, fun x y hxy => ?_⟩
  · refine isClosed_iff_ultrafilter.2 fun p U hU hUs => ?_
    change compMet m m' p.1 p.2 ≤ c
    refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_
    have hUs' : ∀ᶠ r in (U : Filter (E × E)), compMet m m' r.1 r.2 ≤ c := hUs
    have hex : ∀ r : E × E, ∃ z, compMet m m' r.1 r.2 ≤ c → z ∈ K' ∧ m r.1 z + m' z r.2 < c' := fun r => by
      by_cases hr : compMet m m' r.1 r.2 ≤ c
      · obtain ⟨z, hz⟩ := iInf_lt_iff.1 (hr.trans_lt hc')
        exact ⟨z, fun _ => ⟨h'.2 z r.2 fun ht => by rw [ht, add_top] at hz; exact not_top_lt hz, hz⟩⟩
      · exact ⟨r.1, fun h => absurd h hr⟩
    choose z hz using hex
    obtain ⟨w, _, hw⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK' (U.map z) (le_principal_iff.2 (Filter.mem_map.2 (hUs'.mono fun r hr => (hz r hr).1)))
    have hw' : Tendsto z U (𝓝 w) := hw
    refine (iInf_le _ w).trans ?_
    have hl : LowerSemicontinuous fun q : (E × E) × E => m q.1.1 q.2 + m' q.2 q.1.2 :=
      (h.1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add (h'.1.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    have ht : Tendsto (fun r : E × E => (r, z r)) U (𝓝 (p, w)) := Tendsto.prodMk_nhds hU hw'
    exact (hl.isClosed_preimage c').mem_of_tendsto ht (hUs'.mono fun r hr => (hz r hr).2.le)
  · by_contra hx
    refine hxy (iInf_eq_top.2 fun z => ?_)
    have : m x z = ∞ := by_contra fun hne => hx (h.2 x z hne)
    rw [this, top_add]

/-- The cheapest chain with prescribed word of indices `i, l`. -/
def word {ι : Type*} (M : ι → E → E → ℝ≥0∞) : ι → List ι → E → E → ℝ≥0∞
  | i, [] => M i
  | i, j :: l => compMet (M i) (word M j l)

theorem LscOn.word {ι : Type*} {C : ι → Set E} (hC : ∀ i, IsCompact (C i)) {M : ι → E → E → ℝ≥0∞} (h : ∀ i, LscOn (C i) (M i)) (i : ι) (l : List ι) :
    LscOn (C i) (Plane.word M i l) := by
  induction l generalizing i with
  | nil => exact h i
  | cons j l ih => exact (h i).comp (hC j) (ih j)

omit [MetricSpace E] in
theorem glue_eq_iInf_word {ι : Type*} (M : ι → E → E → ℝ≥0∞) (x y : E) : glue M x y = ⨅ w : ι × List ι, word M w.1 w.2 x y := by
  apply le_antisymm
  · refine le_iInf fun w => ?_
    obtain ⟨i, l⟩ := w
    induction l generalizing i x with
    | nil => exact glue_le M i x y
    | cons j l ih => exact le_iInf fun z => (glue_tri M x z y).trans (add_le_add (glue_le M i x z) (ih z j))
  · refine le_iInf fun n => le_iInf fun z => le_iInf fun i => le_iInf fun h0 => le_iInf fun h1 => ?_
    have key : ∀ (n : ℕ) (z : ℕ → E) (i : ℕ → ι), ∃ l, word M (i 0) l (z 0) (z (n + 1)) ≤ ∑ k ∈ Finset.range (n + 1), M (i k) (z k) (z (k + 1)) := by
      intro n
      induction n with
      | zero => intro z i; exact ⟨[], by simp [word]⟩
      | succ n ih =>
        intro z i
        obtain ⟨l, hl⟩ := ih (fun k => z (k + 1)) (fun k => i (k + 1))
        refine ⟨i 1 :: l, ?_⟩
        rw [Finset.sum_range_succ', add_comm (Finset.sum _ _)]
        exact (iInf_le _ (z 1)).trans (add_le_add le_rfl hl)
    obtain ⟨l, hl⟩ := key n z i
    rw [h0, h1] at hl
    exact iInf_le_of_le (i 0, l) hl

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
variable {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → S}

theorem exists_version_word (hY : Measurable Y) {C : ι → Set E} (hC : ∀ i, IsCompact (C i)) {m : Ω → ι → E → E → ℝ≥0∞} (hl : ∀ᵐ ω ∂P, ∀ i, LscOn (C i) (m ω i))
    (hM : ∀ i, ∃ M : S → E × E → ℝ≥0∞, Measurable (fun q : S × (E × E) => M q.1 q.2) ∧ ∀ᵐ ω ∂P, ∀ p, M (Y ω) p = m ω i p.1 p.2) (i : ι) (l : List ι) :
    ∃ M : S → E × E → ℝ≥0∞, Measurable (fun q : S × (E × E) => M q.1 q.2) ∧ ∀ᵐ ω ∂P, ∀ p, M (Y ω) p = word (m ω) i l p.1 p.2 := by
  induction l generalizing i with
  | nil => exact hM i
  | cons j l ih =>
    obtain ⟨M₁, hM₁, h₁⟩ := hM i
    obtain ⟨M₂, hM₂, h₂⟩ := ih j
    refine exists_version (hl.mono fun ω hω => (LscOn.word hC hω i (j :: l)).1) fun O hO => ?_
    let f : S → ℝ≥0∞ := fun s => ⨅ p ∈ O, ⨅ z, M₁ s (p.1, z) + M₂ s (z, p.2)
    obtain ⟨G, hG, hGe⟩ := exists_borel_of_um (P := P) hY (f := f) fun a => by
      have h3 : MeasurableSet {q : S × ((E × E) × E) | q.2.1 ∈ O ∧ M₁ q.1 (q.2.1.1, q.2.2) + M₂ q.1 (q.2.2, q.2.1.2) < a} := by
        refine ((measurable_fst.comp measurable_snd) hO.measurableSet).inter
          (measurableSet_lt (f := fun q : S × ((E × E) × E) => M₁ q.1 (q.2.1.1, q.2.2) + M₂ q.1 (q.2.2, q.2.1.2)) (g := fun _ => a) ?_ measurable_const)
        exact (hM₁.comp (by fun_prop : Measurable fun q : S × ((E × E) × E) => (q.1, (q.2.1.1, q.2.2)))).add
          (hM₂.comp (by fun_prop : Measurable fun q : S × ((E × E) × E) => (q.1, (q.2.2, q.2.1.2))))
      convert LQGMetric.UMeasurableSet.setOf_exists h3 using 1
      ext s
      simp only [f, mem_ofPred_eq, iInf_lt_iff, Prod.exists, exists_prop]
      constructor
      · rintro ⟨x, y, hp, z, hz⟩; exact ⟨x, y, z, hp, hz⟩
      · rintro ⟨x, y, z, hp, hz⟩; exact ⟨x, y, hp, z, hz⟩
    refine ⟨G, hG, ?_⟩
    filter_upwards [hGe, h₁, h₂] with ω e1 e2 e3
    rw [← e1]
    simp only [f, e2, e3]
    rfl

/-- **A glued metric is a Borel function of the field**, almost surely at all pairs simultaneously. -/
theorem exists_version_glue [Countable ι] (hY : Measurable Y) {C : ι → Set E} (hC : ∀ i, IsCompact (C i)) {m : Ω → ι → E → E → ℝ≥0∞}
    (hl : ∀ᵐ ω ∂P, ∀ i, LscOn (C i) (m ω i))
    (hM : ∀ i, ∃ M : S → E × E → ℝ≥0∞, Measurable (fun q : S × (E × E) => M q.1 q.2) ∧ ∀ᵐ ω ∂P, ∀ p, M (Y ω) p = m ω i p.1 p.2) :
    ∃ M : S → E × E → ℝ≥0∞, Measurable (fun q : S × (E × E) => M q.1 q.2) ∧ ∀ᵐ ω ∂P, ∀ p, M (Y ω) p = glue (m ω) p.1 p.2 := by
  choose M hM1 hM2 using fun w : ι × List ι => exists_version_word hY hC hl hM w.1 w.2
  refine ⟨fun s p => ⨅ w, M w s p, Measurable.iInf hM1, ?_⟩
  filter_upwards [ae_all_iff.2 hM2] with ω hω p
  rw [glue_eq_iInf_word]
  exact iInf_congr fun w => hω w p

end Comp
end AllChargeCovariance.Plane
