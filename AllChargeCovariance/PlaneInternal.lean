import AllChargeCovariance.PlaneGlue
import AllChargeCovariance.StatementField

/-!
# Internal distances: comparison and localisation (every dimension)

Facts on `intDist D S` for extended metrics `D : ExtMetric α` on any type `α`; no field and no probability.

* `le_intDist`, `intDist_le_len`: the infimum over curves on `[0,1]` of finite length.
* `intDist_le_of_locally`: if `e : α → β` does not increase distances between a point of `S` and all points of `S` close to it, then `e` does not increase
  internal distances. The size of the neighbourhoods may depend on the point (continuous induction along the curve).
* `le_intDist_of_cover`: localisation on an open cover.
* `pullMet`, `intDist_pullMet`: transport by an injective map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open PositiveQMetric LQGMetric.MetricGeometry

namespace AllChargeCovariance.Plane

variable {α β : Type*}

theorem intDist_le_len (D : ExtMetric α) {S : Set α} {P : ℝ → α} {a b : ℝ} (hP : D.IsCurve P a b) (hS : MapsTo P (Icc a b) S) :
    intDist D S (P a) (P b) ≤ D.len P a b :=
  internalEDist_le_curveLength hP.1 hP.2 fun t ht => ⟨P t, hS ht, rfl⟩

theorem le_intDist (D : ExtMetric α) {S : Set α} {x y : α} {c : ℝ≥0∞}
    (h : ∀ P : ℝ → α, D.IsCurve P 0 1 → MapsTo P (Icc 0 1) S → P 0 = x → P 1 = y → D.len P 0 1 ≠ ∞ → c ≤ D.len P 0 1) :
    c ≤ intDist D S x y := by
  refine le_iInf fun γ => ?_
  by_cases hL : pathLength γ.1 = ∞
  · rw [hL]; exact le_top
  · refine h (fun t => D.val (γ.1.extend t)) ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩ (fun t _ => ?_) ?_ ?_ hL
    · obtain ⟨u, hu, he⟩ := γ.2 (projIcc 0 1 zero_le_one t)
      have : D.val (γ.1.extend t) = u := he.symm
      change D.val (γ.1.extend t) ∈ S
      rw [this]; exact hu
    · rw [Path.extend_zero]; rfl
    · rw [Path.extend_one]; rfl

theorem le_intDist_self (D : ExtMetric α) (S : Set α) (x y : α) : D (x, y) ≤ intDist D S x y :=
  edist_le_internalEDist (D.pt '' S) (D.pt x) (D.pt y)

theorem intDist_anti (D : ExtMetric α) {S T : Set α} (h : S ⊆ T) (x y : α) : intDist D T x y ≤ intDist D S x y :=
  internalEDist_anti (image_mono h) _ _

theorem intDist_tri (D : ExtMetric α) (S : Set α) : Tri (intDist D S) := fun _ _ _ => internalEDist_triangle _ _ _ _

theorem intDist_comm (D : ExtMetric α) (S : Set α) (x y : α) : intDist D S x y = intDist D S y x := internalEDist_comm _ _ _

theorem intDist_self (D : ExtMetric α) {S : Set α} {x : α} (hx : x ∈ S) : intDist D S x x = 0 := internalEDist_self ⟨x, hx, rfl⟩

theorem mem_of_intDist_ne_top (D : ExtMetric α) {S : Set α} {x y : α} (h : intDist D S x y ≠ ∞) : x ∈ S ∧ y ∈ S := by
  constructor
  · by_contra hx
    exact h (internalEDist_eq_top_of_notMem_left (by rintro ⟨u, hu, he⟩; exact hx (by rwa [← show u = x from he])))
  · by_contra hx
    exact h (internalEDist_eq_top_of_notMem_right (by rintro ⟨u, hu, he⟩; exact hx (by rwa [← show u = y from he])))

/-- Continuous induction: a curve which locally, seen from every point, is not longer. -/
theorem dist_le_len_of_locally {D : ExtMetric α} {D' : ExtMetric β} {P : ℝ → α} {Q : ℝ → β} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, D' (Q t, Q s) ≤ D (P t, P s)) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    D' (Q s, Q t) ≤ D.len P s t := by
  let T : Set ℝ := {t | ∀ r ∈ Icc s t, D' (Q s, Q r) ≤ D.len P s r}
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs
  have key : Icc s b ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (isClosed_of_closure_subset fun u hu => ?_) (fun r hr => ?_) ?_
    · have huI : u ∈ Icc s b := closure_minimal inter_subset_right isClosed_Icc hu
      refine ⟨?_, huI⟩
      by_cases hex : ∃ v ∈ T, u ≤ v
      · obtain ⟨v, hv, huv⟩ := hex
        exact fun r hr => hv r ⟨hr.1, hr.2.trans huv⟩
      push Not at hex
      intro r hr
      rcases hr.2.lt_or_eq with hru | rfl
      · obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hu _ isOpen_Ioi (show u ∈ Ioi r from hru)
        exact hv2.1 r ⟨hr.1, le_of_lt hv1⟩
      · obtain ⟨O, hO, hrO, hOs⟩ := mem_nhdsWithin.1 (h r (hsub huI))
        obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hu O hO hrO
        have hvr : v ≤ r := (hex v hv2.1).le
        have h1 : D' (Q r, Q v) ≤ D (P r, P v) := hOs ⟨hv1, hsub hv2.2⟩
        calc D' (Q s, Q r) ≤ D' (Q s, Q v) + D' (Q v, Q r) := D'.triangle _ _ _
          _ ≤ D.len P s v + D.len P v r := by
              refine add_le_add (hv2.1 v ⟨hv2.2.1, le_rfl⟩) ?_
              rw [D'.comm]
              refine h1.trans ?_
              rw [D.comm]
              exact D.le_len P hvr
          _ = D.len P s r := D.len_add P hv2.2.1 hvr
    · have : r = s := le_antisymm hr.2 hr.1
      rw [this, D'.self]; exact bot_le
    · rintro u ⟨hu, hu2⟩
      have huI : u ∈ Icc s b := ⟨hu2.1, hu2.2.le⟩
      obtain ⟨O, hO, huO, hOs⟩ := mem_nhdsWithin.1 (h u (hsub huI))
      obtain ⟨e, he, heO⟩ := Metric.isOpen_iff.1 hO u huO
      have hlt : u < min b (u + e) := lt_min hu2.2 (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hlt] with v hv r hr
      rcases le_total r u with hru | hur
      · exact hu r ⟨hr.1, hru⟩
      have hrb : r ≤ b := hr.2.trans (hv.2.le.trans (min_le_left _ _))
      have hrO : r ∈ O := heO (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        have := hv.2.trans_le (min_le_right b (u + e)); linarith [hr.2])
      calc D' (Q s, Q r) ≤ D' (Q s, Q u) + D' (Q u, Q r) := D'.triangle _ _ _
        _ ≤ D.len P s u + D.len P u r :=
            add_le_add (hu u ⟨hu2.1, le_rfl⟩) ((hOs ⟨hrO, hs.trans hr.1, hrb⟩ : D' (Q u, Q r) ≤ D (P u, P r)).trans (D.le_len P hur))
        _ = D.len P s r := D.len_add P hu2.1 hur
  exact key ⟨hst, ht⟩ t ⟨hst, le_rfl⟩

theorem len_le_of_dist_le {D : ExtMetric α} {D' : ExtMetric β} {P : ℝ → α} {Q : ℝ → β} {a b : ℝ}
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → D' (Q s, Q t) ≤ D.len P s t) : D'.len Q a b ≤ D.len P a b := by
  rw [ExtMetric.len_eq_partitionLengthSup]
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hm : ∀ i ≤ n, a ≤ t i ∧ t i ≤ b := fun i hi =>
    ⟨h0 ▸ ht.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hi) (Nat.zero_le _), hn ▸ ht.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi⟩
  have key : ∀ k ≤ n, ∑ i ∈ Finset.range k, edist ((D'.pt ∘ Q) (t (i + 1))) ((D'.pt ∘ Q) (t i)) ≤ D.len P (t 0) (t k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hle : t k ≤ t (k + 1) := ht.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 hk) (by omega)
      rw [Finset.sum_range_succ, ← D.len_add P (ht.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 (by omega)) (Nat.zero_le _)) hle]
      refine add_le_add (ih (by omega)) ?_
      rw [edist_comm]
      exact h _ _ (hm k (by omega)).1 hle (hm (k + 1) hk).2
  have := key n le_rfl
  rwa [h0, hn] at this

theorem isCurve_of_locally {D : ExtMetric α} {D' : ExtMetric β} {P : ℝ → α} {Q : ℝ → β} {a b : ℝ} (hP : D.IsCurve P a b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, D' (Q t, Q s) ≤ D (P t, P s)) : D'.IsCurve Q a b := by
  refine ⟨hP.1, fun t ht => ?_⟩
  refine tendsto_iff_edist_tendsto_0.2 ?_
  have h0 : Tendsto (fun s => edist ((D.pt ∘ P) s) ((D.pt ∘ P) t)) (𝓝[Icc a b] t) (𝓝 0) := tendsto_iff_edist_tendsto_0.1 (hP.2 t ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h t ht] with s hs
  rw [edist_comm, edist_comm ((D.pt ∘ P) s)]
  exact hs

/-- **Local comparison of internal distances.** -/
theorem intDist_le_of_locally {D : ExtMetric α} {D' : ExtMetric β} {S : Set α} {S' : Set β} (e : α → β) (he : MapsTo e S S')
    (h : ∀ x ∈ S, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ z ∈ S, D (x, z) < δ → D' (e x, e z) ≤ D (x, z)) (x y : α) :
    intDist D' S' (e x) (e y) ≤ intDist D S x y := by
  refine le_intDist D fun P hP hS h0 h1 _ => ?_
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] t, D' ((e ∘ P) t, (e ∘ P) s) ≤ D (P t, P s) := by
    intro t ht
    obtain ⟨δ, hδ, hz⟩ := h (P t) (hS ht)
    have h2 : Tendsto (fun s => edist ((D.pt ∘ P) s) ((D.pt ∘ P) t)) (𝓝[Icc 0 1] t) (𝓝 0) := tendsto_iff_edist_tendsto_0.1 (hP.2 t ht)
    filter_upwards [h2.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with s hs1 hs2
    refine hz _ (hS hs2) ?_
    rw [edist_comm] at hs1
    exact hs1
  have h3 := intDist_le_len D' (isCurve_of_locally hP hl) (S := S') fun t ht => he (hS ht)
  simp only [Function.comp_apply, h0, h1] at h3
  exact h3.trans (len_le_of_dist_le fun s t hs hst ht => dist_le_len_of_locally hl hs hst ht)

/-- The length of a curve of finite length has no jumps. -/
theorem tendsto_len {D : ExtMetric α} {P : ℝ → α} (hP : D.IsCurve P 0 1) (hL : D.len P 0 1 ≠ ∞) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun s => D.len P (min s t) (max s t)) (𝓝[Icc 0 1] t) (𝓝 0) := by
  let V : ℝ → ℝ := fun s => (D.len P 0 s).toReal
  have hfin : ∀ {s u : ℝ}, 0 ≤ s → u ≤ 1 → D.len P s u ≠ ∞ := fun hs hu => ne_top_of_le_ne_top hL (curveLength_mono _ hs hu)
  have hV : ContinuousOn V (Icc 0 1) := by
    refine (HigherDimLQGMetric.continuousOn_variationOnFromTo zero_le_one hP.2 hL).congr fun s hs => ?_
    rw [variationOnFromTo.eq_of_le _ _ hs.1, inter_eq_right.2 (Icc_subset_Icc_right hs.2)]
    rfl
  have hlen : ∀ s u, 0 ≤ s → s ≤ u → u ≤ 1 → D.len P s u = ENNReal.ofReal (V u - V s) := by
    intro s u hs hsu hu
    have h1 := D.len_add P hs hsu
    have h2 : V u = V s + (D.len P s u).toReal := by
      simp only [V]
      rw [← h1, ENNReal.toReal_add (hfin le_rfl (hsu.trans hu)) (hfin hs hu)]
    rw [h2, add_sub_cancel_left, ENNReal.ofReal_toReal (hfin hs hu)]
  have h3 : Tendsto (fun s => ENNReal.ofReal |V s - V t|) (𝓝[Icc 0 1] t) (𝓝 0) := by
    have h4 : Tendsto (fun s => |V s - V t|) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have h5 : Tendsto (fun s => |V s - V t|) (𝓝[Icc 0 1] t) (𝓝 |V t - V t|) := ((hV t ht).sub (tendsto_const_nhds (x := V t))).abs
      rwa [sub_self, abs_zero] at h5
    simpa using ENNReal.tendsto_ofReal h4
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hmono : ∀ s u, 0 ≤ s → s ≤ u → u ≤ 1 → V s ≤ V u := fun s u hs hsu hu =>
    ENNReal.toReal_mono (hfin le_rfl hu) (curveLength_mono _ le_rfl hsu)
  rcases le_total s t with h | h
  · rw [min_eq_left h, max_eq_right h, hlen s t hs.1 h ht.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono s t hs.1 h ht.2))]
  · rw [min_eq_right h, max_eq_left h, hlen t s ht.1 h hs.2, abs_of_nonneg (sub_nonneg.2 (hmono t s ht.1 h hs.2))]

theorem intDist_le_of_le {D : ExtMetric α} {D' : ExtMetric β} {S : Set α} {S' : Set β} (e : α → β) (he : MapsTo e S S')
    (h : ∀ x ∈ S, ∀ z ∈ S, D' (e x, e z) ≤ D (x, z)) (x y : α) : intDist D' S' (e x) (e y) ≤ intDist D S x y :=
  intDist_le_of_locally e he (fun a ha => ⟨1, one_pos, fun z hz _ => h a ha z hz⟩) x y

/-- If the internal metrics on `S` of two metrics are related by `e`, so are those on every subset of `S`. -/
theorem intDist_le_of_intDist_le {D : ExtMetric α} {D' : ExtMetric β} {S T : Set α} {T' : Set β} (hTS : T ⊆ S) (e : α → β) (he : MapsTo e T T')
    (h : ∀ x ∈ S, ∀ z ∈ S, D' (e x, e z) ≤ intDist D S x z) (x y : α) : intDist D' T' (e x) (e y) ≤ intDist D T x y := by
  refine le_intDist D fun P hP hT h0 h1 hL => ?_
  have hle : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → D' ((e ∘ P) s, (e ∘ P) t) ≤ D.len P s t := fun s t hs hst ht =>
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
    (h _ (hTS (hT (hsub (left_mem_Icc.2 hst)))) _ (hTS (hT (hsub (right_mem_Icc.2 hst))))).trans
      (intDist_le_len D ⟨hst, hP.2.mono hsub⟩ fun r hr => hTS (hT (hsub hr)))
  -- `t ↦ len P 0 t` is continuous because the length is finite
  have hcurve : D'.IsCurve (e ∘ P) 0 1 := by
    refine ⟨zero_le_one, fun t ht => tendsto_iff_edist_tendsto_0.2 ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_len hP hL ht) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hle s t hs.1 h ht.2
    · rw [min_eq_right h, max_eq_left h, edist_comm]; exact hle t s ht.1 h hs.2
  have h3 := intDist_le_len D' hcurve (S := T') fun t ht => he (hT ht)
  simp only [Function.comp_apply, h0, h1] at h3
  exact h3.trans (len_le_of_dist_le hle)

theorem intDist_congr_subset {D D' : ExtMetric α} {S T : Set α} (hTS : T ⊆ S) (h : ∀ x ∈ S, ∀ z ∈ S, intDist D S x z = intDist D' S x z) (x y : α) :
    intDist D T x y = intDist D' T x y :=
  le_antisymm
    (intDist_le_of_intDist_le hTS id (mapsTo_id _) (fun x hx z hz => (le_intDist_self D S x z).trans (h x hx z hz).le) x y)
    (intDist_le_of_intDist_le hTS id (mapsTo_id _) (fun x hx z hz => (le_intDist_self D' S x z).trans (h x hx z hz).ge) x y)

/-- Curves of finite length in `S` are continuous for the ambient topology. -/
def CurvesCont [TopologicalSpace α] (D : ExtMetric α) (S : Set α) : Prop :=
  ∀ (P : ℝ → α) (a b : ℝ), D.IsCurve P a b → MapsTo P (Icc a b) S → D.len P a b ≠ ∞ → ContinuousOn P (Icc a b)

theorem curvesCont_of_continuous [TopologicalSpace α] {D : ExtMetric α} (hD : Continuous D.val) (S : Set α) : CurvesCont D S :=
  fun _ _ _ hP _ _ => hD.comp_continuousOn hP.2

/-- **Localisation of an internal distance on an open cover.** -/
theorem le_intDist_of_cover [TopologicalSpace α] {ι : Type*} {D : ExtMetric α} {S : Set α} (hD : CurvesCont D S) {T : ι → Set α} (hT : ∀ i, IsOpen (T i))
    (hcov : S ⊆ ⋃ i, T i) {E : α → α → ℝ≥0∞} (hE : Tri E) (h : ∀ i, ∀ x ∈ S ∩ T i, ∀ y ∈ S ∩ T i, E x y ≤ intDist D (S ∩ T i) x y) (x y : α) :
    E x y ≤ intDist D S x y := by
  refine le_intDist D fun P hP hS h0 h1 hL => ?_
  have key := le_of_cover hT hE zero_le_one (hD P 0 1 hP hS hL) (fun t ht => mem_iUnion.1 (hcov (hS ht))) (ℓ := D.len P)
    (fun s t u _ hst htu _ => (D.len_add _ hst htu).le) (fun i s t hs hst ht hi => by
      have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
      have hm : MapsTo P (Icc s t) (S ∩ T i) := fun r hr => ⟨hS (hsub hr), hi r hr⟩
      exact (h i _ (hm (left_mem_Icc.2 hst)) _ (hm (right_mem_Icc.2 hst))).trans (intDist_le_len D ⟨hst, hP.2.mono hsub⟩ hm))
  rwa [h0, h1] at key

theorem intDist_univ {D : ExtMetric α} (hD : D.IsLength) (x y : α) : intDist D univ x y = D (x, y) := by
  have hi : D.pt '' univ = univ := image_univ_of_surjective fun z => ⟨z, rfl⟩
  rw [intDist, hi]
  exact hD x y

theorem isLength_of_intDist {D : ExtMetric α} (h : ∀ x y, intDist D univ x y ≤ D (x, y)) : D.IsLength := fun x y => by
  have hi : D.pt '' univ = univ := image_univ_of_surjective fun z => ⟨z, rfl⟩
  have h1 := le_antisymm (h x y) (le_intDist_self D univ x y)
  rwa [intDist, hi] at h1

/-- Transport of a metric by an injective map. -/
def pullMet (D : ExtMetric β) (e : α → β) (he : Function.Injective e) : ExtMetric α where
  dist p := D (e p.1, e p.2)
  isExtMetric := ⟨fun x => D.self _, fun _ _ h => he ((D.eq_zero_iff _ _).1 h), fun _ _ => D.comm _ _, fun _ _ _ => D.triangle _ _ _⟩

@[simp] theorem pullMet_apply (D : ExtMetric β) (e : α → β) (he : Function.Injective e) (p : α × α) : pullMet D e he p = D (e p.1, e p.2) := rfl

theorem intDist_pullMet (D : ExtMetric β) (e : α → β) (he : Function.Injective e) (S : Set α) (x y : α) :
    intDist (pullMet D e he) S x y = intDist D (e '' S) (e x) (e y) := by
  have : Nonempty α := ⟨x⟩
  refine le_antisymm ?_ (intDist_le_of_le e (mapsTo_image e S) (fun _ _ _ _ => le_rfl) x y)
  have h := intDist_le_of_le (D := D) (D' := pullMet D e he) (S := e '' S) (S' := S) (Function.invFun e)
    (by rintro _ ⟨u, hu, rfl⟩; rwa [Function.leftInverse_invFun he u])
    (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; simp only [pullMet_apply, Function.leftInverse_invFun he _]; exact le_rfl) (e x) (e y)
  rwa [Function.leftInverse_invFun he x, Function.leftInverse_invFun he y] at h

end AllChargeCovariance.Plane
