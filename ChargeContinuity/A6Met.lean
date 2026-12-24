import ChargeContinuity.A6Min

/-!
# `StA6`, part 5: `M = (w·D)(·,·;U)` as a length metric on `U`

* `Std D U w p Pl m b₁`: the standing hypotheses of `StA6`.
* `locMet h : LSCMetric U`: the metric `M` on the space `U`, lower semicontinuous for the Euclidean topology; `locMet_apply`.
* `locMet_len`: its curve length is `∫ w ds_D`; `isPath_of_locMet`: its curves of finite length are the paths of `D` in `U`; `locMet_isLength`: it is a length metric.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight IsMin)
open scoped ENNReal NNReal

namespace ChargeContinuity.A6
variable {d : ℕ} {D : ExtMetric (Space d)} {U K : Set (Space d)} {w w' : Space d → ℝ} {u v s t κ p m b₁ L M : ℝ} {x y : Space d} {Pl : Set (Space d)}

/-- **the standing hypotheses of `StA6`**: `U` open and bounded, `w` as in (1.3) with exponent `p > b₁ ≥ 0`, `D` locally regular with `D(x,y) ≥ m (|x-y| ∧ 1)^{b₁}` on `U` -/
structure Std (D : ExtMetric (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl : Set (Space d)) (m b₁ : ℝ) : Prop where
  isOpen : IsOpen U
  bounded : Bornology.IsBounded U
  weight : IsBdyWeight U w p Pl
  b_nonneg : 0 ≤ b₁
  lt : b₁ < p
  reg : Reg D
  m_pos : 0 < m
  low : LowB D U m b₁

namespace Std

theorem cont (h : Std D U w p Pl m b₁) : ContinuousOn w U := bdy_cont h.weight
theorem wpos (h : Std D U w p Pl m b₁) : ∀ x ∈ U, 0 < w x := bdy_pos h.weight

/-- finite values are attained by a path of constant speed -/
theorem exists_minimizer (h : Std D U w p Pl m b₁) (hf : wdist D w U x y < ∞) : ∃ P : ℝ → Space d, IsCS D w U P (wdist D w U x y).toReal ∧ P 0 = x ∧ P 1 = y :=
  A6.exists_minimizer h.isOpen h.bounded h.weight h.b_nonneg h.lt h.reg h.m_pos h.low hf

theorem lsc (h : Std D U w p Pl m b₁) : LowerSemicontinuousOn (fun q : Space d × Space d => wdist D w U q.1 q.2) (U ×ˢ U) :=
  lowerSemicontinuousOn_wdist h.isOpen h.bounded h.weight h.b_nonneg h.lt h.reg h.m_pos h.low

end Std

theorem len_mono_of {α β : Type*} (E : ExtMetric α) (E' : ExtMetric β) {P : ℝ → α} {P' : ℝ → β} (h : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, E (P s, P t) ≤ E' (P' s, P' t)) : E.len P u v ≤ E'.len P' u v :=
  iSup_le fun q => (Finset.sum_le_sum fun i _ => h _ (q.2.2.2 (i + 1)) _ (q.2.2.2 i)).trans
    (le_iSup (fun q : ℕ × {u' : ℕ → ℝ // Monotone u' ∧ ∀ i, u' i ∈ Icc u v} => ∑ i ∈ Finset.range q.1, edist ((E'.pt ∘ P') (q.2.1 (i + 1))) ((E'.pt ∘ P') (q.2.1 i))) q)

theorem len_le_of_le_len {α β : Type*} (E : ExtMetric α) (E' : ExtMetric β) {P : ℝ → α} {P' : ℝ → β} (h : ∀ s t, u ≤ s → s ≤ t → t ≤ v → E (P s, P t) ≤ E'.len P' s t) : E.len P u v ≤ E'.len P' u v := by
  refine iSup_le fun q => ?_
  have hm := q.2.2.1
  have hI := q.2.2.2
  refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i ∈ Finset.range q.1, E'.len P' (q.2.1 i) (q.2.1 (i + 1))).trans ?_
  · change E (P (q.2.1 (i + 1)), P (q.2.1 i)) ≤ _
    rw [E.comm]; exact h _ _ (hI i).1 (hm (Nat.le_succ i)) (hI _).2
  · have h1 : ∀ n, ∑ i ∈ Finset.range n, E'.len P' (q.2.1 i) (q.2.1 (i + 1)) = E'.len P' (q.2.1 0) (q.2.1 n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, E'.len_add P' (hm (Nat.zero_le n)) (hm (Nat.le_succ n))]
    rw [h1]
    exact eVariationOn.mono _ (Icc_subset_Icc (hI 0).1 (hI _).2)

/-- **`M = (w·D)(·,·;U)` as an lsc separating extended metric on `U`** -/
def locMet (h : Std D U w p Pl m b₁) : LSCMetric U :=
  ⟨fun q => wdist D w U q.1 q.2, ⟨fun x => wdist_self D w x.2, fun x y h0 => Subtype.ext ((D.eq_zero_iff _ _).1 (le_zero_iff.1 ((le_wdist h.weight.one_le _ _).trans_eq h0))),
    fun x y => wdist_comm h.reg h.cont h.wpos _ _, fun x y z => wdist_triangle h.reg h.cont h.wpos _ _ _⟩, fun q c hc => by
    have h1 : Continuous fun q : U × U => ((q.1 : Space d), (q.2 : Space d)) := by fun_prop
    have h2 : ∀ q : U × U, ((q.1 : Space d), (q.2 : Space d)) ∈ U ×ˢ U := fun q => ⟨q.1.2, q.2.2⟩
    exact (tendsto_nhdsWithin_iff.2 ⟨h1.continuousAt, Eventually.of_forall h2⟩).eventually (h.lsc _ (h2 q) c hc)⟩

theorem locMet_apply (h : Std D U w p Pl m b₁) (x y : U) : locMet h (x, y) = wdist D w U x y := rfl

theorem locMet_apply' (h : Std D U w p Pl m b₁) (x y : U) : (locMet h).toExtMetric (x, y) = wdist D w U x y := rfl

/-- a curve of finite length for `M` is a path of `D` in `U` (so it is Euclidean continuous) -/
theorem isPath_of_locMet (h : Std D U w p Pl m b₁) {P : ℝ → U} (hP : (locMet h).toExtMetric.IsCurve P u v) (hL : (locMet h).toExtMetric.len P u v ≠ ∞) : IsPath D (fun s => (P s : Space d)) u v := by
  have h1 : Continuous fun z : (locMet h).toExtMetric.Space => D.pt ((locMet h).toExtMetric.val z : Space d) :=
    (LipschitzWith.of_edist_le (f := fun z : (locMet h).toExtMetric.Space => D.pt ((locMet h).toExtMetric.val z : Space d)) fun a b => le_wdist h.weight.one_le _ _).continuous
  refine ⟨⟨hP.1, h1.comp_continuousOn hP.2⟩, ne_top_of_le_ne_top hL (len_mono_of _ _ fun s _ t _ => ?_)⟩
  rw [locMet_apply']; exact le_wdist h.weight.one_le _ _

/-- for a path in `U` there is a positive continuous weight `w'` on the whole space with the same weighted lengths, and `w'·D ≤ (w·D)(·,·;U)` between the points of the path -/
theorem exists_weight_path (h : Std D U w p Pl m b₁) {P : ℝ → Space d} (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) :
    ∃ w' : Space d → ℝ, (∀ s t, u ≤ s → s ≤ t → t ≤ v → wlen D w P s t = (weylMet D w').len P s t) ∧ ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, weylMet D w' (P s, P t) ≤ wdist D w U (P s) (P t) := by
  have hsub : ∀ s t, u ≤ s → s ≤ t → t ≤ v → wdist D w U (P s) (P t) ≤ wlen D w P u v := fun s t hs hst ht =>
    (wdist_le (A7.isPath_sub hP hs hst ht) (hPU.mono_left (Icc_subset_Icc hs ht))).trans (wlen_sub_le h.reg h.cont h.wpos hP hPU hs hst ht)
  have hfin := (wlen_lt_top h.reg h.cont hP hPU).ne
  have hK : IsCompact (P '' Icc u v) := isCompact_Icc.image_of_continuousOn (isCurve_continuousOn h.reg hP.curve)
  obtain ⟨κ, hκ, hc⟩ := exists_core_eq (M := (wlen D w P u v).toReal + 1) h.isOpen h.weight h.b_nonneg h.lt hK hPU.image_subset h.m_pos (by positivity)
  obtain ⟨w', c1, c2, c3⟩ := exists_ext_core h.weight hκ
  have hlt : wlen D w P u v < ENNReal.ofReal ((wlen D w P u v).toReal + 1) := (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 (lt_add_one _)
  have hcore := (hc D h.reg h.low).1 _ u v hP hPU hlt.le ⟨u, left_mem_Icc.2 hP.curve.1, mem_image_of_mem _ (left_mem_Icc.2 hP.curve.1)⟩
  refine ⟨w', fun s t hs hst ht => wlen_eq_len h.reg c1 c2 hP (fun t ht => c3 (hcore ht)) hs hst ht, fun s hs t ht => ?_⟩
  have h3 : wdist D w U (P s) (P t) ≤ wlen D w P u v := by
    rcases le_total s t with hst | hst
    · exact hsub s t hs.1 hst ht.2
    · rw [wdist_comm h.reg h.cont h.wpos]; exact hsub t s ht.1 hst hs.2
  rw [← (hc D h.reg h.low).2 _ _ (Or.inl (mem_image_of_mem P hs)) (h3.trans_lt hlt), wdist_eq_intDist h.reg c1 c2 c3]
  exact Tkt.le_intDist

/-- **the length of a path for `M` is `∫ w ds_D`** -/
theorem locMet_len (h : Std D U w p Pl m b₁) {P : ℝ → U} (hP : IsPath D (fun s => (P s : Space d)) u v) : (locMet h).toExtMetric.len P u v = wlen D w (fun s => (P s : Space d)) u v := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ → Space d, R = fun s => (P s : Space d) := ⟨_, rfl⟩
  have hRP : ∀ s, (P s : Space d) = R s := fun s => (congrFun hR s).symm
  rw [← hR] at hP ⊢
  have hPU : MapsTo R (Icc u v) U := fun s _ => hRP s ▸ (P s).2
  obtain ⟨w', h1, h2⟩ := exists_weight_path h hP hPU
  rw [h1 u v le_rfl hP.curve.1 le_rfl]
  have h3 : ∀ s t, u ≤ s → s ≤ t → t ≤ v → (locMet h).toExtMetric (P s, P t) ≤ (weylMet D w').len R s t := fun s t hs hst ht => by
    rw [locMet_apply', hRP, hRP, ← h1 s t hs hst ht]
    exact wdist_le (A7.isPath_sub hP hs hst ht) (hPU.mono_left (Icc_subset_Icc hs ht))
  have h4 : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, weylMet D w' (R s, R t) ≤ (locMet h).toExtMetric (P s, P t) := fun s hs t ht => by
    rw [locMet_apply', hRP, hRP]; exact h2 s hs t ht
  generalize (locMet h).toExtMetric = M at h3 h4 ⊢
  exact le_antisymm (len_le_of_le_len M (weylMet D w') (P := P) (P' := R) h3) (len_mono_of (weylMet D w') M (P := R) (P' := P) h4)

/-- a path of constant speed is a curve for `M` -/
theorem isCurve_locMet (h : Std D U w p Pl m b₁) {P : ℝ → U} (hP : IsCS D w U (fun s => (P s : Space d)) L) : (locMet h).toExtMetric.IsCurve P 0 1 := by
  refine ⟨zero_le_one, LipschitzOnWith.continuousOn (K := L.toNNReal) fun s hs t ht => ?_⟩
  refine (hP.wdist_le h.reg h.cont h.wpos hs ht).trans_eq ?_
  rw [ENNReal.ofReal_mul hP.nonneg, edist_dist, Real.dist_eq]; rfl

/-- **`M` is a length metric on `U`.** -/
theorem locMet_isLength (h : Std D U w p Pl m b₁) : (locMet h).toExtMetric.IsLength := by
  intro x y
  refine le_antisymm ?_ (edist_le_internalEDist univ ((locMet h).toExtMetric.pt x) ((locMet h).toExtMetric.pt y))
  change _ ≤ wdist D w U x y
  rcases eq_or_ne (wdist D w U x y) ∞ with h0 | h0
  · rw [h0]; exact le_top
  obtain ⟨P, hP, h1, h2⟩ := h.exists_minimizer (lt_top_iff_ne_top.2 h0)
  classical
  let Q : ℝ → U := fun s => if hs : s ∈ Icc (0 : ℝ) 1 then ⟨P s, hP.mapsTo hs⟩ else x
  have hQ : ∀ s ∈ Icc (0 : ℝ) 1, (Q s : Space d) = P s := fun s hs => by simp only [Q, dite_eq_left hs]
  have h3 : (locMet h).toExtMetric.IsCurve Q 0 1 ∧ (locMet h).toExtMetric.len Q 0 1 ≤ wdist D w U x y := by
    have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, wdist D w U (Q s) (Q t) ≤ ENNReal.ofReal ((wdist D w U x y).toReal * |s - t|) := fun s hs t ht => by
      rw [hQ s hs, hQ t ht]; exact hP.wdist_le h.reg h.cont h.wpos hs ht
    have hL : LipschitzOnWith (wdist D w U x y).toReal.toNNReal ((locMet h).toExtMetric.pt ∘ Q) (Icc 0 1) := fun s hs t ht => by
      refine (hlip s hs t ht).trans_eq ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, edist_dist, Real.dist_eq]; rfl
    refine ⟨⟨zero_le_one, hL.continuousOn⟩, ?_⟩
    have h4 := hL.comp_eVariationOn_le (g := id) (s := Icc 0 1) (mapsTo_id _)
    rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h4
    exact h4.trans_eq (ENNReal.ofReal_toReal h0)
  have e0 : Q 0 = x := Subtype.ext ((hQ 0 (left_mem_Icc.2 zero_le_one)).trans h1)
  have e1 : Q 1 = y := Subtype.ext ((hQ 1 (right_mem_Icc.2 zero_le_one)).trans h2)
  have h5 : internalEDist univ ((locMet h).toExtMetric.pt (Q 0)) ((locMet h).toExtMetric.pt (Q 1)) ≤ (locMet h).toExtMetric.len Q 0 1 :=
    internalEDist_le_curveLength h3.1.1 h3.1.2 fun t _ => mem_univ _
  rw [e0, e1] at h5
  exact h5.trans h3.2

end ChargeContinuity.A6
