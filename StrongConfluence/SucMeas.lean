import StrongConfluence.TktShell
import StrongConfluence.LfpMeas
import StrongConfluence.NrmMeas

/-!
# The successful shells, part (a), part 1: success of an annulus is a universally measurable property of the metric

`exists_succ_set`: for `U` open, `S`, `A`, `B` closed there is a set `R` of metrics which is null-measurable for every finite measure, such that `M ∈ R ↔ Succ M U S A B C` for every metric `M` of the class (M1).

Proof. If `M` is not successful there are two crossings; parametrize them on `[0,1]` with constant speed `L₁`, `L₂`. So the complement is the projection of the set `bad` of all `(M, f₁, f₂, L₁, L₂)`: `f_i` is `L_i`-Lipschitz for `M`, stays in `S` and joins `A` to `B` (closed conditions, since
`M` is jointly lower semicontinuous), and `M_U(f₁(s), f₂(t)) ≥ (C/2)(L₁ + L₂) + 1/(n+1)` for all `s`, `t` in a countable dense set with `f₁(s), f₂(t) ∈ U`. The internal metric `M_U` is a countable infimum of the metrics `M^{[F_n]}`, `F_n` compact, which are lower semicontinuous.
Countably many times suffice, because `M_U` is continuous along the two curves at interior times. Projections of Borel sets are analytic (`Lfp.nullMeasurableSet_proj_metric`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace StrongConfluence.Suc

variable {d : ℕ}

/-! ### The internal metric of an open set -/

/-- a compact exhaustion of an open set -/
theorem exists_exhaustion {U : Set (Space d)} (hU : IsOpen U) : ∃ F : ℕ → Set (Space d), (∀ n, IsCompact (F n)) ∧ (∀ n, F n ⊆ U) ∧ ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' E n, fun n => (E.isCompact n).image continuous_subtype_val, fun n => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun K hK hKU => ?_⟩
  have h1 : IsCompact (Subtype.val ⁻¹' K : Set U) := Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hK
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact h1
  exact ⟨n, fun x hx => ⟨⟨x, hKU hx⟩, hn hx, rfl⟩⟩

theorem intDist_open {U : Set (Space d)} {F : ℕ → Set (Space d)} (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) {D : ExtMetric (Space d)} (hD : Reg D) (x y : Space d) :
    ⨅ n, intDist D (F n) x y = intDist D U x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => intDist_anti (h1 n) x y)
  obtain ⟨P, L, hP, rfl, rfl, hL⟩ := exists_arc_lt hc
  obtain ⟨n, hn⟩ := h2 _ (isCompact_Icc.image_of_continuousOn (hP.continuousOn hD)) (image_subset_iff.2 hP.mapsTo)
  have h3 := (hP.of_mapsTo (image_subset_iff.1 hn)).intDist_le (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1)
  rw [zero_sub, abs_neg, abs_of_nonneg hP.1] at h3
  exact (iInf_le _ n).trans_lt (h3.trans_lt hL)

/-! ### Crossings with constant speed -/

/-- `f : [0,1] → S` is `L`-Lipschitz for `D` and joins `A` to `B` -/
structure CS (D : ExtMetric (Space d)) (S A B : Set (Space d)) (f : C(I, Space d)) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  lip : ∀ s t : I, D (f s, f t) ≤ ENNReal.ofReal (L * |(s : ℝ) - t|)
  mem : ∀ s, f s ∈ S
  left : f 0 ∈ A
  right : f 1 ∈ B

theorem isClosed_CS {S A B : Set (Space d)} (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | CS q.1.toExtMetric S A B q.2.1 q.2.2} := by
  have h0 : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)
  have hev : ∀ s : I, Continuous fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => q.2.1 s := fun s => (continuous_eval_const s).comp (continuous_fst.comp continuous_snd)
  have h1 : IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | ∀ s t : I, q.1.toExtMetric (q.2.1 s, q.2.1 t) ≤ ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
    have h2 := (h0.comp (g := fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => (q.1, (q.2.1 s, q.2.1 t))) (continuous_fst.prodMk ((hev s).prodMk (hev t)))).isClosed_epigraph
    exact h2.preimage (f := fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => (q, ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|))) (continuous_id.prodMk (ENNReal.continuous_ofReal.comp (by fun_prop)))
  have h2 : IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | ∀ s, q.2.1 s ∈ S} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => hS.preimage (hev s)
  have h3 : IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | 0 ≤ q.2.2} := isClosed_le continuous_const (by fun_prop)
  convert (((h3.inter h1).inter h2).inter (hA.preimage (hev 0))).inter (hB.preimage (hev 1)) using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩

section
variable {D : ExtMetric (Space d)} {S A B U : Set (Space d)} {f : C(I, Space d)} {L : ℝ}

theorem CS.lipschitz (h : CS D S A B f L) : LipschitzOnWith L.toNNReal (D.pt ∘ IccExtend zero_le_one f) (Icc 0 1) := fun s hs t ht => by
  have h1 := h.lip ⟨s, hs⟩ ⟨t, ht⟩
  rw [ENNReal.ofReal_mul h.nonneg] at h1
  have e : ENNReal.ofReal |s - t| = edist s t := by rw [edist_dist, Real.dist_eq]
  rw [e] at h1
  simp only [Function.comp_apply, IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
  exact h1

theorem CS.len_le (h : CS D S A B f L) {s t : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t) (ht : t ≤ 1) : D.len (IccExtend zero_le_one f) s t ≤ ENNReal.ofReal (L * (t - s)) := by
  have h1 := (h.lipschitz.mono (Icc_subset_Icc hs ht)).comp_eVariationOn_le (mapsTo_id (Icc s t))
  rw [eVariationOn_id_Icc] at h1
  rw [ENNReal.ofReal_mul h.nonneg]
  exact h1

theorem CS.isCrossing (h : CS D S A B f L) : IsCrossing D S A B (IccExtend zero_le_one f) 0 1 := by
  refine ⟨⟨zero_le_one, h.lipschitz.continuousOn⟩, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.len_le le_rfl zero_le_one le_rfl), fun s hs => ?_, ?_, ?_⟩
  · rw [IccExtend_of_mem _ _ hs]; exact h.mem _
  · rw [IccExtend_left]; exact h.left
  · rw [IccExtend_right]; exact h.right

/-- every crossing has a parametrization on `[0,1]` with constant speed -/
theorem exists_CS (hD : Reg D) {P : ℝ → Space d} {a b : ℝ} (h : IsCrossing D S A B P a b) : ∃ f : C(I, Space d), CS D S A B f (D.len P a b).toReal ∧ range f ⊆ P '' Icc a b := by
  obtain ⟨Q, hQ, h0, h1, himg⟩ := exists_arc_of_curve h.curve h.finite h.mapsTo
  set l := (D.len P a b).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  have hmem : ∀ s : I, l * (s : ℝ) ∈ Icc 0 l := fun s => ⟨mul_nonneg hl s.2.1, mul_le_of_le_one_right hl s.2.2⟩
  refine ⟨⟨fun s => Q (l * s), (hQ.continuousOn hD).comp_continuous (by fun_prop) hmem⟩, ⟨hl, fun s t => ?_, fun s => hQ.mapsTo (hmem s), ?_, ?_⟩, ?_⟩
  · refine (hQ.dist_le (hmem s) (hmem t)).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg hl]
  · change Q (l * ((0 : I) : ℝ)) ∈ A
    rw [Icc.coe_zero, mul_zero, h0]; exact h.left
  · change Q (l * ((1 : I) : ℝ)) ∈ B
    rw [Icc.coe_one, mul_one, h1]; exact h.right
  · rintro _ ⟨s, rfl⟩
    rw [← himg]; exact ⟨_, hmem s, rfl⟩

/-- at an interior time the curve is continuous for the internal metric of `U` -/
theorem CS.eventually (h : CS D S A B f L) (hU : IsOpen U) {s₀ : I} (hs : f s₀ ∈ U) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, f s ∈ U ∧ intDist D U (f s) (f s₀) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hU.preimage f.continuous).mem_nhds hs)
  have hδ' : 0 < min δ (ε / (L + 1)) := lt_min hδ (div_pos hε (by linarith [h.nonneg]))
  filter_upwards [Metric.ball_mem_nhds s₀ hδ'] with s hsb
  have hsd : |(s : ℝ) - s₀| < min δ (ε / (L + 1)) := hsb
  refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hsb), ?_⟩
  have key : ∀ u v : I, (u : ℝ) ≤ v → (∀ w : I, (u : ℝ) ≤ w → (w : ℝ) ≤ v → |(w : ℝ) - s₀| < δ) → intDist D U (f u) (f v) ≤ ENNReal.ofReal (L * (v - u)) := fun u v huv hw => by
    have h1 := intDist_le_len (D := D) (U := U) (P := IccExtend zero_le_one f) (a := u) (b := v) ⟨huv, h.isCrossing.curve.2.mono (Icc_subset_Icc u.2.1 v.2.2)⟩ fun w hw' => by
      have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨u.2.1.trans hw'.1, hw'.2.trans v.2.2⟩
      rw [IccExtend_of_mem _ _ hwI]
      exact hball (hw ⟨w, hwI⟩ hw'.1 hw'.2)
    simp only [IccExtend_val] at h1
    exact h1.trans (h.len_le u.2.1 huv v.2.2)
  have hb : ∀ {x : ℝ}, 0 ≤ x → x < min δ (ε / (L + 1)) → ENNReal.ofReal (L * x) ≤ ENNReal.ofReal ε := fun {x} h0 hx => by
    have h1 : x * (L + 1) < ε := (lt_div_iff₀ (by linarith [h.nonneg])).1 (hx.trans_le (min_le_right _ _))
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rcases le_total (s : ℝ) s₀ with hle | hle
  · have h2 : |(s : ℝ) - s₀| = s₀ - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    rw [h2] at hsd
    exact (key s s₀ hle fun w h3 h4 => by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h4)]; linarith [min_le_left δ (ε / (L + 1))]).trans (hb (sub_nonneg.2 hle) hsd)
  · have h2 : |(s : ℝ) - s₀| = s - s₀ := abs_of_nonneg (sub_nonneg.2 hle)
    rw [h2] at hsd
    rw [intDist_comm]
    exact (key s₀ s hle fun w h3 h4 => by rw [abs_of_nonneg (sub_nonneg.2 h3)]; linarith [min_le_left δ (ε / (L + 1))]).trans (hb (sub_nonneg.2 hle) hsd)

end

/-! ### The complement of success as a projection -/

/-- the parameters: two curves and their speeds -/
abbrev Par (d : ℕ) : Type := (C(I, Space d) × ℝ) × (C(I, Space d) × ℝ)

/-- the failures with gap `1/(n+1)`, tested at the times `e k` -/
def bad (F : ℕ → Set (Space d)) (U S A B : Set (Space d)) (C : ℝ) (e : ℕ → I) (n : ℕ) : Set (LSCMetric (Space d) × Par d) :=
  {q | CS q.1.toExtMetric S A B q.2.1.1 q.2.1.2 ∧ CS q.1.toExtMetric S A B q.2.2.1 q.2.2.2 ∧ ∀ i j, q.2.1.1 (e i) ∈ U → q.2.2.1 (e j) ∈ U →
    ENNReal.ofReal (C / 2) * (ENNReal.ofReal q.2.1.2 + ENNReal.ofReal q.2.2.2) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ⨅ m, intDist q.1.toExtMetric (F m) (q.2.1.1 (e i)) (q.2.2.1 (e j))}

theorem measurableSet_bad {F : ℕ → Set (Space d)} (hF : ∀ n, IsCompact (F n)) {U S A B : Set (Space d)} (hU : IsOpen U) (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) (C : ℝ) (e : ℕ → I) (n : ℕ) :
    MeasurableSet (bad F U S A B C e n) := by
  have := Nrm.secondCountable_metrics (d := d)
  have h1 : MeasurableSet {q : LSCMetric (Space d) × Par d | CS q.1.toExtMetric S A B q.2.1.1 q.2.1.2} :=
    ((isClosed_CS hS hA hB).preimage (f := fun q : LSCMetric (Space d) × Par d => (q.1, q.2.1)) (by fun_prop)).measurableSet
  have h2 : MeasurableSet {q : LSCMetric (Space d) × Par d | CS q.1.toExtMetric S A B q.2.2.1 q.2.2.2} :=
    ((isClosed_CS hS hA hB).preimage (f := fun q : LSCMetric (Space d) × Par d => (q.1, q.2.2)) (by fun_prop)).measurableSet
  have e1 : ∀ s : I, Continuous fun q : LSCMetric (Space d) × Par d => q.2.1.1 s := fun s => (continuous_eval_const s).comp (by fun_prop)
  have e2 : ∀ s : I, Continuous fun q : LSCMetric (Space d) × Par d => q.2.2.1 s := fun s => (continuous_eval_const s).comp (by fun_prop)
  suffices h5 : MeasurableSet {q : LSCMetric (Space d) × Par d | ∀ i j, q.2.1.1 (e i) ∈ U → q.2.2.1 (e j) ∈ U →
      ENNReal.ofReal (C / 2) * (ENNReal.ofReal q.2.1.2 + ENNReal.ofReal q.2.2.2) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ⨅ m, intDist q.1.toExtMetric (F m) (q.2.1.1 (e i)) (q.2.2.1 (e j))} from h1.inter (h2.inter h5)
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have h3 : MeasurableSet {q : LSCMetric (Space d) × Par d | ENNReal.ofReal (C / 2) * (ENNReal.ofReal q.2.1.2 + ENNReal.ofReal q.2.2.2) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
      ⨅ m, intDist q.1.toExtMetric (F m) (q.2.1.1 (e i)) (q.2.2.1 (e j))} := by
    refine measurableSet_le (by fun_prop) (Measurable.iInf fun m => ?_)
    exact ((Proofs.lsc_internal_joint (hF m)).comp (g := fun q : LSCMetric (Space d) × Par d => (q.1, (q.2.1.1 (e i), q.2.2.1 (e j)))) (continuous_fst.prodMk ((e1 _).prodMk (e2 _)))).measurable
  have h4 := ((hU.preimage (e1 (e i))).measurableSet.compl.union ((hU.preimage (e2 (e j))).measurableSet.compl.union h3))
  convert h4 using 1
  ext q
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
  tauto

theorem not_succ_iff {F : ℕ → Set (Space d)} {U S A B : Set (Space d)} (hU : IsOpen U) (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) (C : ℝ) {e : ℕ → I} (he : DenseRange e)
    {M : LSCMetric (Space d)} (hM : Reg M.toExtMetric) : ¬ Succ M.toExtMetric U S A B C ↔ ∃ p, (M, p) ∈ ⋃ n, bad F U S A B C e n := by
  constructor
  · intro h
    simp only [Succ, not_forall, not_le] at h
    obtain ⟨P₁, a₁, b₁, P₂, a₂, b₂, c₁, c₂, hlt⟩ := h
    obtain ⟨f₁, g₁, r₁⟩ := exists_CS hM c₁
    obtain ⟨f₂, g₂, r₂⟩ := exists_CS hM c₂
    have hne : ENNReal.ofReal (C / 2) * (M.toExtMetric.len P₁ a₁ b₁ + M.toExtMetric.len P₂ a₂ b₂) ≠ ∞ := hlt.ne_top
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal (C / 2) * (M.toExtMetric.len P₁ a₁ b₁ + M.toExtMetric.len P₂ a₂ b₂) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
        intSetDist M.toExtMetric U (P₁ '' Icc a₁ b₁ ∩ U) (P₂ '' Icc a₂ b₂ ∩ U) := by
      have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (C / 2) * (M.toExtMetric.len P₁ a₁ b₁ + M.toExtMetric.len P₂ a₂ b₂) + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal (C / 2) * (M.toExtMetric.len P₁ a₁ b₁ + M.toExtMetric.len P₂ a₂ b₂) + ENNReal.ofReal 0)) :=
        tendsto_const_nhds.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [ENNReal.ofReal_zero, add_zero] at h3
      exact ((h3.eventually_lt_const hlt).exists).imp fun _ h => h.le
    refine ⟨((f₁, _), (f₂, _)), mem_iUnion.2 ⟨n, g₁, g₂, fun i j hi hj => ?_⟩⟩
    change ENNReal.ofReal (C / 2) * (ENNReal.ofReal (M.toExtMetric.len P₁ a₁ b₁).toReal + ENNReal.ofReal (M.toExtMetric.len P₂ a₂ b₂).toReal) + _ ≤ _
    rw [ENNReal.ofReal_toReal c₁.finite, ENNReal.ofReal_toReal c₂.finite, intDist_open h1 h2 hM]
    exact hn.trans ((iInf₂_le _ ⟨r₁ ⟨_, rfl⟩, hi⟩).trans (iInf₂_le _ ⟨r₂ ⟨_, rfl⟩, hj⟩))
  · rintro ⟨⟨⟨f₁, L₁⟩, ⟨f₂, L₂⟩⟩, hp⟩ h
    obtain ⟨n, g₁, g₂, hgap⟩ := mem_iUnion.1 hp
    simp only at g₁ g₂ hgap
    set γ : ℝ := 1 / ((n : ℝ) + 1)
    have hγ : 0 < γ := by positivity
    have h3 := h _ _ _ _ _ _ g₁.isCrossing g₂.isCrossing
    have h4 : ENNReal.ofReal (C / 2) * (M.toExtMetric.len (IccExtend zero_le_one f₁) 0 1 + M.toExtMetric.len (IccExtend zero_le_one f₂) 0 1) ≤ ENNReal.ofReal (C / 2) * (ENNReal.ofReal L₁ + ENNReal.ofReal L₂) := by
      gcongr
      · simpa using g₁.len_le le_rfl zero_le_one le_rfl
      · simpa using g₂.len_le le_rfl zero_le_one le_rfl
    set κ := ENNReal.ofReal (C / 2) * (ENNReal.ofReal L₁ + ENNReal.ofReal L₂)
    have hκ : κ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    have h5 : intSetDist M.toExtMetric U (IccExtend zero_le_one f₁ '' Icc 0 1 ∩ U) (IccExtend zero_le_one f₂ '' Icc 0 1 ∩ U) < κ + ENNReal.ofReal (γ / 3) :=
      (h3.trans h4).trans_lt (ENNReal.lt_add_right hκ (ENNReal.ofReal_pos.2 (by positivity)).ne')
    simp only [intSetDist, iInf_lt_iff] at h5
    obtain ⟨x, ⟨⟨s, hs, rfl⟩, hxU⟩, y, ⟨⟨t, ht, rfl⟩, hyU⟩, h6⟩ := h5
    rw [IccExtend_of_mem _ _ hs] at hxU h6
    rw [IccExtend_of_mem _ _ ht] at hyU h6
    obtain ⟨i, hi1, hi2⟩ := he.exists_mem_open isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 (g₁.eventually hU hxU (ε := γ / 4) (by positivity))⟩ |>.imp fun i hi => interior_subset hi
    obtain ⟨j, hj1, hj2⟩ := he.exists_mem_open isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 (g₂.eventually hU hyU (ε := γ / 4) (by positivity))⟩ |>.imp fun i hi => interior_subset hi
    have h7 := hgap i j hi1 hj1
    rw [intDist_open h1 h2 hM] at h7
    have h8 := (intDist_triangle (D := M.toExtMetric) (S := U) (f₁ (e i)) (f₁ ⟨s, hs⟩) (f₂ (e j))).trans (add_le_add hi2 (intDist_triangle _ (f₂ ⟨t, ht⟩) _))
    rw [intDist_comm (f₂ ⟨t, ht⟩)] at h8
    have h9 : κ + ENNReal.ofReal γ ≤ κ + ENNReal.ofReal (γ / 4 + (γ / 3 + γ / 4)) := by
      refine h7.trans (h8.trans ((add_le_add le_rfl (add_le_add h6.le hj2)).trans (le_of_eq ?_)))
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    have h10 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((ENNReal.add_le_add_iff_left hκ).1 h9)
    linarith

/-- **Success is a universally measurable property of the metric.** -/
theorem exists_succ_set {U S A B : Set (Space d)} (hU : IsOpen U) (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) (C : ℝ) :
    ∃ R : Set (LSCMetric (Space d)), (∀ (μ : Measure (LSCMetric (Space d))) [IsFiniteMeasure μ], NullMeasurableSet R μ) ∧ ∀ M : LSCMetric (Space d), Reg M.toExtMetric → (M ∈ R ↔ Succ M.toExtMetric U S A B C) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_exhaustion hU
  refine ⟨{M | ∃ p, (M, p) ∈ ⋃ n, bad F U S A B C (denseSeq I) n}ᶜ, fun μ _ => ?_, fun M hM => ?_⟩
  · exact (Lfp.nullMeasurableSet_proj_metric (T := Par d) (.iUnion fun n => measurableSet_bad hF hU hS hA hB C _ n) μ).compl
  · rw [mem_compl_iff, mem_ofPred_eq, ← not_succ_iff hU h1 h2 C (denseRange_denseSeq I) hM, not_not]

end StrongConfluence.Suc
