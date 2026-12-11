import PositiveQMetric.S18.T18PDc3bR4
import PositiveQMetric.Prelim.E24CappedMeasurable
import PositiveQMetric.S20.B_22

/-!
# D1-R4, part 1: measurability and locality of R4-a's working event

R4-a (`S18/T18PDc3bR4.lean`, D3b-Profiles) makes the eligible pairs of a label's working event
metric-dependent (Definition 13.20): a deterministic pair of `θ.base.El` is eligible at the field
`s` iff its incoming code and its reversed outgoing code are arms of the class at `s`
(`T18PDc3bArm`: ends in `A0`, `A1`, and (13.17) for the compactly constrained recentred metric
`D[K]`). This file proves, for a compact constraint `K` and closed ends `A0`, `A1`:

* the arm metric `D[K]` is the constrained speed infimum of Appendix A.2
  (`t18d1r4_armMetric_eq_csi`), hence lower semicontinuous in the two points and jointly Borel in
  (metric, points) (`t18d1r4_lsc_csi`, `t18d1r4_measurable_csi`);
* the eligible set of any measurable metric-valued map is Borel
  (`t18d1r4_measurableSet_eligibleOf`), by Lemma A.9's rational speed tests;
* R4-a's working event is null-measurable (`t18d1r4_nullMeasurable_event`), by T18-WL's
  modification off a conull set (Lemma 13.26 through S17's
  `localWorkingEvent_universallyMeasurable_of_bounded`);
* R4-a's working event is local on the label's annulus, recentred on the label's unit sphere
  (`t18d1r4_work_local`), hence `T18PDbWorkingLocality` (`t18d1r4_workingLocality`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The arm metric is Appendix A.2's constrained speed infimum -/

/-- The weighted unit-weight internal distance in `K` is `⊤` unless both points lie in `K`. -/
theorem t18d1r4_weightedDistOn_one_eq_top {α : Type*} (A : ExtMetric α) (K : Set α) {x y : α}
    (h : x ∉ K ∨ y ∉ K) : A.weightedDistOn (fun _ => 1) K (x, y) = ⊤ := by
  by_contra hne
  have hlt := lt_top_iff_ne_top.2 hne
  obtain ⟨hx, hy⟩ := t18pdc3bR4_mem_of_weightedDistOn_lt_top A _ K hlt
  rcases h with h | h
  · exact h hx
  · exact h hy

/-- Outside `K` the constrained speed infimum is `⊤` (no path). -/
theorem t18d1r4_csi_eq_top {X : Type*} (δ : X → X → ℝ≥0∞) (K : Set X) {x y : X}
    (h : x ∉ K ∨ y ∉ K) : Appendix.constrainedSpeedInf δ K x y = ⊤ := by
  unfold Appendix.constrainedSpeedInf
  refine iInf_eq_top.2 fun c => iInf_eq_top.2 fun P => iInf_eq_top.2 fun h0 =>
    iInf_eq_top.2 fun h1 => iInf_eq_top.2 fun _ => ?_
  rcases h with h | h
  · exact absurd (h0 ▸ (P 0).2) h
  · exact absurd (h1 ▸ (P 1).2) h

/-- **`D[K]` is the constrained speed infimum** (every pair of points). -/
theorem t18d1r4_weightedDistOn_one_eq_csi {α : Type*} (A : ExtMetric α) (K : Set α) (x y : α) :
    A.weightedDistOn (fun _ => 1) K (x, y) =
      Appendix.constrainedSpeedInf (fun u v => A (u, v)) K x y := by
  by_cases hxy : x ∈ K ∧ y ∈ K
  · rw [← S20.internal_eq_weightedDistOn_one A K hxy.1 hxy.2]
    exact (e24_csi_eq_internal A K ⟨x, hxy.1⟩ ⟨y, hxy.2⟩).symm
  · have h : x ∉ K ∨ y ∉ K := by tauto
    rw [t18d1r4_weightedDistOn_one_eq_top A K h, t18d1r4_csi_eq_top _ K h]

theorem t18d1r4_armMetric_eq_csi {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (K : Set (Space p.d)) (g : Distribution p.d) :
    t18pdc3bArmMetric D r z K g = fun x y =>
      Appendix.constrainedSpeedInf (fun u v => (D (t18wlRec r z g)).toExtMetric (u, v)) K x y := by
  funext x y
  exact t18d1r4_weightedDistOn_one_eq_csi _ K x y

/-! ## Lower semicontinuity and Borel measurability of `D[K]` in (metric, points) -/

section CSI
variable {d : ℕ}

/-- Evaluation of a separating lsc metric is jointly lower semicontinuous in the epigraph
topology (Lemma A.4). -/
theorem t18d1r4_eval_lsc :
    LowerSemicontinuous (fun q : LSCMetric (Space d) × (Space d × Space d) =>
      q.1.toExtMetric (q.2.1, q.2.2)) := by
  have he : Continuous (LSCMetric.toEpigraph (α := Space d)) :=
    LSCMetric.isEmbedding_toEpigraph.continuous
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (he.prodMap continuous_id)

/-- **A.2: `D[K]` is jointly lower semicontinuous in (metric, points)** for compact `K`. -/
theorem t18d1r4_lsc_csi {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun q : LSCMetric (Space d) × (Space d × Space d) =>
      Appendix.constrainedSpeedInf (fun u v => q.1.toExtMetric (u, v)) K q.2.1 q.2.2) :=
  Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (M : LSCMetric (Space d)) (x y : Space d) => M.toExtMetric (x, y)) t18d1r4_eval_lsc hK

/-- `D[K]` is Borel jointly in (metric, points). -/
theorem t18d1r4_measurable_csi {K : Set (Space d)} (hK : IsCompact K) :
    Measurable (fun q : LSCMetric (Space d) × (Space d × Space d) =>
      Appendix.constrainedSpeedInf (fun u v => q.1.toExtMetric (u, v)) K q.2.1 q.2.2) :=
  (t18d1r4_lsc_csi hK).measurable

end CSI

/-! ## The eligible set of a measurable metric-valued map is Borel -/

section Eligible
variable {d : ℕ} {S : Type*} [MeasurableSpace S]

/-- The arm metric `D[K]` of a metric-valued map at `s`, as a constrained speed infimum. -/
def t18d1r4ArmOf (Dm : S → LSCMetric (Space d)) (K : Set (Space d)) (s : S) :
    Space d → Space d → ℝ≥0∞ :=
  fun x y => Appendix.constrainedSpeedInf (fun u v => (Dm s).toExtMetric (u, v)) K x y

/-- The R4-a eligible set for a general metric-valued map `Dm` (constraint `K`, ends `A0`,
`A1`, deterministic pairs `El`). -/
def t18d1r4EligibleOf (Dm : S → LSCMetric (Space d)) (K A0 A1 : Set (Space d))
    (El : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d))) :
    Set (S × (S17.ArmCode (Space d) × S17.ArmCode (Space d))) :=
  {sPQ | sPQ.2 ∈ El ∧ T18PDc3bArm (t18d1r4ArmOf Dm K sPQ.1) A0 A1 sPQ.2.1 ∧
    T18PDc3bArm (t18d1r4ArmOf Dm K sPQ.1) A0 A1 (t18pdc3bRev sPQ.2.2)}

/-- The reversal of codes is continuous. -/
theorem t18d1r4_continuous_rev :
    Continuous (t18pdc3bRev : S17.ArmCode (Space d) → S17.ArmCode (Space d)) := by
  unfold t18pdc3bRev
  exact ((ContinuousMap.continuous_precomp
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp continuous_fst).prodMk continuous_snd

/-- **The arm relation is Borel** jointly in the data `s` and the code (Lemma A.9's rational
speed tests, with A.2's lower semicontinuity of `D[K]`). -/
theorem t18d1r4_measurableSet_arm (Dm : S → LSCMetric (Space d)) (hDm : Measurable Dm)
    {K A0 A1 : Set (Space d)} (hK : IsCompact K) (hA0 : MeasurableSet A0)
    (hA1 : MeasurableSet A1) :
    MeasurableSet {q : S × S17.ArmCode (Space d) |
      T18PDc3bArm (t18d1r4ArmOf Dm K q.1) A0 A1 q.2} := by
  have hspeed : MeasurableSet {q : S × S17.ArmCode (Space d) |
      Appendix.MetricSpeedBound (t18d1r4ArmOf Dm K q.1) (IccExtend zero_le_one q.2.1)
        q.2.2.toNNReal 0 1} := by
    have hlsc : ∀ q : S × S17.ArmCode (Space d),
        LowerSemicontinuous (fun xy : Space d × Space d =>
          Appendix.constrainedSpeedInf (fun u v => (Dm q.1).toExtMetric (u, v)) K xy.1 xy.2) := by
      intro q
      have h := t18d1r4_lsc_csi (d := d) hK
      have hc : Continuous (fun xy : Space d × Space d => ((Dm q.1, xy) :
          LSCMetric (Space d) × (Space d × Space d))) := continuous_const.prodMk continuous_id
      have h2 := h.comp hc
      exact h2
    have hmeas : Measurable (fun zxy : (S × S17.ArmCode (Space d)) × (Space d × Space d) =>
        Appendix.constrainedSpeedInf (fun u v => (Dm zxy.1.1).toExtMetric (u, v)) K
          zxy.2.1 zxy.2.2) := by
      have hc : Measurable (fun zxy : (S × S17.ArmCode (Space d)) × (Space d × Space d) =>
          ((Dm zxy.1.1, zxy.2) : LSCMetric (Space d) × (Space d × Space d))) :=
        (hDm.comp measurable_fst.fst).prodMk measurable_snd
      have h2 := (t18d1r4_measurable_csi hK).comp hc
      exact h2
    exact Appendix.measurableSet_metricSpeedBound
      (fun q : S × S17.ArmCode (Space d) => t18d1r4ArmOf Dm K q.1)
      (fun q => IccExtend zero_le_one q.2.1) (fun q => q.2.2.toNNReal) zero_le_one hlsc hmeas
      (fun q => q.2.1.continuous.Icc_extend')
      (fun t => (continuous_eval_const (projIcc 0 1 zero_le_one t)).measurable.comp
        measurable_snd.fst)
      (measurable_real_toNNReal.comp measurable_snd.snd)
  have h0 : MeasurableSet {q : S × S17.ArmCode (Space d) | q.2.1 0 ∈ A0} :=
    hA0.preimage ((continuous_eval_const 0).measurable.comp measurable_snd.fst)
  have h1 : MeasurableSet {q : S × S17.ArmCode (Space d) | q.2.1 1 ∈ A1} :=
    hA1.preimage ((continuous_eval_const 1).measurable.comp measurable_snd.fst)
  convert h0.inter (h1.inter hspeed) using 1
  ext q
  simp only [T18PDc3bArm, mem_inter_iff, mem_ofPred_eq]

/-- **The R4-a eligible set of a measurable metric-valued map is Borel.** -/
theorem t18d1r4_measurableSet_eligibleOf (Dm : S → LSCMetric (Space d)) (hDm : Measurable Dm)
    {K A0 A1 : Set (Space d)} (hK : IsCompact K) (hA0 : MeasurableSet A0)
    (hA1 : MeasurableSet A1) {El : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d))}
    (hEl : MeasurableSet El) : MeasurableSet (t18d1r4EligibleOf Dm K A0 A1 El) := by
  have harm := t18d1r4_measurableSet_arm Dm hDm hK hA0 hA1
  have hin : MeasurableSet {sPQ : S × (S17.ArmCode (Space d) × S17.ArmCode (Space d)) |
      T18PDc3bArm (t18d1r4ArmOf Dm K sPQ.1) A0 A1 sPQ.2.1} :=
    harm.preimage (measurable_fst.prodMk measurable_snd.fst)
  have hout : MeasurableSet {sPQ : S × (S17.ArmCode (Space d) × S17.ArmCode (Space d)) |
      T18PDc3bArm (t18d1r4ArmOf Dm K sPQ.1) A0 A1 (t18pdc3bRev sPQ.2.2)} :=
    harm.preimage (measurable_fst.prodMk (t18d1r4_continuous_rev.measurable.comp
      measurable_snd.snd))
  convert (hEl.preimage measurable_snd).inter (hin.inter hout) using 1
  ext sPQ
  simp only [t18d1r4EligibleOf, mem_inter_iff, mem_preimage, mem_ofPred_eq]

end Eligible

/-- R4-a's eligible set is the general one for the recentred rule. -/
theorem t18d1r4_eligible_eq {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) :
    t18pdc3bEligible D r z θ =
      t18d1r4EligibleOf (fun g => D (t18wlRec r z g)) θ.K θ.A0 θ.A1 θ.base.El := by
  ext sPQ
  simp only [t18pdc3bEligible, t18d1r4EligibleOf, mem_ofPred_eq, t18d1r4_armMetric_eq_csi]
  rfl

/-! ## Null-measurability of R4-a's working event -/

/-- S17's working event at `s` depends on the eligible set only through its section at `s`. -/
theorem t18d1r4_localWorkingEvent_congr_elig {S X : Type*} [MeasurableSpace S] [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D E : S → LSCMetric X) (w : X → ℝ) (f : X → ℝ)
    (B W U Bt Ui : Set X) (A b c1 a : ℝ) (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞)
    (other : (n : ℕ) → Fin n → Set X) {el el' : Set (S × (S17.ArmCode X × S17.ArmCode X))}
    {s : S} (h : ∀ q, (s, q) ∈ el ↔ (s, q) ∈ el') :
    s ∈ S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other el ↔
      s ∈ S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other
        el' := by
  simp only [S17.localWorkingEvent, mem_ofPred_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun q => imp_congr (h q) Iff.rfl))

/-- The deterministic hypotheses R4-a adds for measurability: a compact constraint and Borel
ends. -/
structure T18D1R4ArmAdm {d : ℕ} (θ : T18PDc3bArmData d) : Prop where
  hK : IsCompact θ.K
  hA0 : MeasurableSet θ.A0
  hA1 : MeasurableSet θ.A1

/-- **Null-measurability of R4-a's working event** (Lemma 13.26 for the metric-dependent eligible
set): T18-WL's modification of the recentred metrics off a conull Borel set, S17's universal
measurability of the local working event for a Borel eligible set
(`t18d1r4_measurableSet_eligibleOf`), and agreement on the conull set. -/
theorem t18d1r4_nullMeasurable_event (p : Parameters) (D E : Rule p) (hD : BorelRule D)
    (hE : BorelRule E) (G : Distribution p.d → Prop) (hG : ∀ᵐ h ∂i11Law p, G h) (r : ℝ)
    (z : Space p.d)
    (hvD : ∀ h, G h → Continuous (D (t18wlRec r z h)).toExtMetric.val)
    (hvE : ∀ h, G h → Continuous (E (t18wlRec r z h)).toExtMetric.val)
    (θ : T18PDc3bArmData p.d) (hθ : θ.base.Admissible) (hθa : T18D1R4ArmAdm θ) :
    NullMeasurableSet (t18pdc3bEvent D E r z θ) (i11Law p) := by
  set G₀ : Set (Distribution p.d) := (toMeasurable (i11Law p) {h | ¬ G h})ᶜ with hG₀def
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀G : ∀ h ∈ G₀, G h := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hG₀ae : ∀ᵐ h ∂i11Law p, h ∈ G₀ := by
    have h0 : i11Law p (toMeasurable (i11Law p) {h | ¬ G h}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hG
    rw [ae_iff]
    simpa [hG₀def] using h0
  obtain ⟨h₀, hh₀⟩ := hG₀ae.exists
  have hrec : Measurable (t18wlRec r z : Distribution p.d → Distribution p.d) :=
    ((i11_isNormalizedLGF_id p).1.addConst (measurable_sphereAvg_left r z).neg).measurable
  classical
  let D' : Distribution p.d → LSCMetric (Space p.d) :=
    fun h => if h ∈ G₀ then D (t18wlRec r z h) else D (t18wlRec r z h₀)
  let E' : Distribution p.d → LSCMetric (Space p.d) :=
    fun h => if h ∈ G₀ then E (t18wlRec r z h) else E (t18wlRec r z h₀)
  have hD'm : Measurable D' :=
    Measurable.ite hG₀m ((s18_measurable_rule hD).comp hrec) measurable_const
  have hE'm : Measurable E' :=
    Measurable.ite hG₀m ((s18_measurable_rule hE).comp hrec) measurable_const
  have hvD' : ∀ h, Continuous (D' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : D' h = D (t18wlRec r z h) := if_pos hh
      rw [e]; exact hvD h (hG₀G h hh)
    · have e : D' h = D (t18wlRec r z h₀) := if_neg hh
      rw [e]; exact hvD h₀ (hG₀G h₀ hh₀)
  have hvE' : ∀ h, Continuous (E' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : E' h = E (t18wlRec r z h) := if_pos hh
      rw [e]; exact hvE h (hG₀G h hh)
    · have e : E' h = E (t18wlRec r z h₀) := if_neg hh
      rw [e]; exact hvE h₀ (hG₀G h₀ hh₀)
  have hel : MeasurableSet (t18d1r4EligibleOf D' θ.K θ.A0 θ.A1 θ.base.El) :=
    t18d1r4_measurableSet_eligibleOf D' hD'm hθa.hK hθa.hA0 hθa.hA1 hθ.hEl
  have hU := S17.localWorkingEvent_universallyMeasurable_of_bounded D' E' hD'm hE'm θ.base.w
    hvD' hvE' hθ.hf hθ.hB hθ.hW hθ.hU hθ.hUB
    (t18wl_isCompact_closure_sub hθ (fun x hx => Or.inl (Or.inl (hθ.hUB hx)))) hθ.hUi
    (t18wl_isCompact_closure_sub hθ (fun x hx => Or.inr hx)) hθ.hBt θ.base.A θ.base.b θ.base.c1
    θ.base.a θ.base.buffers hθ.hbuf hθ.hbufB hθ.hbufBt
    (fun k => t18wl_isCompact_closure_sub hθ (fun x hx => Or.inl (Or.inl (hθ.hbufB k hx))))
    θ.base.rInactive θ.base.rGeneral θ.base.other hθ.hother hel
  have hnull := hU (i11Law p) inferInstance
  refine hnull.congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  have hDh : D' h = D (t18wlRec r z h) := if_pos hh
  have hEh : E' h = E (t18wlRec r z h) := if_pos hh
  rw [t18pdc3bEvent, t18d1r4_eligible_eq]
  refine (t18wl_localWorkingEvent_congr_data D' E' (fun g => D (t18wlRec r z g))
    (fun g => E (t18wlRec r z g)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDh hEh).trans ?_
  refine t18d1r4_localWorkingEvent_congr_elig (S := Distribution p.d) (X := Space p.d) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun q => ?_
  have harm : t18d1r4ArmOf D' θ.K h = t18d1r4ArmOf (fun g => D (t18wlRec r z g)) θ.K h := by
    unfold t18d1r4ArmOf
    rw [hDh]
  simp only [t18d1r4EligibleOf, mem_ofPred_eq, harm]

/-- The label's working event of a countable R4-a family is null-measurable. -/
theorem t18d1r4_nullMeasurable_work (p : Parameters) (D E : Rule p) (hD : BorelRule D)
    (hE : BorelRule E) (G : Distribution p.d → Prop) (hG : ∀ᵐ h ∂i11Law p, G h)
    (hvD : ∀ h, G h → ∀ r z, Continuous (D (t18wlRec r z h)).toExtMetric.val)
    (hvE : ∀ h, G h → ∀ r z, Continuous (E (t18wlRec r z h)).toExtMetric.val)
    {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18PDc3bArmData p.d)
    (hΘ : ∀ z j k, (Θ z j k).base.Admissible) (hΘa : ∀ z j k, T18D1R4ArmAdm (Θ z j k))
    (z : Space p.d) (j : ℤ) :
    NullMeasurableSet {h | t18pdc3bWork p D E Θ h z j} (i11Law p) := by
  have heq : {h | t18pdc3bWork p D E Θ h z j} =
      ⋃ k, t18pdc3bEvent D E ((64 : ℝ) ^ j) z (Θ z j k) := by
    ext h
    simp only [t18pdc3bWork, mem_iUnion, mem_ofPred_eq]
  rw [heq]
  exact NullMeasurableSet.iUnion fun k => t18d1r4_nullMeasurable_event p D E hD hE G hG _ z
    (fun h hh => hvD h hh _ z) (fun h hh => hvE h hh _ z) (Θ z j k) (hΘ z j k) (hΘa z j k)

/-! ## The conjunct interface: locality on the label's annulus -/

/-- **Locality of a working-event conjunct on the label's domain**: one conull set of good
fields, null-measurable events, and on good fields the conjunct at `(z, j)` depends only on the
field on the annulus `ann z (a 64^j) (b 64^j)`, recentred by its average on `∂B(z, 64^j)`. Every
conjunct of a label's working event (R4-a's event, and any conjunct a later retype adds) is
asked to satisfy this one interface, plus its own marginal bound. -/
def T18D1R4Local (p : Parameters) (a b : ℝ) (W : Distribution p.d → Space p.d → ℤ → Prop) :
    Prop :=
  ∃ Good : Distribution p.d → Prop, (∀ᵐ h ∂i11Law p, Good h) ∧
    (∀ z j, NullMeasurableSet {h | W h z j} (i11Law p)) ∧
    ∀ z j h h', Good h → Good h' →
      e24Recentered (s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) z ((64 : ℝ) ^ j) h =
        e24Recentered (s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) z ((64 : ℝ) ^ j) h' →
      (W h z j ↔ W h' z j)

/-- The interface gives T18-PDb's locality input (`a < 1 < b`). -/
theorem t18d1r4_workingLocality_of_local (p : Parameters) {a b : ℝ} (ha1 : a < 1) (hb1 : 1 < b)
    {W : Distribution p.d → Space p.d → ℤ → Prop} (hW : T18D1R4Local p a b W) :
    T18PDbWorkingLocality p a b W := by
  obtain ⟨Good, hGood, hnull, hfib⟩ := hW
  have hr : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  refine ⟨fun z j => s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j), fun _ j => (64 : ℝ) ^ j,
    Good, hGood, fun z j => subset_rfl, fun _ j => hr j, ?_, hnull, hfib⟩
  intro z j x hx
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_lt_of_lt_one_left (hr j) ha1
  · rw [hx]
    exact lt_mul_of_one_lt_left (hr j) hb1

/-- **Conjuncts close under `∧`.** -/
theorem t18d1r4_local_and (p : Parameters) {a b : ℝ}
    {W₁ W₂ : Distribution p.d → Space p.d → ℤ → Prop} (h₁ : T18D1R4Local p a b W₁)
    (h₂ : T18D1R4Local p a b W₂) :
    T18D1R4Local p a b (fun h z j => W₁ h z j ∧ W₂ h z j) := by
  obtain ⟨G₁, hG₁, hn₁, hf₁⟩ := h₁
  obtain ⟨G₂, hG₂, hn₂, hf₂⟩ := h₂
  refine ⟨fun h => G₁ h ∧ G₂ h, hG₁.and hG₂, fun z j => (hn₁ z j).inter (hn₂ z j), ?_⟩
  intro z j h h' hh hh' he
  exact and_congr (hf₁ z j h h' hh.1 hh'.1 he) (hf₂ z j h h' hh.2 hh'.2 he)

/-- **A countable family of conjuncts** (e.g. one per added clause). -/
theorem t18d1r4_local_iInter (p : Parameters) {a b : ℝ} {ι : Type*} [Countable ι]
    {W : ι → Distribution p.d → Space p.d → ℤ → Prop} (hW : ∀ i, T18D1R4Local p a b (W i)) :
    T18D1R4Local p a b (fun h z j => ∀ i, W i h z j) := by
  choose G hG hn hf using hW
  refine ⟨fun h => ∀ i, G i h, ae_all_iff.2 hG, fun z j => ?_, ?_⟩
  · have heq : {h | ∀ i, W i h z j} = ⋂ i, {h | W i h z j} := by
      ext h; simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact NullMeasurableSet.iInter fun i => hn i z j
  · intro z j h h' hh hh' he
    exact forall_congr' fun i => hf i z j h h' (hh i) (hh' i) he

/-- A deterministic label restriction keeps the interface. -/
theorem t18d1r4_local_restrict (p : Parameters) {a b : ℝ}
    {W : Distribution p.d → Space p.d → ℤ → Prop} (L : Space p.d → ℤ → Prop)
    (h : T18D1R4Local p a b W) : T18D1R4Local p a b (fun g z j => L z j ∧ W g z j) := by
  obtain ⟨G, hG, hn, hf⟩ := h
  refine ⟨G, hG, fun z j => ?_, fun z j g g' hg hg' he => and_congr_right fun _ =>
    hf z j g g' hg hg' he⟩
  by_cases hL : L z j
  · simpa only [hL, true_and] using hn z j
  · simp only [hL, false_and, setOf_false]
    exact nullMeasurableSet_empty

/-! ## R4-a's working event satisfies the interface -/

/-- **Locality of R4-a's working event** (T18-WL's part D with the metric-dependent eligible
set): for `PreStrong` rules with a.s. bounded balls and a countable family whose data fit the
label (`Fits`), with the arm constraint `K` compact inside the data buffer `B` and Borel ends. -/
theorem t18d1r4_work_local (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {a b : ℝ}
    {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18PDc3bArmData p.d)
    (hΘ : ∀ z j k, (Θ z j k).base.Fits a b z j) (hΘa : ∀ z j k, T18D1R4ArmAdm (Θ z j k))
    (hKB : ∀ z j k, (Θ z j k).K ⊆ (Θ z j k).base.B) :
    T18D1R4Local p a b (t18pdc3bWork p D E Θ) := by
  obtain ⟨GD, hGD, hvD, hfD⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, hfE⟩ := t18wl_rule_good p E hEpre hBE
  refine ⟨fun h => GD h ∧ GE h, hGD.and hGE, fun z j => t18d1r4_nullMeasurable_work p D E
    hDpre.borel hEpre.borel (fun h => GD h ∧ GE h) (hGD.and hGE) (fun h hh => hvD h hh.1)
    (fun h hh => hvE h hh.2) Θ (fun z j k => (hΘ z j k).1) hΘa z j, ?_⟩
  rintro z j h₁ h₂ ⟨g1D, g1E⟩ ⟨g2D, g2E⟩ hrec
  have hrec' : restrictTo (s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))
      (t18wlRec ((64 : ℝ) ^ j) z h₁) =
      restrictTo (s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))
        (t18wlRec ((64 : ℝ) ^ j) z h₂) := hrec
  refine exists_congr fun k => ?_
  obtain ⟨hadm, hann⟩ := hΘ z j k
  obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU hadm.hcpt (isOpen_ann z _ _) hann
  have hsub : (Θ z j k).base.B ∪ (Θ z j k).base.Bt ∪ (Θ z j k).base.Ui ⊆ t18wlFU F :=
    subset_closure.trans hKF
  have hsD := hfD h₁ h₂ g1D g2D _ _ z hrec' F hFV
  have hsE := hfE h₁ h₂ g1E g2E _ _ z hrec' F hFV
  have hKF' : (Θ z j k).K ⊆ t18wlFU F := fun x hx => hsub (Or.inl (Or.inl (hKB z j k hx)))
  exact t18wl_localWorkingEvent_congr (fun g => D (t18wlRec ((64 : ℝ) ^ j) z g))
    (fun g => E (t18wlRec ((64 : ℝ) ^ j) z g)) (Θ z j k).base.w.continuous (Θ z j k).base.w.pos
    (Θ z j k).base.f (fun x hx => hsub (Or.inl (Or.inl hx)))
    (fun x hx => hsub (Or.inl (Or.inl (hadm.hUB hx)))) (fun x hx => hsub (Or.inl (Or.inr hx)))
    (fun x hx => hsub (Or.inr hx)) _ _ _ _ (Θ z j k).base.buffers
    (fun k' x hx => hsub (Or.inl (Or.inl (hadm.hbufB k' hx)))) _ _ _ _ hsD hsE
    (hvD h₁ g1D _ z) (hvD h₂ g2D _ z) (hvE h₁ g1E _ z) (hvE h₂ g2E _ z)
    (fun q => t18pdc3bR4_eligible_congr D _ z (Θ z j k) hKF' hsD (hvD h₁ g1D _ z)
      (hvD h₂ g2D _ z) q)

/-- **`T18PDbWorkingLocality` for R4-a's working event** (part (b) of the predecessor record
re-instantiated for R4-a). -/
theorem t18d1r4_workingLocality (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {a b : ℝ} (ha1 : a < 1)
    (hb1 : 1 < b) {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18PDc3bArmData p.d)
    (hΘ : ∀ z j k, (Θ z j k).base.Fits a b z j) (hΘa : ∀ z j k, T18D1R4ArmAdm (Θ z j k))
    (hKB : ∀ z j k, (Θ z j k).K ⊆ (Θ z j k).base.B) :
    T18PDbWorkingLocality p a b (t18pdc3bWork p D E Θ) :=
  t18d1r4_workingLocality_of_local p ha1 hb1
    (t18d1r4_work_local p D E hDpre hEpre hBD hBE Θ hΘ hΘa hKB)

end PositiveQMetric
#print axioms PositiveQMetric.t18d1r4_weightedDistOn_one_eq_top
#print axioms PositiveQMetric.t18d1r4_csi_eq_top
#print axioms PositiveQMetric.t18d1r4_weightedDistOn_one_eq_csi
#print axioms PositiveQMetric.t18d1r4_armMetric_eq_csi
#print axioms PositiveQMetric.t18d1r4_eval_lsc
#print axioms PositiveQMetric.t18d1r4_lsc_csi
#print axioms PositiveQMetric.t18d1r4_measurable_csi
#print axioms PositiveQMetric.t18d1r4_continuous_rev
#print axioms PositiveQMetric.t18d1r4_measurableSet_arm
#print axioms PositiveQMetric.t18d1r4_measurableSet_eligibleOf
#print axioms PositiveQMetric.t18d1r4_eligible_eq
#print axioms PositiveQMetric.t18d1r4_localWorkingEvent_congr_elig
#print axioms PositiveQMetric.t18d1r4_nullMeasurable_event
#print axioms PositiveQMetric.t18d1r4_nullMeasurable_work
#print axioms PositiveQMetric.t18d1r4_workingLocality_of_local
#print axioms PositiveQMetric.t18d1r4_local_and
#print axioms PositiveQMetric.t18d1r4_local_iInter
#print axioms PositiveQMetric.t18d1r4_local_restrict
#print axioms PositiveQMetric.t18d1r4_work_local
#print axioms PositiveQMetric.t18d1r4_workingLocality
