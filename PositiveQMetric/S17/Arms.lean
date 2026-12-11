import PositiveQMetric.S17.Comparison
import PositiveQMetric.S17.LowerPersistence
import PositiveQMetric.S01.Epigraph
import PositiveQMetric.Appendix.A9
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import HigherDimLQGMetric.DGZ.Functionals

/-!
# SV-17.2–3: literal incoming-arm codes

Definition 13.20 and (13.15)–(13.17), paper text lines 3703–3727,
are represented literally in `Incoming`. SV-17.3 formalizes the compactness
and closed-limit assertions of Lemma 13.21, text lines 3728–3776.
The closed constraint uses the
existing Appendix A.2 speed infimum, identified with the actual internal
metric by `S17.constrainedSpeedInf_eq_internal`. The geometry below is
stated for arbitrary compact collars and closed exteriors; in particular it
applies to the cubical collars and closed cubical exteriors of the paper.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- The deterministic collar and quantitative parameters in Definition 13.20. -/
structure ArmCollar (X : Type*) [MetricSpace X] where
  K : Set X
  U : Set X
  A0 : Set X
  A1 : Set X
  F : Set X
  compact_K : IsCompact K
  open_U : IsOpen U
  K_subset_U : K ⊆ U
  closed_A0 : IsClosed A0
  closed_A1 : IsClosed A1
  closed_F : IsClosed F
  A0_subset_K : A0 ⊆ K
  A1_subset_K : A1 ⊆ K
  separation : ℝ
  separation_pos : 0 < separation
  separated : ∀ x ∈ A0, ∀ y ∈ A1, separation ≤ dist x y
  ellMin : ℝ
  ellMax : ℝ
  H : ℝ
  alpha : ℝ
  beta : ℝ
  ellMin_pos : 0 < ellMin
  ellMin_lt_ellMax : ellMin < ellMax
  H_nonneg : 0 ≤ H
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta

/-- The canonical extension outside I, used only to feed the shared length API. -/
def armExtension {X : Type*} [TopologicalSpace X] (P : C(unitInterval, X)) : ℝ → X :=
  IccExtend (show (0 : ℝ) ≤ 1 from zero_le_one) P

@[simp] theorem armExtension_apply {X : Type*} [TopologicalSpace X]
    (P : C(unitInterval, X)) (t : unitInterval) : armExtension P t = P t :=
  IccExtend_of_mem _ _ t.2

/-- Literal incoming codes (13.15)–(13.17). All arm conditions are predicates on
an actual continuous curve and a finite real clock. -/
def IncomingWith {X : Type*} [MetricSpace X] (delta : X × X → ℝ≥0∞) (c : ArmCollar X)
    (P : C(unitInterval, X)) (ell : ℝ) : Prop :=
  (∀ t, P t ∈ c.K ∩ c.F) ∧
  P 0 ∈ c.A0 ∩ frontier c.F ∧ P 1 ∈ c.A1 ∧ ell ∈ Icc c.ellMin c.ellMax ∧
  (∀ s t, dist (P s) (P t) ≤ c.H * (dist s t) ^ c.alpha) ∧
  (∀ s t, ell * dist s t ≤ c.H * (dist (P s) (P t)) ^ c.beta) ∧
  ∀ s t, Appendix.constrainedSpeedInf (fun x y => delta (x, y)) c.K (P s) (P t) ≤
    ENNReal.ofReal (ell * dist s t)

/-- The literal predicate specialized to the shared extended-metric vocabulary. -/
def Incoming {X : Type*} [MetricSpace X] (D : ExtMetric X) (c : ArmCollar X)
    (P : C(unitInterval, X)) (ell : ℝ) : Prop := IncomingWith D c P ell

/-- The common-modulus compact ambient set, independent of the tested metric. -/
def armAmbient {X : Type*} [MetricSpace X] (c : ArmCollar X) :
    Set (C(unitInterval, X) × ℝ) :=
  {P | (∀ t, P t ∈ c.K) ∧
    ∀ s t, dist (P s) (P t) ≤ c.H * (dist s t) ^ c.alpha} ×ˢ
    Icc c.ellMin c.ellMax

/-- SV-17.3: Arzelà–Ascoli gives a compact ambient arm/clock space. -/
theorem isCompact_armAmbient {X : Type*} [MetricSpace X] (c : ArmCollar X) :
    IsCompact (armAmbient c) := by
  have hw : Tendsto (fun r : ℝ => c.H * r ^ c.alpha) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => c.H * r ^ c.alpha) :=
      continuous_const.mul (Real.continuous_rpow_const c.alpha_pos.le)
    simpa only [Real.zero_rpow c.alpha_pos.ne', mul_zero] using hc.tendsto (0 : ℝ)
  exact (Appendix.isCompact_curveCodes c.compact_K _
    (hw.mono_left nhdsWithin_le_nhds)).prod isCompact_Icc

/-- SV-17.3: literal incoming codes are jointly closed whenever distance
evaluation is jointly lsc. This applies to the actual A.4 epigraph carrier. -/
theorem isClosed_incomingWith {Z X : Type*} [TopologicalSpace Z] [MetricSpace X]
    (delta : Z → X × X → ℝ≥0∞)
    (hdelta : LowerSemicontinuous (fun q : Z × (X × X) => delta q.1 q.2))
    (c : ArmCollar X) :
    IsClosed {q : Z × (C(unitInterval, X) × ℝ) |
      IncomingWith (delta q.1) c q.2.1 q.2.2} := by
  let T := Z × (C(unitInterval, X) × ℝ)
  have heval (t : unitInterval) : Continuous (fun q : T => q.2.1 t) :=
    (continuous_eval_const t).comp continuous_snd.fst
  have hrange : IsClosed {q : T | ∀ t, q.2.1 t ∈ c.K ∩ c.F} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => (c.compact_K.isClosed.inter c.closed_F).preimage (heval t)
  have hstart : IsClosed {q : T | q.2.1 0 ∈ c.A0 ∩ frontier c.F} :=
    (c.closed_A0.inter isClosed_frontier).preimage (heval 0)
  have hend : IsClosed {q : T | q.2.1 1 ∈ c.A1} := c.closed_A1.preimage (heval 1)
  have hell : IsClosed {q : T | q.2.2 ∈ Icc c.ellMin c.ellMax} :=
    isClosed_Icc.preimage continuous_snd.snd
  have hforward : IsClosed {q : T |
      ∀ s t, dist (q.2.1 s) (q.2.1 t) ≤ c.H * (dist s t) ^ c.alpha} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le ((heval s).dist (heval t)) continuous_const
  have hinverse : IsClosed {q : T |
      ∀ s t, q.2.2 * dist s t ≤ c.H * (dist (q.2.1 s) (q.2.1 t)) ^ c.beta} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le (continuous_snd.snd.mul continuous_const)
        (continuous_const.mul ((Real.continuous_rpow_const c.beta_pos.le).comp
          ((heval s).dist (heval t))))
  have hspeed := Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun z x y => delta z (x, y)) hdelta c.compact_K
  have hclock : IsClosed {q : T | ∀ s t,
      Appendix.constrainedSpeedInf (fun x y => delta q.1 (x, y)) c.K (q.2.1 s) (q.2.1 t) ≤
        ENNReal.ofReal (q.2.2 * dist s t)} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    have hleft : LowerSemicontinuous (fun q : T =>
        Appendix.constrainedSpeedInf (fun x y => delta q.1 (x, y)) c.K (q.2.1 s) (q.2.1 t)) :=
      hspeed.comp (g := fun q : T => (q.1, (q.2.1 s, q.2.1 t)))
        (continuous_fst.prodMk ((heval s).prodMk (heval t)))
    exact hleft.isClosed_epigraph.preimage
      (continuous_id.prodMk (ENNReal.continuous_ofReal.comp
        (continuous_snd.snd.mul continuous_const)))
  exact hrange.inter (hstart.inter (hend.inter (hell.inter
    (hforward.inter (hinverse.inter hclock)))))

/-- SV-17.3: the full literal incoming class is compact. No upper recovery
assumption occurs in this fixed-metric compactness assertion. -/
theorem isCompact_incomingWith {X : Type*} [MetricSpace X]
    (delta : X × X → ℝ≥0∞) (hdelta : LowerSemicontinuous delta) (c : ArmCollar X) :
    IsCompact {z : C(unitInterval, X) × ℝ | IncomingWith delta c z.1 z.2} := by
  have hclosed : IsClosed {z : C(unitInterval, X) × ℝ | IncomingWith delta c z.1 z.2} :=
    (isClosed_incomingWith (fun _ : Unit => delta)
      (hdelta.comp continuous_snd) c).preimage (f := fun z => ((), z))
        (continuous_const.prodMk continuous_id)
  apply (isCompact_armAmbient c).of_isClosed_subset hclosed
  intro z hz
  exact ⟨⟨fun t => (hz.1 t).1, hz.2.2.2.2.1⟩, hz.2.2.2.1⟩

/-- The actual lsc metric specialization of compact incoming classes. -/
theorem isCompact_incoming {X : Type*} [MetricSpace X] (D : LSCMetric X)
    (c : ArmCollar X) :
    IsCompact {z : C(unitInterval, X) × ℝ | Incoming D.toExtMetric c z.1 z.2} :=
  isCompact_incomingWith D D.lowerSemicontinuous c

/-- SV-17.2: the compact intrinsic clock is exactly the subpath length clock.
The proof produces metric continuity from its Lipschitz bound before using
an actual subpath as an internal-distance competitor. -/
theorem incoming_clock_iff {X : Type*} [MetricSpace X] (D : ExtMetric X)
    (K : Set X) (P : C(unitInterval, X)) (ell : ℝ) (hell : 0 ≤ ell)
    (hK : ∀ t, P t ∈ K) :
    (∀ s t, Appendix.constrainedSpeedInf (fun x y => D (x, y)) K (P s) (P t) ≤
      ENNReal.ofReal (ell * dist s t)) ↔
    (∀ s t : unitInterval, s ≤ t →
      D.len (armExtension P) s t ≤ ENNReal.ofReal (ell * ((t : ℝ) - s))) := by
  have hExt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      armExtension P t = P ⟨t, ht⟩ := IccExtend_of_mem _ _ ht
  have hReal (s t : ℝ) :
      ENNReal.ofReal (ell * dist s t) = (Real.toNNReal ell : ℝ≥0∞) * edist s t := by
    rw [edist_dist, ENNReal.ofReal_mul hell]
    rfl
  have hlen (hLip : LipschitzOnWith (Real.toNNReal ell)
      (D.pt ∘ armExtension P) (Icc (0 : ℝ) 1))
      (s t : unitInterval) (hst : s ≤ t) :
      D.len (armExtension P) s t ≤ ENNReal.ofReal (ell * ((t : ℝ) - s)) := by
    have hv := (hLip.mono (Icc_subset_Icc s.2.1 t.2.2)).comp_eVariationOn_le
      (g := id) (s := Icc (s : ℝ) (t : ℝ)) (fun _ hu => hu)
    simpa only [Function.comp_id, ExtMetric.len, curveLength, eVariationOn_id_Icc,
      ENNReal.ofReal_mul hell, ENNReal.ofNNReal_toNNReal] using hv
  constructor
  · intro hc
    apply hlen
    intro s hs t ht
    have hlo := D.le_internal K (⟨P ⟨s, hs⟩, hK _⟩, ⟨P ⟨t, ht⟩, hK _⟩)
    rw [← S17.constrainedSpeedInf_eq_internal] at hlo
    have hh := hlo.trans (hc ⟨s, hs⟩ ⟨t, ht⟩)
    simpa only [Function.comp_apply, ExtMetric.edist_pt, hExt s hs, hExt t ht,
      Subtype.dist_eq, hReal] using hh
  · intro hl
    have hLip : LipschitzOnWith (Real.toNNReal ell)
        (D.pt ∘ armExtension P) (Icc (0 : ℝ) 1) := by
      intro s hs t ht
      rcases le_total s t with hst | hts
      · have hh := (D.le_len (armExtension P) hst).trans (hl ⟨s, hs⟩ ⟨t, ht⟩ hst)
        have heq : (t - s) = dist s t := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
        simpa only [Function.comp_apply, ExtMetric.edist_pt, heq, hReal] using hh
      · have hh := (D.le_len (armExtension P) hts).trans (hl ⟨t, ht⟩ ⟨s, hs⟩ hts)
        have heq : (s - t) = dist t s := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
        rw [D.comm, heq, hReal, edist_comm] at hh
        exact hh
    intro s t
    rcases le_total s t with hst | hts
    · have hsub : Icc (s : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc s.2.1 t.2.2
      have hImage : MapsTo (armExtension P) (Icc (s : ℝ) (t : ℝ)) K := by
        intro u hu
        rw [hExt u (hsub hu)]
        exact hK _
      have hi := D.internal_le_len K ⟨hst, (hLip.mono hsub).continuousOn⟩ hImage
      rw [← S17.constrainedSpeedInf_eq_internal] at hi
      have heq : ((t : ℝ) - s) = dist s t := by
        change ((t : ℝ) - s) = |(s : ℝ) - t|
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
      simpa only [armExtension_apply, heq] using hi.trans (hl s t hst)
    · have hsub : Icc (t : ℝ) (s : ℝ) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc t.2.1 s.2.2
      have hImage : MapsTo (armExtension P) (Icc (t : ℝ) (s : ℝ)) K := by
        intro u hu
        rw [hExt u (hsub hu)]
        exact hK _
      have hi := D.internal_le_len K ⟨hts, (hLip.mono hsub).continuousOn⟩ hImage
      have heq : ((s : ℝ) - t) = dist s t := by
        change ((s : ℝ) - t) = |(s : ℝ) - t|
        rw [abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hts))]
      have hi' := hi.trans (hl t s hts)
      rw [D.internal_comm] at hi'
      rw [← S17.constrainedSpeedInf_eq_internal] at hi'
      simpa only [armExtension_apply, heq] using hi'

/-- SV-17.3's closed-limit assertion, with any jointly lsc metric coordinates. -/
theorem incomingWith_of_joint_limit {Z X : Type*} [TopologicalSpace Z] [MetricSpace X]
    (delta : Z → X × X → ℝ≥0∞)
    (hdelta : LowerSemicontinuous (fun q : Z × (X × X) => delta q.1 q.2))
    (c : ArmCollar X) {zn : ℕ → Z} {z : Z}
    {Pn : ℕ → C(unitInterval, X)} {P : C(unitInterval, X)} {elln : ℕ → ℝ} {ell : ℝ}
    (hz : Tendsto zn atTop (𝓝 z)) (hP : Tendsto Pn atTop (𝓝 P))
    (hell : Tendsto elln atTop (𝓝 ell))
    (hn : ∀ n, IncomingWith (delta (zn n)) c (Pn n) (elln n)) :
    IncomingWith (delta z) c P ell :=
  (isClosed_incomingWith delta hdelta c).mem_of_tendsto
    (hz.prodMk_nhds (hP.prodMk_nhds hell)) (Eventually.of_forall hn)

/-- SV-17.3: varying-metric limits of incoming arms remain incoming. The
metric convergence is on Appendix A.4's actual epigraph carrier. -/
theorem incoming_of_joint_limit {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (c : ArmCollar X)
    {Dn : ℕ → LSCMetric X} {D : LSCMetric X}
    {Pn : ℕ → C(unitInterval, X)} {P : C(unitInterval, X)} {elln : ℕ → ℝ} {ell : ℝ}
    (hD : Tendsto (fun n => (Dn n).toEpigraph) atTop (𝓝 (D.toEpigraph)))
    (hP : Tendsto Pn atTop (𝓝 P)) (hell : Tendsto elln atTop (𝓝 ell))
    (hn : ∀ n, Incoming (Dn n).toExtMetric c (Pn n) (elln n)) :
    Incoming D.toExtMetric c P ell := by
  have heval : LowerSemicontinuous (fun q : Appendix.EpigraphFun (X × X) × (X × X) =>
      q.1 q.2) := Appendix.EpigraphFun.lowerSemicontinuous_eval
  exact incomingWith_of_joint_limit
    (fun delta : Appendix.EpigraphFun (X × X) => (delta : X × X → ℝ≥0∞))
    heval c (zn := fun n => (Dn n).toEpigraph) (z := D.toEpigraph)
    (Pn := Pn) (P := P) (elln := elln) (ell := ell) hD hP hell hn

/-- Time reversal of a continuous arm. -/
def reverseArm {X : Type*} [TopologicalSpace X] (P : C(unitInterval, X)) :
    C(unitInterval, X) := ⟨fun t => P (unitInterval.symm t),
      P.continuous.comp unitInterval.continuous_symm⟩

@[simp] theorem reverseArm_apply {X : Type*} [TopologicalSpace X]
    (P : C(unitInterval, X)) (t : unitInterval) :
    reverseArm P t = P (unitInterval.symm t) := rfl

@[simp] theorem reverseArm_reverseArm {X : Type*} [TopologicalSpace X]
    (P : C(unitInterval, X)) : reverseArm (reverseArm P) = P := by
  ext t
  simp only [reverseArm_apply, unitInterval.symm_symm]

private theorem arm_symm_dist (s t : unitInterval) :
    dist (unitInterval.symm s) (unitInterval.symm t) = dist s t := by
  change |(1 - (s : ℝ)) - (1 - (t : ℝ))| = |(s : ℝ) - t|
  rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = -((s : ℝ) - t) by ring, abs_neg]

/-- The literal outgoing class has the incoming endpoint conditions interchanged;
its quantitative parameters, constraint, and two moduli are unchanged. -/
def OutgoingWith {X : Type*} [MetricSpace X] (delta : X × X → ℝ≥0∞)
    (c : ArmCollar X) (P : C(unitInterval, X)) (ell : ℝ) : Prop :=
  (∀ t, P t ∈ c.K ∩ c.F) ∧
  P 1 ∈ c.A0 ∩ frontier c.F ∧ P 0 ∈ c.A1 ∧ ell ∈ Icc c.ellMin c.ellMax ∧
  (∀ s t, dist (P s) (P t) ≤ c.H * (dist s t) ^ c.alpha) ∧
  (∀ s t, ell * dist s t ≤ c.H * (dist (P s) (P t)) ^ c.beta) ∧
  ∀ s t, Appendix.constrainedSpeedInf (fun x y => delta (x, y)) c.K (P s) (P t) ≤
    ENNReal.ofReal (ell * dist s t)

/-- SV-17.2: time reversal produces the outgoing version with identical constants. -/
theorem outgoing_reverse_of_incoming {X : Type*} [MetricSpace X]
    {delta : X × X → ℝ≥0∞} {c : ArmCollar X} {P : C(unitInterval, X)} {ell : ℝ}
    (h : IncomingWith delta c P ell) : OutgoingWith delta c (reverseArm P) ell := by
  refine ⟨fun t => h.1 (unitInterval.symm t), ?_, ?_, h.2.2.2.1, ?_, ?_, ?_⟩
  · simpa only [reverseArm_apply, unitInterval.symm_one] using h.2.1
  · simpa only [reverseArm_apply, unitInterval.symm_zero] using h.2.2.1
  · intro s t
    simpa only [reverseArm_apply, arm_symm_dist] using
      h.2.2.2.2.1 (unitInterval.symm s) (unitInterval.symm t)
  · intro s t
    simpa only [reverseArm_apply, arm_symm_dist] using
      h.2.2.2.2.2.1 (unitInterval.symm s) (unitInterval.symm t)
  · intro s t
    simpa only [reverseArm_apply, arm_symm_dist] using
      h.2.2.2.2.2.2 (unitInterval.symm s) (unitInterval.symm t)

namespace Incoming
variable {X : Type*} [MetricSpace X] {D : ExtMetric X} {c : ArmCollar X}
  {P : C(unitInterval, X)} {ell : ℝ}

theorem ell_pos (h : Incoming D c P ell) : 0 < ell := c.ellMin_pos.trans_le h.2.2.2.1.1

/-- The inverse modulus makes every incoming arm injective. -/
theorem injective (h : Incoming D c P ell) : Function.Injective P := by
  intro s t hst
  have hi := h.2.2.2.2.2.1 s t
  rw [hst, dist_self, Real.zero_rpow c.beta_pos.ne', mul_zero] at hi
  have hdist : dist s t = 0 := by
    have he := h.ell_pos
    have hd := dist_nonneg (x := s) (y := t)
    nlinarith
  exact dist_eq_zero.mp hdist

/-- The last incoming condition controls the actual length of every subpath. -/
theorem length_le (h : Incoming D c P ell) (s t : unitInterval) (hst : s ≤ t) :
    D.len (armExtension P) s t ≤ ENNReal.ofReal (ell * ((t : ℝ) - s)) :=
  (incoming_clock_iff D c.K P ell h.ell_pos.le (fun t => (h.1 t).1)).mp
    h.2.2.2.2.2.2 s t hst

/-- SV-17.2's terminal occupation estimate in its metric-independent form.
A segment staying in a ball/cube supplies the endpoint distance bound. -/
theorem terminal_length_le (h : Incoming D c P ell) (t : unitInterval)
    {B : ℝ} (hB : dist (P 0) (P t) ≤ B) :
    D.len (armExtension P) 0 t ≤ ENNReal.ofReal (c.H * B ^ c.beta) := by
  have hl := h.length_le 0 t t.2.1
  have hi := h.2.2.2.2.2.1 (0 : unitInterval) t
  have hdt : dist (0 : unitInterval) t = (t : ℝ) := by
    change |(0 : ℝ) - t| = (t : ℝ)
    rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
  rw [hdt] at hi
  have hp : c.H * (dist (P 0) (P t)) ^ c.beta ≤ c.H * B ^ c.beta :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hB c.beta_pos.le) c.H_nonneg
  change D.len (armExtension P) 0 t ≤ ENNReal.ofReal (ell * ((t : ℝ) - 0)) at hl
  have hl' : D.len (armExtension P) 0 t ≤ ENNReal.ofReal (ell * (t : ℝ)) := by
    simpa only [sub_zero] using hl
  exact hl'.trans (ENNReal.ofReal_le_ofReal (hi.trans hp))

/-- The same terminal piece has the comparison-controlled E length. -/
theorem terminal_comparison_length_le {E : ExtMetric X} {cstar C : ℝ}
    (hc : MetricComparable D E cstar C) (h : Incoming D c P ell)
    (t : unitInterval) {B : ℝ} (hB : dist (P 0) (P t) ≤ B) :
    E.len (armExtension P) 0 t ≤
      ENNReal.ofReal C * ENNReal.ofReal (c.H * B ^ c.beta) :=
  (hc.length_compare (armExtension P) 0 t).2.trans
    (mul_le_mul' le_rfl (h.terminal_length_le t hB))

/-- H=0 makes the code class empty, as its two parameter endpoints differ. -/
theorem ne_zero_H (h : Incoming D c P ell) : c.H ≠ 0 := by
  intro hH
  have hf := h.2.2.2.2.1 (0 : unitInterval) 1
  rw [hH, zero_mul] at hf
  have hp : P 0 = P 1 := dist_eq_zero.mp (le_antisymm hf dist_nonneg)
  have htime := h.injective hp
  exact zero_ne_one htime

/-- SV-17.2: the corrected Euclidean terminal bound for a coordinate cube.
The whole initial segment may be constrained to the cube; its terminal point
alone suffices for this estimate. The dimension factor is not suppressed. -/
theorem terminal_length_cube {d : ℕ} {D : ExtMetric (HigherDimLFPP.Rd d)}
    {c : ArmCollar (HigherDimLFPP.Rd d)} {P : C(unitInterval, HigherDimLFPP.Rd d)}
    {ell : ℝ} (h : Incoming D c P ell) (t : unitInterval)
    {R : ℝ} (hR : 0 ≤ R)
    (hstay : ∀ u : unitInterval, u ≤ t → ∀ i, |P u i - P 0 i| ≤ R) :
    D.len (armExtension P) 0 t ≤
      ENNReal.ofReal (c.H * (2 * Real.sqrt d * R) ^ c.beta) := by
  apply h.terminal_length_le
  have hb : dist (P t) (P 0) ≤ Real.sqrt d * R := by
    rw [dist_eq_norm]
    exact HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (hstay t le_rfl)
  rw [dist_comm]
  exact hb.trans (by nlinarith [Real.sqrt_nonneg (d : ℝ)])

end Incoming
end PositiveQMetric

#print axioms PositiveQMetric.incoming_clock_iff
#print axioms PositiveQMetric.isCompact_armAmbient
#print axioms PositiveQMetric.isClosed_incomingWith
#print axioms PositiveQMetric.isCompact_incomingWith
#print axioms PositiveQMetric.isCompact_incoming
#print axioms PositiveQMetric.incomingWith_of_joint_limit
#print axioms PositiveQMetric.incoming_of_joint_limit
#print axioms PositiveQMetric.outgoing_reverse_of_incoming
#print axioms PositiveQMetric.Incoming.injective
#print axioms PositiveQMetric.Incoming.ne_zero_H
#print axioms PositiveQMetric.Incoming.length_le
#print axioms PositiveQMetric.Incoming.terminal_length_le
#print axioms PositiveQMetric.Incoming.terminal_comparison_length_le
#print axioms PositiveQMetric.Incoming.terminal_length_cube
