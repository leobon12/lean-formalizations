import PositiveQMetric.S18.O1InsCode
import PositiveQMetric.S18.O1Meas

/-!
# O1-Ins, part 3: the insertion event of a fixed code is null-measurable

`o1measIns … τ cert` (`S18/O1MeasChart.lean`) is the event "the insertion clause holds for some contact set
containing the eligible contacts, and the recentred `D` has a continuous coordinate map". It is the second conjunct
of O1-Meas's coding input `O1MeasCodedInput` (`S18/O1Meas.lean`). This file proves it null-measurable for every
code with an open insertion region and an open `upperTube ∩ Ui` (`O1InsReg`):

* the existential over contact sets is the clause on the eligible contacts themselves (`o1ins_exists_iff`);
* on the conull set where the recentred `E` has a continuous coordinate map, the pair predicate is the Borel code
  relation of `S18/O1InsCode.lean` (`o1ins_pair_iff`, `o1ins_measurableSet_rel`), and the eligible relation is
  Borel (`t18d1r4_measurableSet_eligibleOf`), so "for all eligible pairs" is co-analytic, hence universally
  measurable (`LQGMetric.UMeasurableSet.setOf_forall`);
* the continuity of the recentred `D`'s coordinate map is co-analytic as well (`o1ins_continuous_val_iff`: a
  countable-quantifier form; `o1ins_continuousVal_umeas`) — no ball-boundedness of `D` is needed.

The main theorem is `o1ins_nullMeasurable`. The bridge `o1ins_codedInput` turns the deterministic coding input
`O1InsCodedInput` (codes regular in O1-Meas's sense and in `O1InsReg`, with completeness) into
`O1MeasCodedInput`; `o1ins_certEvent_nullMeasurable` is O1-Meas's main theorem under it. The template part of the
codes' admissibility already gives the Borel eligible relation (`o1ins_arm_of_adm`) and, for a pinned code, the
openness of `Ui` (`o1ins_Ui_open_of_pin`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

local instance o1insEvLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-! ## §1. Continuity of the coordinate map is co-analytic -/

section Cont

variable {d : ℕ}

/-- **Continuity of the coordinate map through countable quantifiers**: `M.val` is continuous iff for every
`k` and every point `x` there is `j` such that every point at ambient distance `≥ 1/(k+1)` from `x` is at
`M`-distance `> 1/(j+1)`. -/
theorem o1ins_continuous_val_iff (M : ExtMetric (Space d)) :
    Continuous M.val ↔ ∀ (k : ℕ) (x : Space d), ∃ j : ℕ, ∀ y : Space d,
      1 / ((k : ℝ) + 1) ≤ dist y x → ENNReal.ofReal (1 / ((j : ℝ) + 1)) < M (x, y) := by
  constructor
  · intro hc k x
    obtain ⟨δ, hδ, H⟩ := EMetric.continuous_iff.1 hc (M.pt x) (ENNReal.ofReal (1 / ((k : ℝ) + 1)))
      (ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨r, _, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
    refine ⟨j, fun y hy => ?_⟩
    by_contra hle
    rw [not_lt] at hle
    have h1 : edist (M.pt y) (M.pt x) < δ := by
      show M (y, x) < δ
      rw [M.comm]
      exact hle.trans_lt ((ENNReal.ofReal_le_ofReal hj.le).trans_lt hrδ)
    have h2 := H (M.pt y) h1
    rw [M.val_pt, M.val_pt, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    linarith
  · intro H
    refine EMetric.continuous_iff.2 fun b ε hε => ?_
    obtain ⟨r, _, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    obtain ⟨j, hj⟩ := H k (M.val b)
    refine ⟨ENNReal.ofReal (1 / ((j : ℝ) + 1)), ENNReal.ofReal_pos.2 (by positivity), fun a ha => ?_⟩
    have hd : dist (M.val a) (M.val b) < 1 / ((k : ℝ) + 1) := by
      by_contra hn
      rw [not_lt] at hn
      have h1 := hj (M.val a) hn
      have ha' : M (M.val b, M.val a) < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
        rw [M.comm]
        exact ha
      exact lt_asymm h1 ha'
    rw [edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 (hd.trans hk)).trans hrε

/-- The far-point set `{(M, x) | some y in the ball of radius n, ambient distance ≥ 1/(k+1) from x, has
M-distance ≤ 1/(j+1)}` is closed (A.2's lower semicontinuity, projection along a compact ball). -/
theorem o1ins_isClosed_farBall (k j n : ℕ) :
    IsClosed {q : LSCMetric (Space d) × Space d | ∃ y ∈ Metric.closedBall (0 : Space d) n,
      1 / ((k : ℝ) + 1) ≤ dist y q.2 ∧ q.1.toExtMetric (q.2, y) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))} := by
  set C := Metric.closedBall (0 : Space d) n with hC
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hD : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2) :=
    S17.lowerSemicontinuous_lscMetric_eval
  let A : Set ((LSCMetric (Space d) × Space d) × C) :=
    {w | 1 / ((k : ℝ) + 1) ≤ dist (w.2 : Space d) w.1.2 ∧
      w.1.1.toExtMetric (w.1.2, (w.2 : Space d)) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))}
  have h1 : IsClosed {w : (LSCMetric (Space d) × Space d) × C |
      1 / ((k : ℝ) + 1) ≤ dist (w.2 : Space d) w.1.2} :=
    isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_snd).dist continuous_fst.snd)
  have h2 : IsClosed {w : (LSCMetric (Space d) × Space d) × C |
      w.1.1.toExtMetric (w.1.2, (w.2 : Space d)) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))} :=
    (hD.comp (show Continuous (fun w : (LSCMetric (Space d) × Space d) × C =>
      ((w.1.1, (w.1.2, (w.2 : Space d))) : LSCMetric (Space d) × (Space d × Space d))) by
        fun_prop)).isClosed_preimage _
  have hA : IsClosed A := h1.inter h2
  have e : {q : LSCMetric (Space d) × Space d | ∃ y ∈ C,
      1 / ((k : ℝ) + 1) ≤ dist y q.2 ∧ q.1.toExtMetric (q.2, y) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))} =
      Prod.fst '' A := by
    ext q
    constructor
    · rintro ⟨y, hy, h1, h2⟩
      exact ⟨(q, ⟨y, hy⟩), ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨q', y⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨y, y.2, h1, h2⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace A hA

/-- **The continuity of the coordinate map of a Borel family of metrics is a universally measurable event**
(co-analytic: "for all points" of a Borel condition). -/
theorem o1ins_continuousVal_umeas {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (Dm : S → LSCMetric (Space d)) (hDm : Measurable Dm) :
    LQGMetric.UMeasurableSet {s | Continuous (Dm s).toExtMetric.val} := by
  set F : ℕ → ℕ → ℕ → Set (LSCMetric (Space d) × Space d) := fun k j n =>
    {q | ∃ y ∈ Metric.closedBall (0 : Space d) n,
      1 / ((k : ℝ) + 1) ≤ dist y q.2 ∧ q.1.toExtMetric (q.2, y) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))}
    with hF
  have hφ : Measurable (fun q : S × Space d => ((Dm q.1, q.2) : LSCMetric (Space d) × Space d)) :=
    (hDm.comp measurable_fst).prodMk measurable_snd
  set B : ℕ → Set (S × Space d) := fun k => ⋃ j : ℕ,
    (⋃ n : ℕ, (fun q : S × Space d => ((Dm q.1, q.2) : LSCMetric (Space d) × Space d)) ⁻¹' F k j n)ᶜ
    with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => MeasurableSet.iUnion fun j =>
    (MeasurableSet.iUnion fun n => (o1ins_isClosed_farBall k j n).measurableSet.preimage hφ).compl
  have e : {s | Continuous (Dm s).toExtMetric.val} = ⋂ k, {s | ∀ x, (s, x) ∈ B k} := by
    ext s
    rw [mem_ofPred_eq, o1ins_continuous_val_iff, mem_iInter]
    refine forall_congr' fun k => ?_
    rw [mem_ofPred_eq]
    refine forall_congr' fun x => ?_
    simp only [hB, mem_iUnion, mem_compl_iff, mem_preimage, hF, mem_ofPred_eq, not_exists, not_and]
    refine exists_congr fun j => ?_
    constructor
    · intro H n y _ h1 h2
      exact absurd (H y h1) (not_lt.2 h2)
    · intro H y h1
      obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      by_contra h2
      exact H n y (by rw [Metric.mem_closedBall, dist_zero_right]; exact hn) h1 (not_lt.1 h2)
  rw [e]
  exact LQGMetric.UMeasurableSet.iInter fun k => LQGMetric.UMeasurableSet.setOf_forall (hBm k)

end Cont

/-! ## §2. The insertion event -/

/-- **Regularity of a code for the insertion clause**: the insertion region and the part of the upper tube in it
are open. -/
structure O1InsReg {d : ℕ} (cert : S17.WallCertificate (Space d)) : Prop where
  Ui_open : IsOpen cert.Ui
  tube_open : IsOpen (cert.upperTube ∩ cert.Ui)

/-- **(3) O1-Ins, main theorem: the insertion event of a fixed code is null-measurable.** For `PreStrong` rules
`D`, `E` (`E` with almost surely bounded balls), a code with an open insertion region and an open
`upperTube ∩ Ui`, and a placed datum with compact arm constraint, Borel ends and Borel arm class (automatic for
admissible templates, `o1ins_arm_of_adm`), the event `o1measIns` is null-measurable for the law of the field. -/
theorem o1ins_nullMeasurable (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))) (cert : S17.WallCertificate (Space p.d))
    (hreg : O1InsReg cert)
    (harm : T18D1R4ArmAdm (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))))
    (hEl : MeasurableSet (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))).base.El) :
    NullMeasurableSet (o1measIns p D E c c₁ v σ j z τ cert) (i11Law p) := by
  obtain ⟨Good, hGood, hGv, -⟩ := t18wl_rule_good p E hEpre hEB
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hr
  set w : Space p.d := z + v (j + σ) with hw
  set θ := o1certPlaceC7S p.ξ.1 c c₁ τ w r with hθ
  set G₀ : Set (Distribution p.d) := (toMeasurable (i11Law p) {h | ¬ Good h})ᶜ with hG₀def
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀G : ∀ h ∈ G₀, Good h := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hG₀ae : ∀ᵐ h ∂i11Law p, h ∈ G₀ := by
    have h0 : i11Law p (toMeasurable (i11Law p) {h | ¬ Good h}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hGood
    rw [ae_iff]
    simpa [hG₀def] using h0
  obtain ⟨h₀, hh₀⟩ := hG₀ae.exists
  have hrec : Measurable (t18wlRec r w : Distribution p.d → Distribution p.d) :=
    ((i11_isNormalizedLGF_id p).1.addConst (measurable_sphereAvg_left r w).neg).measurable
  classical
  let E' : Distribution p.d → LSCMetric (Space p.d) :=
    fun h => if h ∈ G₀ then E (t18wlRec r w h) else E (t18wlRec r w h₀)
  have hE'm : Measurable E' :=
    Measurable.ite hG₀m ((s18_measurable_rule hEpre.borel).comp hrec) measurable_const
  have hvE' : ∀ h, Continuous (E' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : E' h = E (t18wlRec r w h) := by simp [E', hh]
      rw [e]; exact hGv h (hG₀G h hh) r w
    · have e : E' h = E (t18wlRec r w h₀) := by simp [E', hh]
      rw [e]; exact hGv h₀ (hG₀G h₀ hh₀) r w
  set Dm : Distribution p.d → LSCMetric (Space p.d) := fun g => D (t18wlRec r w g) with hDmdef
  have hDm : Measurable Dm := (s18_measurable_rule hDpre.borel).comp hrec
  have hElig : MeasurableSet (t18pdc3bEligible D r w θ) := by
    rw [t18d1r4_eligible_eq]
    exact t18d1r4_measurableSet_eligibleOf Dm hDm harm.hK harm.hA0 harm.hA1 hEl
  have : PolishSpace C(unitInterval, Space p.d) := LQGMetric.polishSpace_continuousMap _ _
  set A : Set (Distribution p.d × (S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d))) :=
    (t18pdc3bEligible D r w θ)ᶜ ∪
      (fun q : Distribution p.d × (S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)) =>
        ((E' q.1, (q.2.1.1 0, q.2.2.1 1)) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) ⁻¹'
        (⋃ n : ℕ, o1insRel cert n) with hAdef
  have hev : Measurable (fun q : Distribution p.d × (S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)) =>
      ((E' q.1, (q.2.1.1 0, q.2.2.1 1)) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
    (hE'm.comp measurable_fst).prodMk
      (((continuous_eval_const (0 : unitInterval)).measurable.comp measurable_snd.fst.fst).prodMk
        ((continuous_eval_const (1 : unitInterval)).measurable.comp measurable_snd.snd.fst))
  have hAm : MeasurableSet A := hElig.compl.union ((o1ins_measurableSet_rel cert).preimage hev)
  have hU1 := LQGMetric.UMeasurableSet.setOf_forall hAm
  have hU2 := o1ins_continuousVal_umeas Dm hDm
  refine ((hU1.inter hU2).nullMeasurableSet (i11Law p)).congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  have e : E' h = E (t18wlRec r w h) := by simp [E', hh]
  have hpair : ∀ x y, O1InsPair cert (E (t18wlRec r w h)) x y ↔
      ((E' h, (x, y)) : LSCMetric (Space p.d) × (Space p.d × Space p.d)) ∈ ⋃ n : ℕ, o1insRel cert n := by
    intro x y
    rw [mem_iUnion, ← e]
    exact o1ins_pair_iff cert hreg.Ui_open hreg.tube_open (E' h) (hvE' h) x y
  have hex := o1ins_exists_iff cert (E (t18wlRec r w h))
    (fun PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d) => (h, PQ) ∈ t18pdc3bEligible D r w θ)
    (fun PQ => (PQ.1.1 0, PQ.2.1 1))
  show (h ∈ {a | ∀ b, (a, b) ∈ A} ∩ {s | Continuous (Dm s).toExtMetric.val}) ↔
    ((∃ eX : Set (Space p.d × Space p.d), O1MeasIns cert (E (t18wlRec r w h)) eX ∧
      ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D r w θ → (PQ.1.1 0, PQ.2.1 1) ∈ eX) ∧
      Continuous (D (t18wlRec r w h)).toExtMetric.val)
  constructor
  · rintro ⟨hA', hc⟩
    refine ⟨hex.2 fun PQ hPQ => ?_, hc⟩
    rcases hA' PQ with hn | hin
    · exact absurd hPQ hn
    · exact (hpair _ _).2 hin
  · rintro ⟨hins, hc⟩
    refine ⟨fun PQ => ?_, hc⟩
    by_cases hPQ : (h, PQ) ∈ t18pdc3bEligible D r w θ
    · exact Or.inr ((hpair _ _).1 (hex.1 hins PQ hPQ))
    · exact Or.inl hPQ

/-! ## §3. The coding input without the insertion conjunct -/

/-- **The template part of admissibility gives the Borel eligible relation**: compact arm constraint, Borel ends,
Borel arm class of the placed datum (`o1box_placeC7r_ctr`). -/
theorem o1ins_arm_of_adm (p : Parameters) (K₀ : T18C7Consts) {r Λ κ : ℝ} (hr : 0 < r) (c : ℝ → ℝ)
    (c₁ : ℝ) (w : Space p.d) {τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))}
    {cert : S17.WallCertificate (Space p.d)} (hadm : O1MeasAdm p K₀ r Λ κ τ cert) :
    T18D1R4ArmAdm (o1certPlaceC7S p.ξ.1 c c₁ τ w r) ∧
      MeasurableSet (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.El := by
  have hok : O1BoxOKC7r τ.1 τ.2 := hadm.1.1.2
  have hctr := o1box_placeC7r_ctr p.ξ.1 c c₁ τ.1 τ.2.1 hok.1.1 hok.2.1.nonpos w hr
  exact ⟨hctr.armAdm, hctr.adm.hEl⟩

/-- **A pinned code has an open insertion region** (the template's `Ui` is open and the placement is a
homeomorphism). So `O1InsReg.Ui_open` is automatic for every code whose fixed event is nonempty. -/
theorem o1ins_Ui_open_of_pin (p : Parameters) (K₀ : T18C7Consts) {r Λ κ : ℝ} (hr : 0 < r) (c : ℝ → ℝ)
    (c₁ : ℝ) (w : Space p.d) {τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))}
    {cert : S17.WallCertificate (Space p.d)} (hadm : O1MeasAdm p K₀ r Λ κ τ cert)
    (hpin : O1MeasPin (o1certPlaceC7S p.ξ.1 c c₁ τ w r) cert) : IsOpen cert.Ui := by
  have hok : O1BoxOKC7r τ.1 τ.2 := hadm.1.1.2
  have hctr := o1box_placeC7r_ctr p.ξ.1 c c₁ τ.1 τ.2.1 hok.1.1 hok.2.1.nonpos w hr
  rw [hpin.2.2.2.2.1]
  exact hctr.adm.hUi

/-- **The deterministic coding input**: O1-Meas's `O1MeasCodedInput` with the insertion conjunct replaced by the
deterministic regularity `O1InsReg` of every code (open `Ui`, open `upperTube ∩ Ui`). -/
def O1InsCodedInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (τc : ι → T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (certc : ι → S17.WallCertificate (Space p.d)) (Λc κc : ι → ℝ),
    (∀ k, O1MeasAdm p K₀ ((64 : ℝ) ^ (j + σ)) (Λc k) (κc k) (τc k) (certc k) ∧ O1MeasReg (certc k) ∧
      O1InsReg (certc k)) ∧
    ∀ᵐ h ∂(i11Law p), ∀ Λ₁ Λ₂ κ₁ κ₂ : ℝ, Λ₁ < Λ₂ → κ₂ < κ₁ →
      h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ₁ κ₁ →
      ∃ k, Λc k < Λ₂ ∧ κ₂ < κc k ∧ h ∈ o1measFixed p D E c c₁ v σ j z (τc k) (certc k)

/-- **The insertion conjunct of `O1MeasCodedInput` is discharged**: the deterministic coding input gives
O1-Meas's coding input. -/
theorem o1ins_codedInput (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (H : O1InsCodedInput p D E c c₁ K₀ v σ j z) : O1MeasCodedInput p D E c c₁ K₀ v σ j z := by
  obtain ⟨ι, hι, τc, certc, Λc, κc, hadm, hcomp⟩ := H
  refine ⟨ι, hι, τc, certc, Λc, κc, fun k => ⟨(hadm k).1, (hadm k).2.1⟩, fun k => ?_, hcomp⟩
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  obtain ⟨harm, hEl⟩ := o1ins_arm_of_adm p K₀ hr c c₁ (z + v (j + σ)) (hadm k).1
  exact o1ins_nullMeasurable p D E hDpre hEpre hEB c c₁ v σ j z (τc k) (certc k) (hadm k).2.2 harm hEl

/-- **O1-Meas's main theorem under the deterministic coding input** (the insertion conjunct proved). -/
theorem o1ins_certEvent_nullMeasurable (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (H : O1InsCodedInput p D E c c₁ K₀ v σ j z) :
    (∀ Λ κ : ℝ, NullMeasurableSet (o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ) (i11Law p)) ∧
    ∀ Λ κ : ℝ, {s : ℝ | ¬ NullMeasurableSet (o1slackGood p D E c c₁ K₀ v σ j z (Λ - s) (κ + s))
      (i11Law p)}.Countable :=
  o1meas_certEvent_nullMeasurable p D E hDpre hEpre hEB c c₁ K₀ v σ j z
    (o1ins_codedInput p D E hDpre hEpre hEB c c₁ K₀ v σ j z H)

/-! ## §4. Only the tube regularity is needed -/

/-- **The coding input with only the tube regularity**: as `O1InsCodedInput`, but each code is only asked for an
open `upperTube ∩ Ui`; the openness of `Ui` is automatic for the codes that matter (`o1ins_Ui_open_of_pin`). -/
def O1InsCodedInputT (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (τc : ι → T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (certc : ι → S17.WallCertificate (Space p.d)) (Λc κc : ι → ℝ),
    (∀ k, O1MeasAdm p K₀ ((64 : ℝ) ^ (j + σ)) (Λc k) (κc k) (τc k) (certc k) ∧ O1MeasReg (certc k) ∧
      IsOpen ((certc k).upperTube ∩ (certc k).Ui)) ∧
    ∀ᵐ h ∂(i11Law p), ∀ Λ₁ Λ₂ κ₁ κ₂ : ℝ, Λ₁ < Λ₂ → κ₂ < κ₁ →
      h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ₁ κ₁ →
      ∃ k, Λc k < Λ₂ ∧ κ₂ < κc k ∧ h ∈ o1measFixed p D E c c₁ v σ j z (τc k) (certc k)

/-- **Restricting a code family to its pinned codes keeps completeness** (a realization in a code's fixed event
pins the code, `o1meas_fixed_eq`), and pinned codes have an open `Ui`. -/
theorem o1ins_codedInput_of_tube (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ)
    (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (H : O1InsCodedInputT p D E c c₁ K₀ v σ j z) : O1InsCodedInput p D E c c₁ K₀ v σ j z := by
  obtain ⟨ι, hι, τc, certc, Λc, κc, hadm, hcomp⟩ := H
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  let ι' : Type := {k : ι // O1MeasPin (o1certPlaceC7S p.ξ.1 c c₁ (τc k) (z + v (j + σ))
    ((64 : ℝ) ^ (j + σ))) (certc k)}
  have hι' : Countable ι' := by have := hι; infer_instance
  refine ⟨ι', hι', fun k => τc k.1, fun k => certc k.1, fun k => Λc k.1, fun k => κc k.1,
    fun k => ⟨(hadm k.1).1, (hadm k.1).2.1,
      ⟨o1ins_Ui_open_of_pin p K₀ hr c c₁ (z + v (j + σ)) (hadm k.1).1 k.2, (hadm k.1).2.2⟩⟩, ?_⟩
  filter_upwards [hcomp] with h hh
  intro Λ₁ Λ₂ κ₁ κ₂ h1 h2 hg
  obtain ⟨k, hk1, hk2, hfix⟩ := hh Λ₁ Λ₂ κ₁ κ₂ h1 h2 hg
  have hfix' := hfix
  rw [o1meas_fixed_eq] at hfix'
  exact ⟨⟨k, hfix'.1.1⟩, hk1, hk2, hfix⟩

/-- **O1-Meas's main theorem under the coding input with only the tube regularity.** -/
theorem o1ins_certEvent_nullMeasurable_tube (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (H : O1InsCodedInputT p D E c c₁ K₀ v σ j z) :
    (∀ Λ κ : ℝ, NullMeasurableSet (o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ) (i11Law p)) ∧
    ∀ Λ κ : ℝ, {s : ℝ | ¬ NullMeasurableSet (o1slackGood p D E c c₁ K₀ v σ j z (Λ - s) (κ + s))
      (i11Law p)}.Countable :=
  o1ins_certEvent_nullMeasurable p D E hDpre hEpre hEB c c₁ K₀ v σ j z
    (o1ins_codedInput_of_tube p D E c c₁ K₀ v σ j z H)

end PositiveQMetric

#print axioms PositiveQMetric.o1ins_codedInput_of_tube
#print axioms PositiveQMetric.o1ins_certEvent_nullMeasurable_tube
#print axioms PositiveQMetric.o1ins_continuous_val_iff
#print axioms PositiveQMetric.o1ins_continuousVal_umeas
#print axioms PositiveQMetric.o1ins_nullMeasurable
#print axioms PositiveQMetric.o1ins_arm_of_adm
#print axioms PositiveQMetric.o1ins_Ui_open_of_pin
#print axioms PositiveQMetric.o1ins_codedInput
#print axioms PositiveQMetric.o1ins_certEvent_nullMeasurable
