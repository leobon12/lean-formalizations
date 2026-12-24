import ChargeContinuity.R5Sel
import ChargeContinuity.SkelR2
import ChargeContinuity.S4aLow
import ChargeContinuity.C6Mass
import ChargeContinuity.B9Field

/-!
# The predicates `A_Z`

`main : Skel.StR5 d`.

* `ae_law`: `h` has a lower Hölder bound at almost every field for the LAW of `h` (`StS4a` on `Ω`, then the bound is a null-measurable property of the field).
* `sel g` is the Borel choice of `R5Sel` at the record `(D_0^g, X g, Y g)`; a geodesic exists by `StA6`(b).
* `nullMeasurableSet_AZ`: every clause at `g + f_Z` is a clause for the metric `D^{g+f_Z}`, a Borel function of `g`, which is locally regular almost surely because `h + f_Z` is admissible. No absolute continuity is used, so the labels of `Z` may be any continuous functions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open StrongConfluence.Tkt (Reg)
open AllChargeCovariance (IsAdmissible)
open ChargeContinuity.Skel ChargeContinuity.A5
open scoped Distributions ENNReal NNReal unitInterval

namespace ChargeContinuity.R5
variable {d : ℕ}

theorem isDom_annA : IsDom (annA d) := Or.inr ⟨0, 1, 1 / 4, 4, one_pos, by norm_num, by norm_num, rfl⟩

theorem zero_notMem_annA : (0 : Space d) ∉ annA d := fun h => by
  have := (mem_annA.1 h).1
  rw [norm_zero] at this; norm_num at this

variable [NeZero d] {K : NoiseKernel d}

/-! ### The law of the field -/

omit [NeZero d] in
theorem measurable_addF (f : C(Space d, ℝ)) : Measurable fun g : Distr d => addF g f := HigherDimLQGMetric.measurable_addFun_left f

omit [NeZero d] in
theorem pinF_eq (η : PinDensity (Space d)) (g : Distr d) : pinF η g 0 1 = addF g fun _ => -(g η.toFun) := by
  have h : HigherDimLQGMetric.affineComp 1 0 g = g := by
    have h2 := HigherDimLQGMetric.affineComp_inv_affineComp (r := 1) one_ne_zero (0 : Space d) g
    rw [HigherDimLQGMetric.affineComp_affineComp] at h2
    simpa only [inv_one, mul_one, smul_zero, neg_zero, add_zero, one_ne_zero] using h2
  rw [pinF, h]; rfl

/-- the identity is an admissible field for the law of `h` -/
theorem isAdmissible_law (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) : IsAdmissible (E := Space d) (fun g : Distr d => g) (μ.map S.h) :=
  ST.isAdmissible_of_field (Pin.field_iff.2 (Pin.field_iff.1 (A2.isSpherePinnedField_h hd S).field).map_id)

omit [NeZero d] in
theorem isAdmissible_shift {P : Measure (Distr d)} (hP : IsAdmissible (E := Space d) (fun g : Distr d => g) P) (f : C(Space d, ℝ)) : IsAdmissible (E := Space d) (fun g : Distr d => pinF (pinA d) (addF g f) 0 1) P :=
  A4.isAdmissible_pinF (pinA d) 0 one_pos (AllChargeCovariance.ST.IsAdmissible.add_cont hP (f := fun _ => f) measurable_const)

/-- the metric of `g + f`, as an element of the space of metrics -/
def dl (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ) (f : C(Space d, ℝ)) (g : Distr d) : LSCMetric (Space d) := D t (pinF (pinA d) (addF g f) 0 1)

theorem measurable_dl {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) (f : C(Space d, ℝ)) : Measurable (dl D t f) :=
  (hD t ht).measurable.comp ((measurable_pin (pinA d)).comp (measurable_addF f))

theorem ae_reg_dl {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) {P : Measure (Distr d)} [IsProbabilityMeasure P] (hP : IsAdmissible (E := Space d) (fun g : Distr d => g) P)
    (f : C(Space d, ℝ)) : ∀ᵐ g ∂P, Reg (dl D t f g).toExtMetric :=
  A7.ae_reg (hD t ht) P _ (isAdmissible_shift hP f)

omit [NeZero d] in
theorem dl_zero (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ) (g : Distr d) : (dl D t 0 g).toExtMetric = dz D t g := by rw [dl, addF_zero]; rfl

/-- a path for `D^{g+f}` is a path for `D^g` -/
theorem ae_path {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) {P : Measure (Distr d)} [IsProbabilityMeasure P] (hP : IsAdmissible (E := Space d) (fun g : Distr d => g) P)
    (f : C(Space d, ℝ)) : ∀ᵐ g ∂P, ∀ (Q : ℝ → Space d) (u v : ℝ), IsPath (dm D t g f) Q u v → IsPath (dz D t g) Q u v := by
  have h0 := isAdmissible_shift hP (0 : C(Space d, ℝ))
  simp only [addF_zero] at h0
  filter_upwards [B9.ae_weylMet hD (countable_singleton t) (by rintro _ rfl; exact ht) h0] with g h Q u v hQ
  obtain ⟨hR, hw⟩ := h t rfl
  have e : dm D t g f = NonposCharge.weylMet (dz D t g) fun x => Real.exp (t * B9.wt (pinA d) f 0 1 x) := by
    refine Eq.trans ?_ (hw _)
    rw [dm, dz, B9.pinF_addF _ _ _ _ one_pos]
  rw [e] at hQ
  exact (C6.isPath_weyl hR (Real.continuous_exp.comp ((B9.wt (pinA d) f 0 1).continuous.const_mul t)) fun _ => Real.exp_pos _).1 hQ

/-- **the Hölder lower bound at almost every field, for the law of `h`** -/
theorem ae_law (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t b₁ : ℝ} (ht : 0 < t) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ)
    (h : ∀ᵐ ω ∂μ, ∃ m : ℝ, 0 < m ∧ A6.LowB (D t (S.h ω)).toExtMetric (annA d) m b₁) : ∀ᵐ g ∂μ.map S.h, ∃ m : ℝ, 0 < m ∧ A6.LowB (dz D t g) (annA d) m b₁ := by
  have := S.isProbabilityMeasure
  have hh : Measurable S.h := A2.measurable_h S
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hh.aemeasurable).2 inferInstance
  have hP := isAdmissible_law hd S
  have h1 : ∀ᵐ g ∂μ.map S.h, ∃ m : ℝ, 0 < m ∧ A6.LowB (D t g).toExtMetric (annA d) m b₁ := by
    have hA : MeasurableSet (annA d) := (isOpen_oband (0 : Space d) 1 (1 / 4) 4).measurableSet
    let F : ℕ → Set (Distr d) := fun n => {g | ∀ p : Space d × Space d, (g, p) ∈ {q : Distr d × (Space d × Space d) | q.2.1 ∈ annA d → q.2.2 ∈ annA d → ENNReal.ofReal (1 / ((n : ℝ) + 1) * min ‖q.2.1 - q.2.2‖ 1 ^ b₁) ≤ D t q.1 q.2}}
    have hF : ∀ n, NullMeasurableSet (F n) (μ.map S.h) := fun n => by
      refine nullMeasurableSet_forall ?_
      have m1 : Measurable fun q : Distr d × (Space d × Space d) => D t q.1 q.2 := (rdist_metric (hD t ht).measurable).meas
      have m2 : Measurable fun q : Distr d × (Space d × Space d) => ENNReal.ofReal (1 / ((n : ℝ) + 1) * min ‖q.2.1 - q.2.2‖ 1 ^ b₁) := by fun_prop
      have a1 : MeasurableSet {q : Distr d × (Space d × Space d) | q.2.1 ∈ annA d} := hA.preimage (by fun_prop)
      have a2 : MeasurableSet {q : Distr d × (Space d × Space d) | q.2.2 ∈ annA d} := hA.preimage (by fun_prop)
      exact a1.imp (a2.imp (measurableSet_le m2 m1))
    have hU : NullMeasurableSet (⋃ n, F n) (μ.map S.h) := .iUnion hF
    have h2 : ∀ᵐ g ∂μ.map S.h, g ∈ ⋃ n, F n := by
      rw [ae_iff, show {g | ¬ g ∈ ⋃ n, F n} = (⋃ n, F n)ᶜ from rfl, Measure.map_apply₀ hh.aemeasurable hU.compl]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
      rintro ⟨m, hm, hl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
      exact hω (mem_iUnion.2 ⟨n, fun p hp hp' => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn.le (by positivity))).trans (hl p.1 hp p.2 hp')⟩)
    filter_upwards [h2] with g hg
    obtain ⟨n, hn⟩ := mem_iUnion.1 hg
    exact ⟨1 / ((n : ℝ) + 1), by positivity, fun x hx y hy => hn (x, y) hx hy⟩
  filter_upwards [h1, B11.ae_add_const (hD t ht) _ _ hP] with g ⟨m, hm, hl⟩ hc
  refine ⟨Real.exp (t * -(g (pinA d).toFun)) * m, by positivity, fun x hx y hy => ?_⟩
  have e : dz D t g (x, y) = ENNReal.ofReal (Real.exp (t * -(g (pinA d).toFun))) * D t g (x, y) := by
    rw [← hc, dz, pinF_eq]; rfl
  rw [e, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (hl x hx y hy) _

/-! ### The events -/

section Events
variable {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {w₀ : Space d → ℝ} {X Y : Distr d → Space d} {P : Measure (Distr d)} [IsProbabilityMeasure P]

omit [NeZero d] in
/-- the clause `contacts` for a random path and a Borel class of points -/
theorem nullMeasurableSet_contacts {G : Distr d → C(I, Space d)} (hG : Measurable G) {R : Set (Distr d × Space d)} (hR : MeasurableSet R) :
    NullMeasurableSet {g | ∀ τ ∈ Icc (0 : ℝ) 1, 6 / 5 ≤ ‖A5.ext (G g) τ‖ → ‖A5.ext (G g) τ‖ ≤ 9 / 5 → (g, A5.ext (G g) τ) ∈ R} P := by
  have m : Measurable fun p : Distr d × ℝ => A5.ext (G p.1) p.2 := measurable_ext (hG.comp measurable_fst) measurable_snd
  have a1 : MeasurableSet {p : Distr d × ℝ | p.2 ∈ Icc (0 : ℝ) 1} := measurableSet_Icc.preimage measurable_snd
  have a2 : MeasurableSet {p : Distr d × ℝ | 6 / 5 ≤ ‖A5.ext (G p.1) p.2‖} := measurableSet_le measurable_const m.norm
  have a3 : MeasurableSet {p : Distr d × ℝ | ‖A5.ext (G p.1) p.2‖ ≤ 9 / 5} := measurableSet_le m.norm measurable_const
  have a4 : MeasurableSet {p : Distr d × ℝ | (p.1, A5.ext (G p.1) p.2) ∈ R} := hR.preimage (measurable_fst.prodMk m)
  have a : MeasurableSet {p : Distr d × ℝ | p.2 ∈ Icc (0 : ℝ) 1 → 6 / 5 ≤ ‖A5.ext (G p.1) p.2‖ → ‖A5.ext (G p.1) p.2‖ ≤ 9 / 5 → (p.1, A5.ext (G p.1) p.2) ∈ R} := a1.imp (a2.imp (a3.imp a4))
  exact nullMeasurableSet_forall a

/-- the record of the output field -/
def rec (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ) (X Y : Distr d → Space d) (g : Distr d) : Rec d := (dl D t 0 g, (X g, Y g))

theorem nullMeasurableSet_AZ (hD : IsFam K χ D) (hw : ContinuousOn w₀ (annA d)) (hpos : ∀ x ∈ annA d, 0 < w₀ x) (hX : Measurable X) (hY : Measurable Y) (hP : IsAdmissible (E := Space d) (fun g : Distr d => g) P)
    {q : Cnt} (ht : 0 < q.t) (hs : 0 < q.s) {s : Rec d → C(I, Space d)} {B : Set (Rec d)} (hsm : Measurable s) (hB : MeasurableSet B)
    (hsB : ∀ r : Rec d, Reg r.1.toExtMetric → (IsMin r.1.toExtMetric w₀ (annA d) (ext (s r)) 0 1 ↔ r ∈ B)) (φ : PinDensity (Space d)) (q' δ H k₀ : ℝ) (Z : Finset (Space d × C(Space d, ℝ))) :
    NullMeasurableSet {g : Distr d | AZ q D w₀ (fun g => clsR φ g q' δ H k₀) X Y (fun g => ext (s (rec D q.t X Y g))) Z g} P := by
  have hA : IsOpen (annA d) := isOpen_oband _ _ _ _
  set f := fsum Z q.r with hf
  have hrec : Measurable (rec D q.t X Y) := (measurable_dl hD ht 0).prodMk (hX.prodMk hY)
  have hsh : Measurable fun g : Distr d => addF g f := measurable_addF f
  let G : Distr d → C(I, Space d) := fun g => s (rec D q.t X Y (addF g f))
  have hG : Measurable G := hsm.comp (hrec.comp hsh)
  have hR := measurableSet_regRel φ q' δ H k₀
  have mD0 := (measurable_dl hD ht 0).aemeasurable (μ := P)
  have mE0 := (measurable_dl hD hs 0).aemeasurable (μ := P)
  have mDf := (measurable_dl hD ht f).aemeasurable (μ := P)
  have mEf := (measurable_dl hD hs f).aemeasurable (μ := P)
  have rD0 := ae_reg_dl hD ht hP 0
  have rE0 := ae_reg_dl hD hs hP 0
  have rDf := ae_reg_dl hD ht hP f
  have rEf := ae_reg_dl hD hs hP f
  have wD0 : AEMeasurable (fun g => wdist (dl D q.t 0 g).toExtMetric w₀ (annA d) (X g) (Y g)) P := aemeasurable_wdist mD0 rD0 hA hw hX.aemeasurable hY.aemeasurable
  have wE0 : AEMeasurable (fun g => wdist (dl D q.s 0 g).toExtMetric w₀ (annA d) (X g) (Y g)) P := aemeasurable_wdist mE0 rE0 hA hw hX.aemeasurable hY.aemeasurable
  have wDf : AEMeasurable (fun g => wdist (dl D q.t f g).toExtMetric w₀ (annA d) (X g) (Y g)) P := aemeasurable_wdist mDf rDf hA hw hX.aemeasurable hY.aemeasurable
  have ev : ∀ r : ℝ, Measurable fun g => ext (G g) r := fun r => measurable_ext hG measurable_const
  classical
  let L : Distr d → ℝ≥0∞ := fun g => if ∀ r, G g r ∈ annA d then cWLen (fun p => dl D q.t 0 g p) w₀ (G g) 0 1 else ∞
  have hL : Measurable L := measurable_cWLen_on (rdist_metric (measurable_dl hD ht 0)) hA hw hG measurable_const measurable_const
  have n1 : NullMeasurableSet {g | GTest (dl D q.t 0 g).toExtMetric (dl D q.s 0 g).toExtMetric w₀ (clsR φ g q' δ H k₀) q.c' q.ε (2 * q.U₀)} P :=
    nullMeasurableSet_gTest mD0 mE0 rD0 rE0 hw hpos (η := fun g : Distr d => g) aemeasurable_id hR _ _ _
  have n2 : NullMeasurableSet {g | X g ∈ clsR φ g q' δ H k₀} P := (hR.preimage (measurable_id.prodMk hX)).nullMeasurableSet
  have n3 : NullMeasurableSet {g | Y g ∈ clsR φ g q' δ H k₀} P := (hR.preimage (measurable_id.prodMk hY)).nullMeasurableSet
  have n4 := nullMeasurableSet_le wD0 (aemeasurable_const (b := ENNReal.ofReal q.U₀))
  have n5 := nullMeasurableSet_le (wD0.const_mul (ENNReal.ofReal (q.c' - q.Γ))) wE0
  have n6 : NullMeasurableSet {g | rec D q.t X Y (addF g f) ∈ B} P := (hB.preimage (hrec.comp hsh)).nullMeasurableSet
  have n7 : NullMeasurableSet {g | ext (G g) 0 = X g} P := (measurableSet_eq_fun (ev 0) hX).nullMeasurableSet
  have n8 : NullMeasurableSet {g | ext (G g) 1 = Y g} P := (measurableSet_eq_fun (ev 1) hY).nullMeasurableSet
  have n9 := nullMeasurableSet_le (wDf.add_const (ENNReal.ofReal (q.g₀ * q.k * q.u))) wD0
  have n10 := nullMeasurableSet_le hL.aemeasurable (wDf.add_const (ENNReal.ofReal (q.C₆ * Z.card * q.u)))
  have n11 : NullMeasurableSet {g | ∀ τ ∈ Icc (0 : ℝ) 1, 6 / 5 ≤ ‖ext (G g) τ‖ → ‖ext (G g) τ‖ ≤ 9 / 5 → ext (G g) τ ∈ clsR φ g q' δ H k₀} P := nullMeasurableSet_contacts hG hR
  have n12 : NullMeasurableSet (⋂ p ∈ Z, {g | Active (dl D q.t f g).toExtMetric (dl D q.s f g).toExtMetric q.v (q.bv * q.u) p.1 q.r (ext (G g)) 0 1}) P :=
    .biInter Z.countable_toSet fun p _ => nullMeasurableSet_active mDf mEf rEf hG.aemeasurable _ _ _ _
  refine (n1.inter (n2.inter (n3.inter (n4.inter (n5.inter (n6.inter (n7.inter (n8.inter (n9.inter (n10.inter (n11.inter n12))))))))))).congr ?_
  filter_upwards [rD0, rDf, ae_path hD ht hP f] with g h0 hf' hp
  refine propext ?_
  have e0 : (dl D q.t 0 g).toExtMetric = dz D q.t g := dl_zero D q.t g
  have e0' : (dl D q.s 0 g).toExtMetric = dz D q.s g := dl_zero D q.s g
  have ef : (dl D q.t f g).toExtMetric = dm D q.t g f := rfl
  have ef' : (dl D q.s f g).toExtMetric = dm D q.s g f := rfl
  have er : (rec D q.t X Y (addF g f)).1.toExtMetric = dm D q.t g f := dl_zero D q.t (addF g f)
  have hgeo : IsMin (dm D q.t g f) w₀ (annA d) (ext (G g)) 0 1 ↔ rec D q.t X Y (addF g f) ∈ B := by
    have := hsB (rec D q.t X Y (addF g f)) (by rw [er, ← ef]; exact hf')
    rwa [er] at this
  have hund : IsMin (dm D q.t g f) w₀ (annA d) (ext (G g)) 0 1 → L g = wlen (dz D q.t g) w₀ (ext (G g)) 0 1 := fun h => by
    have hm : ∀ r, G g r ∈ annA d := fun r => by have := h.mapsTo r.2; rwa [A5.ext, IccExtend_val] at this
    rw [← e0, wlen_eq_weightedLen h0 hw (by rw [e0]; exact hp _ _ _ h.toIsPath) h.mapsTo, ← cWLen_metric]
    exact ite_eq_left hm
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    have a6' := hgeo.2 a6
    simp only [mem_ofPred_eq, e0, e0', ef] at a1 a4 a5 a9 a10
    rw [hund a6'] at a10
    exact ⟨a1, a2, a3, a4, a5, a6', a7, a8, a9, a10, a11, fun p hp => mem_iInter₂.1 a12 p hp⟩
  · intro h
    refine ⟨?_, h.left, h.right, ?_, ?_, hgeo.1 h.geo, h.start, h.stop, ?_, ?_, h.contacts, mem_iInter₂.2 fun p hp => h.active p hp⟩
    · simp only [mem_ofPred_eq, e0, e0']; exact h.good
    · simp only [mem_ofPred_eq, e0]; exact h.cost
    · simp only [mem_ofPred_eq, e0, e0']; exact h.bad
    · simp only [mem_ofPred_eq, e0, ef]; exact h.gain
    · simp only [mem_ofPred_eq, ef]; rw [hund h.geo]; exact h.undo

end Events

/-- **`StR5`** -/
theorem main (hd : 2 ≤ d) : StR5 d := by
  intro K
  refine ⟨1, 1, one_pos, one_pos, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ => ?_⟩⟩
  obtain ⟨b₁, hb₁, hlow⟩ := S4a.ae_lowB hd hW.fam (b := b) hW.pos
  refine ⟨b₁, fun w₀ p hp hw₀ t ht s hs X Y hX hY _ Ω _ μ S => ?_⟩
  have := S.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) (A2.measurable_h S).aemeasurable).2 inferInstance
  have hP := isAdmissible_law hd S
  obtain ⟨hA, hAb⟩ := A6.isDom_isOpen (isDom_annA (d := d))
  have hw : ContinuousOn w₀ (annA d) := hw₀.smooth.continuousOn
  have hpos : ∀ x ∈ annA d, 0 < w₀ x := fun x hx => one_pos.trans_le (hw₀.one_le x hx)
  have ht0 := hW.pos_of_mem ht
  have hrec : Measurable (rec D t X Y) := (measurable_dl hW.fam ht0 0).prodMk (hX.prodMk hY)
  obtain ⟨sl, B, hsm, hB, h1, h2, h3⟩ := exists_good_sel hA hw hpos (zero_notMem_annA (d := d)) ((μ.map S.h).map (rec D t X Y))
  refine ⟨fun g => ext (sl (rec D t X Y g)), ?_, ?_⟩
  · filter_upwards [ae_of_ae_map hrec.aemeasurable h3, ae_reg_dl hW.fam ht0 hP 0, ae_law hd hW.fam ht0 S (hlow _ hAb t ht S)] with g h3 hR ⟨m, hm, hl⟩ hfin
    have e : (rec D t X Y g).1.toExtMetric = dz D t g := dl_zero D t g
    have hR' : Reg (dz D t g) := by rw [← e]; exact hR
    obtain ⟨Q, hQ, hQ0, hQ1⟩ := A6.exists_isMin hA hAb hw₀ hb₁.le hp hR' hm hl (lt_top_iff_ne_top.2 hfin)
    have hr := h3 hR ⟨Q, 0, 1, by rw [e]; exact hQ, hQ0, hQ1⟩
    have h4 := (h1 _ hR).2 hr
    rw [e] at h4
    exact ⟨h4, h2 _ hr⟩
  · rintro q rfl rfl δ H k₀ Z
    exact nullMeasurableSet_AZ hW.fam hw hpos hX hY hP ht0 (hW.pos_of_mem hs) hsm hB h1 φ _ δ H k₀ Z

end ChargeContinuity.R5
