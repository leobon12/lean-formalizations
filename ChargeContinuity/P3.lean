import ChargeContinuity.P3Det
import ChargeContinuity.A4Pin
import ChargeContinuity.SkelP

/-!
# The annular test

`main : 2 ≤ d → Skel.StP3 K`. Used: `StA4` (`A4.pinF_values`), `StA5` (`A5.hTestAt_local`, `A5.nullMeasurableSet_hTestAt`), `StA7` (`ae_reg`).

* (a) `loc_hTest`: for every admissible field;
* (b) `prob_hTest`: the probability is the one under the law of the pinned field (`Pin.law_unique`), for every two whole-space fields;
* (c) `ae_co`: `D_t(pinF g)(x,y) = s_t(z,r)⁻¹ D_t(g)(z+rx, z+ry)` a.s. for all `x`, `y`; then `hTestAt_of_hTest`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open NonposCharge (Setup intDist)
open HigherDimLQGMetric (affineComp ann)
open ChargeContinuity.Skel
open scoped Distributions ENNReal

namespace ChargeContinuity.P3
variable {d : ℕ}

/-- the unit annulus `𝒜 = {1/4 < |x| < 4}` -/
def ring (d : ℕ) : Opens (Space d) := ⟨oband .round 0 1 (1 / 4) 4, A5.isOpen_oband 0 1 (1 / 4) 4⟩

/-- the pin is in `𝒜` -/
theorem pin_subset (hd : 0 < d) : tsupport (pinA d).toFun ⊆ ring d := fun x hx => by
  have h1 : 31 / 10 < ‖x - 0‖ ∧ ‖x - 0‖ < 33 / 10 := tsupport_pinA hd hx
  change 1 * (1 / 4) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 4
  constructor <;> linarith [h1.1, h1.2]

/-- `g(z + r·)` is a whole-space field pinned by `η`, after subtraction of `m_{z,r}` -/
theorem isPinnedField_pinF (η : PinDensity (Space d)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsWholeSpaceField g P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    IsPinnedField η (fun ω => pinF η (g ω) z r) P := Pin.isPinnedField_repin η (Pin.field_iff.2 ((Pin.field_iff.1 hg).affineComp hr z))

variable [NeZero d] {K : NoiseKernel d}

/-- the work fields are whole-space fields -/
theorem isField_of_work (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {g : Ω → Distr d} (hg : IsWorkField S g) : IsWholeSpaceField g P := by
  have h : IsWholeSpaceField S.h P := (A2.isSpherePinnedField_h hd S).field
  rcases hg with rfl | rfl
  · exact h
  · exact (isPinnedField_pinF (pinA d) h 0 one_pos).field

variable {t s χ χ' : ℝ} {D E : Distr d → LSCMetric (Space d)}

/-- **(a)**, for every admissible field -/
theorem loc_hTest (hD : IsMetricAssignment K t χ D) (hE : IsMetricAssignment K s χ' E) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P)
    (z : Space d) {r : ℝ} (hr : 0 < r) (M b : ℝ) :
    Sep.Loc P (restrictionSigma g (oband .round z r (1 / 4) 4)) {ω | HTest (D (pinF (pinA d) (g ω) z r)).toExtMetric (E (pinF (pinA d) (g ω) z r)).toExtMetric M b} := by
  have hp := A4.isAdmissible_pinF (pinA d) z hr hg
  have hF : ∀ n, IsCompact (A5.exhC (A5.isOpen_oband (0 : Space d) 1 (1 / 4) 4) n : Set (Space d)) := fun n => A5.isCompact_exh (A5.isOpen_oband 0 1 (1 / 4) 4) n
  have hFV : ∀ n, (A5.exhC (A5.isOpen_oband (0 : Space d) 1 (1 / 4) 4) n : Set (Space d)) ⊆ ring d := fun n => A5.exh_subset (A5.isOpen_oband 0 1 (1 / 4) 4) n
  have hVU : (fun x => z + r • x) '' (ring d : Set (Space d)) ⊆ oband .round z r (1 / 4) 4 := (aff_image_oband hr (1 / 4) 4).subset
  have key : ∀ {τ X : ℝ} {G : Distr d → LSCMetric (Space d)}, IsMetricAssignment K τ X G → ∀ n, ∃ e : Ω → NonposCharge.LSCOn (A5.exhC (A5.isOpen_oband (0 : Space d) 1 (1 / 4) 4) n),
      Measurable[restrictionSigma g (oband .round z r (1 / 4) 4)] e ∧ ∀ᵐ ω ∂P, ∀ p : A5.exhC (A5.isOpen_oband (0 : Space d) 1 (1 / 4) 4) n × A5.exhC (A5.isOpen_oband (0 : Space d) 1 (1 / 4) 4) n,
        e ω p = intDist (G (pinF (pinA d) (g ω) z r)).toExtMetric (A5.exh (A5.isOpen_oband (0 : Space d) 1 (1 / 4) 4) n) p.1 p.2 := fun hG n => by
    obtain ⟨e, h1, h2⟩ := A4.pinF_values (ι := Unit) (fun _ => hG) P hg (fun _ => hF n) (fun _ => hFV n) hr (pin_subset (NeZero.pos d)) hVU
    exact ⟨fun ω => e ω (), (@measurable_pi_iff _ _ _ (_) _ _).1 h1 (), h2.mono fun ω h p => h () p⟩
  exact A5.hTestAt_local (restrictionSigma_le_ambient hg.1 _) (A7.ae_reg hD P _ hp) (A7.ae_reg hE P _ hp) one_pos M b (key hD) (key hE)

/-- the set of the fields for which the test fails is null-measurable for the law of every admissible field -/
theorem nullMeasurableSet_law (hD : IsMetricAssignment K t χ D) (hE : IsMetricAssignment K s χ' E) (P : Measure (Distr d)) [IsProbabilityMeasure P] (hP : IsAdmissible (fun k : Distr d => k) P) (M b : ℝ) :
    NullMeasurableSet {k : Distr d | ¬ HTest (D k).toExtMetric (E k).toExtMetric M b} P :=
  (A5.nullMeasurableSet_hTestAt (z := 0) (r := 1) hD.measurable.aemeasurable hE.measurable.aemeasurable (A7.ae_reg hD P _ hP) (A7.ae_reg hE P _ hP) one_pos M b).compl

/-- **(b)**, for every two whole-space fields and every two places -/
theorem prob_hTest (hD : IsMetricAssignment K t χ D) (hE : IsMetricAssignment K s χ' E) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    {g : Ω → Distr d} {g' : Ω' → Distr d} (hg : IsWholeSpaceField g P) (hg' : IsWholeSpaceField g' P') (z z' : Space d) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (M b : ℝ) :
    P {ω | ¬ HTest (D (pinF (pinA d) (g ω) z r)).toExtMetric (E (pinF (pinA d) (g ω) z r)).toExtMetric M b} =
      P' {ω | ¬ HTest (D (pinF (pinA d) (g' ω) z' r')).toExtMetric (E (pinF (pinA d) (g' ω) z' r')).toExtMetric M b} := by
  have h1 := isPinnedField_pinF (pinA d) hg z hr
  have h2 := isPinnedField_pinF (pinA d) hg' z' hr'
  have m1 := (Pin.field_iff.1 h1.field).measurable
  have m2 := (Pin.field_iff.1 h2.field).measurable
  have e := Pin.law_unique (pinA d) h1 h2
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) m1.aemeasurable).2 inferInstance
  have hB := nullMeasurableSet_law hD hE (P.map fun ω => pinF (pinA d) (g ω) z r) (ST.isAdmissible_of_field (Pin.field_iff.2 (Pin.field_iff.1 h1.field).map_id)) M b
  have a1 := Measure.map_apply₀ m1.aemeasurable hB
  have a2 := Measure.map_apply₀ m2.aemeasurable (e ▸ hB)
  rw [← e] at a2
  exact a1.symm.trans a2

omit [NeZero d] in
/-- the field in the coordinates of `(z,r)`, without a pin, is admissible -/
theorem isAdmissible_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsAdmissible g P) (z : Space d) {r : ℝ} (hr : 0 < r) : IsAdmissible (fun ω => affineComp r z (g ω)) P := by
  refine (AllChargeCovariance.ST.isAdmissible_iff_LGF _ P).2 ?_
  simpa only [HigherDimLQGMetric.addConst_zero] using ((AllChargeCovariance.ST.isAdmissible_iff_LGF _ P).1 hg).affine hr z 0

/-- **The metric of the field pinned at `(z,r)`** is the metric of `g` in the coordinates of `(z,r)`, divided by the local unit: a.s. `D(pinF g)(x,y) = s_t(z,r)⁻¹ D(g)(z+rx, z+ry)` for all `x`, `y`. -/
theorem ae_co {X : ℝ → ℝ} (hD : IsMetricAssignment K t (X t) D) (η : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, (D (pinF η (g ω) z r)).toExtMetric = co (D (g ω)).toExtMetric z hr (inv_pos.2 (unitS_pos η X t (g ω) z hr)) := by
  have ha := isAdmissible_affine hg z hr
  filter_upwards [hD.similarity P g hg z r hr (LinearIsometryEquiv.refl ℝ _), hD.weyl P _ ha, A7.ae_reg hD P _ ha] with ω h1 h2 h3
  refine ExtMetric.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  have hc : 0 < Real.exp (t * -pinM η (g ω) z r) := Real.exp_pos _
  have e1 := (h2 (ContinuousMap.const (Space d) (-pinM η (g ω) z r)) x y).trans (NonposCharge.weyl_const _ h3.isLength hc x y)
  have e2 := h1 x y
  rw [A2.similarO_refl, Can.similar_eq (NeZero.pos d)] at e2
  change D (addF (affineComp r z (g ω)) (ContinuousMap.const (Space d) (-pinM η (g ω) z r))) (x, y) = ENNReal.ofReal (unitS η X t (g ω) z r)⁻¹ * D (g ω) (z + r • x, z + r • y)
  have hrx : 0 < r ^ X t := Real.rpow_pos_of_pos hr _
  refine e1.trans ?_
  rw [show D (g ω) (z + r • x, z + r • y) = _ from e2, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (unitS_pos η X t (g ω) z hr)).le]
  congr 2
  rw [unitS, mul_neg, Real.exp_neg]
  field_simp

/-- **`StP3`.** -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) : StP3 K := by
  intro χ D hF s t hs ht Ω _ μ S g hg z r hr
  have := Lem.isProb S
  have hf := isField_of_work hd S hg
  have ha : IsAdmissible g μ := ST.isAdmissible_of_field hf
  refine ⟨fun M b => loc_hTest (hF t ht) (hF s hs) μ ha z hr M b, fun S' M b => ?_, ?_⟩
  · exact prob_hTest (hF t ht) (hF s hs) μ _ hf (A2.isSpherePinnedField_h hd S').field z 0 hr one_pos M b
  · filter_upwards [ae_co (hF t ht) (pinA d) μ ha z hr, ae_co (hF s hs) (pinA d) μ ha z hr] with ω h1 h2 M b κ h hκ
    rw [h1, h2] at h
    have u1 := unitS_pos (pinA d) χ t (g ω) z hr
    have u2 := unitS_pos (pinA d) χ s (g ω) z hr
    refine hTestAt_of_hTest hr (inv_pos.2 u1) (inv_pos.2 u2) (Real.exp_pos κ).le ?_ h (le_of_eq ?_)
    · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ u1 u2, one_mul]; exact hκ
    · rw [mul_comm M, inv_mul_cancel_left₀ u1.ne']

end ChargeContinuity.P3
