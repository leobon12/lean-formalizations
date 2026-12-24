import ChargeContinuity.SkelB2
import ChargeContinuity.A2Field
import StrongConfluence.LfpMeas
import StrongConfluence.LfpClauses

/-!
# `StB11`, part 2: the clauses of `IsExponentialMetric` which follow at once from Definition 1.1

* `ae_nonempty`: the finite component is not empty (`ball_finite`). `ae_component_add`: "one finite component" does not change if a random continuous function is added to the field.
* `ae_add_const`: constants, also random ones. `ae_scaling`: the scale rule with the pin.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B11

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- `𝒞` is not empty: two disjoint balls have a finite distance -/
theorem ae_nonempty {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, (finitePoints (D (g ω)).toExtMetric).Nonempty := by
  let e : Space d := EuclideanSpace.single 0 1
  have he : dist (0 : Space d) e = 1 := by simp [e]
  have hdis : Disjoint (Metric.closedBall (0 : Space d) (1 / 4)) (Metric.closedBall e (1 / 4)) := Metric.closedBall_disjoint_closedBall (by rw [he]; norm_num)
  have hb : BallPair (⊤ : Opens (Space d)) 0 e (1 / 4) (1 / 4) := ⟨by simpa using isConnected_univ, by norm_num, by norm_num, by simp, by simp, hdis⟩
  filter_upwards [hD.ball_finite P g hg ⊤ 0 e (1 / 4) (1 / 4) hb, hD.length P g hg] with ω h hl
  simp only [iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨x, y, fun hxy => disjoint_left.1 hdis hx (hxy ▸ hy), ?_⟩
  have h1 : intDist (D (g ω)).toExtMetric univ x y < ∞ := h
  rwa [Tkt.intDist_univ hl] at h1

/-- a random continuous function added to the field does not change the finite distances -/
theorem ae_component_add {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distr d) (hg : IsAdmissible g P) (f : Ω → C(Space d, ℝ)) (h : ∀ᵐ ω ∂P, OneFiniteComponent (D (g ω)).toExtMetric) : ∀ᵐ ω ∂P, OneFiniteComponent (D (addF (g ω) (f ω))).toExtMetric := by
  filter_upwards [h, A7.ae_reg hD P g hg, hD.weyl P g hg] with ω h hR hw
  have hc : Continuous fun z => Real.exp (t * f ω z) := Real.continuous_exp.comp ((f ω).continuous.const_mul t)
  have e : ∀ x y, (D (addF (g ω) (f ω))).toExtMetric (x, y) < ∞ ↔ (D (g ω)).toExtMetric (x, y) < ∞ := fun x y => by
    rw [← Tkt.weylMet_lt_top_iff hR hc (fun _ => Real.exp_pos _), Tkt.weylMet_val hR hc fun _ => Real.exp_pos _]
    exact iff_of_eq (congrArg (· < ∞) (hw (f ω) x y))
  have e2 : finitePoints (D (addF (g ω) (f ω))).toExtMetric = finitePoints (D (g ω)).toExtMetric := by ext x; simp only [finitePoints, mem_ofPred_eq, e]
  exact ⟨e2 ▸ h.nonempty, fun x hx y hy => (e x y).2 (h.finite x (e2 ▸ hx) y (e2 ▸ hy))⟩

omit [NeZero d] in
/-- the weight `1` does not change a length metric -/
theorem weyl_one {D : ExtMetric (Space d)} (hD : D.IsLength) (x y : Space d) : NonposCharge.weyl D (fun _ => 1) (x, y) = D (x, y) := by
  rw [← wdist_univ, wdist_one, Tkt.intDist_univ hD]

/-- adding a constant, also a random one: one event for all constants -/
theorem ae_add_const {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addF (g ω) fun _ => c) (x, y) = ENNReal.ofReal (Real.exp (t * c)) * D (g ω) (x, y) := by
  filter_upwards [hD.weyl P g hg, hD.length P g hg] with ω hw hl c x y
  have h1 := Lfp.weyl_const_mul (D (g ω)).toExtMetric (fun _ => 1) (Real.exp_pos (t * c)) (x, y)
  simp only [mul_one] at h1
  exact (hw (ContinuousMap.const _ c) x y).trans (h1.trans (by rw [weyl_one hl]; rfl))

/-- (1.1) without rotation, in the normalization of `IsExponentialMetric` -/
theorem ae_scaling {t χ : ℝ} (ht : 0 < t) {D : Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ D) (ρ : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d)
    (hh : IsWholeSpaceField h P) (z : Space d) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ∀ u v : Space d,
      D (h ω) (z + r • u, z + r • v) = ENNReal.ofReal (r ^ (t * (χ / t)) * Real.exp (t * similar hr z (h ω) ρ.toFun)) * D (addF (similar hr z (h ω)) fun _ => -(similar hr z (h ω) ρ.toFun)) (u, v) := by
  have hs : IsWholeSpaceField (fun ω => similar hr z (h ω)) P := Pin.field_iff.2 (by simpa only [Can.similar_eq (NeZero.pos d) hr z] using (Pin.field_iff.1 hh).affineComp hr z)
  filter_upwards [hD.similarity P h (ST.isAdmissible_of_field hh) z r hr (LinearIsometryEquiv.refl ℝ _), ae_add_const hD P _ (ST.isAdmissible_of_field hs)] with ω h1 h2 u v
  have h3 := h1 u v
  rw [A2.similarO_refl] at h3
  simp only [LinearIsometryEquiv.coe_refl, id] at h3
  rw [h3, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, mul_div_cancel₀ _ ht.ne']
  simp

end ChargeContinuity.B11
