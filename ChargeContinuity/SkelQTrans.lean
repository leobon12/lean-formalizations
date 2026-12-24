import ChargeContinuity.SkelQ
import ChargeContinuity.SkelQSim
import ChargeContinuity.P3

/-!
# From the unit scale to every `(z,r)`, every whole-space field

`q10_of : StQ10u K → StQ10a K → StQ10 K`. The event is `TwoEnt` for the field pinned at `(z,r)`. Its probability is the one on the unit scale, because all pinned fields have the same law (`Pin.law_unique`) and the event is null-measurable (`StQ10a`).
`P3.ae_co` (scaling and Weyl) and `twoEnt_transfer` bring it back to the metrics of `g` itself.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open NonposCharge (Setup)
open scoped Distributions ENNReal

namespace ChargeContinuity.Skel

open P3 (co)
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
/-- the probability of the event is the same for all whole-space fields and places -/
theorem prob_twoEnt {t s : ℝ} {D E : Distr d → LSCMetric (Space d)} {𝓛 : Finset (Space d → ℝ)} {A₀ g₀ b v : ℝ}
    (hm : ∀ (P : Measure (Distr d)) [IsProbabilityMeasure P], IsAdmissible (fun k : Distr d => k) P → NullMeasurableSet {k : Distr d | TwoEnt (D k).toExtMetric (E k).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ b v} P)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] {g : Ω → Distr d} {g' : Ω' → Distr d} (hg : IsWholeSpaceField g P) (hg' : IsWholeSpaceField g' P') (z z' : Space d) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    P {ω | ¬ TwoEnt (D (pinF (pinA d) (g ω) z r)).toExtMetric (E (pinF (pinA d) (g ω) z r)).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ b v} =
      P' {ω | ¬ TwoEnt (D (pinF (pinA d) (g' ω) z' r')).toExtMetric (E (pinF (pinA d) (g' ω) z' r')).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ b v} := by
  have h1 := P3.isPinnedField_pinF (pinA d) hg z hr
  have h2 := P3.isPinnedField_pinF (pinA d) hg' z' hr'
  have m1 := (Pin.field_iff.1 h1.field).measurable
  have m2 := (Pin.field_iff.1 h2.field).measurable
  have e := Pin.law_unique (pinA d) h1 h2
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) m1.aemeasurable).2 inferInstance
  have hB := (hm (P.map fun ω => pinF (pinA d) (g ω) z r) (ST.isAdmissible_of_field (Pin.field_iff.2 (Pin.field_iff.1 h1.field).map_id))).compl
  have a1 := Measure.map_apply₀ m1.aemeasurable hB
  have a2 := Measure.map_apply₀ m2.aemeasurable (e ▸ hB)
  rw [← e] at a2
  exact a1.symm.trans a2

theorem q10_of (hd : 2 ≤ d) (hu : StQ10u K) (hm : StQ10a K) : StQ10 K := by
  obtain ⟨p₀, p₁, h0, h1, hu⟩ := hu
  refine ⟨p₀, p₁, h0, h1, fun χ a b => ?_⟩
  obtain ⟨b₀, hu⟩ := hu χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hC hC' p' hp' => ?_⟩
  obtain ⟨g₀, hg₀, hu⟩ := hu D β θ R hW wB Pw pw η hC hC' p' hp'
  refine ⟨g₀, hg₀, fun A₀ hA₀ => ?_⟩
  obtain ⟨Φ, iΦ, hu⟩ := hu A₀ hA₀
  refine ⟨Φ, iΦ, fun v hv hv1 => ?_⟩
  obtain ⟨𝓛, hL, hu⟩ := hu v hv hv1
  refine ⟨𝓛, hL, fun t ht s hs hts Ω _ P _ g hg z r hr => ?_⟩
  have ht0 := hW.pos_of_mem ht
  have hs0 := hW.pos_of_mem hs
  obtain ⟨m1, m2⟩ := hm t s (χ t) (χ s) (D t) (D s) ht0 hs0 (hW.fam t ht0) (hW.fam s hs0) 𝓛 _ A₀ g₀ (Φ v⁻¹)⁻¹ v hL.shift
  have ha : IsAdmissible g P := ST.isAdmissible_of_field hg
  obtain ⟨F, hF, hEF⟩ := m1 P g ha z r hr
  have hco := (P3.ae_co (hW.fam t ht0) (pinA d) P ha z hr).and (P3.ae_co (hW.fam s hs0) (pinA d) P ha z hr)
  refine ⟨{ω | TwoEnt (D t (pinF (pinA d) (g ω) z r)).toExtMetric (D s (pinF (pinA d) (g ω) z r)).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ (Φ v⁻¹)⁻¹ v} ∩
    {ω | (D t (pinF (pinA d) (g ω) z r)).toExtMetric = co (D t (g ω)).toExtMetric z hr (inv_pos.2 (unitS_pos (pinA d) χ t (g ω) z hr)) ∧
      (D s (pinF (pinA d) (g ω) z r)).toExtMetric = co (D s (g ω)).toExtMetric z hr (inv_pos.2 (unitS_pos (pinA d) χ s (g ω) z hr))}, ⟨F, hF, ?_⟩, ?_, ?_⟩
  · filter_upwards [hEF, hco] with ω h1 h2
    exact propext ⟨fun h => h1.mp h.1, fun h => ⟨h1.mpr h, h2⟩⟩
  · obtain ⟨Ω₀, _, _, P₀, _, S, hS, -⟩ := A2.exists_noise hd K
    rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [show P {ω | (D t (pinF (pinA d) (g ω) z r)).toExtMetric = co (D t (g ω)).toExtMetric z hr (inv_pos.2 (unitS_pos (pinA d) χ t (g ω) z hr)) ∧
      (D s (pinF (pinA d) (g ω) z r)).toExtMetric = co (D s (g ω)).toExtMetric z hr (inv_pos.2 (unitS_pos (pinA d) χ s (g ω) z hr))}ᶜ = 0 from hco, add_zero]
    exact (prob_twoEnt m2 P P₀ hg hS.field z 0 hr one_pos).le.trans (hu t ht s hs hts S)
  · rintro ω ⟨h1, h2, h3⟩
    have u1 := unitS_pos (pinA d) χ t (g ω) z hr
    have u2 := unitS_pos (pinA d) χ s (g ω) z hr
    have sc : ∀ {M M' : ExtMetric (Space d)} {u : ℝ} (hu : 0 < u), M' = co M z hr (inv_pos.2 hu) → ∀ x y, M (z + r • x, z + r • y) = ENNReal.ofReal u * M' (x, y) := fun hu h x y => by
      rw [h]
      exact (ofReal_inv_mul hu _).symm
    exact twoEnt_transfer hr u1 u2 (sc u1 h2) (sc u2 h3) h1

end ChargeContinuity.Skel
