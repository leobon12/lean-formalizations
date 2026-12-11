import PositiveQMetric.S19.RadiusLaw
import PositiveQMetric.S19.Endpoints
import PositiveQMetric.S19.Inputs
import PositiveQMetric.S13.Cubical

/-!
# SV-19.2–SV-19.3: the actual cubical equality event

Lemma 13.32 and display (13.32), paper p. 85, text lines 4514–4530.
The source cubes are the existing coordinate cubes on the Euclidean carrier.
Intrinsic rational access is the named Proposition 12.7 input; it is not
replaced by ambient rational density. The fixed-radius shape-law upgrade is
separate from the almost-every-radius assertion proved here.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox cbox obox_subset_cbox)
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

/-- The literal all-endpoint event (13.32), with the existing actual
open-internal and closed-constrained length metrics. -/
def s19_cubeEqualityEvent {d : ℕ} (D : ExtMetric (Space d)) (R : ℝ) : Prop :=
  ∀ x y : obox (0 : Space d) R,
    D.internal (obox 0 R) (x, y) = D.internal (cbox 0 R)
      (⟨x, obox_subset_cbox 0 R x.2⟩, ⟨y, obox_subset_cbox 0 R y.2⟩)

/-- The countable rational-pair version of exactly the same event. -/
def s19_rationalCubeEqualityEvent {d : ℕ} (D : ExtMetric (Space d)) (R : ℝ) : Prop :=
  ∀ p q : Fin d → ℚ,
    ∀ (hp : HigherDimLFPP.ratPt p ∈ obox 0 R) (hq : HigherDimLFPP.ratPt q ∈ obox 0 R),
      D.internal (obox 0 R) (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
        D.internal (cbox 0 R)
          (⟨HigherDimLFPP.ratPt p, obox_subset_cbox 0 R hp⟩,
            ⟨HigherDimLFPP.ratPt q, obox_subset_cbox 0 R hq⟩)

/-- SV-19.3: on the enhanced geometry event the all-endpoint event is
equivalent to its countable rational version. -/
theorem s19_cubeEqualityEvent_iff_rational {d : ℕ} (D : ExtMetric (Space d))
    (haccess : S19IntrinsicRationalAccessInput D) (R : ℝ) :
    s19_cubeEqualityEvent D R ↔ s19_rationalCubeEqualityEvent D R := by
  constructor
  · intro h p q hp hq
    exact h ⟨HigherDimLFPP.ratPt p, hp⟩ ⟨HigherDimLFPP.ratPt q, hq⟩
  · intro h x y
    apply s19_internal_eq_of_menu_access D (obox_subset_cbox 0 R) HigherDimLFPP.ratPt
      ?_ h x y
    intro z hz η hη
    obtain ⟨p, hp, hzp⟩ := haccess (obox 0 R) (HigherDimLFPP.DGZ.isOpen_obox 0 R)
      z z.2 hz (η : ℝ) (by exact_mod_cast hη)
    refine ⟨p, hp, ?_⟩
    simpa only [ENNReal.ofReal_coe_nnreal] using hzp

section Probability
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local instance : TopologicalSpace (LSCMetric (Space d)) := s19_metricTopology (Space d)
local instance : MeasurableSpace (LSCMetric (Space d)) := s19_metricMeasurableSpace (Space d)

/-- SV-19.1: rational-radius deterministic-point events give finiteness
at every admissible real radius on one event for all rational endpoint pairs. -/
theorem s19_ae_rational_cube_finite
    (P : Measure Ω) (E : Ω → LSCMetric (Space d))
    (hfinite : S19DeterministicPointFinitenessInput P (fun ω => (E ω).toExtMetric)) :
    ∀ᵐ ω ∂P, ∀ p q : Fin d → ℚ, ∀ R : ℝ,
      max (linfDist 0 (HigherDimLFPP.ratPt p)) (linfDist 0 (HigherDimLFPP.ratPt q)) < R →
      s19_openRadiusDistance (E ω).toExtMetric (linfDist 0)
        (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) R < ∞ := by
  have hcount : ∀ᵐ ω ∂P, ∀ p q : Fin d → ℚ, ∀ t : ℚ,
      max (linfDist 0 (HigherDimLFPP.ratPt p)) (linfDist 0 (HigherDimLFPP.ratPt q)) < (t : ℝ) →
      s19_openRadiusDistance (E ω).toExtMetric (linfDist 0)
        (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) t < ∞ := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro t
    by_cases ht : max (linfDist 0 (HigherDimLFPP.ratPt p))
        (linfDist 0 (HigherDimLFPP.ratPt q)) < (t : ℝ)
    · have hp' := lt_of_le_of_lt (le_max_left _ _) ht
      have hq' := lt_of_le_of_lt (le_max_right _ _) ht
      have hpos : 0 < (t : ℝ) :=
        (HigherDimLQGMetric.DGZ.linfDist_nonneg 0 (HigherDimLFPP.ratPt p)).trans_lt hp'
      have hp := HigherDimLQGMetric.DGZ.linfDist_lt_iff hpos |>.mp hp'
      have hq := HigherDimLQGMetric.DGZ.linfDist_lt_iff hpos |>.mp hq'
      have hconn : IsConnected (obox (0 : Space d) (t : ℝ)) :=
        ⟨⟨0, HigherDimLFPP.DGZ.mem_obox_self 0 hpos⟩,
          (HigherDimLFPP.DGZ.convex_obox 0 (t : ℝ)).isPreconnected⟩
      have hU : {x : Space d | linfDist 0 x < (t : ℝ)} = obox 0 t :=
        Set.ext fun _ => HigherDimLQGMetric.DGZ.linfDist_lt_iff hpos
      filter_upwards [hfinite (obox 0 t) (HigherDimLFPP.DGZ.isOpen_obox 0 t)
        hconn (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) hp hq] with ω hω
      intro _
      simpa only [s19_openRadiusDistance, hU, ExtMetric.internal] using hω
    · exact Filter.Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hcount] with ω hω
  intro p q R hR
  exact s19_radius_finite_of_rational (E ω).toExtMetric (linfDist 0)
    (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) (hω p q) hR

/-- SV-19.2, specialized faithfully to rational points and the paper's open
and closed cubes. No dilation covariance is used. -/
theorem s19_ae_radius_rational_open_eq_closed
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → LSCMetric (Space d)) (hE : Measurable E) :
    ∀ᵐ R ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P,
      s19_rationalCubeEqualityEvent (E ω).toExtMetric R := by
  have hraw := s19_ae_radius_countable_open_eq_closed P E hE (linfDist 0)
    (HigherDimLQGMetric.DGZ.continuous_linfDist 0)
    (S13.isCompact_linfDist_sublevel 0) (HigherDimLFPP.ratPt (d := d))
  filter_upwards [hraw, ae_restrict_mem measurableSet_Ioi] with R hR hpos
  have hopen : {x : Space d | linfDist 0 x < R} = obox 0 R :=
    Set.ext fun _ => HigherDimLQGMetric.DGZ.linfDist_lt_iff hpos
  have hclosed : {x : Space d | linfDist 0 x ≤ R} = cbox 0 R :=
    Set.ext fun _ => HigherDimLQGMetric.DGZ.linfDist_le_iff hpos.le
  filter_upwards [hR] with ω hω
  intro p q hp hq
  simpa only [s19_openRadiusDistance, s19_closedRadiusDistance, hopen, hclosed,
    ExtMetric.internal] using hω p q

/-- SV-19.3, the a.e.-radius all-endpoint assertion in (13.32). Its sole
geometric input is the exact rational access theorem from Proposition 12.7. -/
theorem s19_ae_radius_all_endpoints_open_eq_closed
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → LSCMetric (Space d)) (hE : Measurable E)
    (haccess : ∀ᵐ ω ∂P, S19IntrinsicRationalAccessInput (E ω).toExtMetric) :
    ∀ᵐ R ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P,
      s19_cubeEqualityEvent (E ω).toExtMetric R := by
  filter_upwards [s19_ae_radius_rational_open_eq_closed P E hE] with R hR
  filter_upwards [hR, haccess] with ω hω hacc
  exact (s19_cubeEqualityEvent_iff_rational _ hacc R).mpr hω

end Probability

#print axioms s19_cubeEqualityEvent_iff_rational
#print axioms s19_ae_rational_cube_finite
#print axioms s19_ae_radius_rational_open_eq_closed
#print axioms s19_ae_radius_all_endpoints_open_eq_closed

end PositiveQMetric
