import PositiveQMetric.S18.O1MeasRoute

/-!
# O1-Meas, part 4: the upper event splits into the routes (null-measurable) and the rest

The upper event `o1measUpper` of a fixed template and certificate (`S18/O1MeasLower.lean`) is
"the upper half of validity holds for some contact set containing the eligible contacts, and the recentred `D` has
a continuous coordinate map". The route clauses do not involve the contact set, so (`o1meas_upper_eq`)

  `o1measUpper = o1measRoutesEv ∩ o1measRest`,

where `o1measRest` keeps the two gate charts, the insertion clause with its contact set, and the continuity. For a
`PreStrong` rule `E` with almost surely bounded balls, the route event is null-measurable
(`o1meas_routesEv_nullMeasurable`): T18-WL's conull set of good fields (`t18wl_rule_good`) makes every recentred
coordinate map continuous, the rule is modified off a measurable conull set (the pattern of
`t18d1r4_nullMeasurable_event`), and `o1meas_routes_umeas` applies.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- The upper half of validity without the routes: the two gate charts and the insertion clause. -/
def O1MeasRest {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X)
    (eligible : Set (X × X)) : Prop :=
  (∀ i, StrictGateAccess E.toExtMetric (cert.leafOuter i) (cert.leafHole i)
    (cert.leafΓ E.toExtMetric i) cert.T) ∧
  (∀ R s, GateAccessProperty E.toExtMetric (cert.cutOuter R s) (cert.cutHole R s)
    (cert.cutΓ E.toExtMetric R s) cert.T) ∧
  (∀ x y, (x, y) ∈ eligible → ∃ (p q : X)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) left ≤
        ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) right ≤
        ENNReal.ofReal cert.η₀ ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.upperTube) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ cert.Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ cert.Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui))

theorem o1meas_upperValid_iff {X : Type*} [MetricSpace X] (cert : WallCertificate X) (D E : LSCMetric X)
    (eligible : Set (X × X)) :
    O1MeasUpperValid cert D E eligible ↔ O1MeasRoutes cert E ∧ O1MeasRest cert E eligible := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h3, h4, h5⟩, ⟨h1, h2, h6⟩⟩
  · rintro ⟨⟨h3, h4, h5⟩, ⟨h1, h2, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The route event** of a fixed certificate at the placed label. -/
def o1measRoutesEv (p : Parameters) (E : Rule p) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | O1MeasRoutes cert (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))}

/-- **The rest event**: gate charts and insertion for some contact set containing the eligible contacts, and a
continuous coordinate map for the recentred `D`. -/
def o1measRest (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | (∃ eX : Set (Space p.d × Space p.d),
      O1MeasRest cert (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)) eX ∧
      ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
        (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) →
        (PQ.1.1 0, PQ.2.1 1) ∈ eX) ∧
    Continuous (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric.val}

/-- **The upper event is routes ∩ rest.** -/
theorem o1meas_upper_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) :
    o1measUpper p D E c c₁ v σ j z τ cert =
      o1measRoutesEv p E v σ j z cert ∩ o1measRest p D E c c₁ v σ j z τ cert := by
  ext h
  constructor
  · rintro ⟨⟨eX, hup, hel⟩, hd⟩
    obtain ⟨hr, hrest⟩ := (o1meas_upperValid_iff cert _ _ eX).1 hup
    exact ⟨hr, ⟨eX, hrest, hel⟩, hd⟩
  · rintro ⟨hr, ⟨eX, hrest, hel⟩, hd⟩
    exact ⟨⟨eX, (o1meas_upperValid_iff cert _ _ eX).2 ⟨hr, hrest⟩, hel⟩, hd⟩

/-- **The route event of a `PreStrong` rule with almost surely bounded balls is null-measurable** (regular
route data). -/
theorem o1meas_routesEv_nullMeasurable (p : Parameters) (E : Rule p) (hEpre : PreStrong p E)
    (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) (cert : S17.WallCertificate (Space p.d)) (hreg : O1MeasRouteReg cert) :
    NullMeasurableSet (o1measRoutesEv p E v σ j z cert) (i11Law p) := by
  obtain ⟨Good, hGood, hGv, -⟩ := t18wl_rule_good p E hEpre hEB
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hr
  set w : Space p.d := z + v (j + σ) with hw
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
    · have e : E' h = E (t18wlRec r w h) := if_pos hh
      rw [e]; exact hGv h (hG₀G h hh) r w
    · have e : E' h = E (t18wlRec r w h₀) := if_neg hh
      rw [e]; exact hGv h₀ (hG₀G h₀ hh₀) r w
  have hU := o1meas_routes_umeas cert hreg E' hE'm hvE'
  refine (hU.nullMeasurableSet (i11Law p)).congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  have e : E' h = E (t18wlRec r w h) := if_pos hh
  show O1MeasRoutes cert (E' h) ↔ O1MeasRoutes cert (E (t18wlRec r w h))
  rw [e]

end PositiveQMetric

#print axioms PositiveQMetric.o1meas_upperValid_iff
#print axioms PositiveQMetric.o1meas_upper_eq
#print axioms PositiveQMetric.o1meas_routesEv_nullMeasurable
