import PositiveQMetric.S11.Confinement
import PositiveQMetric.S11.RationalPairs
import PositiveQMetric.S11.LimitConnectors
import PositiveQMetric.S11.Components
import PositiveQMetric.S11.B_Assembly

/-!
# §§12.1–12.4 on one realization of the enhanced coupling: assembly of SV-11.5–SV-11.23

Assembly of Proposition 12.3 (SV-11.5–.10), Proposition 12.7 (SV-11.14–.16), Lemma 12.8
(SV-11.17–.19), Lemma 12.9 (SV-11.20–.22) and Lemma 12.10 (SV-11.23); paper §§12.1–12.4,
pp. 40–45, text lines 2154–2408.

`S11Realization d` records exactly the realization-level data retained by SV-11.2 and the
realization-level conclusions of SV-11.3, SV-11.4 and SV-11.9 together with the eventual prelimit
success events (SV-11.1, Proposition 11.2, through the retained bits of SV-11.2): it contains no
conclusion of §12 about the limiting metric. All the fields hold simultaneously on one
probability-one event of the coupling (the probabilistic statements are SV-11.2
`s11_enhanced_extraction*`, SV-11.3 `s11_annular_density_on_coupling` /
`s11_exact_center_disjoint_annuli_with_property`, SV-11.4 `s11_large_crossings_tendsto_top`,
SV-11.9 `s11_rational_menu_errors`, and the retained-bit stabilization `s11_bit_eventually_eq`).

The limiting metric is the literal boundary envelope (12.3). Every downstream hypothesis of the
SV-11.20–.23 providers (`B_GeodesicInput`, `B_BoundedBallsInput`, `B_FinitePathRecoveryInput`,
`B_ActualConnectorInput`, `B_EpigraphInput`, `B_AnnularDensityInput`) is discharged here by
the proved steps. The only remaining hypothesis of Lemma 12.9's common-mass clause is the
all-outcomes prelimit network estimate of Proposition 8.2 / Theorem 11.1(4).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

open HigherDimLQGMetric

/-- Realization-level data of §§12.1–12.4 (outputs of SV-11.1–SV-11.4 and SV-11.9 on the fixed
good event). Two cubical bands: the narrower `(inner0, outer0)` carries the prelimit success
events, the strictly wider `(inner1, outer1)` is tested by limiting arms. -/
structure S11Realization (d : ℕ) where
  /-- The rescaled smooth prelimit metrics `D_n = a_(ε_n)^(-1) D_(h^n)^(ε_n)`. -/
  Dn : ℕ → ContMetric d
  isLength : ∀ n, (Dn n).IsLength
  /-- SV-11.2: retained boundary limits `b(V,W) = lim D_n(∂V, ∂W)` for all rational cubes. -/
  b : RationalCube d → RationalCube d → ℝ≥0∞
  boundary : ∀ V W : RationalCube d,
    Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
      ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W))
  /-- SV-11.2: the retained A.4 epigraph coordinate of `D_n`. -/
  E : Appendix.EpigraphFun (Space d × Space d)
  epi : Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n)) E
  /-- SV-11.2: retained concentric rational annular crossings are positive. -/
  annPos : ∀ U : RationalCube d, 0 < b U (boundaryDoubleCube U)
  /-- SV-11.4: the retained crossings of `B_(2^(j+1)) \ B_(2^j)` tend to infinity. -/
  large : Tendsto (fun j : ℕ => b (bigCube d j) (bigCube d (j + 1))) atTop (𝓝 ∞)
  /-- SV-11.2: retained rational point limits, finite. -/
  R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞
  ratConv : ∀ p q : Fin d → ℚ, Tendsto
    (fun n => ENNReal.ofReal ((Dn n).1 (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))
    atTop (𝓝 (R p q))
  ratFin : ∀ p q, R p q < ∞
  /-- The retained annular templates (SV-11.1, SV-11.3). -/
  A : Type
  inner0 : A → RationalCube d
  outer0 : A → RationalCube d
  inner1 : A → RationalCube d
  outer1 : A → RationalCube d
  work : A → Set (Space d)
  success : A → Prop
  menu : A → Finset (Fin d → ℚ)
  C0 : ℝ≥0
  workCompact : ∀ ann, IsCompact (work ann)
  h10 : ∀ ann, closure (inner1 ann).openSet ⊆ (inner0 ann).openSet
  h00 : ∀ ann, closure (inner0 ann).openSet ⊆ (outer0 ann).openSet
  h01 : ∀ ann, closure (outer0 ann).openSet ⊆ (outer1 ann).openSet
  band : ∀ ann, B_band (inner1 ann) (outer1 ann) ⊆ work ann
  /-- SV-11.3: successful annuli around every point. -/
  density : B_AnnularDensityInput inner1 work success
  /-- SV-11.3 exact rational centres, with the SV-11.9 menu errors below any accuracy. -/
  exactCenter : ∀ (p : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ ann : Fin N → A, (∀ i, success (ann i)) ∧
      (∀ i, HigherDimLFPP.ratPt p ∈ (inner1 (ann i)).openSet) ∧
      (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
      Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
      (∀ i, ∀ v ∈ menu (ann i), R p v < δ)
  /-- SV-11.1/11.2: eventual prelimit all-arm menu attachments of successful annuli. -/
  attach : ∀ ann, success ann → ∀ᶠ n in atTop,
    S11PrelimitAttachmentEvent (contExtMetric (Dn n)) (inner0 ann) (outer0 ann) (work ann)
      (menu ann) C0
  /-- SV-11.1/11.2: eventual prelimit all-arm pair connectors of successful annuli. -/
  connect : ∀ ann, success ann → ∀ᶠ n in atTop,
    S11PrelimitConnectorEvent (contExtMetric (Dn n)) (inner0 ann) (outer0 ann) (work ann) C0

namespace S11Realization

variable {d : ℕ} (ρ : S11Realization d)

/-- The prelimit metrics in the shared `ExtMetric` vocabulary. -/
def Dext (n : ℕ) : ExtMetric (Space d) := contExtMetric (ρ.Dn n)

theorem continuous_pt (n : ℕ) : Continuous (ρ.Dext n).pt :=
  (isometry_spaceToCont (ρ.Dn n)).continuous.comp (ρ.Dn n).continuous_pt

theorem hIO1 (ann : ρ.A) : closure (ρ.inner1 ann).openSet ⊆ (ρ.outer1 ann).openSet :=
  (ρ.h10 ann).trans (subset_closure.trans ((ρ.h00 ann).trans (subset_closure.trans (ρ.h01 ann))))

theorem band0 (ann : ρ.A) : B_band (ρ.inner0 ann) (ρ.outer0 ann) ⊆ ρ.work ann := by
  intro x hx
  apply ρ.band ann
  refine ⟨?_, fun h => hx.2 ((ρ.h10 ann) (subset_closure h))⟩
  have h1 : x ∈ closure (ρ.outer0 ann).openSet := by
    rw [(ρ.outer0 ann).closure_openSet_eq_closedSet]; exact hx.1
  exact (ρ.outer1 ann).closure_subset_closedSet (subset_closure (ρ.h01 ann h1))

theorem density0 : B_AnnularDensityInput ρ.inner0 ρ.work ρ.success := by
  intro x N r hr
  obtain ⟨ann, h1, h2, h3, h4⟩ := ρ.density x N r hr
  exact ⟨ann, h1, fun i => ρ.h10 _ (subset_closure (h2 i)), h3, h4⟩

theorem exact0 : ∀ (q : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ ann : Fin N → ρ.A, (∀ i, ρ.success (ann i)) ∧
      (∀ i, HigherDimLFPP.ratPt q ∈ (ρ.inner0 (ann i)).openSet) ∧
      (∀ i, ρ.work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt q) r) ∧
      Pairwise (fun i j => Disjoint (ρ.work (ann i)) (ρ.work (ann j))) ∧
      (∀ i, ∀ v ∈ ρ.menu (ann i), ρ.R q v < δ) := by
  intro q N r hr δ hδ
  obtain ⟨ann, h1, h2, h3, h4, h5⟩ := ρ.exactCenter q N r hr δ hδ
  exact ⟨ann, h1, fun i => ρ.h10 _ (subset_closure (h2 i)), h3, h4, h5⟩

/-- Proposition 12.3, metric clauses. -/
theorem metric_spec (hd : 0 < d) :
    SupercriticalLQGUniqueness.IsExtMetric
        (fun p : Space d × Space d => boundaryEnvelope ρ.b p.1 p.2) ∧
      LowerSemicontinuous (fun p : Space d × Space d => boundaryEnvelope ρ.b p.1 p.2) ∧
      Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (ρ.Dn n))
        (boundaryEnvelopeEpigraph ρ.b) ∧
      boundaryEnvelopeEpigraph ρ.b = ρ.E :=
  boundaryEnvelope_metric hd ρ.Dn ρ.isLength ρ.b ρ.E ρ.epi ρ.boundary ρ.annPos ρ.inner0
    ρ.outer0 ρ.work ρ.success ρ.C0 ρ.h00 ρ.band0 ρ.density0 ρ.connect

/-- The limiting metric `D` of (12.3), with its proved metric axioms. -/
def metric (hd : 0 < d) : LSCMetric (Space d) :=
  ⟨fun p => boundaryEnvelope ρ.b p.1 p.2, (ρ.metric_spec hd).1, (ρ.metric_spec hd).2.1⟩

theorem metric_apply (hd : 0 < d) (p : Space d × Space d) :
    ρ.metric hd p = boundaryEnvelope ρ.b p.1 p.2 := rfl

/-- (1.1)–(1.2) for `D_n → D`. -/
theorem lscTendsto (hd : 0 < d) : SupercriticalLQGUniqueness.LSCTendsto
    (fun n p => (ρ.Dext n p : EReal)) (fun p => (ρ.metric hd p : EReal)) :=
  lscTendsto_of_epiConverges ρ.Dn (boundaryEnvelopeEpigraph ρ.b) (ρ.metric_spec hd).2.2.1

/-- Proposition 12.3 (SV-11.5–SV-11.10): `D` is a separating Euclidean-lsc extended metric, the
epigraph limit of `D_n`, equal to the retained epigraph coordinate, and (12.4) holds with finite
limits at all rational pairs simultaneously. -/
theorem prop_12_3 (hd : 0 < d) :
    SupercriticalLQGUniqueness.IsExtMetric (ρ.metric hd : Space d × Space d → ℝ≥0∞) ∧
    LowerSemicontinuous (ρ.metric hd : Space d × Space d → ℝ≥0∞) ∧
    SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (ρ.Dext n p : EReal)) (fun p => (ρ.metric hd p : EReal)) ∧
    (∀ p, ρ.metric hd p = ρ.E p) ∧
    ∀ p q : Fin d → ℚ,
      Tendsto (fun n => ρ.Dext n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (ρ.metric hd (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) ∧
      ρ.metric hd (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ := by
  refine ⟨(ρ.metric_spec hd).1, (ρ.metric_spec hd).2.1, ρ.lscTendsto hd,
    fun p => by rw [← (ρ.metric_spec hd).2.2.2]; rfl, fun p q => ?_⟩
  exact tendsto_rational_pair hd ρ.Dext (fun n => contExtMetric_isLength _ (ρ.isLength n))
    (fun n => contExtMetric_lt_top _) (fun n => continuous_contExtMetric_val _)
    (ρ.metric hd) (ρ.lscTendsto hd) ρ.R ρ.ratConv ρ.ratFin ρ.inner0 ρ.outer0 ρ.work ρ.success
    ρ.menu ρ.C0 ρ.h00 ρ.band0
    (fun p N r hr δ hδ => by
      obtain ⟨ann, h1, h2, h3, h4, h5⟩ := ρ.exactCenter p N r hr δ hδ
      exact ⟨ann, h1, fun i => ρ.h10 _ (subset_closure (h2 i)), h3, h4, h5⟩)
    ρ.attach p q

/-- SV-11.12 confinement for the realization. -/
theorem confine : ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
    ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
      ∀ (x y : Space d) (γ : Path ((ρ.Dext n).pt x) ((ρ.Dext n).pt y)),
        x ∈ K₀ → pathLength γ ≤ L → ∀ t, (ρ.Dext n).val (γ t) ∈ K :=
  confinement_of_large_barriers ρ.Dn ρ.b ρ.boundary ρ.large

/-- SV-11.15: Euclidean boundedness of metric balls. -/
theorem bounded_balls (hd : 0 < d) (x : Space d) (R : ℝ≥0∞) (hR : R < ∞) :
    Bornology.IsBounded {y : Space d | ρ.metric hd (x, y) ≤ R} :=
  bounded_balls_of_large_barriers (ρ.metric hd) ρ.Dn ρ.isLength (ρ.lscTendsto hd) ρ.b
    ρ.boundary ρ.large x R hR

theorem bounded_balls' (hd : 0 < d) (x : Space d) (R : ℝ) :
    Bornology.IsBounded {y : Space d | ρ.metric hd (y, x) ≤ ENNReal.ofReal R} := by
  have h := ρ.bounded_balls hd x (ENNReal.ofReal R) ENNReal.ofReal_lt_top
  have heq : {y : Space d | ρ.metric hd (y, x) ≤ ENNReal.ofReal R} =
      {y : Space d | ρ.metric hd (x, y) ≤ ENNReal.ofReal R} := by
    ext y
    exact iff_of_eq (congrArg (· ≤ ENNReal.ofReal R) ((ρ.metric hd).toExtMetric.comm y x))
  rw [heq]; exact h

theorem bounded_unit (hd : 0 < d) (x : Space d) :
    Bornology.IsBounded {y : Space d | ρ.metric hd (y, x) ≤ 1} := by
  simpa only [ENNReal.ofReal_one] using ρ.bounded_balls' hd x 1

/-- SV-11.15 in the interface form used by SV-11.23. -/
theorem boundedBallsInput (hd : 0 < d) : B_BoundedBallsInput (ρ.metric hd).toExtMetric :=
  fun x R _ => ρ.bounded_balls hd x _ ENNReal.ofReal_lt_top

/-- SV-11.15: every finite component is complete for its ordinary metric. -/
theorem finiteComponent_complete (hd : 0 < d) (x : Space d) :
    letI := (ρ.metric hd).toExtMetric.componentMetricSpace x
    CompleteSpace ((ρ.metric hd).toExtMetric.Component x) :=
  LSCMetric.finiteComponent_complete_of_bounded_balls (ρ.metric hd) (ρ.bounded_balls' hd) x

/-- SV-11.14: geodesics with their original prelimit realizations, for every finite pair. -/
theorem geodesic_with_prelimit (hd : 0 < d) (x y : Space d)
    (hxy : ρ.metric hd (x, y) < ∞) :
    ∃ (xn yn : ℕ → Space d)
      (γ : ∀ n, Path ((ρ.Dext n).pt (xn n)) ((ρ.Dext n).pt (yn n)))
      (φ : ℕ → ℕ) (δ : Path ((ρ.metric hd).toExtMetric.pt x) ((ρ.metric hd).toExtMetric.pt y)),
      StrictMono φ ∧ Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧
      Tendsto (fun n => pathLength (γ n)) atTop (𝓝 (ρ.metric hd (x, y))) ∧
      TendstoUniformly (fun n t => (ρ.Dext (φ n)).val (γ (φ n) t))
        (fun t => (ρ.metric hd).toExtMetric.val (δ t)) atTop ∧
      Continuous ((ρ.metric hd).toExtMetric.val ∘ δ) ∧
      (∀ s t, ρ.metric hd ((ρ.metric hd).toExtMetric.val (δ s),
        (ρ.metric hd).toExtMetric.val (δ t)) = ρ.metric hd (x, y) * edist s t) ∧
      pathLength δ = ρ.metric hd (x, y) ∧
      (∀ n, pathLength (γ n) < ρ.Dext n (xn n, yn n) + ENNReal.ofReal (1 / (n + 1 : ℝ))) ∧
      ∀ n, LipschitzWith (pathLength (γ n)).toNNReal (γ n) :=
  exists_geodesic_with_prelimit_of_confinement (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => contExtMetric_isLength _ (ρ.isLength n)) (fun n => contExtMetric_lt_top _)
    (fun n => continuous_contExtMetric_val _) ρ.confine x y hxy

/-- SV-11.14: `D` is a length metric, `Int D univ = D` for all pairs, including infinite ones. -/
theorem metric_isLength (hd : 0 < d) : (ρ.metric hd).toExtMetric.IsLength :=
  ExtMetric.isLength_of_finite_geodesics _ fun x y hxy => by
    obtain ⟨-, -, -, -, δ, -, -, -, -, -, -, -, hδ, -, -⟩ := ρ.geodesic_with_prelimit hd x y hxy
    exact ⟨δ, hδ⟩

/-- SV-11.14 in the interface form used by SV-11.23. -/
theorem geodesicInput (hd : 0 < d) : B_GeodesicInput (ρ.metric hd).toExtMetric := by
  intro x y hxy
  obtain ⟨-, -, -, -, δ, -, -, -, -, -, -, hspeed, hδ, -, -⟩ :=
    ρ.geodesic_with_prelimit hd x y hxy
  let E := (ρ.metric hd).toExtMetric
  refine ⟨pathCurve E δ, pathCurve_isCurve E δ, pathCurve_zero E δ, pathCurve_one E δ,
    (pathCurve_len E δ).trans hδ, fun s hs t ht => ?_⟩
  have h := hspeed ⟨s, hs⟩ ⟨t, ht⟩
  simp only [pathCurve, Path.extend_apply δ hs, Path.extend_apply δ ht]
  rw [show E (E.val (δ ⟨s, hs⟩), E.val (δ ⟨t, ht⟩)) =
    ρ.metric hd (E.val (δ ⟨s, hs⟩), E.val (δ ⟨t, ht⟩)) from rfl, h]
  congr 1
  rw [Subtype.edist_mk_mk, edist_dist, Real.dist_eq]

/-- SV-11.16 (Proposition 12.7): local intrinsic rational density. -/
theorem local_rational_density (hd : 0 < d) {x : Space d}
    (hx : (ρ.metric hd).toExtMetric.Nonsingular x) {U : Set (Space d)} (hU : IsOpen U)
    (hxU : x ∈ U) {η : ℝ} (hη : 0 < η) :
    ∃ q : Fin d → ℚ, ∃ hq : HigherDimLFPP.ratPt q ∈ U, ∃ K : Set (Space d),
      IsCompact K ∧ K ⊆ U ∧
      ∃ γ : Path ((ρ.metric hd).toExtMetric.pt x)
          ((ρ.metric hd).toExtMetric.pt (HigherDimLFPP.ratPt q)),
        (∀ t, (ρ.metric hd).toExtMetric.val (γ t) ∈ K) ∧ pathLength γ < ENNReal.ofReal η ∧
        (ρ.metric hd).toExtMetric.internal U (⟨x, hxU⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) <
          ENNReal.ofReal η :=
  local_intrinsic_rational_density hd (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => contExtMetric_isLength _ (ρ.isLength n)) (fun n => contExtMetric_lt_top _)
    (fun n => continuous_contExtMetric_val _) ρ.confine ρ.inner0 ρ.outer0 ρ.work ρ.success
    ρ.menu ρ.C0 ρ.h00 ρ.band0 ρ.density0 ρ.attach hx hU hxU hη

/-- SV-11.16: every nonsingular point is at finite distance from every rational point; all
rational points are nonsingular. -/
theorem one_component (hd : 0 < d) {x : Space d}
    (hx : (ρ.metric hd).toExtMetric.Nonsingular x) (p : Fin d → ℚ) :
    ρ.metric hd (x, HigherDimLFPP.ratPt p) < ∞ ∧
      (ρ.metric hd).toExtMetric.Nonsingular (HigherDimLFPP.ratPt p) :=
  ⟨nonsingular_finite_to_rational hd (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => contExtMetric_isLength _ (ρ.isLength n)) (fun n => contExtMetric_lt_top _)
    (fun n => continuous_contExtMetric_val _) ρ.confine ρ.inner0 ρ.outer0 ρ.work ρ.success
    ρ.menu ρ.C0 ρ.h00 ρ.band0 ρ.density0 ρ.attach (fun p q => ((ρ.prop_12_3 hd).2.2.2.2 p q).2)
    hx p, rational_nonsingular hd (ρ.metric hd) (fun p q => ((ρ.prop_12_3 hd).2.2.2.2 p q).2) p⟩

/-- The rational-density form consumed by SV-11.18. -/
theorem rational_near (hd : 0 < d) (x : Space d)
    (hx : (ρ.metric hd).toExtMetric.Nonsingular x) (r : ℝ) (hr : 0 < r) (θ : ℝ≥0∞)
    (hθ : 0 < θ) : ∃ q : Fin d → ℚ,
      dist (HigherDimLFPP.ratPt q) x < r ∧ ρ.metric hd (x, HigherDimLFPP.ratPt q) < θ := by
  set η : ℝ := (min θ 1).toReal with hη
  have hη0 : 0 < η := ENNReal.toReal_pos (lt_min hθ one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hηθ : ENNReal.ofReal η ≤ θ := by
    rw [hη, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨q, hqU, K, hKc, hKU, γ, hγK, hγ, hint⟩ :=
    ρ.local_rational_density hd hx isOpen_ball (mem_ball_self hr) hη0
  refine ⟨q, mem_ball.mp hqU, ?_⟩
  have hle := (ρ.metric hd).toExtMetric.le_internal (ball x r)
    (⟨x, mem_ball_self hr⟩, ⟨HigherDimLFPP.ratPt q, hqU⟩)
  exact hle.trans_lt (hint.trans_le hηθ)

/-- Lemma 12.8 (SV-11.17–SV-11.19): full path recovery. -/
theorem pathRecovery (hd : 0 < d) : B_FinitePathRecoveryInput (ρ.metric hd).toExtMetric ρ.Dext :=
  finite_path_recovery (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => contExtMetric_isLength _ (ρ.isLength n)) (fun n => contExtMetric_lt_top _)
    (fun n => continuous_contExtMetric_val _) ρ.continuous_pt (ρ.bounded_unit hd)
    (ρ.rational_near hd) (fun p q => ((ρ.prop_12_3 hd).2.2.2.2 p q).1)

/-- Lemma 12.9, connector clause (SV-11.20), for the wider band. -/
theorem actualConnector (hd : 0 < d) :
    B_ActualConnectorInput (ρ.metric hd).toExtMetric ρ.inner1 ρ.outer1 ρ.work ρ.success ρ.C0 :=
  retained_success_actual_connector (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => continuous_contExtMetric_val _) (ρ.bounded_unit hd) (ρ.pathRecovery hd)
    ρ.inner0 ρ.outer0 ρ.inner1 ρ.outer1 ρ.work ρ.success ρ.C0 ρ.workCompact ρ.h10 ρ.h00 ρ.h01
    ρ.connect

/-- Lemma 12.10 (SV-11.23): bounded-path germ access on the realization. This instantiates the
single assembled form `bounded_path_germ_access_assembled` (B_Assembly.lean), with the retained
large barriers of the dyadic cubes. -/
theorem germAccess (hd : 3 ≤ d) {x : Space d}
    (hx : (ρ.metric (by omega)).toExtMetric.Nonsingular x)
    {U W : Set (Space d)} (hU : IsOpen U) (hxU : x ∈ U) (hW : IsOpen W) (hxW : x ∈ W)
    (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ' r : ℝ, 0 < ρ' ∧ ρ' < r ∧
      closure (HigherDimLFPP.DGZ.obox x r) ⊆ U ∩ W ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), (ρ.metric (by omega)).toExtMetric.IsCurve P a b →
        (ρ.metric (by omega)).toExtMetric.len P a b < ∞ →
        ((ρ.metric (by omega)).toExtMetric.len P a b).toReal ≤ T →
        ((P '' Icc a b) ∩ HigherDimLFPP.DGZ.obox x ρ').Nonempty →
        ((P '' Icc a b) \ HigherDimLFPP.DGZ.obox x r).Nonempty →
        ∃ (y : Space d), y ∈ P '' Icc a b ∧ ∃ hy : y ∈ U ∩ W,
          ∃ γ : Path ((ρ.metric (by omega)).toExtMetric.pt x)
              ((ρ.metric (by omega)).toExtMetric.pt y),
            (∀ u, (ρ.metric (by omega)).toExtMetric.val (γ u) ∈ U ∩ W) ∧
            pathLength γ < ENNReal.ofReal η ∧
            (ρ.metric (by omega)).toExtMetric.internal (U ∩ W) (⟨x, hxU, hxW⟩, ⟨y, hy⟩) <
              ENNReal.ofReal η :=
  bounded_path_germ_access_assembled hd (ρ.metric (by omega)) ρ.Dext (ρ.lscTendsto (by omega))
    (fun n => contExtMetric_isLength _ (ρ.isLength n)) (fun n => contExtMetric_lt_top _)
    (fun n => continuous_contExtMetric_val _) ρ.continuous_pt
    (fun j => (bigCube d j).openSet) (fun j => (bigCube d (j + 1)).openSet)
    (fun j => (bigCube d j).isOpen) (fun j => (bigCube d (j + 1)).isCompact_closure)
    (fun K hK => eventually_subset_bigCube hK.isBounded)
    (fun n j => ⨅ u ∈ frontier (bigCube d j).openSet, ⨅ v ∈ frontier (bigCube d (j + 1)).openSet,
      ENNReal.ofReal ((ρ.Dn n).1 (u, v)))
    (fun j => ρ.b (bigCube d j) (bigCube d (j + 1))) (fun j => ρ.boundary _ _) ρ.large
    (fun n j x y γ hx hout => crossing_le_pathLength (ρ.Dn n) (closure_bigCube_subset j) γ hx hout)
    ρ.R ρ.ratConv ρ.ratFin ρ.inner0 ρ.outer0 ρ.inner1 ρ.outer1 ρ.work ρ.success ρ.menu ρ.C0
    ρ.workCompact ρ.h10 ρ.h00 ρ.h01 ρ.band ρ.density ρ.exact0 ρ.attach ρ.connect hx hU hxU hW
    hxW T hη

/-- Lemma 12.9, common-mass clause (SV-11.21–SV-11.22), on the realization, for an arbitrary
core annulus `(I, O)` with prelimit band `(Ipre, Opre)`. This instantiates the single assembled
form `finite_arm_common_mass_limit_assembled` (B_Assembly.lean); the remaining premise `hPre` is
the all-outcomes prelimit network estimate of Proposition 8.2 / Theorem 11.1(4), with retained
scalar factors `αn → α`, `Mn → M`. -/
theorem commonMass (hd : 0 < d) (I O Ipre Opre : RationalCube d)
    (hIbuffer : closure I.openSet ⊆ Ipre.openSet)
    (hObuffer : closure Opre.openSet ⊆ O.openSet)
    (hIOpre : closure Ipre.openSet ⊆ Opre.openSet)
    {K : Set (Space d)} (hK : IsCompact K)
    (αn Mn : ℕ → ℝ≥0∞) {α M : ℝ≥0∞}
    (hα : Tendsto αn atTop (𝓝 α)) (hM : Tendsto Mn atTop (𝓝 M))
    (hαfin : α < ∞) (hMfin : M < ∞)
    (hPre : B_PrelimitCoreNetworkInput ρ.Dext Ipre Opre K αn Mn)
    (k : ℕ) (P : Fin k → ℝ → Space d) (a b : Fin k → ℝ)
    (hArm : ∀ i, B_IsArm (ρ.metric hd).toExtMetric I O (P i) (a i) (b i)) :
    ∃ (v : ℕ) (loc : Fin v → Space d)
      (net : FinitePathNetwork (ρ.metric hd).toExtMetric K loc) (contact : Fin k → Fin v),
      (∀ i, contact i ∈ net.vertices ∧ ∃ t ∈ Icc (a i) (b i), loc (contact i) = P i t) ∧
      net.total ≤ α * ∑ i, (ρ.metric hd).toExtMetric.len (P i) (a i) (b i) + M :=
  finite_arm_common_mass_limit_assembled hd (ρ.metric hd) ρ.Dext (ρ.lscTendsto hd)
    (fun n => contExtMetric_isLength _ (ρ.isLength n)) (fun n => contExtMetric_lt_top _)
    (fun n => continuous_contExtMetric_val _) ρ.continuous_pt
    (fun j => (bigCube d j).openSet) (fun j => (bigCube d (j + 1)).openSet)
    (fun j => (bigCube d j).isOpen) (fun j => (bigCube d (j + 1)).isCompact_closure)
    (fun K hK => eventually_subset_bigCube hK.isBounded)
    (fun n j => ⨅ u ∈ frontier (bigCube d j).openSet, ⨅ v ∈ frontier (bigCube d (j + 1)).openSet,
      ENNReal.ofReal ((ρ.Dn n).1 (u, v)))
    (fun j => ρ.b (bigCube d j) (bigCube d (j + 1))) (fun j => ρ.boundary _ _) ρ.large
    (fun n j x y γ hx hout => crossing_le_pathLength (ρ.Dn n) (closure_bigCube_subset j) γ hx hout)
    ρ.R ρ.ratConv ρ.ratFin ρ.inner0 ρ.outer0 ρ.work ρ.success ρ.menu ρ.C0 ρ.h00 ρ.band0
    ρ.density0 ρ.exact0 ρ.attach I O Ipre Opre hIbuffer hObuffer hIOpre hK αn Mn hα hM hαfin hMfin
    hPre k P a b hArm

end S11Realization

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.S11Realization.prop_12_3
#print axioms PositiveQMetric.S11.S11Realization.metric_isLength
#print axioms PositiveQMetric.S11.S11Realization.geodesicInput
#print axioms PositiveQMetric.S11.S11Realization.finiteComponent_complete
#print axioms PositiveQMetric.S11.S11Realization.local_rational_density
#print axioms PositiveQMetric.S11.S11Realization.one_component
#print axioms PositiveQMetric.S11.S11Realization.pathRecovery
#print axioms PositiveQMetric.S11.S11Realization.actualConnector
#print axioms PositiveQMetric.S11.S11Realization.germAccess
#print axioms PositiveQMetric.S11.S11Realization.commonMass
