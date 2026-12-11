import PositiveQMetric.S11.BoundaryLimit
import PositiveQMetric.S11.RetainedBoundary
import PositiveQMetric.S11.TriangleLimit
import LQGMetric.Metric.InternalOps

/-!
# The smooth prelimit metrics as extended metrics; Proposition 12.3 (metric clauses)

SV-11.5–SV-11.8, Proposition 12.3, paper §12.2, text lines 2224–2285.

The rescaled LFPP metrics `D_n = a_(ε_n)^(-1) D_(h^n)^(ε_n)` are the existing continuous
length metrics `HigherDimLQGMetric.ContMetric d` (see `PositiveQMetric.lfppMetric`). The
boundary-envelope files use that carrier; the gluing files use the shared `ExtMetric`
vocabulary of V-0. `contExtMetric` is the identity bridge between them: same values, and the
identity of carriers is an isometry, so lengths, length-space property and continuity of the
Euclidean value map all transfer.

`boundaryEnvelope_metric` assembles the metric clauses of Proposition 12.3: the literal
supremum (12.3) is a separating, symmetric, Euclidean-lsc extended metric satisfying (12.5)
and the recovery clause, and equals the retained A.4 epigraph coordinate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

open HigherDimLQGMetric

/-- The smooth prelimit metric as a separating extended metric on the Euclidean carrier. -/
def contExtMetric {d : ℕ} (D : ContMetric d) : ExtMetric (Space d) where
  dist p := ENNReal.ofReal (D.1 p)
  isExtMetric := by
    refine ⟨fun x => by simp only [D.apply_self, ENNReal.ofReal_zero], fun x y h => ?_,
      fun x y => by simp only [D.apply_comm], fun x y z => ?_⟩
    · exact D.eq_of_apply_eq_zero (le_antisymm (ENNReal.ofReal_eq_zero.mp h) (D.nonneg x y))
    · exact (ENNReal.ofReal_le_ofReal (D.apply_triangle x y z)).trans ENNReal.ofReal_add_le

@[simp] theorem contExtMetric_apply {d : ℕ} (D : ContMetric d) (p : Space d × Space d) :
    contExtMetric D p = ENNReal.ofReal (D.1 p) := rfl

theorem contExtMetric_lt_top {d : ℕ} (D : ContMetric d) (x y : Space d) :
    contExtMetric D (x, y) < ∞ := ENNReal.ofReal_lt_top

/-- Identity from the extended-metric carrier to the smooth-metric carrier. -/
def contToSpace {d : ℕ} (D : ContMetric d) : (contExtMetric D).Space → D.Space :=
  fun x => D.pt ((contExtMetric D).val x)

/-- Identity from the smooth-metric carrier to the extended-metric carrier. -/
def spaceToCont {d : ℕ} (D : ContMetric d) : D.Space → (contExtMetric D).Space :=
  fun x => (contExtMetric D).pt (D.unpt x)

theorem isometry_contToSpace {d : ℕ} (D : ContMetric d) : Isometry (contToSpace D) :=
  fun x y => D.edist_pt _ _

theorem isometry_spaceToCont {d : ℕ} (D : ContMetric d) : Isometry (spaceToCont D) :=
  fun x y => (D.edist_pt (D.unpt x) (D.unpt y)).symm

/-- The Euclidean value map of the bridged metric is continuous. -/
theorem continuous_contExtMetric_val {d : ℕ} (D : ContMetric d) :
    Continuous (contExtMetric D).val :=
  D.continuous_unpt.comp (isometry_contToSpace D).continuous

/-- The bridged metric is a length metric (source definition, infinite values allowed). -/
theorem contExtMetric_isLength {d : ℕ} (D : ContMetric d) (hD : D.IsLength) :
    (contExtMetric D).IsLength := by
  intro x y
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨γ, hγ⟩ := hD (D.pt x) (D.pt y) ε (by exact_mod_cast hε)
    let γ' : Path ((contExtMetric D).pt x) ((contExtMetric D).pt y) :=
      γ.map (isometry_spaceToCont D).continuous
    have hlen : pathLength γ' = pathLength γ := by
      have h := pathLength_map_of_edist_eq (c := 1)
        (fun a b => by rw [one_mul]; exact (isometry_spaceToCont D).edist_eq a b)
        (isometry_spaceToCont D).continuous γ
      rwa [one_mul] at h
    calc internalEDist univ ((contExtMetric D).pt x) ((contExtMetric D).pt y)
        ≤ pathLength γ' := internalEDist_le_pathLength γ' (fun _ => mem_univ _)
      _ = pathLength γ := hlen
      _ ≤ edist (D.pt x) (D.pt y) + ENNReal.ofReal ε := hγ
      _ = contExtMetric D (x, y) + ε := by
        rw [D.edist_pt, ENNReal.ofReal_coe_nnreal]; rfl
  · exact edist_le_internalEDist (X := (contExtMetric D).Space) univ
      ((contExtMetric D).pt x) ((contExtMetric D).pt y)

/-- Epigraph convergence of the smooth metrics in the generic `LSCTendsto` form. -/
theorem lscTendsto_of_epiConverges {d : ℕ} (Dn : ℕ → ContMetric d)
    (E : Appendix.EpigraphFun (Space d × Space d))
    (hE : Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n)) E) :
    SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (contExtMetric (Dn n) p : EReal)) (fun p => (E p : EReal)) :=
  (epiConverges_iff_lscTendsto (fun n => smoothDistanceEpigraph (Dn n)) E).mp hE

/-- Proposition 12.3, metric clauses (SV-11.5–SV-11.8). Given the retained scalar boundary
limits `b`, the retained epigraph coordinate `E`, positivity of the retained concentric annular
crossings (SV-11.2), the all-point successful-annulus conclusion of SV-11.3 and the eventual
prelimit all-arm connector events (Proposition 11.2 through SV-11.1–2), the literal supremum
(12.3) is a separating, symmetric, Euclidean-lsc extended metric, the epigraph limit of the
prelimit metrics (both clauses (1.1)–(1.2), (12.5) for every converging endpoint sequence), and it
is equal to the retained epigraph coordinate. -/
theorem boundaryEnvelope_metric {d : ℕ} {A : Type*} (hd : 0 < d)
    (Dn : ℕ → ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (E : Appendix.EpigraphFun (Space d × Space d))
    (hE : Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n)) E)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (hann : ∀ U : RationalCube d, 0 < b U (boundaryDoubleCube U))
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hConn : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitConnectorEvent (contExtMetric (Dn n)) (inner ann) (outer ann) (work ann) C0) :
    SupercriticalLQGUniqueness.IsExtMetric (fun p : Space d × Space d => boundaryEnvelope b p.1 p.2) ∧
      LowerSemicontinuous (fun p : Space d × Space d => boundaryEnvelope b p.1 p.2) ∧
      Appendix.EpigraphFun.EpiConverges (fun n => smoothDistanceEpigraph (Dn n))
        (boundaryEnvelopeEpigraph b) ∧
      boundaryEnvelopeEpigraph b = E := by
  have heq := boundaryEnvelopeEpigraph_eq_retained hd Dn hDn b E hE hboundary
  have hconv := boundaryEnvelope_epiConverges hd Dn hDn b E hE hboundary
  have hlsc : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (contExtMetric (Dn n) p : EReal))
      (fun p => (boundaryEnvelope b p.1 p.2 : EReal)) := by
    exact lscTendsto_of_epiConverges Dn (boundaryEnvelopeEpigraph b) hconv
  have hpos : ∀ V W : RationalCube d, Disjoint (closure V.openSet) (closure W.openSet) →
      0 < b V W := fun V W h =>
    boundary_limit_pos Dn hDn b hboundary hann V W
      (h.mono frontier_subset_closure frontier_subset_closure)
  refine ⟨⟨fun x => boundaryEnvelope_self b x, fun x y h => ?_,
    fun x y => boundaryEnvelope_comm b (boundary_limit_symmetric Dn b hboundary) x y,
    fun x y z => ?_⟩, lowerSemicontinuous_boundaryEnvelope b, hconv, heq⟩
  · by_contra hxy
    exact (boundaryEnvelope_pos b hpos hxy).ne' h
  · exact epiLimit_triangle hd (fun n => contExtMetric (Dn n))
      (fun n => contExtMetric_isLength (Dn n) (hDn n))
      (fun n => contExtMetric_lt_top (Dn n)) (fun n => continuous_contExtMetric_val (Dn n))
      (fun p => boundaryEnvelope b p.1 p.2) hlsc inner outer work success C0 hIO hband
      hDensity hConn x y z

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.contExtMetric_isLength
#print axioms PositiveQMetric.S11.boundaryEnvelope_metric
