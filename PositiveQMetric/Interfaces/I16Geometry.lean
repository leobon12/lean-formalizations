import PositiveQMetric.Interfaces.I16Inputs
import PositiveQMetric.Interfaces.I10Adapters
import PositiveQMetric.S11.LocalDensity
import PositiveQMetric.S13.Geodesics
import PositiveQMetric.S13.Completeness
import PositiveQMetric.S13.StrongGeometry

/-!
# I16: finite-component geometry of a canonical rule

Interface `Assembly.GeometryStatement p` (assembly row I16): every canonical
rule `D`, at the pinned field `h`, almost surely has one nonempty complete
geodesic nonsingular component and Euclidean-bounded metric-bounded sets, and
every fixed deterministic pair in every fixed deterministic connected open
domain has finite internal distance almost surely.

Source: Theorem 1.2's last two sentences (text lines 164–166), from
Lemma 12.2 (lines 2206–2216), Proposition 12.7 (lines 2332–2353) and
Corollary 12.12 (lines 2448–2457).

Proof. Per field, deterministically (`i16_field_geometry`):
* (12.4) rational finiteness plus local intrinsic rational density (SV-11.16)
  put every nonsingular point at finite distance from the rational component,
  so the nonsingular set is one finite-distance component, nonempty because
  rational points are nonsingular (`S11.rational_nonsingular`);
* bounded unit balls (SV-11.15) and lower semicontinuity make the whole metric
  space complete (`S13.completeSpace_of_bounded_unitBalls`), and the component
  is a closed `eball _ ⊤`;
* the length property with bounded balls gives unit-speed geodesics by compact
  ambient extraction (`S13.exists_unit_geodesic`), reparametrized on `[0,1]`;
* bounded balls give Euclidean boundedness of all metric-bounded sets
  (`S13.bounded_sets_of_bounded_balls`).
Probabilistically: rational finiteness is the countable intersection of
Corollary 12.12 at rational pairs with `U = univ`; the length property is
`PreStrong.length` of the I10 reconstruction `E`, which agrees with `D` on the
pinned field; everything is transferred to an arbitrary probability space
carrying the normalized field by `i10_ae_of_normalized_field`.

Main theorem: `i16_holds` (inputs: the I10 interface, IF-10's Corollary 12.12
input, and the two SV-11.15/SV-11.16 inputs of `I16Inputs.lean`). Variants:
`i16_holds_of_i10Inputs` (from IF-10's two inputs and the I09 interface alone,
no new input), `i16_holds_of_covariance` (bounded balls from Lemma 13.1 for the
exactly covariant reconstruction, so the SV-11.15/Lemma 12.2 input disappears).
`I16EnhancedTransfer.lean` adds `i16_holds_of_i09Input` (from IF-09's enhanced
limit and IF-10's Corollary 12.12 input only, with the projected-limit transfer
of assembly note 7 proved by Lusin's theorem).
The premises `UniformEstimates p`, `ConnectorEstimates p` of the interface are
predecessors of the section producers and are not used by this assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-! ## Deterministic geometry of one field -/

section Deterministic

variable {p : Parameters}

/-- SV-11.16's component clause: local intrinsic rational density and finite
rational pair distances put any two nonsingular points at finite distance. -/
theorem i16_finite_of_nonsingular (D : MetricValue p)
    (hdens : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hrat : ∀ a b : Fin p.d → ℚ, D (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞)
    {x y : Space p.d} (hx : D.toExtMetric.Nonsingular x) (hy : D.toExtMetric.Nonsingular y) :
    D (x, y) < ∞ := by
  obtain ⟨a, ha, hxa⟩ := hdens univ isOpen_univ x (mem_univ x) hx 1 one_pos
  obtain ⟨b, hb, hyb⟩ := hdens univ isOpen_univ y (mem_univ y) hy 1 one_pos
  have hxa' : D (x, HigherDimLFPP.ratPt a) < ∞ :=
    (D.toExtMetric.le_internal univ (⟨x, mem_univ x⟩, ⟨HigherDimLFPP.ratPt a, ha⟩)).trans_lt
      (hxa.trans ENNReal.ofReal_lt_top)
  have hyb' : D (y, HigherDimLFPP.ratPt b) < ∞ :=
    (D.toExtMetric.le_internal univ (⟨y, mem_univ y⟩, ⟨HigherDimLFPP.ratPt b, hb⟩)).trans_lt
      (hyb.trans ENNReal.ofReal_lt_top)
  have hby : D (HigherDimLFPP.ratPt b, y) < ∞ := by
    rw [show D (HigherDimLFPP.ratPt b, y) = D (y, HigherDimLFPP.ratPt b) from
      D.toExtMetric.comm _ _]
    exact hyb'
  calc D (x, y) ≤ D (x, HigherDimLFPP.ratPt a) + D (HigherDimLFPP.ratPt a, y) :=
        D.toExtMetric.triangle _ _ _
    _ ≤ D (x, HigherDimLFPP.ratPt a) +
        (D (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) + D (HigherDimLFPP.ratPt b, y)) :=
        add_le_add le_rfl (D.toExtMetric.triangle _ _ _)
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hxa', ENNReal.add_lt_top.mpr ⟨hrat a b, hby⟩⟩

/-- When all nonsingular points are at mutual finite distance, the nonsingular
set is the finite-distance component of any one of them. -/
theorem i16_nonsingular_eq_eball (D : MetricValue p)
    (hone : ∀ x y : Space p.d, D.toExtMetric.Nonsingular x → D.toExtMetric.Nonsingular y →
      D (x, y) < ∞)
    {x₀ : Space p.d} (hx₀ : D.toExtMetric.Nonsingular x₀) :
    nonsingular D = Metric.eball (D.toExtMetric.pt x₀) ⊤ := by
  ext z
  constructor
  · intro hz
    rw [Metric.mem_eball']
    exact hone x₀ (D.toExtMetric.val z) hx₀ hz
  · intro hz
    rw [Metric.mem_eball'] at hz
    change D.toExtMetric.Nonsingular (D.toExtMetric.val z)
    by_cases hzx : D.toExtMetric.val z = x₀
    · rw [hzx]
      exact hx₀
    · refine ⟨x₀, fun h => hzx h.symm, ?_⟩
      change D (D.toExtMetric.val z, x₀) < ∞
      rw [show D (D.toExtMetric.val z, x₀) = D (x₀, D.toExtMetric.val z) from
        D.toExtMetric.comm _ _]
      exact hz

/-- SV-11.14 in the interface's form: a finite-distance pair has a
constant-speed geodesic on `[0,1]`, continuous for the metric topology. It is
the unit-speed geodesic of compact ambient extraction (Lemma 13.1's argument,
`S13.exists_unit_geodesic`), reparametrized. -/
theorem i16_geodesic (D : MetricValue p) (hL : D.toExtMetric.IsLength)
    (hballs : MetricBallsBoundedInput D.toExtMetric)
    (x y : D.toExtMetric.Space) (hfin : edist x y < ∞) :
    ∃ P : ℝ → D.toExtMetric.Space, ContinuousOn P (Icc 0 1) ∧ P 0 = x ∧ P 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        edist (P s) (P t) = ENNReal.ofReal |s - t| * edist x y := by
  have hfin' : D (D.toExtMetric.val x, D.toExtMetric.val y) < ⊤ := hfin
  obtain ⟨γ, hγ0, hγ1, -, hγ⟩ :=
    S13.exists_unit_geodesic D hL (fun z B hB => hballs z B hB) hfin'
  set L : ℝ := (D (D.toExtMetric.val x, D.toExtMetric.val y)).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hxy : edist x y = D (D.toExtMetric.val x, D.toExtMetric.val y) := rfl
  have hofL : ENNReal.ofReal L = edist x y := by
    rw [hxy, hLdef, ENNReal.ofReal_toReal hfin'.ne]
  let P : ℝ → D.toExtMetric.Space := fun t => D.toExtMetric.pt (γ (t * L))
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * L ∈ Icc 0 L := fun s hs =>
    ⟨mul_nonneg hs.1 hL0, mul_le_of_le_one_left hL0 hs.2⟩
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (P s) (P t) = ENNReal.ofReal |s - t| * edist x y := by
    intro s hs t ht
    have h := hγ (s * L) (hmem s hs) (t * L) (hmem t ht)
    change D (γ (s * L), γ (t * L)) = _
    rw [h, ← sub_mul, abs_mul, abs_of_nonneg hL0, ENNReal.ofReal_mul (abs_nonneg _), hofL]
  refine ⟨P, ?_, ?_, ?_, hdist⟩
  · have hlip : LipschitzOnWith (edist x y).toNNReal P (Icc 0 1) := by
      intro s hs t ht
      rw [hdist s hs t ht, ENNReal.coe_toNNReal hfin.ne, edist_dist, Real.dist_eq, mul_comm]
    exact hlip.continuousOn
  · change D.toExtMetric.pt (γ (0 * L)) = x
    rw [zero_mul, hγ0]
    rfl
  · change D.toExtMetric.pt (γ (1 * L)) = y
    rw [one_mul, hγ1]
    rfl

/-- Proposition 12.7's component clause in the interface's form, from the
length property, bounded balls, the single-component property and one
nonsingular point. -/
theorem i16_oneComponent (D : MetricValue p) (hL : D.toExtMetric.IsLength)
    (hballs : MetricBallsBoundedInput D.toExtMetric)
    (hone : ∀ x y : Space p.d, D.toExtMetric.Nonsingular x → D.toExtMetric.Nonsingular y →
      D (x, y) < ∞)
    {x₀ : Space p.d} (hx₀ : D.toExtMetric.Nonsingular x₀) :
    OneCompleteGeodesicComponent D := by
  have : CompleteSpace D.toExtMetric.Space :=
    S13.completeSpace_of_bounded_unitBalls D fun x => hballs x 1 ENNReal.one_lt_top
  refine ⟨⟨D.toExtMetric.pt x₀, hx₀⟩, ?_, ?_⟩
  · rw [i16_nonsingular_eq_eball D hone hx₀]
    exact Metric.isClosed_eball_top.isComplete
  · intro x hx y hy
    have hfin : edist x y < ∞ := hone _ _ hx hy
    obtain ⟨P, hPc, hP0, hP1, hPd⟩ := i16_geodesic D hL hballs x y hfin
    refine ⟨hfin, P, hPc, hP0, hP1, ?_, hPd⟩
    intro t ht
    rw [i16_nonsingular_eq_eball D hone hx₀] at hx ⊢
    rw [Metric.mem_eball'] at hx ⊢
    have hxt : edist x (P t) < ⊤ := by
      have h := hPd 0 (left_mem_Icc.mpr zero_le_one) t ht
      rw [hP0] at h
      rw [h]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    exact (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hxt⟩)

/-- **Per-field §12 geometry.** Length property (SV-11.14), bounded balls
(SV-11.15), local intrinsic rational density (SV-11.16) and finite rational
pair distances ((12.4)) give Theorem 1.2's two all-point geometry clauses. -/
theorem i16_field_geometry (D : MetricValue p) (hL : D.toExtMetric.IsLength)
    (hballs : MetricBallsBoundedInput D.toExtMetric)
    (hdens : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hrat : ∀ a b : Fin p.d → ℚ, D (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞) :
    OneCompleteGeodesicComponent D ∧ BoundedSetsEuclideanBounded D := by
  have hd : 0 < p.d := by have := p.dimension; omega
  refine ⟨i16_oneComponent D hL hballs
    (fun x y hx hy => i16_finite_of_nonsingular D hdens hrat hx hy)
    (S11.rational_nonsingular hd D hrat 0), ?_⟩
  rintro A ⟨R, hR⟩
  exact S13.bounded_sets_of_bounded_balls D (fun x B hB => hballs x B hB)
    ⟨R, ENNReal.coe_lt_top, hR⟩

end Deterministic

/-! ## From the pinned field to every normalized field -/

/-- Corollary 12.12 at the countably many rational pairs (`U = univ`) gives the
finiteness (12.4) of all rational pair distances on one event. -/
theorem i16_ae_rational_finite (p : Parameters) (D : Rule p)
    (hpointD : ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ (x y : Space p.d), x ∈ U → y ∈ U →
        ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, internal (D h) U x y < ∞) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ a b : Fin p.d → ℚ, D h (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞ := by
  have hconn : IsConnected ((⊤ : Opens (Space p.d)) : Set (Space p.d)) := by
    rw [Opens.coe_top]
    exact isConnected_univ
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  filter_upwards [hpointD ⊤ hconn (HigherDimLFPP.ratPt a) (HigherDimLFPP.ratPt b)
    (mem_univ _) (mem_univ _)] with h hh
  exact (LQGMetric.MetricGeometry.edist_le_internalEDist _ _ _).trans_lt hh

/-- **Geometry of one rule from its a.e. per-field §12 properties.** The
all-point clauses hold on one event of the pinned field; the deterministic-pair
clause is Corollary 12.12 itself. Both are transferred to every probability
space carrying the normalized field. -/
theorem i16_geometry_of_ae {p : Parameters} (D : Rule p)
    (hgood : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      (D h).toExtMetric.IsLength ∧ MetricBallsBoundedInput (D h).toExtMetric ∧
        LocalIntrinsicRationalDensityInput (D h).toExtMetric)
    (hpointD : ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ (x y : Space p.d), x ∈ U → y ∈ U →
        ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, internal (D h) U x y < ∞) :
    Geometry p D := by
  have hall : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      OneCompleteGeodesicComponent (D h) ∧ BoundedSetsEuclideanBounded (D h) := by
    filter_upwards [hgood, i16_ae_rational_finite p D hpointD] with h hh hrat
    exact i16_field_geometry (D h) hh.1 hh.2.1 hh.2.2 hrat
  intro Ω _ P _ g hg
  exact ⟨i10_ae_of_normalized_field P g hg hall,
    fun U hU x y hx hy => i10_ae_of_normalized_field P g hg (hpointD U hU x y hx hy)⟩

/-- The pinned law and the identity field, as in `S13.ae_strong_geometry`. -/
theorem i16_normLGFLaw_spec (p : Parameters) :
    IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw p.d) ∧
      HigherDimLQGMetric.IsNormalizedLGF id (HigherDimLQGMetric.normLGFLaw p.d) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  exact ⟨(HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd).1,
    (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd).2.1⟩

/-- Definition 1.1(i) of a `PreStrong` rule at the pinned field. -/
theorem i16_ae_isLength_of_preStrong {p : Parameters} {E : Rule p} (hE : PreStrong p E) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, (E h).toExtMetric.IsLength := by
  have := (i16_normLGFLaw_spec p).1
  exact hE.length _ id (i16_normLGFLaw_spec p).2.1.isLGFPlusCont

/-! ## Interface I16 -/

/-- **Interface I16** (Lemma 12.2, Proposition 12.7, Corollary 12.12),
conditional on:
* the I10 interface `ReconstructionStatement p` (assembly edge I10 → I16), used
  only for the length property of a `PreStrong` version agreeing with `D` on the
  pinned field;
* IF-10's committed `I10DeterministicPointFinitenessInput` (Corollary 12.12,
  SV-12.5);
* `I16CanonicalBoundedBallsInput` (SV-11.15) and
  `I16CanonicalRationalDensityInput` (SV-11.16), Proposition 12.7 on the
  projected canonical class.
The interface's own premises (I06, I07 outputs) are not needed by this
assembly; the producers of the inputs use them. -/
theorem i16_holds (p : Parameters)
    (hrec : ReconstructionStatement p)
    (hpoint : I10DeterministicPointFinitenessInput p)
    (hballs : I16CanonicalBoundedBallsInput p)
    (hdens : I16CanonicalRationalDensityInput p) : GeometryStatement p := by
  intro _ _ D hD
  obtain ⟨E, -, hPre, hEq⟩ := hrec D hD
  refine i16_geometry_of_ae D ?_ (hpoint D hD)
  filter_upwards [i16_ae_isLength_of_preStrong hPre, hEq, hballs D hD, hdens D hD]
    with h hl he hb hdn
  rw [he] at hl
  exact ⟨hl, hb, hdn⟩

/-! ## Variants -/

/-- IF-10's original-space good event (with its I09 premise) contains both
Proposition 12.7 inputs of I16. -/
theorem i16_inputs_of_originalSpaceGood (p : Parameters)
    (hfield : FieldDeterminationStatement p) (horiginal : I10OriginalSpaceGoodInput p) :
    I16CanonicalBoundedBallsInput p ∧ I16CanonicalRationalDensityInput p := by
  refine ⟨fun D hD => ?_, fun D hD => ?_⟩
  · obtain ⟨ε, b, -, hgood⟩ := horiginal hfield D hD
    filter_upwards [hgood] with h hh
    exact hh.2.1
  · obtain ⟨ε, b, -, hgood⟩ := horiginal hfield D hD
    filter_upwards [hgood] with h hh
    exact hh.2.2.1

/-- **I16 from IF-10's inputs alone**: the I09 interface and IF-10's two named
inputs, i.e. exactly the hypotheses of `i10_holds`. The length property is read
off the original-space good event, so the I10 interface is not needed, and I16
adds no section obligation beyond I10's. -/
theorem i16_holds_of_i10Inputs (p : Parameters)
    (hfield : FieldDeterminationStatement p) (horiginal : I10OriginalSpaceGoodInput p)
    (hpoint : I10DeterministicPointFinitenessInput p) : GeometryStatement p := by
  intro _ _ D hD
  obtain ⟨ε, b, -, hgood⟩ := horiginal hfield D hD
  refine i16_geometry_of_ae D ?_ (hpoint D hD)
  filter_upwards [hgood] with h hh
  exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

/-- **I16 without Lemma 12.2.** Once the I10 reconstruction `E` of a canonical
rule is exactly covariant (I12, with I11 and the interface's own premise
`UniformEstimates p`), Lemma 13.1 for strong assignments
(`S13.ae_strong_geometry`, PR-SV-13, proved with no input) gives its bounded
balls; only Corollary 12.12 and the SV-11.16 density remain as section inputs. -/
theorem i16_holds_of_covariance (p : Parameters) (hQ : 0 < Q p)
    (hrec : ReconstructionStatement p)
    (hrig : CanonicalRigidityStatement p)
    (hcov : ExactCovarianceStatement p)
    (hpoint : I10DeterministicPointFinitenessInput p)
    (hdens : I16CanonicalRationalDensityInput p) : GeometryStatement p := by
  intro hest _ D hD
  obtain ⟨E, hE, hPre, hEq⟩ := hrec D hD
  have hCov : ExactCovariance p E := hcov hest hrig E hE hPre
  have := (i16_normLGFLaw_spec p).1
  have hcov0 : ∀ r : Scale, ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y : Space p.d,
      E h (r.1 • x, r.1 • y) = E (HigherDimLQGMetric.addConst
        (HigherDimLQGMetric.affineComp r.1 0 h) (Q p * Real.log r.1)) (x, y) := by
    intro r
    filter_upwards [hCov _ id (i16_normLGFLaw_spec p).2.1.isLGFPlusCont r 0] with h hh x y
    simpa only [add_zero, id] using hh x y
  have hgood : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      (D h).toExtMetric.IsLength ∧ MetricBallsBoundedInput (D h).toExtMetric ∧
        LocalIntrinsicRationalDensityInput (D h).toExtMetric := by
    filter_upwards [S13.ae_strong_geometry p E hPre hQ hcov0, i16_ae_isLength_of_preStrong hPre,
      hEq, hdens D hD] with h hg hl he hdn
    rw [he] at hg hl
    exact ⟨hl, fun x B hB => hg.2.1 x B hB, hdn⟩
  intro Ω _ P _ g hg
  exact i16_geometry_of_ae D hgood (hpoint D hD) P g hg

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i16_finite_of_nonsingular
#print axioms PositiveQMetric.Interfaces.i16_nonsingular_eq_eball
#print axioms PositiveQMetric.Interfaces.i16_geodesic
#print axioms PositiveQMetric.Interfaces.i16_oneComponent
#print axioms PositiveQMetric.Interfaces.i16_field_geometry
#print axioms PositiveQMetric.Interfaces.i16_ae_rational_finite
#print axioms PositiveQMetric.Interfaces.i16_geometry_of_ae
#print axioms PositiveQMetric.Interfaces.i16_holds
#print axioms PositiveQMetric.Interfaces.i16_inputs_of_originalSpaceGood
#print axioms PositiveQMetric.Interfaces.i16_holds_of_i10Inputs
#print axioms PositiveQMetric.Interfaces.i16_holds_of_covariance
