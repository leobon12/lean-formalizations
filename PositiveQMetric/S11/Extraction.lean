import PositiveQMetric.Field.WholeSpace
import PositiveQMetric.S12.RationalCube
import PositiveQMetric.Appendix.A12Field
import PositiveQMetric.Appendix.A34
import PositiveQMetric.Appendix.A56
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The countable enhanced extraction

SV-11.2; paper §12.2, text lines 2217–2231, together with the retained bits
of Lemma 12.1 and core masses of Lemma 12.9. The field carrier below is a
type synonym for the existing distribution carrier with the compatible
Polish model proved in Appendix A.1. No weak-distribution topology is claimed.
Scalar coordinates use the compact carrier `ENNReal`; their finiteness and
positivity are separate consequences of the quantitative estimates.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric

/-- The existing field carrier, with A.1's compatible Polish topology. -/
def S11FieldModel (d : ℕ) : Type := Distribution d

namespace S11FieldModel

instance (d : ℕ) : MeasurableSpace (S11FieldModel d) :=
  inferInstanceAs (MeasurableSpace (Distribution d))

instance (d : ℕ) : TopologicalSpace (S11FieldModel d) :=
  (upgradeStandardBorel (Distribution d)).toTopologicalSpace

instance (d : ℕ) : BorelSpace (S11FieldModel d) :=
  (upgradeStandardBorel (Distribution d)).toBorelSpace

instance (d : ℕ) : PolishSpace (S11FieldModel d) :=
  (upgradeStandardBorel (Distribution d)).toPolishSpace

/-- This map changes only the topology model, not the distribution or its σ-field. -/
def distribution {d : ℕ} (h : S11FieldModel d) : Distribution d := h

theorem measurable_distribution (d : ℕ) :
    Measurable (distribution : S11FieldModel d → Distribution d) := measurable_id

end S11FieldModel

/-- Rational location, positive rational radius and a countable template tag.
The index includes fixed-center dyadic annuli as well as the grid annuli. -/
abbrev S11AnnularIndex (d : ℕ) := (Fin d → ℚ) × {r : ℚ // 0 < r} × ℕ

/-- Boundary pairs, annular crossings, rational global distances, rational
internal distances in finite rational polycubes, scale ratios, and core masses.
`Core` indexes the uncapped mass/factor coordinates actually supplied upstream. -/
abbrev S11ScalarIndex (d : ℕ) (Core : Type) :=
  (RationalCube d × RationalCube d) ⊕
  (S11AnnularIndex d ⊕
  (((Fin d → ℚ) × (Fin d → ℚ)) ⊕
  ((Finset (RationalCube d) × (Fin d → ℚ) × (Fin d → ℚ)) ⊕
  ({r : ℚ // 0 < r} ⊕ Core))))

/-- The countable dependent coordinate index: field, scalars, bits, epigraph. -/
abbrev S11Coordinate (d : ℕ) (Core : Type) :=
  Unit ⊕ (S11ScalarIndex d Core ⊕ (S11AnnularIndex d ⊕ Unit))

/-- The actual Polish value carrier of each retained coordinate. -/
def S11CoordinateValue (d : ℕ) (Core : Type) : S11Coordinate d Core → Type
  | .inl _ => S11FieldModel d
  | .inr (.inl _) => ℝ≥0∞
  | .inr (.inr (.inl _)) => Bool
  | .inr (.inr (.inr _)) => Appendix.EpigraphFun (Space d × Space d)

private instance s11_bool_polish : PolishSpace Bool := by
  let _ := metrizableSpaceMetric Bool
  have : CompleteSpace Bool := complete_of_compact
  infer_instance

instance s11_coordinate_topology (d : ℕ) (Core : Type) (i : S11Coordinate d Core) :
    TopologicalSpace (S11CoordinateValue d Core i) := by
  rcases i with ⟨⟩ | (i | (i | ⟨⟩)) <;> dsimp [S11CoordinateValue] <;> infer_instance

instance s11_coordinate_measurable (d : ℕ) (Core : Type) (i : S11Coordinate d Core) :
    MeasurableSpace (S11CoordinateValue d Core i) := by
  rcases i with ⟨⟩ | (i | (i | ⟨⟩))
  · exact inferInstanceAs (MeasurableSpace (S11FieldModel d))
  · exact inferInstanceAs (MeasurableSpace ℝ≥0∞)
  · exact inferInstanceAs (MeasurableSpace Bool)
  · exact borel (Appendix.EpigraphFun (Space d × Space d))

instance s11_coordinate_borel (d : ℕ) (Core : Type) (i : S11Coordinate d Core) :
    BorelSpace (S11CoordinateValue d Core i) := by
  rcases i with ⟨⟩ | (i | (i | ⟨⟩))
  · exact inferInstanceAs (BorelSpace (S11FieldModel d))
  · exact inferInstanceAs (BorelSpace ℝ≥0∞)
  · exact inferInstanceAs (BorelSpace Bool)
  · exact ⟨rfl⟩

instance s11_coordinate_polish (d : ℕ) (Core : Type) (i : S11Coordinate d Core) :
    PolishSpace (S11CoordinateValue d Core i) := by
  rcases i with ⟨⟩ | (i | (i | ⟨⟩)) <;> dsimp [S11CoordinateValue] <;> infer_instance

/-- The entire enhanced array, rather than separate scalar random variables. -/
abbrev S11EnhancedArray (d : ℕ) (Core : Type) :=
  ∀ i : S11Coordinate d Core, S11CoordinateValue d Core i

/-- SV-11.2: one deterministic subsequence couples the whole enhanced array.
The only tightness hypothesis concerns its field coordinate, since every
remaining value carrier is compact. All full joint marginal laws are retained. -/
theorem s11_enhanced_extraction {d : ℕ} {Core : Type} [Countable Core]
    (μ : ℕ → ProbabilityMeasure (S11EnhancedArray d Core))
    (hfield : IsTightMeasureSet
      (range fun n => (μ n : Measure (S11EnhancedArray d Core)).map
        (fun x => x (.inl ())))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧
        ∃ (Zk : ℕ → Ω → S11EnhancedArray d Core) (Z : Ω → S11EnhancedArray d Core),
          (∀ k, Measurable (Zk k)) ∧ Measurable Z ∧
          (∀ k, P.map (Zk k) = (μ (φ k) : Measure (S11EnhancedArray d Core))) ∧
          ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => Zk k ω i) atTop (𝓝 (Z ω i)) := by
  have ht : ∀ i : S11Coordinate d Core, IsTightMeasureSet
      (range fun n => (μ n : Measure (S11EnhancedArray d Core)).map (fun x => x i)) := by
    rintro (⟨⟩ | (i | (i | ⟨⟩)))
    · exact hfield
    · have : CompactSpace (S11CoordinateValue d Core (.inr (.inl i))) := by
        change CompactSpace ℝ≥0∞
        infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace (S11CoordinateValue d Core (.inr (.inr (.inl i)))) := by
        change CompactSpace Bool
        infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace (S11CoordinateValue d Core (.inr (.inr (.inr ())))) := by
        change CompactSpace (Appendix.EpigraphFun (Space d × Space d))
        infer_instance
      exact IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ :=
    Appendix.lemmaA6_coupledSubsequence_pi μ ht
  refine ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, ?_⟩
  filter_upwards [hconv] with ω hω
  exact tendsto_pi_nhds.mp hω

/-- The full coupled marginal law implies every coordinate's correct law. -/
theorem s11_projection_law {d : ℕ} {Core Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → S11EnhancedArray d Core)
    (μ : Measure (S11EnhancedArray d Core)) (hZ : Measurable Z) (hlaw : P.map Z = μ)
    (i : S11Coordinate d Core) :
    P.map (fun ω => Z ω i) = μ.map (fun x => x i) := by
  rw [← hlaw, Measure.map_map (measurable_pi_apply i) hZ]
  rfl

/-- Every almost-sure graph relation in an original full array law survives
the coupling. In applications `build` is the measurable prelimit array map of
its own field copy; no continuity of `build` is needed. -/
theorem s11_graph_persistence {d : ℕ} {Core Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → S11EnhancedArray d Core)
    (μ : Measure (S11EnhancedArray d Core)) (hZ : Measurable Z) (hlaw : P.map Z = μ)
    (build : S11FieldModel d → S11EnhancedArray d Core)
    (hgraph : ∀ᵐ x ∂μ, x = build (x (.inl ()))) :
    ∀ᵐ ω ∂P, Z ω = build (Z ω (.inl ())) := by
  apply ae_of_ae_map (μ := P) (p := fun x => x = build (x (.inl ()))) hZ.aemeasurable
  rwa [hlaw]

/-- A retained Boolean success coordinate is eventually exactly its limit.
This applies on the common convergence event before selecting any arms. -/
theorem s11_bit_eventually_eq {u : ℕ → Bool} {b : Bool}
    (hu : Tendsto u atTop (𝓝 b)) : ∀ᶠ n in atTop, u n = b := by
  have hmem : ∀ᶠ y in 𝓝 b, y = b := by simp [nhds_discrete]
  exact hu.eventually hmem

/-- The limiting field has the original fixed field law. Almost-sure field
convergence gives weak convergence of its laws, whose constant value is
identified by Hausdorff uniqueness. -/
theorem s11_limit_field_law {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S11FieldModel d) (Y : Ω → S11FieldModel d)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (law : ProbabilityMeasure (S11FieldModel d))
    (hlaw : ∀ n, P.map (X n) = (law : Measure (S11FieldModel d))) :
    P.map Y = (law : Measure (S11FieldModel d)) := by
  have ht := (tendstoInDistribution_of_ae_tendsto
    (fun n => (hX n).aemeasurable) hY.aemeasurable hconv).tendsto
  have hconst : (fun n : ℕ =>
      (⟨P.map (X n), inferInstance⟩ : ProbabilityMeasure (S11FieldModel d))) =
      fun _ => law := by
    funext n
    exact Subtype.ext (hlaw n)
  rw [hconst] at ht
  exact congrArg (fun m : ProbabilityMeasure (S11FieldModel d) =>
    (m : Measure (S11FieldModel d)))
    (tendsto_nhds_unique ht tendsto_const_nhds)

/-- The extraction for arrays that are measurable functions of their own field.
The field law is fixed, as in §12.2. Its tightness follows from A.3, rather
than becoming an extra construction assumption. Both the entire original law
and the measurable graph relation survive in each prelimit copy. -/
theorem s11_enhanced_extraction_from_field {d : ℕ} {Core : Type} [Countable Core]
    (law : ProbabilityMeasure (S11FieldModel d))
    (build : ℕ → S11FieldModel d → S11EnhancedArray d Core)
    (hbuild : ∀ n, Measurable (build n))
    (hfield : ∀ n h, build n h (.inl ()) = h) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧
        ∃ (Zk : ℕ → Ω → S11EnhancedArray d Core) (Z : Ω → S11EnhancedArray d Core),
          (∀ k, Measurable (Zk k)) ∧ Measurable Z ∧
          (∀ k, P.map (Zk k) = (law : Measure (S11FieldModel d)).map (build (φ k))) ∧
          (∀ k, P.map (fun ω => Zk k ω (.inl ())) = (law : Measure (S11FieldModel d))) ∧
          (∀ k, ∀ᵐ ω ∂P, Zk k ω = build (φ k) (Zk k ω (.inl ()))) ∧
          ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => Zk k ω i) atTop (𝓝 (Z ω i)) := by
  let μ : ℕ → ProbabilityMeasure (S11EnhancedArray d Core) := fun n => law.map (build n)
  have hfieldLaw (n : ℕ) : (μ n : Measure (S11EnhancedArray d Core)).map
      (fun x => x (.inl ())) = (law : Measure (S11FieldModel d)) := by
    change ((law : Measure (S11FieldModel d)).map (build n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply _) (hbuild n)]
    have he : (fun x : S11FieldModel d => build n x (.inl ())) = id := funext (hfield n)
    simp only [Function.comp_def, he]
    exact Measure.map_id
  have ht : IsTightMeasureSet
      (range fun n => (μ n : Measure (S11EnhancedArray d Core)).map
        (fun x => x (.inl ()))) := by
    apply (isTightMeasureSet_singleton (μ := (law : Measure (S11FieldModel d)))).subset
    rintro _ ⟨n, rfl⟩
    exact Set.mem_singleton_iff.mpr (hfieldLaw n)
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ :=
    s11_enhanced_extraction μ ht
  refine ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, ?_, ?_, hconv⟩
  · intro k
    exact (s11_projection_law P (Zk k) _ (hZk k) (hlaw k) (.inl ())).trans (hfieldLaw _)
  · intro k
    apply s11_graph_persistence P (Zk k) _ (hZk k) (hlaw k) (build (φ k))
    change ∀ᵐ x ∂(law : Measure (S11FieldModel d)).map (build (φ k)),
      x = build (φ k) (x (.inl ()))
    apply (ae_map_iff (hbuild (φ k)).aemeasurable ?_).mpr
    · exact ae_of_all _ fun h => by rw [hfield]
    · exact measurableSet_eq_fun measurable_id
        ((hbuild (φ k)).comp (measurable_pi_apply _))

end PositiveQMetric

#print axioms PositiveQMetric.s11_enhanced_extraction
#print axioms PositiveQMetric.s11_projection_law
#print axioms PositiveQMetric.s11_graph_persistence
#print axioms PositiveQMetric.s11_bit_eventually_eq
#print axioms PositiveQMetric.s11_limit_field_law
#print axioms PositiveQMetric.s11_enhanced_extraction_from_field
