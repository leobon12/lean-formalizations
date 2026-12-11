import PositiveQMetric.S08.ClipOneFaceCore
import PositiveQMetric.S11.BoundaryLimit
import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.S12.OriginalSpaceEvent
import PositiveQMetric.S01.StationarySplit
import PositiveQMetric.Bridges.F0.S05

/-!
# One near face: the template core as a function of the field, and translation in law
(P2a-OneFace, finishing plan, field 2)

The centre-apex orthant template's core excess depends on the outcome only through the continuous
mollified field `X = sourceStationary ρ F N ω`, and the translated template's core is the same
functional at the translated field `X(c + ·)`. The fine field is exactly stationary
(`Bridges.FieldTranslationInput_holds`), so both have the same moments: the translated template is
bounded in law by the centred one, uniformly in the translation.

* `s08FieldDistEpi ξ Y`: the LFPP distance of a continuous field `Y` as an A.4 epigraph code, with
  `s08FieldDistEpi_apply` and `measurable_s08FieldDistEpi` (Borel in `Y`);
* `s08OrthCoreCode`: the template core of an epigraph code; `s08OrthCoreCode_nullMeasurable` (for
  every finite law on codes, from S15's `nullMeasurable_localCoreExcess`);
* `s08_orthCore_eq_code` and **`s08_orthCore_comap_eq_code`**: for a metric `E` whose distance is the
  LFPP distance of `Y`, the template core of `E` is the code functional at `Y`, and the template core
  of the pullback of `E` by `x ↦ c + x` is the code functional at `Y(c + ·)`;
* **`s08_lintegral_translate_eq`**: if `X(c + ·)` has the law of `X`, every a.e.-measurable
  functional has the same integral at both;
* `s08_exists_measurable_ge`: an a.e.-measurable `G` is dominated EVERYWHERE by a measurable `G'`
  equal to it almost everywhere (so moments transfer to the dominating variable).
-/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

attribute [local instance] epigraphBorel

variable {d : ℕ}

/-! ### The LFPP distance of a continuous field as an epigraph code -/

/-- The LFPP distance of a continuous field `Y` (weight `e^{ξ Y}`), as an A.4 epigraph code. -/
def s08FieldDistEpi (ξ : ℝ) (Y : C(Space d, ℝ)) : Appendix.EpigraphFun (Space d × Space d) :=
  smoothDistanceEpigraph (HigherDimLQGMetric.fieldLfppMetric ξ Y)

theorem s08FieldDistEpi_apply (ξ : ℝ) (Y : C(Space d, ℝ)) (x y : Space d) :
    s08FieldDistEpi ξ Y (x, y) = weightedDistanceIn ξ Y univ x y := by
  rw [weightedDistanceIn_univ ξ Y.continuous,
    HigherDimLQGMetric.fieldLfppE_eq_ofReal_fieldLfpp Y.continuous]
  rfl

theorem continuous_s08FieldDistEpi (ξ : ℝ) (Y : C(Space d, ℝ)) :
    Continuous fun p : Space d × Space d => s08FieldDistEpi ξ Y p :=
  ENNReal.continuous_ofReal.comp (HigherDimLQGMetric.fieldLfppMetric ξ Y).continuous_apply

/-- The code is a Borel function of the continuous field. -/
theorem measurable_s08FieldDistEpi (ξ : ℝ) : Measurable (s08FieldDistEpi (d := d) ξ) := by
  apply S12.measurable_epigraphFun_of_compactMinima
  intro K _
  refine LQGMetric.measurable_biInf_of_continuous (fun Y => continuous_s08FieldDistEpi ξ Y)
    (fun z => ?_) K
  have heq : (fun Y : C(Space d, ℝ) => s08FieldDistEpi ξ Y z) =
      fun Y : C(Space d, ℝ) => weightedDistanceIn ξ (⇑Y) univ z.1 z.2 :=
    funext fun Y => s08FieldDistEpi_apply ξ Y _ _
  rw [heq]
  exact S01.measurable_weightedDistanceIn_contField ξ isOpen_univ z.1 z.2

/-! ### The template core as a functional of the code -/

/-- The orthant template `s08BandK r₀ r₁ η ∩ s08Orthant S sg` is compact. -/
theorem s08_orthTemplate_isCompact (r₀ r₁ η : ℝ) (S : Finset (Fin d)) (sg : Fin d → ℤ) :
    IsCompact (s08BandK r₀ r₁ η ∩ s08Orthant S sg) := by
  have hclosed : IsClosed (s08Orthant (d := d) S sg) := by
    have heq : s08Orthant (d := d) S sg = ⋂ i ∈ S, {x : Space d | 0 ≤ (sg i : ℝ) * x i} := by
      ext x
      simp [s08Orthant]
    rw [heq]
    exact isClosed_biInter fun i _ => isClosed_le continuous_const (by fun_prop)
  exact ((HigherDimLQGMetric.DGZ.isCompact_cbox _ _).diff
    (HigherDimLFPP.DGZ.isOpen_obox _ _)).inter_right hclosed

/-- The template core of an epigraph code. -/
def s08OrthCoreCode (r₀ r₁ η : ℝ) (S : Finset (Fin d)) (sg : Fin d → ℤ) (ε : ℝ)
    (w : Appendix.EpigraphFun (Space d × Space d)) : ℝ≥0∞ :=
  localCoreExcess (fun x y => Appendix.constrainedSpeedInf (fun u v => w (u, v))
      (s08BandK r₀ r₁ η ∩ s08Orthant S sg) x y)
    (s08BandK r₀ r₁ η ∩ s08Orthant S sg) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) ε 1

theorem s08OrthCoreCode_nullMeasurable (r₀ r₁ η : ℝ) (S : Finset (Fin d)) (sg : Fin d → ℤ)
    (ε : ℝ) (μ : Measure (Appendix.EpigraphFun (Space d × Space d))) [IsFiniteMeasure μ] :
    NullMeasurable (s08OrthCoreCode r₀ r₁ η S sg ε) μ :=
  nullMeasurable_localCoreExcess
    (fun (w : Appendix.EpigraphFun (Space d × Space d)) (x y : Space d) =>
      Appendix.constrainedSpeedInf (fun u v => w (u, v)) (s08BandK r₀ r₁ η ∩ s08Orthant S sg) x y)
    (t131m_code_csi_lsc_gen (s08_orthTemplate_isCompact r₀ r₁ η S sg))
    (s08_orthTemplate_isCompact r₀ r₁ η S sg) (HigherDimLFPP.DGZ.isClosed_cbox _ _)
    (HigherDimLFPP.DGZ.isOpen_obox _ _) ε 1 μ

/-- The template core at a continuous field is a.e.-measurable for every finite law of fields. -/
theorem s08OrthCoreField_aemeasurable (ξ : ℝ) (r₀ r₁ η : ℝ) (S : Finset (Fin d))
    (sg : Fin d → ℤ) (ε : ℝ) (μ : Measure C(Space d, ℝ)) [IsFiniteMeasure μ] :
    AEMeasurable (fun Y => s08OrthCoreCode r₀ r₁ η S sg ε (s08FieldDistEpi ξ Y)) μ :=
  (s08OrthCoreCode_nullMeasurable r₀ r₁ η S sg ε (μ.map (s08FieldDistEpi ξ))).aemeasurable.comp_measurable
    (measurable_s08FieldDistEpi ξ)

/-- **The template core of a metric with LFPP distances of `Y` is the code functional at `Y`.** -/
theorem s08_orthCore_eq_code (E : ExtMetric (Space d)) {ξ : ℝ} (Y : C(Space d, ℝ))
    (hE : ∀ x y, E (x, y) = weightedDistanceIn ξ Y univ x y) (r₀ r₁ η : ℝ) (S : Finset (Fin d))
    (sg : Fin d → ℤ) (ε : ℝ) :
    localCoreExcess (localRho E (s08BandK r₀ r₁ η ∩ s08Orthant S sg))
        (s08BandK r₀ r₁ η ∩ s08Orthant S sg) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁)
        ε 1 =
      s08OrthCoreCode r₀ r₁ η S sg ε (s08FieldDistEpi ξ Y) := by
  unfold s08OrthCoreCode
  congr 1
  funext x y
  rw [t21r2_localRho_eq_csi]
  congr 1
  funext u v
  rw [hE, s08FieldDistEpi_apply]

/-- The translation `x ↦ c + x` of a continuous field. -/
def s08ShiftField (c : Space d) (Y : C(Space d, ℝ)) : C(Space d, ℝ) :=
  Y.comp ⟨fun x => c + x, continuous_const.add continuous_id⟩

/-- LFPP distances of the translated field. -/
theorem s08_weightedDistance_shift (ξ : ℝ) (c : Space d) (Y : C(Space d, ℝ)) (x y : Space d) :
    weightedDistanceIn ξ Y univ (c + x) (c + y) =
      weightedDistanceIn ξ (s08ShiftField c Y) univ x y := by
  have h := S01.weightedDistanceIn_similarity ξ Y.continuous c one_pos univ x y
  have himg : (fun u : Space d => c + (1 : ℝ) • u) '' univ = univ := by
    refine eq_univ_of_forall fun w => ⟨w - c, mem_univ _, ?_⟩
    simp
  simp only [one_smul, ENNReal.ofReal_one, one_mul] at h himg
  rw [himg] at h
  exact h

/-- **The translated template core is the code functional at the translated field.** For a metric
`E` with LFPP distances of `Y`, the template core of the pullback of `E` by `x ↦ c + x` is the code
functional at `Y(c + ·)`. -/
theorem s08_orthCore_comap_eq_code (E : ExtMetric (Space d)) {ξ : ℝ} (Y : C(Space d, ℝ))
    (hE : ∀ x y, E (x, y) = weightedDistanceIn ξ Y univ x y) (c : Space d) (r₀ r₁ η : ℝ)
    (S : Finset (Fin d)) (sg : Fin d → ℤ) (ε : ℝ) :
    localCoreExcess (localRho (s08ExtComap E (Homeomorph.addLeft c).toEquiv)
          (s08BandK r₀ r₁ η ∩ s08Orthant S sg))
        (s08BandK r₀ r₁ η ∩ s08Orthant S sg) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁)
        ε 1 =
      s08OrthCoreCode r₀ r₁ η S sg ε (s08FieldDistEpi ξ (s08ShiftField c Y)) :=
  s08_orthCore_eq_code _ _ (fun x y => by
    rw [s08ExtComap_apply]
    exact (hE _ _).trans (s08_weightedDistance_shift ξ c Y x y)) r₀ r₁ η S sg ε

/-! ### Translation in law -/

/-- **Equal integrals under a translation in law.** -/
theorem s08_lintegral_translate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → C(Space d, ℝ)} (c : Space d)
    (hX : IdentDistrib (fun ω => s08ShiftField c (X ω)) X P P)
    {Φ : C(Space d, ℝ) → ℝ≥0∞} (hΦ : AEMeasurable Φ (P.map X)) :
    ∫⁻ ω, Φ (s08ShiftField c (X ω)) ∂P = ∫⁻ ω, Φ (X ω) ∂P := by
  have hΦ' : AEMeasurable Φ (P.map fun ω => s08ShiftField c (X ω)) := by
    rw [hX.map_eq]; exact hΦ
  exact (hX.comp_of_aemeasurable hΦ').lintegral_eq

/-- **Measurable domination of an a.e.-measurable function**, everywhere, with the same values
almost everywhere. -/
theorem s08_exists_measurable_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ≥0∞} (hG : AEMeasurable G P) :
    ∃ G' : Ω → ℝ≥0∞, Measurable G' ∧ (∀ ω, G ω ≤ G' ω) ∧ G' =ᵐ[P] G := by
  classical
  set S := toMeasurable P {ω | G ω ≠ hG.mk G ω} with hSdef
  have hS0 : P S = 0 := by
    rw [hSdef, measure_toMeasurable]
    exact ae_iff.mp hG.ae_eq_mk
  refine ⟨S.piecewise (fun _ => ⊤) (hG.mk G),
    Measurable.piecewise (measurableSet_toMeasurable _ _) measurable_const hG.measurable_mk,
    fun ω => ?_, ?_⟩
  · by_cases hω : ω ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hω]; exact le_top
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      have : G ω = hG.mk G ω := by
        by_contra h
        exact hω (subset_toMeasurable _ _ h)
      exact this.le
  · have hSc : ∀ᵐ ω ∂P, ω ∉ S := measure_eq_zero_iff_ae_notMem.mp hS0
    filter_upwards [hSc, hG.ae_eq_mk] with ω hω hmk
    rw [Set.piecewise_eq_of_notMem _ _ _ hω, hmk]

end PositiveQMetric

#print axioms PositiveQMetric.measurable_s08FieldDistEpi
#print axioms PositiveQMetric.s08OrthCoreField_aemeasurable
#print axioms PositiveQMetric.s08_orthCore_comap_eq_code
#print axioms PositiveQMetric.s08_lintegral_translate_eq
#print axioms PositiveQMetric.s08_exists_measurable_ge
