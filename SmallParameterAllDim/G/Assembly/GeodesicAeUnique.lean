import SmallParameterAllDim.G.Geodesic.Unique
import HigherDimLFPP.Frozen.E1
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Select.GeodRel
import HigherDimLQGMetric.Select.GeodSelector
import HigherDimLQGContinuity.Param.Interval

/-!
# G Theorem A, first sentence: existence, a.s. uniqueness and measurable choice of the geodesic (packet PG-A2)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Theorem A, first sentence (p. 3, txt l. 142–144);
Lemma 4.1 (p. 11, l. 583–586); measurable choice p. 10 l. 486–487.

Provider of the frozen anchor `SmallParameterAllDim.STG.geodesic_ae_unique`
(`SmallParameterAllDim/Frozen/G/GeodesicAeUnique.lean`): `SmallParameterAllDim.G.Assembly.geodesic_ae_unique` below has
the anchor's statement byte for byte (same `open`s, same text from `∀ (d : ℕ)` to `:=`).

Proof. Take `ξ₁ = min ξ₀ ξ_c` (`ξ_c = HigherDimLQGContinuity.xiCrit d`), so `Ioo 0 ξ₁ ⊆ subcritSet d`
(`HigherDimLQGContinuity.subcritSet_eq_Ioo`).
* uniqueness: `SmallParameterAllDim.G.ae_existsUnique_constSpeedGeod` (PG-L41; which itself uses
  `ConformalDimension.strong_proper`);
* measurable choice: `η ξ ω = sel (D ξ (h ω))` with the Borel selector `sel` of
  `HigherDimLQGMetric.exists_measurable_geodSelector`; measurable since `h` (`IsWholeSpaceLGF.measurable`) and `D ξ`
  (`IsStrongExpMetric.measurable`) are; for `ξ ∉ Ioo 0 ξ₁` a constant path;
* AEMeasurable: any a.s. choice agrees a.s. with the measurable one by a.s. uniqueness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Assembly

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- Abstract: a.s. uniqueness plus one measurable a.s. choice make every a.s. choice AEMeasurable. -/
theorem aemeasurable_of_ae_unique {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    (R : Ω → E → Prop) (huniq : ∀ᵐ ω ∂P, ∃! x, R ω x) (η' : Ω → E) (hη' : Measurable η')
    (hR' : ∀ᵐ ω ∂P, R ω (η' ω)) (η : Ω → E) (hR : ∀ᵐ ω ∂P, R ω (η ω)) : AEMeasurable η P := by
  refine ⟨η', hη', ?_⟩
  filter_upwards [huniq, hR', hR] with ω hu h1 h2
  exact hu.unique h2 h1

/-- **Theorem A** (existence and a.s. uniqueness of the geodesic). -/
theorem geodesic_ae_unique :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ᵐ ω ∂P,
        ∃! η : C(unitInterval, Rd d), IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) η) ∧
      (∃ η : ℝ → Ω → C(unitInterval, Rd d), (∀ ξ, Measurable (η ξ)) ∧
        ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω))
      ∧ ∀ η : ℝ → Ω → C(unitInterval, Rd d), ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
          (∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) → AEMeasurable (η ξ) P := by
  intro d hd ξ₀ hξ₀ D hD
  refine ⟨min ξ₀ (HigherDimLQGContinuity.xiCrit d),
    lt_min hξ₀ (HigherDimLQGContinuity.xiCrit_pos hd), ?_⟩
  intro Ω _ P _ h hh
  have hsub : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (HigherDimLQGContinuity.xiCrit d)),
      ξ ∈ HigherDimLQGContinuity.subcritSet d ∧ IsStrongExpMetric d ξ (distExp d ξ) (D ξ) := by
    intro ξ hξ
    refine ⟨?_, hD ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩⟩
    rw [HigherDimLQGContinuity.subcritSet_eq_Ioo hd]
    exact ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
  have huniq : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (HigherDimLQGContinuity.xiCrit d)), ∀ᵐ ω ∂P,
      ∃! η : C(unitInterval, Rd d), IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) η := fun ξ hξ =>
    SmallParameterAllDim.G.ae_existsUnique_constSpeedGeod hd (hsub ξ hξ).1 (hsub ξ hξ).2 P hh
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodSelector (d := d) 0 (e₁ d)
  have hex : ∀ ξ : ℝ, ∃ η : Ω → C(unitInterval, Rd d), Measurable η ∧
      (ξ ∈ Ioo (0 : ℝ) (min ξ₀ (HigherDimLQGContinuity.xiCrit d)) →
        ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ω)) := by
    intro ξ
    by_cases hξ : ξ ∈ Ioo (0 : ℝ) (min ξ₀ (HigherDimLQGContinuity.xiCrit d))
    · refine ⟨fun ω => sel (D ξ (h ω)).1, ?_, fun _ => ?_⟩
      · exact hselm.comp (measurable_subtype_coe.comp
          ((hsub ξ hξ).2.measurable.comp hh.1.measurable))
      · filter_upwards [huniq ξ hξ] with ω hω
        exact (hsel (D ξ (h ω)) hω.exists).1
    · exact ⟨fun _ => ContinuousMap.const _ 0, measurable_const, fun h' => absurd h' hξ⟩
  choose η hηm hη using hex
  exact ⟨huniq, ⟨η, hηm, hη⟩, fun η' ξ hξ hη' =>
    aemeasurable_of_ae_unique _ (huniq ξ hξ) (η ξ) (hηm ξ) (hη ξ hξ) (η' ξ) hη'⟩

end SmallParameterAllDim.G.Assembly
