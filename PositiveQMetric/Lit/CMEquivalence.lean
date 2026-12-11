import HigherDimLQGMetric.CM.Holder

/-!
# Equivalence on full and local field sigma-algebras

Paper §2.3 and Lemma 13.26. Any measurable observation of the pinned field has
an equivalent law after a compact smooth shift. The null-set conclusion is
for arbitrary sets, so it also controls subsets of null sets in completions.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric.Lit

/-- A compact smooth shift preserves the null sets of every measurable field
observation. Take the observation to be `id` or `restrictTo U`. -/
theorem cameronMartin_observation_equivalence {d : ℕ} (hd : 2 ≤ d)
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) (F : C(Rd d, ℝ))
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (T : DistRd d → E) (hT : Measurable T) :
    P.map (fun ω => T (shiftNorm (h ω) F)) ≪ P.map (fun ω => T (h ω)) ∧
      P.map (fun ω => T (h ω)) ≪ P.map (fun ω => T (shiftNorm (h ω) F)) ∧
      ∀ A : Set E,
        P.map (fun ω => T (shiftNorm (h ω) F)) A = 0 ↔
          P.map (fun ω => T (h ω)) A = 0 := by
  obtain ⟨C, _, hC⟩ := exists_isCMBounded (by omega : 1 ≤ d) hF hc
  obtain ⟨hforward, hbackward⟩ := map_shiftNorm_ac hd hh F hC
  have hmShift : Measurable (fun ω => shiftNorm (h ω) F) :=
    (measurable_addConst_left _).comp
      ((measurable_addFun_left F).comp hh.1.measurable)
  have hforward' :
      P.map (fun ω => T (shiftNorm (h ω) F)) ≪ P.map (fun ω => T (h ω)) := by
    simpa only [Measure.map_map hT hmShift,
      Measure.map_map hT hh.1.measurable, Function.comp_def] using hforward.map hT
  have hbackward' :
      P.map (fun ω => T (h ω)) ≪ P.map (fun ω => T (shiftNorm (h ω) F)) := by
    simpa only [Measure.map_map hT hmShift,
      Measure.map_map hT hh.1.measurable, Function.comp_def] using hbackward.map hT
  exact ⟨hforward', hbackward', fun _ =>
    ⟨fun hz => hbackward' hz, fun hz => hforward' hz⟩⟩

end PositiveQMetric.Lit
