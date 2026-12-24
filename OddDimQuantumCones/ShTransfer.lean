import OddDimQuantumCones.ShMeas
import OddDimQuantumCones.BrTheoremA
import Mathlib.Probability.IdentDistrib

/-!
# A regular version of the radial process of the field, with the law of the moving average

`X ω = Y ω` if the continuous version `Y ω` lies in the measurable set `good j`, and `X ω = 0` otherwise.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OddDimQuantumCones.Sh

open HigherDimLQGMetric

lemma zero_mem_good (j : ℕ) : (0 : C(ℝ, ℝ)) ∈ good j := by
  refine ⟨contDiff_const (c := (0 : ℝ)), fun α _ T => ⟨0, fun s _ t _ => ?_⟩⟩
  have : iteratedDeriv j ((0 : C(ℝ, ℝ)) : ℝ → ℝ) = fun _ => 0 := by
    have e : ((0 : C(ℝ, ℝ)) : ℝ → ℝ) = fun _ => (0 : ℝ) := rfl
    funext x
    rw [e, iteratedDeriv_const]
    split_ifs <;> rfl
  rw [this]; simp

lemma iteratedDeriv_zero_path (j : ℕ) (s : ℝ) : iteratedDeriv j ((0 : C(ℝ, ℝ)) : ℝ → ℝ) s = 0 := by
  have e : ((0 : C(ℝ, ℝ)) : ℝ → ℝ) = fun _ => (0 : ℝ) := rfl
  rw [e, iteratedDeriv_const]
  split_ifs <;> rfl

/-- The canonical Brownian motion, as a Brownian motion on the space of paths. -/
lemma isBMPath_copy_id : LBMHigherDim.Copy.IsBMPath (id : C(ℝ, ℝ) → C(ℝ, ℝ)) GMCTilings.twoSidedWienerLaw :=
  ⟨GMCTilings.isBMPath_id.1, GMCTilings.isBMPath_id.2, GMCTilings.isBMPath_id.3, GMCTilings.isBMPath_id.4,
    GMCTilings.isBMPath_id.5⟩

/-- **The regular version.** -/
theorem exists_regular_version (d j : ℕ) (hodd : Odd d) (hd : 2 < d)
    (hreg : ∀ᵐ w ∂GMCTilings.twoSidedWienerLaw, GMCTilings.maPath d w ∈ good j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∃ X : Ω → C(ℝ, ℝ), Measurable X ∧ (∀ᵐ ω ∂P, ∀ t : ℝ, X ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧
      (∀ ω, X ω ∈ good j) ∧
      ∀ s t : ℝ, IdentDistrib (fun ω => iteratedDeriv j (X ω) s - iteratedDeriv j (X ω) t)
        (fun w => iteratedDeriv j (GMCTilings.maPath d w) s - iteratedDeriv j (GMCTilings.maPath d w) t)
        P GMCTilings.twoSidedWienerLaw := by
  classical
  have hd3 : 3 ≤ d := hd
  have hW : IsProbabilityMeasure GMCTilings.twoSidedWienerLaw := GMCTilings.isBMPath_id.isProbabilityMeasure
  obtain ⟨Y, -, hYm, -, hY, -, hYl, -⟩ := Br.theoremA d hodd hd hh isBMPath_copy_id
  have hml := GMCTilings.map_twoSidedWienerLaw_maPath hd3
  have hmm := GMCTilings.measurable_maPath d
  have hid : IdentDistrib Y (GMCTilings.maPath d) P GMCTilings.twoSidedWienerLaw :=
    ⟨hYm.aemeasurable, hmm.aemeasurable, hYl.trans hml.symm⟩
  have hYg : ∀ᵐ ω ∂P, Y ω ∈ good j := hid.symm.ae_mem_snd (measurableSet_good j) hreg
  refine ⟨fun ω => if Y ω ∈ good j then Y ω else 0, Measurable.ite (hYm (measurableSet_good j)) hYm measurable_const,
    ?_, fun ω => ?_, fun s t => ?_⟩
  · filter_upwards [hY, hYg] with ω h1 h2 r
    rw [ite_eq_left h2, h1]
  · dsimp only
    split_ifs with hω
    · exact hω
    · exact zero_mem_good j
  · set D : ℝ → C(ℝ, ℝ) → ℝ := fun r => (good j).indicator fun f => iteratedDeriv j f r with hD
    have hDm : Measurable fun f => D s f - D t f := (measurable_topDerivEval j s).sub (measurable_topDerivEval j t)
    have h1 := hid.comp hDm
    have e : (fun ω => iteratedDeriv j (if Y ω ∈ good j then Y ω else 0 : C(ℝ, ℝ)) s -
        iteratedDeriv j (if Y ω ∈ good j then Y ω else 0 : C(ℝ, ℝ)) t) = (fun f => D s f - D t f) ∘ Y := by
      funext ω
      simp only [hD, Function.comp_apply]
      by_cases hω : Y ω ∈ good j
      · rw [ite_eq_left hω, indicator_of_mem hω, indicator_of_mem hω]
      · rw [ite_eq_right hω, indicator_of_notMem hω, indicator_of_notMem hω, iteratedDeriv_zero_path,
          iteratedDeriv_zero_path]
    rw [e]
    refine h1.trans (IdentDistrib.of_ae_eq (hDm.comp hmm).aemeasurable ?_)
    filter_upwards [hreg] with w hw
    simp only [hD, Function.comp_apply, indicator_of_mem hw]

end OddDimQuantumCones.Sh
