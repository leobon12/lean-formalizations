import LBMHigherDim.GMC.Inputs

/-!
# Every `σ(h)`-measurable variable is a.e. `ℱ_∞`-measurable (blueprint L1, Prop L1.10's proof, step (iii))

`aeSigma m P` is the σ-algebra of the sets that are `P`-a.e. equal to a set of `m`. A real function measurable for it is
a.e. `m`-strongly measurable (`aestronglyMeasurable_of_measurable_aeSigma`). Hence, if every pairing `ω ↦ (X ω, φ)` of a
random distribution is a.e. `m`-strongly measurable, so is every measurable functional of `X`
(`aestronglyMeasurable_comp_of_eval`). With (M3) for the Gram–Schmidt filtration (`IsCovField.aestronglyMeasurable_eval_gs`)
this gives `σ(h) ⊆ ℱ_∞` modulo null sets (`IsCovField.aestronglyMeasurable_iSup_gsSigma`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The σ-algebra of the sets that are `P`-a.e. equal to an `m`-measurable set. -/
def aeSigma (m : MeasurableSpace Ω) (P : @Measure Ω mΩ) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, EventuallyEq.rfl⟩
  measurableSet_compl := fun _ ⟨t, ht, hst⟩ => ⟨tᶜ, ht.compl, EventuallyEqSet.compl hst⟩
  measurableSet_iUnion := fun _ hf => by
    choose t ht hft using hf
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, EventuallyEqSet.countable_iUnion hft⟩

/-- An a.e. limit of a.e. `m`-strongly measurable real functions is a.e. `m`-strongly measurable. -/
theorem aestronglyMeasurable_of_tendsto_ae_sub {m : MeasurableSpace Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable[m] (F n) P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) :
    AEStronglyMeasurable[m] f P := by
  choose G hGm hGe using hF
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hlim, ae_all_iff.2 hGe] with ω h1 h2
    exact h1.congr fun n => h2 n
  refine ⟨fun ω => limsup (fun n => G n ω) atTop, ?_, ?_⟩
  · letI : MeasurableSpace Ω := m
    exact (Measurable.limsup fun n => (hGm n).measurable).stronglyMeasurable
  · filter_upwards [hae] with ω hω
    exact hω.limsup_eq.symm

/-- A simple function for `aeSigma m P` is a.e. `m`-strongly measurable. -/
theorem aestronglyMeasurable_simpleFunc_aeSigma {m : MeasurableSpace Ω} (s : @SimpleFunc Ω (aeSigma m P) ℝ) :
    AEStronglyMeasurable[m] (⇑s) P := by
  refine @SimpleFunc.induction Ω ℝ (aeSigma m P) _ (fun s => AEStronglyMeasurable[m] (⇑s) P) ?_ ?_ s
  · intro c u hu
    have hu' : ∃ t, MeasurableSet[m] t ∧ u =ᵐ[P] t := hu
    obtain ⟨t, ht, hut⟩ := hu'
    refine ⟨t.indicator fun _ => c, stronglyMeasurable_const.indicator ht, ?_⟩
    filter_upwards [hut] with ω hω
    have hiff : (ω ∈ u) ↔ (ω ∈ t) := Iff.of_eq hω
    rw [@SimpleFunc.coe_piecewise Ω ℝ (aeSigma m P)]
    by_cases h1 : ω ∈ t <;> simp [Set.piecewise, h1, hiff]
  · intro f g _ hf hg
    rw [@SimpleFunc.coe_add Ω ℝ (aeSigma m P)]
    exact hf.add hg

/-- A real function measurable for `aeSigma m P` is a.e. `m`-strongly measurable. -/
theorem aestronglyMeasurable_of_measurable_aeSigma {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[aeSigma m P] f) : AEStronglyMeasurable[m] f P := by
  have hsf : StronglyMeasurable[aeSigma m P] f := @Measurable.stronglyMeasurable _ _ _ (aeSigma m P) _ _ _ _ _ hf
  exact aestronglyMeasurable_of_tendsto_ae_sub (fun n => aestronglyMeasurable_simpleFunc_aeSigma (hsf.approx n))
    (ae_of_all _ fun ω => hsf.tendsto_approx ω)

/-- If every pairing of the random distribution `X` is a.e. `m`-strongly measurable, so is every measurable functional
of `X`. -/
theorem aestronglyMeasurable_comp_of_eval {m : MeasurableSpace Ω} {X : Ω → DistRd d}
    (hX : ∀ φ : TestRd d, AEStronglyMeasurable[m] (fun ω => X ω φ) P) {G : DistRd d → ℝ} (hG : Measurable G) :
    AEStronglyMeasurable[m] (fun ω => G (X ω)) P := by
  refine aestronglyMeasurable_of_measurable_aeSigma ?_
  let m' : MeasurableSpace Ω := aeSigma m P
  have hXm : Measurable X := by
    refine measurable_distOn_iff.2 fun φ => ?_
    obtain ⟨g, hg, hfg⟩ := hX φ
    intro B hB
    refine ⟨g ⁻¹' B, hg.measurable hB, ?_⟩
    filter_upwards [hfg] with ω hω
    simp only [Set.preimage, Set.mem_setOf_eq, hω]
  exact hG.comp hXm

end General

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **`σ(h) ⊆ ℱ_∞` modulo null sets** (blueprint L1, proof of Prop L1.10, (iii)): every measurable functional of `h` is
a.e. strongly measurable for `ℱ_∞ = ⨆ n, ℱ_n` (the Gram–Schmidt filtration). -/
theorem _root_.GMCTilings.IsCovField.aestronglyMeasurable_iSup_gsSigma (hd : 2 ≤ d) (hh : GMCTilings.IsCovField h P)
    {G : DistRd d → ℝ} (hG : Measurable G) : AEStronglyMeasurable[⨆ n, gsSigma d h n] (fun ω => G (h ω)) P :=
  aestronglyMeasurable_comp_of_eval (fun φ => hh.aestronglyMeasurable_eval_gs hd φ) hG

end Field

end LBMHigherDim
