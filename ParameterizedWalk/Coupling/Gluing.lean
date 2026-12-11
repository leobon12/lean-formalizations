import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Gluing couplings along regular conditional distributions

Blueprint W4, proof of Theorem 7.1: "`X^{n,z}` … and `(B, A)` … are glued onto this coupling by regular conditional distributions", and proof of Theorem 7.D(c):
"a coupling … transfers to any reference graph, by gluing along the stopped path". The first space of a coupling is an arbitrary measurable space (`𝓧.Ω` of a walk family); only
the space `F` of the second coordinate has to be standard Borel.

* `exists_coupling_transfer`: a coupling of `(Ω°, P°)` and `F` is carried over to `(Ω, P)`, along random elements `S`, `S°` with the same law;
* `exists_glued_coupling`: a coupling `γ` of the laws of `Y₁` and `Y₂` is lifted to a coupling of the underlying spaces.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace ParameterizedWalk

variable {Ω Ω' 𝒮 F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝒮] [MeasurableSpace F]
  [StandardBorelSpace F] [Nonempty F]

/-- **Transfer of a coupling.** Let `Q'` be a probability measure on `Ω' × F` with first marginal `P'`, and let `S'` on `(Ω', P')` and `S` on `(Ω, P)` have the same law. Then there is
a probability measure `Q` on `Ω × F` with first marginal `P`, the same second marginal as `Q'`, and such that `(S, id)` has the same law under `Q` as `(S', id)` under `Q'`. -/
theorem exists_coupling_transfer {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {Q' : Measure (Ω' × F)}
    [IsProbabilityMeasure Q'] {S : Ω → 𝒮} {S' : Ω' → 𝒮} (hS : Measurable S) (hS' : Measurable S')
    (hQ' : Q'.fst = P') (hlaw : P.map S = P'.map S') :
    ∃ Q : Measure (Ω × F), IsProbabilityMeasure Q ∧ Q.fst = P ∧ Q.snd = Q'.snd ∧
      Q.map (fun p => (S p.1, p.2)) = Q'.map (fun p => (S' p.1, p.2)) := by
  have hΦ' : Measurable fun p : Ω' × F => (S' p.1, p.2) := (hS'.comp measurable_fst).prodMk measurable_snd
  have hΦ : Measurable fun p : Ω × F => (S p.1, p.2) := (hS.comp measurable_fst).prodMk measurable_snd
  let ρ : Measure (𝒮 × F) := Q'.map fun p => (S' p.1, p.2)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hΦ'.aemeasurable).mpr inferInstance
  have hρfst : ρ.fst = P.map S := by
    rw [hlaw, ← hQ', Measure.fst, Measure.fst, Measure.map_map measurable_fst hΦ', Measure.map_map hS' measurable_fst]
    rfl
  let κ : Kernel Ω F := ρ.condKernel.comap S hS
  have : IsMarkovKernel κ := by
    simp only [κ]
    infer_instance
  let Q : Measure (Ω × F) := P ⊗ₘ κ
  have hjoint : Q.map (fun p => (S p.1, p.2)) = ρ := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg hΦ]
    change ∫⁻ a, (g ∘ fun p : Ω × F => (S p.1, p.2)) a ∂(P ⊗ₘ κ) = _
    rw [Measure.lintegral_compProd (hg.comp hΦ)]
    have hρ : ρ = ρ.fst ⊗ₘ ρ.condKernel := (Measure.disintegrate ρ _).symm
    have hinner : Measurable fun s => ∫⁻ f, g (s, f) ∂ρ.condKernel s := hg.lintegral_kernel_prod_right'
    calc ∫⁻ ω, ∫⁻ f, g (S ω, f) ∂κ ω ∂P
        = ∫⁻ ω, (fun s => ∫⁻ f, g (s, f) ∂ρ.condKernel s) (S ω) ∂P := rfl
      _ = ∫⁻ s, ∫⁻ f, g (s, f) ∂ρ.condKernel s ∂P.map S := (lintegral_map hinner hS).symm
      _ = ∫⁻ s, ∫⁻ f, g (s, f) ∂ρ.condKernel s ∂ρ.fst := by rw [hρfst]
      _ = ∫⁻ x, g x ∂(ρ.fst ⊗ₘ ρ.condKernel) := (Measure.lintegral_compProd hg).symm
      _ = ∫⁻ x, g x ∂ρ := by rw [← hρ]
  refine ⟨Q, inferInstance, Measure.fst_compProd _ _, ?_, hjoint⟩
  have hsnd : Q.snd = (Q.map fun p => (S p.1, p.2)).snd := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hΦ]
    rfl
  rw [hsnd, hjoint, Measure.snd, Measure.snd, Measure.map_map measurable_snd hΦ']
  rfl

variable {E : Type*} [MeasurableSpace E]

/-- **Gluing.** Let `Y₁` on `(Ω, P)` and `Y₂` on `(F, W)` be random elements of `E`, and `γ` a coupling of their laws. There is a coupling `Q` of `P` and `W` under which `(Y₁, Y₂)` has law `γ`.
This uses that the diagonal of `E` is measurable. -/
theorem exists_glued_coupling [MeasurableEq E] {P : Measure Ω} [IsProbabilityMeasure P] {W : Measure F}
    [IsProbabilityMeasure W] {Y₁ : Ω → E} {Y₂ : F → E} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {γ : Measure (E × E)} [IsProbabilityMeasure γ] (h₁ : γ.fst = P.map Y₁) (h₂ : γ.snd = W.map Y₂) :
    ∃ Q : Measure (Ω × F), IsProbabilityMeasure Q ∧ Q.fst = P ∧ Q.snd = W ∧
      Q.map (fun p => (Y₁ p.1, Y₂ p.2)) = γ := by
  -- first glue `F` onto `γ` along the second coordinate
  let D : Measure (F × F) := W.map fun f => (f, f)
  have hdiag : Measurable fun f : F => (f, f) := measurable_id.prodMk measurable_id
  have : IsProbabilityMeasure D := (Measure.isProbabilityMeasure_map_iff hdiag.aemeasurable).mpr inferInstance
  have hDfst : D.fst = W := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag]
    exact Measure.map_id
  have hDsnd : D.snd = W := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag]
    exact Measure.map_id
  obtain ⟨Q₁, _, hQ₁f, hQ₁s, hQ₁j⟩ := exists_coupling_transfer (P := γ) (P' := W) (Q' := D) (S := Prod.snd) (S' := Y₂)
    measurable_snd hY₂ hDfst (by rw [← h₂]; rfl)
  rw [hDsnd] at hQ₁s
  -- under `Q₁`, the second coordinate of `γ` is `Y₂` of the `F`-coordinate
  have hae : ∀ᵐ q ∂Q₁, q.1.2 = Y₂ q.2 := by
    have hmeasSet : MeasurableSet {p : E × F | p.1 = Y₂ p.2} :=
      measurableSet_eq_fun measurable_fst (hY₂.comp measurable_snd)
    have hΦ : Measurable fun q : (E × E) × F => (q.1.2, q.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hΨ : Measurable fun p : F × F => (Y₂ p.1, p.2) := (hY₂.comp measurable_fst).prodMk measurable_snd
    have hfull : (Q₁.map fun q : (E × E) × F => (q.1.2, q.2)) {p | p.1 = Y₂ p.2}ᶜ = 0 := by
      rw [hQ₁j, Measure.map_apply hΨ hmeasSet.compl, Measure.map_apply hdiag (hΨ hmeasSet.compl)]
      simp
    rw [Measure.map_apply hΦ hmeasSet.compl] at hfull
    rw [ae_iff]
    exact hfull
  -- then glue `Ω` onto `Q₁` along the first coordinate
  obtain ⟨Q, _, hQf, hQs, hQj⟩ := exists_coupling_transfer (P := P) (P' := γ) (Q' := Q₁) (S := Y₁) (S' := Prod.fst)
    hY₁ measurable_fst hQ₁f (by rw [← h₁]; rfl)
  refine ⟨Q, inferInstance, hQf, hQs.trans hQ₁s, ?_⟩
  have hΦ₁ : Measurable fun p : E × F => (p.1, Y₂ p.2) := measurable_fst.prodMk (hY₂.comp measurable_snd)
  have hΦ₂ : Measurable fun p : Ω × F => (Y₁ p.1, p.2) := (hY₁.comp measurable_fst).prodMk measurable_snd
  have hΦ₃ : Measurable fun q : (E × E) × F => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hcomp : (fun p : Ω × F => (Y₁ p.1, Y₂ p.2)) = (fun p : E × F => (p.1, Y₂ p.2)) ∘ fun p : Ω × F => (Y₁ p.1, p.2) := rfl
  rw [hcomp, ← Measure.map_map hΦ₁ hΦ₂, hQj, Measure.map_map hΦ₁ hΦ₃]
  have hcongr : Q₁.map ((fun p : E × F => (p.1, Y₂ p.2)) ∘ fun q : (E × E) × F => (q.1.1, q.2)) = Q₁.map Prod.fst := by
    refine Measure.map_congr ?_
    filter_upwards [hae] with q hq
    simp only [Function.comp_apply, ← hq]
  rw [hcongr]
  exact hQ₁f

end ParameterizedWalk
