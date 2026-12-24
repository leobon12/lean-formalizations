/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Sec7.Aux125Kernel
import InteractingSLE.WangWu.NonBoundaryGerm
import Mathlib.Probability.Kernel.Condexp

/-!
# Aux. lemma 125: the kernel `Q_Θ` from the Gaussian field kernels and the canonical driving law

Packet PROVE-STRIPSYS11. Specification §7.4, Aux. lemma 125, "Full field–curve law" (p. 397):

> Apply Aux. lemma 50 under this conditional law on each deterministic relative capacity horizon `n`. […] The entire
> conditional law of `H_C` given its relative history through `n` is therefore the canonical Brownian-integral mean
> plus the raw-range Green kernel. It depends only on `Θ` and that relative history. […] Hence the full joint law of
> `(H_C, X_C|_{[0,n]})` given `ℰ` depends only on `Θ`. […] yields the claimed full kernel `Q_Θ`.

This file turns the two inputs of the layered kernel theorem (`Aux125Kernel.condIndepEv_of_layers`) into the forms
in which the specification supplies them:

* `condIndepEv_of_condExp_stronglyMeasurable` : a conditional law given `ℰ` with `𝒦`-measurable versions (`𝒦 ≤ ℰ`)
  depends only on `𝒦`;
* `condIndepEv_of_condExpKernel_map_eq` (**the driving input in kernel form**): if the regular conditional law of `X`
  given `ℰ` is `L (Θ ω)` for a Markov kernel `L` ("the common conditional driving law is the full integrated SLE law
  specified by `Θ`"), then `σ(X) ⟂ ℰ | σ(Θ)`;
* `condIndepEv_of_condExp_exp_gauss` (**the field input in Gaussian form**): if the conditional characteristic
  functional of the field given `𝓖` is `e^{i m(φ)} e^{−v(φ)/2}` with `m(φ), v(φ)` measurable from `𝒦 ≤ 𝓖` (the
  canonical mean and the Green covariance, functions of `Θ` and the relative history), then `σ(H) ⟂ 𝓖 | 𝒦`;
* `condIndepEv_of_layers_gauss` (**the kernel `Q_Θ`**, Aux. lemma 125's "Full field–curve law"): the conjunction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace InteractingSLE
namespace Sec7
namespace Aux125Kernel

open LQGMetric (CondIndepEv DistOn TestOn)

section Bridge

variable {Ω : Type*} {𝒦 𝓔 A : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A conditional law given `ℰ` whose conditional probabilities have `𝒦`-measurable versions (`𝒦 ≤ ℰ`) depends only on
`𝒦`: `A ⟂ ℰ | 𝒦`. -/
theorem condIndepEv_of_condExp_stronglyMeasurable (h𝒦𝓔 : 𝒦 ≤ 𝓔) (h𝓔 : 𝓔 ≤ mΩ) (hA : A ≤ mΩ)
    (hc : ∀ a, MeasurableSet[A] a → ∃ c : Ω → ℝ, StronglyMeasurable[𝒦] c ∧ P⟦a | 𝓔⟧ =ᵐ[P] c) :
    CondIndepEv 𝒦 A 𝓔 P := by
  refine condIndepEv_of_condExp_eq (h𝒦𝓔.trans h𝓔) hA h𝓔 h𝒦𝓔 fun a ha => ?_
  obtain ⟨c, hcm, hac⟩ := hc a ha
  have hci : Integrable c P := integrable_condExp.congr hac
  calc P⟦a | 𝓔⟧ =ᵐ[P] c := hac
    _ = P[c | 𝒦] := (condExp_of_stronglyMeasurable (h𝒦𝓔.trans h𝓔) hcm hci).symm
    _ =ᵐ[P] P[P⟦a | 𝓔⟧ | 𝒦] := condExp_congr_ae hac.symm
    _ =ᵐ[P] P⟦a | 𝒦⟧ := condExp_condExp_of_le h𝒦𝓔 h𝓔

/-- **The driving input in kernel form.** If, for a Markov kernel `L` from the data space, the regular conditional law
of `X` given `ℰ` is almost surely `L (Θ ω)` with `Θ` `ℰ`-measurable ("the common conditional driving law is the full
integrated SLE law specified by `Θ`"), then the conditional law of `X` given `ℰ` depends only on `Θ`. -/
theorem condIndepEv_of_condExpKernel_map_eq [StandardBorelSpace Ω] {β τ : Type*} [mβ : MeasurableSpace β]
    [mτ : MeasurableSpace τ] {X : Ω → β} {Θ : Ω → τ} (h𝓔 : 𝓔 ≤ mΩ) (hX : Measurable X)
    (hΘ : Measurable[𝓔] Θ) (L : Kernel τ β) [IsMarkovKernel L]
    (hlaw : ∀ᵐ ω ∂P, (condExpKernel P 𝓔 ω).map X = L (Θ ω)) :
    CondIndepEv (mτ.comap Θ) (mβ.comap X) 𝓔 P := by
  refine condIndepEv_of_condExp_stronglyMeasurable hΘ.comap_le h𝓔 hX.comap_le ?_
  rintro _ ⟨S, hS, rfl⟩
  refine ⟨fun ω => (L (Θ ω)).real S, ?_, ?_⟩
  · have hm : Measurable fun θ => (L θ).real S := by
      simp only [measureReal_def]
      exact (L.measurable_coe hS).ennreal_toReal
    exact (hm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  · filter_upwards [condExpKernel_ae_eq_condExp (μ := P) h𝓔 (hX hS), hlaw] with ω h1 h2
    rw [← h1, measureReal_def, measureReal_def, ← h2, Measure.map_apply hX hS]

end Bridge

section Gauss

variable {Ω : Type*} {𝒦 𝓖 G 𝓔 X : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The field input in Gaussian form.** If `𝒦 ≤ 𝓖` and the conditional characteristic functional of the field `F`
given `𝓖` is the Gaussian one `e^{i m(φ)} e^{−v(φ)/2}` with `𝒦`-measurable mean and variance (Aux. lemma 50: "the
canonical Brownian-integral mean plus the raw-range Green kernel. It depends only on `Θ` and that relative history"),
then the conditional law of the field given `𝓖` depends only on `𝒦`: `σ(F) ⟂ 𝓖 | 𝒦`. -/
theorem condIndepEv_of_condExp_exp_gauss (h𝒦𝓖 : 𝒦 ≤ 𝓖) (h𝓖 : 𝓖 ≤ mΩ) {F : Ω → DistOn upperHalfPlaneOpens}
    (hF : Measurable F) (m v : TestOn upperHalfPlaneOpens → Ω → ℝ) (hm : ∀ φ, Measurable[𝒦] (m φ))
    (hv : ∀ φ, Measurable[𝒦] (v φ))
    (hgauss : ∀ φ, P[fun ω => Complex.exp (Complex.I * (F ω φ : ℂ)) | 𝓖] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * (m φ ω : ℂ)) * ((Real.exp (-(1 / 2) * v φ ω) : ℝ) : ℂ)) :
    CondIndepEv 𝒦 (MeasurableSpace.comap F inferInstance) 𝓖 P := by
  refine WangWu.condIndepEv_of_condExp_exp h𝒦𝓖 h𝓖 hF fun φ => ⟨_, ?_, hgauss φ⟩
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.mul ?_ ?_
  · exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (hm φ)))
  · exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hv φ)))

/-- **The kernel `Q_Θ`** (Aux. lemma 125, "Full field–curve law", pp. 397–398), in the form the specification supplies
its inputs. Let `ℰ` be the initial information, `G = σ(Θ) ≤ ℰ`, `𝒳 n` the (increasing) relative histories through
`n`, `𝓖 n ≥ ℰ ∨ 𝒳 n` the `ℰ`-enlarged relative filtration at `n`, and `F` the field `H_C`. If

* the conditional law of the relative history through `n` given `ℰ` depends only on `Θ` (`hdrv`; for instance from
  the kernel form `condIndepEv_of_condExpKernel_map_eq`), and
* the conditional characteristic functional of `F` given `𝓖 n` is Gaussian with mean and variance measurable from
  `𝒳 n ∨ G` ("the canonical Brownian-integral mean plus the raw-range Green kernel. It depends only on `Θ` and that
  relative history"),

then the joint conditional law given `ℰ` of the field and of any `X ≤ ⨆ n, 𝒳 n` (the complete curve) depends only on
`Θ`. -/
theorem condIndepEv_of_layers_gauss {𝒳 𝓖' : ℕ → MeasurableSpace Ω} (hG : G ≤ mΩ)
    (h𝓔 : 𝓔 ≤ mΩ) (hG𝓔 : G ≤ 𝓔) (h𝒳 : ∀ n, 𝒳 n ≤ mΩ) (h𝒳m : Monotone 𝒳) (h𝓖 : ∀ n, 𝓖' n ≤ mΩ)
    (h𝓔𝓖 : ∀ n, 𝓔 ≤ 𝓖' n) (h𝒳𝓖 : ∀ n, 𝒳 n ≤ 𝓖' n) (hdrv : ∀ n, CondIndepEv G (𝒳 n) 𝓔 P)
    {F : Ω → DistOn upperHalfPlaneOpens} (hF : Measurable F)
    (m v : ℕ → TestOn upperHalfPlaneOpens → Ω → ℝ) (hm : ∀ n φ, Measurable[𝒳 n ⊔ G] (m n φ))
    (hv : ∀ n φ, Measurable[𝒳 n ⊔ G] (v n φ))
    (hgauss : ∀ n φ, P[fun ω => Complex.exp (Complex.I * (F ω φ : ℂ)) | 𝓖' n] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * (m n φ ω : ℂ)) * ((Real.exp (-(1 / 2) * v n φ ω) : ℝ) : ℂ))
    (hX : X ≤ ⨆ n, 𝒳 n) :
    CondIndepEv G (X ⊔ MeasurableSpace.comap F inferInstance) 𝓔 P := by
  refine condIndepEv_of_layers hG h𝓔 h𝒳 h𝒳m hF.comap_le h𝓔𝓖 hdrv (fun n => ?_) hX
  exact condIndepEv_of_condExp_exp_gauss (sup_le (h𝒳𝓖 n) (hG𝓔.trans (h𝓔𝓖 n))) (h𝓖 n) hF (m n) (v n) (hm n)
    (hv n) (hgauss n)

end Gauss

end Aux125Kernel
end Sec7
end InteractingSLE
