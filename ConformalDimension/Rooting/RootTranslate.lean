import ConformalDimension.Rooting.RootIdentification
import ConformalDimension.Rooting.SingularWeylAffine

/-!
# The rooted metric in coordinates centred at the root (packet PC4b, item 4)

For Lebesgue-a.e. root `x`, almost surely, for every continuous `g`, the translate `τ_x` of the rooted metric,
`(u, v) ↦ D(h + γK̄(x,·) + g)(u + x, v + x)`, is the singular Weyl scaling, with singular point `0`, of the metric
`D(h(· + x))` of the translated UNROOTED field, by the weight `γK̄(x, · + x) + g(· + x)`
(`ae_ae_rooted_translate_eq_singWeylScale`).

Proof: item 3 (`ae_ae_rooted_eq_singWeylScale`), the coordinate-change property (IV) of `D` at the FIXED point `x`
(`r = 1`: `D(h(· + x)) = D(h)(· + x, · + x)` a.s.), and the deterministic translation rule `singWeylScale_translate`.
Translation covariance is used only at the fixed point `x`, inside the Lebesgue-a.e. statement (ruling C10).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric GMCTilings.Normalizer
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- The coordinate-change property (IV) at `r = 1`: `D(h(· + x))` is the translate of `D(h)`, a.s., for each fixed `x`. -/
theorem ae_eq_affine_translate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hD : IsStrongExpMetric d ξ Q D) (hh : IsLGFPlusCont h P) (x : Rd d) :
    ∀ᵐ ω ∂P, D (affineComp 1 x (h ω)) = (D (h ω)).affine 1 one_ne_zero x := by
  filter_upwards [hD.coord P h hh 1 one_pos x] with ω hω
  apply Subtype.ext
  ext p
  rw [ContMetric.affine_apply]
  have := hω p.1 p.2
  rw [Real.log_one, mul_zero, addConst_zero] at this
  exact this.symm

/-- **Item 4: the rooted metric centred at the root.** For Lebesgue-a.e. root `x`, a.s., for every continuous `g`,
`D(h + γK̄(x,·) + g)(· + x, · + x) = e^{ξ(γK̄(x,· + x) + g(· + x))}·D(h(· + x))`, singular point `0`. -/
theorem ae_ae_rooted_translate_eq_singWeylScale {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (u v : Rd d),
      ENNReal.ofReal ((D (addFun (h ω + insF γ x) g)).1 (u + x, v + x)) =
        singWeylScale ξ (fun y => insFun d γ x (y + x) + g (y + x)) 0
          (D (affineComp 1 x (h ω))) u v := by
  filter_upwards [ae_ae_rooted_eq_singWeylScale hd hγ hγ2 hξ hD hh] with x hx
  filter_upwards [hx, ae_eq_affine_translate hD hh.1.isLGFPlusCont x] with ω hω hM g u v
  rw [hM, singWeylScale_translate (φ := fun y => insFun d γ x y + g y)]
  exact hω g (u + x) (v + x)

end ConformalDimension.Rooting
