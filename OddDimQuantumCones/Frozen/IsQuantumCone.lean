import LBMHigherDim.Frozen.Subcritical
import LBMHigherDim.Frozen.CopyRadialDist
import GMCTilings.Frozen.Coupling
import GMCTilings.Frozen.IsFirstPassageLimit
import GMCTilings.Frozen.SphericalLaw
import HigherDimLQGMetric.Frozen.DistRd

/-!
# The quantum cone of Definition 2.1

"Let `h⋆_sph` have the law of the projection of the whole-space LGF onto `H_{d,sph}`, independently of `S∞`. The d-dimensional β-quantum
cone field is `h⋆ = h⋆_rad + h⋆_sph`, where `h⋆_rad` is constant equal to `S_{∞,s} + βs` on the sphere `∂B(0, e^{−s})`, for each `s ∈ ℝ`.
The additive constant is fixed by the condition `h⋆_1(0) = 0`." The parameters are `d` odd, `d > 2`, `γ ∈ (0, √(2d))`,
`Q = d/γ + γ/2`, `β < Q`, `a = Q − β`.

In Lean `h⋆` is a measurable random distribution whose law is that of `𝖵^β[X] + G`, with
* `X` a random continuous path with the law of `S∞`, the limit of Theorem B: `GMCTilings.IsFirstPassageLimit d (Q − β)` says that the
  recentrings `(S_{σ_b + s} − S_{σ_b})_s` converge to it in total variation on every `[T, ∞)`. The limit is unique, so this
  determines the law of `X`;
* `𝖵^β[X] = LBMHigherDim.Copy.radialDist β X` the radial function equal to `X_s + βs` on `∂B(0, e^{−s})`, as a distribution (`h⋆_rad`);
* `G` with law `GMCTilings.sphericalLaw d`, the law of the spherical part `h − (x ↦ h_{|x|}(0))` of the normalized whole-space field
  (`h⋆_sph`; Lemma 3.1), independent of `X`.

The condition `h⋆_1(0) = 0` holds automatically, since `S_{∞,0} = 0` and `G` has zero spherical averages; so it is not a separate
clause. The law is unique (`GMCTilings.eq_coneRadialLaw_of_isFirstPassageLimit`), and a cone exists (`Br.exists_isQuantumCone`). The
hypotheses on the parameters are arguments of the predicate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace OddDimQuantumCones

open HigherDimLQGMetric

/-- **The odd-dimensional β-quantum cone field** (Definition 2.1; `d` odd, `d > 2`, `γ ∈ (0, √(2d))`, `β < Q`):
`h` is measurable and has the law of `h⋆ = 𝖵^β[X] + G`, where `X` has the law of `S∞` (the first-passage limit of
Theorem B for `a = Q − β`), `G` has the law of the spherical projection of the whole-space LGF, and `X`, `G` are
independent. -/
def IsQuantumCone {d : ℕ} (_hodd : Odd d) (_hd : 2 < d) {γ : ℝ} (_hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (_hβ : β < GMCTilings.coupling d γ) {Ω : Type*} [MeasurableSpace Ω] (h : Ω → DistRd d) (P : Measure Ω) : Prop :=
  Measurable h ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (X : Ω' → C(ℝ, ℝ))
      (G : Ω' → DistRd d), Measurable X ∧ Measurable G ∧
      GMCTilings.IsFirstPassageLimit d (GMCTilings.coupling d γ - β) (P'.map X) ∧
      P'.map G = GMCTilings.sphericalLaw d ∧ IndepFun X G P' ∧
      P.map h = P'.map (fun w => LBMHigherDim.Copy.radialDist β (X w) + G w)

end OddDimQuantumCones
