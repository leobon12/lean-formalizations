import LBMHigherDim.Cone.TheoremD
import LBMHigherDim.Prototype.TierC
import Mathlib

/-!
# Named inputs of block CONE: Lemma 6.8 (the `G₁` form) and Proposition 6.9 (blueprint L5, §6.4)

Both statements concern the GMC of the cone (Definition L5.20, Lemma L5.20a) and the cone clock (Proposition L6.8), which are
the targets of packet LBM-CLBM1 (`coneClock`, not landed); neither is on the path of any target (ruling L17).

* `Lemma68Input d`: for every `β`-cone and every measurable version `M` of its `α`-GMC on `ℝ^d ∖ {0}` (`M{0} = 0`), a.s.
  `∫_{B(0,1)} G₁(0, y) M(dy) = greenPot 1 M 0 < ∞` (B–G Lemma 6.8 in the Green-function form (G₁), ruling L16 (5)).
  `lemma68_of_bounded_greenPot`: it follows from Proposition L6.8(a) (`coneClock`'s bounded potentials).
* `Prop69Input d`: Proposition 6.9(b) (joint local limit in total variation of the zoomed field and the rescaled two-sided LBM of
  `h^z − α log|·|`, towards the `α`-cone and its two-sided LBM), for every centre `z`, every `R₀, t₀ > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

/-- **Named input: Lemma 6.8** (`G₁` form; even `d ≥ 2`, every `β < Q`, every measurable version of the cone's GMC). -/
def Lemma68Input (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ → ∀ {β : ℝ}, β < GMCTilings.coupling d γ →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d},
      GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P →
      ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
        ∀ᵐ ω ∂P, greenPot 1 (M ω) 0 ≠ ⊤

/-- Lemma 6.8 from the bounded potentials of Proposition L6.8(a). -/
theorem lemma68_of_bounded_greenPot {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Rd d)}
    (H : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, ∀ x, greenPot 1 (M ω) x ≤ C) : ∀ᵐ ω ∂P, greenPot 1 (M ω) 0 ≠ ⊤ :=
  H.mono fun _ hC => ne_top_of_le_ne_top ENNReal.coe_ne_top (hC.choose_spec 0)

/-- **Named input: Proposition 6.9(b)** (even `d ≥ 2`; `α` the LBM parameter, `Q = Q(γ)`): for the normalized LGF `h`, every
centre `z`, a measurable version `M` of the `α`-GMC of `h^z − α log|·|` on `ℝ^d ∖ {0}` and a measurable version `M⋆` of the
`α`-GMC of an `α`-cone `h⋆`, with independent pairs of driving Brownian motions: for all `R₀, t₀ > 0`, the joint law of
`(h^{σ_b,b}|_{B(0,R₀)}, (e^{σ_b} 𝔅_{e^{−αb} t})_{|t| ≤ t₀})` converges in total variation to that of
`(h⋆|_{B(0,R₀)}, (𝔅⋆_t)_{|t| ≤ t₀})` as `b → ∞` (`𝔅`, `𝔅⋆` the two-sided LBMs of Definition 2.12). -/
def Prop69Input (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, Subcritical d γ → ∀ (z : Rd d) {R₀ t₀ : ℝ}, 0 < R₀ → 0 < t₀ →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
      IsNormalizedLGF h P →
      ∀ M : Ω → Measure (Rd d), Measurable M →
        IsGMCOf P (GMCTilings.alpha d γ) (fun ω => normAt z (h ω) - GMCTilings.alpha d γ • logDist d 0) {0}ᶜ M →
        (∀ ω, M ω {0} = 0) →
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {hs : Ω' → DistRd d},
        GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P' →
      ∀ M' : Ω' → Measure (Rd d), Measurable M' → IsGMCOf P' (GMCTilings.alpha d γ) hs {0}ᶜ M' → (∀ ω, M' ω {0} = 0) →
        Tendsto (fun b : ℝ => tvDist
          ((P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map fun q =>
            (restrictTo (ballOpens d R₀) (zoomField (GMCTilings.coupling d γ) (GMCTilings.alpha d γ) z
                (zoomPassage (GMCTilings.coupling d γ) (GMCTilings.alpha d γ) z b (h q.1)) b (h q.1)),
              fun t : Icc (-t₀) t₀ => Real.exp (zoomPassage (GMCTilings.coupling d γ) (GMCTilings.alpha d γ) z b (h q.1)) •
                twoSidedLBM (M q.1) q.2 (Real.exp (-(GMCTilings.alpha d γ * b)) * t)))
          ((P'.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map fun q =>
            (restrictTo (ballOpens d R₀) (hs q.1), fun t : Icc (-t₀) t₀ => twoSidedLBM (M' q.1) q.2 t)))
          atTop (𝓝 0)

end LBMHigherDim
