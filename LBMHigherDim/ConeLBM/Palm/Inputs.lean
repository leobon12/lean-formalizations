import LBMHigherDim.ConeLBM.Palm.Transport
import LBMHigherDim.Prototype.Params
import LBMHigherDim.Prototype.GMC
import LBMHigherDim.Prototype.Brownian
import LBMHigherDim.Prototype.PCAF
import LBMHigherDim.Prototype.ConeLBM
import BouRabeeGwynne.EuclideanWienerLaw
import GMCTilings.Frozen.Alpha
import GMCTilings.Frozen.Coupling
import GMCTilings.Frozen.IsAlphaQuantumCone

/-!
# The named inputs of Theorem E's Palm route (blueprint L6; packet LBM-CLBM2)

* `ConeLBMFacts d` — **LBM-CLBM1's results** (`coneClock` with `β = α`, Proposition L6.8, Definition 2.12): a measurable version
  of the cone's GMC exists; for every version, a.s. it is in `𝒦_pb` with a strictly increasing divergent clock from every
  start; and `(h⋆, 𝒳)` is jointly a.e.-measurable. ONE local input, as the packet asks, until CLBM1's files build.
* `ConeRerootTransport d` — **Proposition L6.11 with Proposition L6.14 and Corollary L6.15** (first sentence): for the law
  `𝒞 = Law(h⋆, 𝒳)` and its suspension `𝕄 = κ ∫ (a_τ)_# 𝒞 dτ` by the dilation flow, the map `J(x, U) = (ρ_U x, −U)` preserves
  `𝕄 ⊗ Leb`. (Blueprint: `𝕄_E = Π_#(𝕄|_𝒢)` is the suspension (L6.11) and `J` preserves `𝕄_E ⊗ Leb` (L6.15), by the
  Campbell identities (L6.13) and the two-point symmetry (L6.14).)
* `ConeHeightInput d` — **Lemma L6.12 with Lemma L6.4 (f), read with HigherDimLQGMetric's `sphereAvg`** (R2-L6#03, the bridge
  `sphereAvg = 𝔞`): there is a measurable height `Tm₀` with `Tm₀(a_τ h⋆) = τ` for a.e. `τ`, a.s.; and a.s. the cone lies in a
  measurable set `G` of fields `f` such that for EVERY `τ` the last-passage radius at `0` of the dilated field `a_τ f` is `e^τ`
  (level set nonempty and bounded above).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The law `𝒞 = Law(h⋆, 𝒳)` of the field and its two-sided LBM (blueprint L6, Definition 2.12), for a version `M` of the
GMC of `hs`, the paths `(B¹, B²)` being independent Brownian motions from `0`, independent of `hs`. -/
noncomputable def coneLBMLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (hs : Ω → DistRd d)
    (M : Ω → Measure (Euc d)) : Measure (DistRd d × PathR d) :=
  (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))).map fun q => (hs q.1, twoSidedLBM (M q.1) q.2)

/-- **Named input (LBM-CLBM1's results)**: `coneClock` with `β = α` (Proposition L6.8, the parts Theorem E restates) and the
joint measurability of `(h⋆, 𝒳)` (Definition 2.12). -/
def ConeLBMFacts.{u} (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {hs : Ω → DistRd d},
    GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      (∀ᵐ ω ∂P, IsKatoPB (M ω) ∧ ∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧
        (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧ Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤)) ∧
      AEMeasurable (fun q : Ω × BrownianPath d × BrownianPath d => (hs q.1, twoSidedLBM (M q.1) q.2))
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d)))

/-- **Named input (Proposition L6.11, Proposition L6.14, Corollary L6.15)**: `J(x, U) = (ρ_U x, −U)` preserves `𝕄 ⊗ Leb`, where
`𝕄 = κ ∫ (a_τ)_# 𝒞 dτ` is the suspension of `𝒞 = Law(h⋆, 𝒳)` by the dilation flow `a_τ = flowX Q τ`, `κ = Q − α`. -/
def ConeRerootTransport.{u} (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {hs : Ω → DistRd d},
    GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      ((suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (coneLBMLaw P hs M)
          (flowX (GMCTilings.coupling d γ))).prod volume).map
          (fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) =
        (suspension (ENNReal.ofReal (GMCTilings.coupling d γ - GMCTilings.alpha d γ)) (coneLBMLaw P hs M)
          (flowX (GMCTilings.coupling d γ))).prod volume

/-- **Named input (Lemma L6.12 with Lemma L6.4 (f), for `sphereAvg`)**: a measurable height with `Tm₀(a_τ h⋆) = τ` for a.e.
`τ`, a.s.; and a measurable set `G` containing the cone a.s., on which the last-passage radius at `0` of `a_τ f` is `e^τ` for
every `τ`. -/
def ConeHeightInput.{u} (d : ℕ) : Prop :=
  Even d → ∀ {γ : ℝ}, Subcritical d γ → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {hs : Ω → DistRd d},
    GMCTilings.IsAlphaQuantumCone d (GMCTilings.alpha d γ) (GMCTilings.coupling d γ - GMCTilings.alpha d γ) hs P →
    (∃ Tm₀ : DistRd d → ℝ, Measurable Tm₀ ∧
      ∀ᵐ ω ∂P, ∀ᵐ τ : ℝ, Tm₀ (flowF (GMCTilings.coupling d γ) τ (hs ω)) = τ) ∧
    ∃ G : Set (DistRd d), MeasurableSet G ∧ (∀ᵐ ω ∂P, hs ω ∈ G) ∧
      ∀ f ∈ G, ∀ τ : ℝ, IsLevelAt (GMCTilings.coupling d γ) (flowF (GMCTilings.coupling d γ) τ f) (Real.exp τ)

end LBMHigherDim
