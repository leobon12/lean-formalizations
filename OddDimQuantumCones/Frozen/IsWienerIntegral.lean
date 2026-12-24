import LBMHigherDim.Frozen.CopyIsBMPath
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Wiener integrals of deterministic functions

The paper uses `∫ f(s) dB_s` for deterministic `f ∈ L²(ℝ)` and a standard two-sided Brownian motion `B` in (4.16), (5.12), (5.13), in
Theorem 7.3 and in Lemma A.1. It is the classical isometric extension: for a step function `g = ∑ₖ cₖ 1_{(aₖ,bₖ]}` put
`I(g) = ∑ₖ cₖ (B_{bₖ} − B_{aₖ})`; then `g ↦ I(g)` is a linear isometry into `L²(P)` on a dense subspace of `L²(ℝ)`, and `∫ f dB` is the
value at `f` of its continuous extension.

The predicate below says that `I` is a version of this value: `B` is a two-sided Brownian motion, `f ∈ L²(ℝ)`, `I` is almost everywhere
measurable, and `‖I − I(g)‖_{L²(P)} = ‖f − g‖_{L²(ℝ)}` for every step function `g`. For step functions `gₙ → f` this gives
`I = lim I(gₙ)`; so the predicate determines `I` up to almost sure equality, and the integral satisfies it. If `B` is not a Brownian
motion or `f ∉ L²(ℝ)`, the predicate is false.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace OddDimQuantumCones

/-- **`I = ∫ f(s) dB_s` a.s.** (the Wiener integral of a deterministic `f ∈ L²(ℝ)` against the standard two-sided Brownian
motion `B`): `B` is a two-sided Brownian motion under `P`, `f ∈ L²(ℝ)`, `I` is a.e. measurable, and for every step function
`g = ∑ₖ cₖ 1_{(aₖ,bₖ]}` (`aₖ ≤ bₖ`), `‖I − ∑ₖ cₖ (B_{bₖ} − B_{aₖ})‖_{L²(P)} = ‖f − g‖_{L²(ℝ)}`. -/
def IsWienerIntegral {Ω : Type*} [MeasurableSpace Ω] (B : Ω → C(ℝ, ℝ)) (f : ℝ → ℝ) (I : Ω → ℝ) (P : Measure Ω) :
    Prop :=
  LBMHigherDim.Copy.IsBMPath B P ∧ MemLp f 2 volume ∧ AEMeasurable I P ∧
    ∀ (n : ℕ) (a b c : Fin n → ℝ), (∀ k, a k ≤ b k) →
      eLpNorm (fun ω => I ω - ∑ k, c k * (B ω (b k) - B ω (a k))) 2 P =
        eLpNorm (fun s => f s - ∑ k, (Set.Ioc (a k) (b k)).indicator (fun _ => c k) s) 2 volume

end OddDimQuantumCones
