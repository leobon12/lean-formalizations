import PositiveQMetric.S18.B_Inputs

/-!
# Earlier-step conclusions assumed by the second backward SV-18 prover

Packet PR-SV-18-B2 proves SV-18.22, SV-18.21, ... backward from the end of
`blueprint/SV-18.md`. When one of its steps needs the conclusion of an
earlier SV-18 step that is not finished, that conclusion is stated here as a
named predicate on the literal carriers, with the producing step in its
docstring. These are conditional interfaces, not proved dependencies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Classical in
/-- SV-18.21, literal conclusion in the **unpinned** representative (blueprint
SV-18.20: "For fixed h evaluate `A_Z` at `h+f_Z` in the unpinned
representative"; SV-18.21: "`B_m(h) ≤ 2^(⌈H₁k⌉) max(1,H₀)^k q^(−(m−r_m)) =: C_k
q^(−(m−r_m))`. If no target output exists, `B_m=0` and the bound is
automatic."). For every endpoint pair `e`, deterministic bin `b` and output
size `m ∈ [r,k]`, almost surely the number of labels `Z` of the deterministic
size-`m` universe `U e b m` whose (completed, not necessarily Borel) output
event `A e b m Z` holds at the shifted field `h + f_Z` is at most
`K q_b^(-(m - r_m))`, `K = C_k`, `active m = r_m = ⌈κ₂ m⌉`.

Compared with PR-SV-18-B's `S18PinnedShiftedCountInput`, this is stated with
`addFun` (no unit-sphere repinning) and for the completed events; the
passage to the pinned count of Borel representatives is SV-18.22's
pinning/representative argument (`B2_22.lean`). -/
def S18UnpinnedShiftedCountInput {d : ℕ} {Ω ι β L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → Distribution d)
    (menu : Finset ι) (bins : Finset β) (r k : ℕ)
    (U : ι → β → ℕ → Finset L) (A : ι → β → ℕ → L → Set (Distribution d))
    (F : ι → β → ℕ → L → C(Space d, ℝ)) (q : β → ℝ) (active : ℕ → ℕ)
    (K : ℝ) : Prop :=
  ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
    (((U e b m).filter (fun Z =>
        HigherDimLQGMetric.addFun (h ω) (F e b m Z) ∈ A e b m Z)).card : ℝ) ≤
      K * q b ^ (-((m : ℝ) - active m))

end PositiveQMetric
