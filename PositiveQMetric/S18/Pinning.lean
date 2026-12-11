import PositiveQMetric.S18.B_23

/-!
# SV-18.22: removing the pinning from the Gaussian count

Proposition 13.31, the Gaussian bound after (13.31), paper text lines
4482–4490 (PDF p. 84): "The library's pinned shift is `f_Z` minus its
unit-sphere mean. All normalized events, units and selector inputs are
invariant under the resulting common constant Weyl factor, so its shifted
count is `B_m`."

`HigherDimLQGMetric.shiftNorm g F = addConst (addFun g F) (-mean F)`. For
events that are invariant under adding constants to the field (the normalized
events of SV-18.13/SV-18.19: every metric is divided by the macro unit, which
scales identically), the pinned and unpinned shifted events coincide
(`shiftNorm_mem_iff`). Hence the backward prover's moment adapter
`s18_actual_output_count_moment` applies to the literal unpinned shifted
count bound of SV-18.21 (`output_count_moment_unpinned`).

**Superseded for completed events:** this lemma needs global constant invariance
and Borel measurability of the same sets. For the completed output events use
PR-SV-18-B2's `s18b2_output_moment_completed` / `s18b2_pinned_count_of_unpinned`
(the assembly does; see `ShiftedBridge.pinnedShiftedCount_of_ledgers_completed`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory HigherDimLQGMetric

namespace PositiveQMetric

/-- Pinned and unpinned shifted events agree for constant-invariant events. -/
theorem shiftNorm_mem_iff {d : ℕ} (A : Set (Distribution d))
    (hinv : ∀ (g : Distribution d) (c : ℝ), addConst g c ∈ A ↔ g ∈ A)
    (g : Distribution d) (F : C(Space d, ℝ)) :
    shiftNorm g F ∈ A ↔ addFun g F ∈ A :=
  hinv _ _

open Classical in
/-- SV-18.22: the weighted Gaussian moment bound from the unpinned shifted
count bound of SV-18.21, for constant-invariant events. -/
theorem output_count_moment_unpinned {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (E : ι → Set (Distribution d))
    (hE : ∀ i, MeasurableSet (E i))
    (hinv : ∀ i (g : Distribution d) (c : ℝ), addConst g c ∈ E i ↔ g ∈ E i)
    (F : ι → C(Space d, ℝ))
    {M α H K q ε κ θ : ℝ} {m k : ℕ} (r : ℕ)
    (hF : ∀ i, IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hmk : m ≤ k)
    (hr : κ * (m : ℝ) ≤ r) (hunit : q ≤ ε ^ θ)
    (hcard : (S.card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m)
    (hshift : ∀ᵐ ω ∂P,
      ((S.filter (fun i => addFun (h ω) (F i) ∈ E i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - r))) :
    Integrable (fun ω => ((S.filter (fun i => h ω ∈ E i)).card : ℝ)) P ∧
      q ^ m * (∫ ω, ((S.filter (fun i => h ω ∈ E i)).card : ℝ) ∂P) ≤
        (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
          ε ^ ((α * κ * θ - 2 * (d : ℝ) * (1 - α)) * (m : ℝ)) := by
  have hshift' : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ E i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - r)) := by
    filter_upwards [hshift] with ω hω
    have hfilt : S.filter (fun i => shiftNorm (h ω) (F i) ∈ E i) =
        S.filter (fun i => addFun (h ω) (F i) ∈ E i) :=
      Finset.filter_congr fun i _ => shiftNorm_mem_iff (E i) (hinv i) (h ω) (F i)
    rw [hfilt]
    exact hω
  exact s18_actual_output_count_moment hd P h hh S E hE F r hF hα0 hα1 hH hK hq hq1 hε
    hκ hθ hmk hr hunit hcard hshift'

end PositiveQMetric

#print axioms PositiveQMetric.shiftNorm_mem_iff
#print axioms PositiveQMetric.output_count_moment_unpinned
