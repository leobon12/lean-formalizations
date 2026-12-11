import PositiveQMetric.S18.Pinning
import PositiveQMetric.S18.ActiveUnion
import PositiveQMetric.S18.B2_21
import PositiveQMetric.S18.B2_22

/-!
# SV-18.20–SV-18.22 → PR-SV-18-B's `S18PinnedShiftedCountInput`

Proposition 13.31, (13.31) and the Gaussian bound after it (paper text lines
4462–4490). PR-SV-18-B's bundle field `S18PinnedShiftedCountInput` asks, for
each endpoint `e`, bin `b`, size `m`, almost surely,
`#{Z ∈ U : shiftNorm h f_Z ∈ Ev Z} ≤ K q^{-(m - r_m)}`.

* `pinnedShiftedCount_of_unpinned`: for constant-invariant output events
  (SV-18.22's pinning identification, `shiftNorm_mem_iff`), the pinned count
  equals the unpinned count `#{Z : h + f_Z ∈ Ev Z}`;
* `unpinned_count_of_universes`: the unpinned count is bounded by SV-18.21's
  `shifted_output_count` once every shifted output lies in one visited universe
  (`|V| ≤ H₀/q`, SV-18.20 `visited_universe_card_le`) and contains `r_m`
  labels of one active universe (`|A| ≤ H₁k`, SV-18.21 `active_union_le`).

**Superseded for the completed output events** (PR-SV-18-B2's IMPRECISE note):
`pinnedShiftedCount_of_unpinned` and `Pinning.output_count_moment_unpinned` assume
global constant invariance *and* Borel measurability of the same sets, which a
completed event and its Borel representative need not have together. The route
used for the assembly is `pinnedShiftedCount_of_ledgers_completed` below: SV-18.21's
a.s. ledgers give the unpinned count of the completed events
(`s18b2_unpinned_shifted_count`), and B2's `s18b2_pinned_count_of_unpinned`
passes to the pinned count of Borel representatives using only a.s. invariance at
the shifted fields and a null symmetric difference.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory HigherDimLQGMetric

namespace PositiveQMetric

open Classical in
/-- Pinned from unpinned shifted counts, for constant-invariant events. -/
theorem pinnedShiftedCount_of_unpinned {d : ℕ} {Ω ι β L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → Distribution d) (menu : Finset ι) (bins : Finset β) (r k : ℕ)
    (U : ι → β → ℕ → Finset L) (Ev : ι → β → ℕ → L → Set (Distribution d))
    (F : ι → β → ℕ → L → C(Space d, ℝ)) (q : β → ℝ) (active : ℕ → ℕ) (K : ℝ)
    (hinv : ∀ e b m Z (g : Distribution d) (c : ℝ), addConst g c ∈ Ev e b m Z ↔ g ∈ Ev e b m Z)
    (hunpinned : ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      (((U e b m).filter (fun Z => addFun (h ω) (F e b m Z) ∈ Ev e b m Z)).card : ℝ) ≤
        K * q b ^ (-((m : ℝ) - active m))) :
    S18PinnedShiftedCountInput P h menu bins r k U Ev F q active K := by
  intro e he b hb m hm
  filter_upwards [hunpinned e he b hb m hm] with ω hω
  have hfilt : (U e b m).filter (fun Z => shiftNorm (h ω) (F e b m Z) ∈ Ev e b m Z) =
      (U e b m).filter (fun Z => addFun (h ω) (F e b m Z) ∈ Ev e b m Z) :=
    Finset.filter_congr fun Z _ => shiftNorm_mem_iff (Ev e b m Z) (hinv e b m Z) (h ω) _
  rw [hfilt]
  exact hω

open Classical in
/-- SV-18.21's count for the literal shifted outputs: if every `Z ∈ U` whose
shifted field lies in its output event has size `m`, lies in the visited
universe `V`, and meets the active universe `A` in at least `r` labels, then
`#{Z : h + f_Z ∈ Ev Z} ≤ 2^{⌈H₁k⌉} max(1,H₀)^k q^{-(m-r)}`. -/
theorem unpinned_count_of_universes {d : ℕ} {L : Type*} [DecidableEq L]
    (g : Distribution d) (U : Finset (Finset L)) (Ev : Finset L → Set (Distribution d))
    (F : Finset L → C(Space d, ℝ)) (A V : Finset L) (m r k : ℕ) {H₁ H₀ q : ℝ}
    (hq : 0 < q) (hrm : r ≤ m) (hmk : m ≤ k)
    (hA : (A.card : ℝ) ≤ H₁ * k) (hV : (V.card : ℝ) ≤ H₀ / q)
    (hout : ∀ Z ∈ U, addFun g (F Z) ∈ Ev Z → Z ⊆ V ∧ Z.card = m ∧ r ≤ (Z ∩ A).card) :
    ((U.filter (fun Z => addFun g (F Z) ∈ Ev Z)).card : ℝ) ≤
      2 ^ (⌈H₁ * k⌉₊) * (max 1 H₀) ^ k * q ^ (-((m : ℝ) - r)) := by
  apply shifted_output_count A V (U.filter (fun Z => addFun g (F Z) ∈ Ev Z)) m r k
    (fun Z hZ => (hout Z (Finset.mem_filter.mp hZ).1 (Finset.mem_filter.mp hZ).2).1)
    (fun Z hZ => (hout Z (Finset.mem_filter.mp hZ).1 (Finset.mem_filter.mp hZ).2).2.1)
    (fun Z hZ => (hout Z (Finset.mem_filter.mp hZ).1 (Finset.mem_filter.mp hZ).2).2.2)
    hA hV hq hrm hmk

open Classical in
/-- SV-18.21 + SV-18.22 by PR-SV-18-B2's route (replaces the two lemmas above for
completed events): a.s. per-realization ledgers give the unpinned count of the
completed output events `A`, and their Borel representatives `Ev` (null symmetric
difference `N`, a.s. constant invariance at the shifted fields) satisfy
PR-SV-18-B's `S18PinnedShiftedCountInput`. -/
theorem pinnedShiftedCount_of_ledgers_completed {d : ℕ} (hd : 2 ≤ d) {Ω ι β α : Type*}
    [MeasurableSpace Ω] [DecidableEq α] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (menu : Finset ι) (bins : Finset β) (r k : ℕ) (hk : 1 ≤ k)
    (U : ι → β → ℕ → Finset (Finset α)) (A Ev N : ι → β → ℕ → Finset α → Set (Distribution d))
    (hN : ∀ e b m Z, MeasurableSet (N e b m Z))
    (hdiff : ∀ e b m Z, symmDiff (A e b m Z) (Ev e b m Z) ⊆ N e b m Z)
    (hnull : ∀ e b m Z, P {ω | h ω ∈ N e b m Z} = 0)
    (F : ι → β → ℕ → Finset α → C(Space d, ℝ)) {M : ℝ}
    (hF : ∀ e b m Z, IsCMBounded (F e b m Z) M)
    (hinv : ∀ e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
      addConst (addFun (h ω) (F e b m Z)) c ∈ A e b m Z ↔
        addFun (h ω) (F e b m Z) ∈ A e b m Z)
    (q : β → ℝ) (active : ℕ → ℕ)
    {H₀ C c₁ b Arest δ ε : ℝ} (hCc : c₁ < C) (hb : 0 < b) (hε : ε ≤ 1)
    (hq : ∀ b' ∈ bins, 0 < q b' ∧ δ / q b' ≤ 2 * ε)
    (hsize : ∀ e b' m, ∀ Z ∈ U e b' m, Z.card = m)
    (hrk : ∀ m ∈ Finset.Icc r k, active m ≤ m)
    (hgeom : ∀ e ∈ menu, ∀ b' ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ∃ (visited : Finset α) (activeOf : Finset α → Finset α) (S : ℝ), 0 < S ∧
        (visited.card : ℝ) ≤ H₀ / q b' ∧
        ∀ Z ∈ (U e b' m).filter (fun Z => addFun (h ω) (F e b' m Z) ∈ A e b' m Z),
          Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ active m ≤ (activeOf Z).card ∧
          (C - c₁) * b * ((((U e b' m).filter (fun Z =>
              addFun (h ω) (F e b' m Z) ∈ A e b' m Z)).biUnion activeOf \
                Z).card : ℝ) * q b' * S ≤
            2 * Arest * k * q b' * S + δ * S) :
    S18PinnedShiftedCountInput P h menu bins r k U Ev F q active
      (2 ^ ⌈(1 + (2 * Arest + 2) / ((C - c₁) * b)) * k⌉₊ * max 1 H₀ ^ k) :=
  s18b2_pinned_count_of_unpinned hd hh hN hdiff hnull hF hinv
    (s18b2_unpinned_shifted_count P h menu bins r k hk U A F q active hCc hb hε hq hsize hrk
      hgeom)

end PositiveQMetric

#print axioms PositiveQMetric.pinnedShiftedCount_of_unpinned
#print axioms PositiveQMetric.unpinned_count_of_universes
#print axioms PositiveQMetric.pinnedShiftedCount_of_ledgers_completed
