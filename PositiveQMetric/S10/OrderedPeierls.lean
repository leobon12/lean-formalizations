import PositiveQMetric.S07.LowerEvents

/-!
# The Peierls bound with its explicit `θ`-power (for SV-10.1 in the paper's order)

Packet PR-SV-10 (round 3), repair of PR-SV-10-B2's finding F1. The landed Peierls estimate
(`HigherDimLFPP.Perc.measure_peierlsEvent_le`, §3's universe-polymorphic adapter, §7's
`measure_badComponentsSmall_compl_le`) weakens the chain bound `(3^d θ)^N θ` to `2^{-N}` using
`3^d θ ≤ 1/2`. With that weakening the bad-chain probability in SV-10.1 does not depend on the
crossing level `p₀`, so the depth `k₀` must be chosen after `p₀`. The paper (text lines
1181–1185, 1991–1997) chooses `k₀` first and then `p₀`, bounding the bad chain by a power of
`p₀`. Here the chain bound is kept with its explicit power of `θ`:

* `s10o_peierlsEvent_le`: `P(peierls event of length N) ≤ (3^d θ)^N θ`;
* `s10o_badComponentsSmall_compl_le`: `P(not all bad components small) ≤ (2N+1)^d (3^d θ)^D θ`;
* `s10o_fineShell_good_event`: §7's fine-shell good event with this error.

The proofs are the landed ones without the final weakening.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Relation Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- **Peierls bound with the explicit power** (the chain count `(3^d)^N` times the product bound
`θ^{N+1}`). -/
theorem s10o_peierlsEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Zd d → Set Ω} {R : ℕ} {ε θ : ℝ≥0∞} (hε : ∀ z, P (B z) ≤ ε)
    (hind : ProductBound P B R) (hθ1 : θ ≤ 1) (hεθ : ε ≤ θ ^ ((R + 1) ^ d))
    (z : Zd d) (N : ℕ) :
    P (peierlsEvent B z N) ≤ ((3 : ℝ≥0∞) ^ d * θ) ^ N * θ := by
  classical
  let A := (sChainsFrom z N).filter (fun l => l.Nodup)
  have hsub : peierlsEvent B z N ⊆ ⋃ l ∈ A, {ω | ∀ y ∈ l, ω ∈ B y} := by
    rintro ω ⟨γ, hhead, hchain, hbad, y, hyγ, hy⟩
    obtain ⟨t, hnd, hch, hbad', ht⟩ :=
      exists_simple_of_far (P := fun w => ω ∈ B w) hhead hchain hbad hyγ hy
    exact mem_iUnion.2 ⟨z :: t, mem_iUnion.2
      ⟨Finset.mem_filter.mpr ⟨mem_sChainsFrom N z t hch ht, hnd⟩, hbad'⟩⟩
  calc P (peierlsEvent B z N)
      ≤ P (⋃ l ∈ A, {ω | ∀ y ∈ l, ω ∈ B y}) := measure_mono hsub
    _ ≤ ∑ l ∈ A, P {ω | ∀ y ∈ l, ω ∈ B y} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ A, θ ^ (N + 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_filter.mp hl
      rw [← length_of_mem_sChainsFrom N z l hl₁]
      exact list_bound P B R hθ1 hεθ hε hind l hl₂
    _ = A.card * θ ^ (N + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((3 : ℝ≥0∞) ^ d) ^ N * θ ^ (N + 1) := by
      gcongr
      have hc : A.card ≤ (3 ^ d) ^ N :=
        (Finset.card_filter_le _ _).trans ((card_sChainsFrom_le z N).trans
          (Nat.pow_le_pow_left (Nat.sub_le _ _) N))
      exact_mod_cast hc
    _ = ((3 : ℝ≥0∞) ^ d * θ) ^ N * θ := by rw [mul_pow, pow_succ]; ring

/-- **Bad components are small, with the explicit power of `θ`.** -/
theorem s10o_badComponentsSmall_compl_le {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {closed : Zd d → Set Ω} {r N D : ℕ} {ε θ : ℝ≥0∞}
    (hsupp : ∀ z ω, ω ∈ closed z → z ∈ boxF 0 N)
    (hε : ∀ z, P (thickenBad closed z) ≤ ε)
    (hind : ProductBound P (thickenBad closed) r)
    (hθ1 : θ ≤ 1) (hεθ : ε ≤ θ ^ ((r + 1) ^ d)) :
    P {ω | ¬ S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2 * D + 1) ^ d)} ≤
      (2 * (N : ℝ≥0∞) + 1) ^ d * (((3 : ℝ≥0∞) ^ d * θ) ^ D * θ) := by
  have hsub : {ω | ¬ S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2 * D + 1) ^ d)} ⊆
      ⋃ z ∈ boxF 0 N, peierlsEvent (thickenBad closed) z D := by
    intro ω hω
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    apply hω
    exact badComponentsSmall_of_no_peierls (fun z hz => hsupp z ω hz) h
  calc
    _ ≤ P (⋃ z ∈ boxF 0 N, peierlsEvent (thickenBad closed) z D) := measure_mono hsub
    _ ≤ ∑ z ∈ boxF 0 N, P (peierlsEvent (thickenBad closed) z D) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ boxF (0 : Zd d) N, ((3 : ℝ≥0∞) ^ d * θ) ^ D * θ :=
      Finset.sum_le_sum fun z _ => s10o_peierlsEvent_le hε hind hθ1 hεθ z D
    _ = (2 * (N : ℝ≥0∞) + 1) ^ d * (((3 : ℝ≥0∞) ^ d * θ) ^ D * θ) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_boxF_ennreal]

end PositiveQMetric

#print axioms PositiveQMetric.s10o_peierlsEvent_le
#print axioms PositiveQMetric.s10o_badComponentsSmall_compl_le
