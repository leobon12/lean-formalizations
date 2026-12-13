import HigherDimLQGContinuity.Routing.Leads

/-!
# Named inputs of the every-dimension Part B fork (packet RB-GEN, route R2; `blueprint/RB.md` §2, §6)

HigherDimLQGContinuity (HDLC) proves the Part B chain (`siteCert_holds`, `prop35_of`) for `d ≥ 3`. The fork in
`SmallParameterAllDim/R2/Gen/` restates it for `2 ≤ d`; the genuinely dimension-dependent inputs become hypotheses.

* `LeadsInput d`: the exact statement of `HigherDimLQGContinuity.Routing.exists_leads` (`Routing/Leads.lean:553`) with
  its `3 ≤ d` hypothesis removed (the two leads of a seed arc in a reserved box). It is the only point where the
  site-certificate chain uses `d ≥ 3` (through `exists_gp_two_chains` → `gp_core` → `exists_normal`, and through
  `exists_prelead` → Lemma 4.1′ → contractible loops). Planar Lemma 4.1′ (RB-L41) is consumed only inside
  `exists_leads`, so it is subsumed by this input. At `d = 2` RB-LEAD2 supplies it; at `d ≥ 3` it is
  `leadsInput_of_three`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)

namespace SmallParameterAllDim.R2.Gen

open HigherDimLQGContinuity HigherDimLQGContinuity.Routing
open HigherDimLQGContinuity.Topology (ArcModuli)

/-- **The two-leads input** in dimension `d`: the conclusion of `Routing.exists_leads` under its hypotheses (verbatim,
without `3 ≤ d`). -/
def LeadsInput (d : ℕ) : Prop :=
  ∀ {A α β : ℝ} (_hA : 1 ≤ A) (_hα : 0 < α) (_hα1 : α ≤ 1) (_hβ : 0 < β) (_hβ1 : β ≤ 1)
    {m : Rd d} {L : ℝ} (_hL : 0 < L) (_hL1 : L ≤ 1) (_hbox : resBox m L ⊆ closedBall 0 4)
    {u : Rd d} (_hu : ‖u‖ = 1) {ν : ℝ} {o : Rd d}
    (_hν : 0 < ν) (_hp₀ : OnGrid ν o (m - L • u)) (_hp₁ : OnGrid ν o (m + L • u))
    {γ : ℝ → Rd d} (_hγ : ArcModuli γ A α β)
    (_hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall m (L / 32)) {t₀ : ℝ} (_ht₀ : 0 < t₀)
    (_ht₀' : t₀ ≤ 1 / 6)
    (_hνN : ν ≤ gpC0 d * (leadR A α β L t₀ / (4 * √(d : ℝ))) /
      (2 * (leadN d (leadR A α β L t₀) : ℝ) + 5) ^ 3)
    (_hνr : √(d : ℝ) * ν ≤ leadR A α β L t₀),
    ∃ (n₀ n₁ : ℕ) (y₀ y₁ : ℕ → Rd d),
      IsLead m L (m - L • u) (γ 0) (Icc t₀ 1) γ (leadR A α β L t₀) ν o
        (leadN d (leadR A α β L t₀)) n₀ y₀ ∧
      IsLead m L (m + L • u) (γ 1) (Icc 0 (1 - t₀)) γ (leadR A α β L t₀) ν o
        (leadN d (leadR A α β L t₀)) n₁ y₁ ∧
      (∀ j ≤ n₀, ∀ j' ≤ n₁, y₀ j ≠ y₁ j') ∧
      (∀ j < n₀, ∀ j' < n₁, ∀ x ∈ segment ℝ (y₀ j) (y₀ (j + 1)),
        ∀ x' ∈ segment ℝ (y₁ j') (y₁ (j' + 1)), gpC1 4 * ν ^ 3 ≤ dist x x')

/-- For `d ≥ 3` the two-leads input is HDLC's `Routing.exists_leads`. -/
theorem leadsInput_of_three {d : ℕ} (hd : 3 ≤ d) : LeadsInput d := by
  intro A α β hA hα hα1 hβ hβ1 m L hL hL1 hbox u hu ν o hν hp₀ hp₁ γ hγ hγm t₀ ht₀ ht₀' hνN hνr
  exact exists_leads hd hA hα hα1 hβ hβ1 hL hL1 hbox hu hν hp₀ hp₁ hγ hγm ht₀ ht₀' hνN hνr

end SmallParameterAllDim.R2.Gen
