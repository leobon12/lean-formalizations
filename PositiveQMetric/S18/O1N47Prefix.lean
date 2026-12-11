import PositiveQMetric.S18.O1Unif
import PositiveQMetric.S18.O1Meas

/-!
# O1-N47, part 1: Lemma 13.27's finite prefix on the strictly relaxed certified set

`o1unif_at_centres` (`S18/O1Unif.lean`) turns Lemma 13.27's sequential hypothesis along capped levels **and centres**
(`O1UnifExtractCentresAt`) into the uniform clause `O1UniformAt`, but it asks the bad sets
`o1unifBad = marks ∩ scale ∖ G(Λ, κ)` to be null-measurable at **every** `(Λ, κ)`. The certificate-code argument
(`S18/O1Meas.lean`, `o1meas_certEvent_nullMeasurable`) reaches null-measurability only for the strict relaxation
`G⁺(Λ, κ) = ⋃ₙ G(Λ - 1/(n+1), κ + 1/(n+1))` (`o1measGoodPlus`), and the uniform clause is unchanged by that
relaxation (`o1meas_uniform_iff`). This file runs the finite prefix on the relaxed bad sets:

* `o1n47Bad` — `marks ∩ scale ∖ G⁺(Λ, κ)`, the set of `O1UniformPlusAt`;
* `o1n47Bad_menu_anti` — decreasing along the menu `(n+1, 1/(n+1))` (`o1meas_plus_mono`);
* `o1n47_menu_strict` — every `(Λ, κ)` with `κ > 0` is **strictly** dominated by a menu entry, so a realization
  outside the exact bad set at `(Λ, κ)` is outside the relaxed bad set at that entry (`o1n47_not_bad_of_not_unifBad`);
* **`o1n47_at_centres_plus`** — `O1UnifExtractCentresAt` (for the exact bad sets, at every `σ ≥ σR`, `β > 0`) and
  null-measurability of the relaxed bad sets at the menu give `O1UniformPlusAt`, hence `O1UniformAt`
  (`o1n47_at_centres`) and `O1BuildSlackInput` (`o1n47_buildSlack_of_extract`);
* `o1n47Bad_nullMeasurable` — the relaxed bad set is null-measurable from O1-Meas's coded input and the
  null-measurability of marks ∩ scale.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The relaxed bad set and the menu -/

/-- **The relaxed bad set**: marks ∩ scale, and not certified at any strictly better `(Λ', κ')` (the set bounded in
`O1UniformPlusAt`). -/
def o1n47Bad (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) (Λ κ : ℝ) : Set (Distribution p.d) :=
  o1slackEvent p D E c ARev b₂ G σ β z j ∩ {h | h ∉ o1measGoodPlus p D E c c₁ K₀ G.v σ j z Λ κ}

/-- The relaxed bad sets decrease along the menu `(n+1, 1/(n+1))`. -/
theorem o1n47Bad_menu_anti (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) :
    Antitone fun n : ℕ => o1n47Bad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n) := by
  intro m n hmn h ⟨hev, hng⟩
  refine ⟨hev, fun hg => hng ?_⟩
  exact o1meas_plus_mono (o1meas_good_mono p D E c c₁ K₀ G.v σ j z) _ _ _ _
    (o1unifMenuΛ_mono hmn) (o1unifMenuκ_anti hmn) hg

/-- **Strict cofinality of the menu**: every `(Λ, κ)` with `κ > 0` is strictly dominated by a menu entry. -/
theorem o1n47_menu_strict {Λ κ : ℝ} (hκ : 0 < κ) : ∃ n : ℕ, Λ < o1unifMenuΛ n ∧ o1unifMenuκ n < κ := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt Λ
  obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hκ
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · have : ((n₁ : ℕ) : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left n₁ n₂
    unfold o1unifMenuΛ
    linarith
  · exact lt_of_le_of_lt (o1unifMenuκ_anti (le_max_right n₁ n₂)) hn₂

/-- Outside the exact bad set at `(Λ, κ)` means outside the relaxed bad set at every strictly better menu entry. -/
theorem o1n47_not_bad_of_not_unifBad (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) {Λ κ : ℝ} {n : ℕ}
    (hΛ : Λ < o1unifMenuΛ n) (hκ : o1unifMenuκ n < κ) {h : Distribution p.d}
    (hh : h ∉ o1unifBad p D E c c₁ ARev b₂ G σ β z j Λ κ) :
    h ∉ o1n47Bad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n) := by
  rintro ⟨hev, hng⟩
  refine hng (o1meas_subset_goodPlus p D E c c₁ K₀ G.v σ j z hΛ hκ ?_)
  by_contra hg
  exact hh ⟨hev, hg⟩

/-! ## §2. Lemma 13.27 on the relaxed bad sets -/

/-- **The uniform clause with the relaxed certified set, from Lemma 13.27's sequential hypothesis along levels and
centres** (`O1UnifExtractCentresAt`, stated for the exact bad sets) and null-measurability of the relaxed bad sets
at the menu entries. The proof is `o1unif_at_centres`' with `G⁺` in place of `G`. -/
theorem o1n47_at_centres_plus {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (hM : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∀ n : ℕ,
        NullMeasurableSet (o1n47Bad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) (i11Law p))
    (hC : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1UnifExtractCentresAt p D E c c₁ ARev pRev b₂ η G σ β) :
    O1UniformPlusAt p D E c c₁ ARev pRev b₂ η G := by
  intro σ hσ β hβ
  have := s19_normLGFLaw_prob p
  set I := {j : ℤ // j ∈ t18pdaCapLevels p D E c ARev pRev b₂} × Space p.d
  set B : I → ℕ → Set (Distribution p.d) :=
    fun i n => o1n47Bad p D E c c₁ ARev b₂ G σ β i.2 i.1.1 (o1unifMenuΛ n) (o1unifMenuκ n) with hB
  have hanti : ∀ i, Antitone (B i) := fun i => o1n47Bad_menu_anti p D E c c₁ ARev b₂ G σ β i.2 i.1.1
  have hBm : ∀ i n, NullMeasurableSet (B i n) (i11Law p) := fun i n =>
    hM σ hσ β hβ i.1.1 i.1.2 i.2 n
  obtain ⟨n, hn⟩ := o1unif_finite_prefix (i11Law p) B hanti hBm η fun ι => by
    obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, hS⟩ :=
      hC σ hσ β hβ (fun k => (ι k).1.1) (fun k => (ι k).2) (fun k => (ι k).1.2)
    let _ : MeasurableSpace Ω := mΩ
    refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, lt_of_lt_of_le hS (measure_mono ?_)⟩
    rintro ω ⟨Λ, κ, -, hκ, K, hK⟩
    obtain ⟨m, hΛm, hκm⟩ := o1n47_menu_strict (Λ := Λ) hκ
    exact ⟨m, K, fun k hk => o1n47_not_bad_of_not_unifBad p D E c c₁ ARev b₂ G σ β _ _ hΛm hκm (hK k hk)⟩
  exact ⟨o1unifMenuΛ n, o1unifMenuκ n, o1unifMenuΛ_pos n, o1unifMenuκ_pos n,
    fun j hj z => hn (⟨j, hj⟩, z)⟩

/-- The same, in the unrelaxed form `O1UniformAt` (`o1meas_uniform_iff`). -/
theorem o1n47_at_centres {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (hM : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∀ n : ℕ,
        NullMeasurableSet (o1n47Bad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) (i11Law p))
    (hC : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1UnifExtractCentresAt p D E c c₁ ARev pRev b₂ η G σ β) :
    O1UniformAt p D E c c₁ ARev pRev b₂ η G :=
  (o1meas_uniform_iff G).2 (o1n47_at_centres_plus G hM hC)

/-- **`O1BuildSlackInput` from the sequential hypothesis over levels and centres** at one geometry (the `∃ G` form:
`o1split3_slack_of_uniform` needs one geometry per `η`). -/
theorem o1n47_buildSlack_of_extract {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (hM : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∀ n : ℕ,
        NullMeasurableSet (o1n47Bad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) (i11Law p))
    (hC : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1UnifExtractCentresAt p D E c c₁ ARev pRev b₂ η G σ β) :
    O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ :=
  o1meas_buildSlack_of_plus G (o1n47_at_centres_plus G hM hC)

/-! ## §3. Measurability of the relaxed bad sets -/

/-- **The relaxed bad set is null-measurable** once marks ∩ scale is, given O1-Meas's coded input at the level
(`o1meas_certEvent_nullMeasurable`: `G⁺` is null-measurable at every `(Λ, κ)`). -/
theorem o1n47Bad_nullMeasurable (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ)
    (z : Space p.d) (j : ℤ) (Λ κ : ℝ)
    (hev : NullMeasurableSet (o1slackEvent p D E c ARev b₂ G σ β z j) (i11Law p))
    (hcode : O1MeasCodedInput p D E c c₁ K₀ G.v σ j z) :
    NullMeasurableSet (o1n47Bad p D E c c₁ ARev b₂ G σ β z j Λ κ) (i11Law p) :=
  hev.inter ((o1meas_certEvent_nullMeasurable p D E hDpre hEpre hEB c c₁ K₀ G.v σ j z hcode).1 Λ κ).compl

end PositiveQMetric

#print axioms PositiveQMetric.o1n47Bad_menu_anti
#print axioms PositiveQMetric.o1n47_menu_strict
#print axioms PositiveQMetric.o1n47_not_bad_of_not_unifBad
#print axioms PositiveQMetric.o1n47_at_centres_plus
#print axioms PositiveQMetric.o1n47_at_centres
#print axioms PositiveQMetric.o1n47_buildSlack_of_extract
#print axioms PositiveQMetric.o1n47Bad_nullMeasurable
