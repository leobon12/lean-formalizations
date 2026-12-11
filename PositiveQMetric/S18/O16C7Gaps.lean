import PositiveQMetric.S18.C7Rev3
import PositiveQMetric.S18.EscC7
import PositiveQMetric.S18.O4BadL

/-!
# O16C7: proved glue for the assembly, and the exact places where it stops

`T18F4O16C7b` (`C7Rev3.lean:682`) asks for field 4 from the corrected recount `T18F4RecountC7b`.
This file proves the assembly's small deterministic and probabilistic links that do not depend on the
open design questions, so that the report (`planning/reports/O16C7.md`) can point at exact Lean
statements:

* `o16c7_allowed_mono`, `o16c7_allowed_of_o11`: O11C7's span event holds on the subsets allowed at
  `Hsep₁ = 2·t18MesoRadius R (c7Nν ε ν) + εR` with the sites `t18c4zR`; a survivor core's own allowed
  subsets (sites `L.z`, separation `L.Hsep`) are among them as soon as `Hsep₁ ≤ L.Hsep` and `L.z` agrees
  with `t18c4zR` on `S0`. The builder statement `T18F4O13C7b` does not expose `Hsep₁ ≤ Lc'.Hsep`
  (finding B4 of the report), so the assembly cannot make this step from the recount as typed.
* `o16c7_hbadW_of_local`: the record's `hbadW` (bound `pUp/48`, no `Ex`) for **every local** working
  predicate, from `0 < Q p` alone (O4 in `t18o4_badL_of_Q`'s form, `Ex := ∅`, budget `pUp/2`).
* `o16c7_goodLevel_of_union`: the six-way per-label budget (`escC7_label_failure_union`) puts a level
  into `t18pdbGoodLevels q₀` of the **combined** predicate `t18WorkC7 ∧ occ ∧ esc`. O4 then needs
  `T18PDbWorkingLocality` of that combined predicate; `c7OccEvent` quantifies over all geodesics and
  `c7EscEvent` reads shells up to `t18MesoRadius R (c7Nν ε ν)`, so neither is local at the label scale
  (finding B1 of the report). `o16c7_esc_of_local` is the deterministic half of the local repair.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Allowed subsets: from O11C7's separation to a core's -/

/-- **Allowed subsets are monotone in the separation** (and only the sites on `S0` matter): a subset
allowed at separation `H'` for the sites `z` is allowed at any `H ≤ H'` for sites `z'` agreeing with
`z` on `S0`. -/
theorem o16c7_allowed_mono {d : ℕ} {α : Type*} [DecidableEq α] {S0 Z : Finset α}
    {z z' : α → Space d} {H H' : ℝ} (hH : H ≤ H') (hz : ∀ i ∈ S0, z' i = z i)
    (hZ : S18AllowedSubset S0 (s18Forbidden S0 z H') Z) :
    S18AllowedSubset S0 (s18Forbidden S0 z' H) Z := by
  refine ⟨hZ.1, fun i hi j hj hne hmem => ?_⟩
  have hiS := hZ.1 hi
  simp only [s18Forbidden, Finset.mem_filter] at hmem
  obtain ⟨hjS, hlt⟩ := hmem
  rw [hz j hjS, hz i hiS] at hlt
  exact hZ.2 i hi j hj hne (by
    simp only [s18Forbidden, Finset.mem_filter]
    exact ⟨hjS, lt_of_lt_of_le hlt hH⟩)

/-- **O11C7's allowed-subset conclusion at a core's allowed subsets**: if a property holds on every
subset allowed at `Hsep₁` for the sites `t18c4zR`, it holds on every subset allowed for a core's own
sites `zc` (equal to `t18c4zR` on `S0`) and separation `Hc ≥ Hsep₁`. With `Hsep₁ :=
2·t18MesoRadius R (c7Nν ε ν) + εR` and the property `ω ∈ i11SpanEvent …` this turns
`T18SurvivorSpanEventC7A`'s conclusion into record C7d's span conjunct (`O16C7Allowed.lean`). -/
theorem o16c7_allowed_of_o11 {d : ℕ} [DecidableEq (T18C4Lab d)] {S0 : Finset (T18C4Lab d)}
    {zc : T18C4Lab d → Space d} {Hsep₁ Hc : ℝ} (P : Finset (T18C4Lab d) → Prop)
    (hO : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep₁) Z → P Z)
    (hH : Hsep₁ ≤ Hc) (hz : ∀ i ∈ S0, zc i = t18c4zR i) :
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 zc Hc) Z → P Z :=
  fun Z hZ => hO Z (o16c7_allowed_mono hH (fun i hi => (hz i hi).symm) hZ)

/-! ## §2. `hbadW` for a local working predicate -/

/-- **The record's `hbadW` for every local working predicate** (from `0 < Q p` alone):
`t18o4_badL_of_Q` at budget `pUp/2` with `Ex := ∅`. `q₀` depends only on `d, a, b`. -/
theorem o16c7_hbadW_of_local (p : Parameters) (hQ : 0 < Q p) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ Work : Distribution p.d → Space p.d → ℤ → Prop, T18PDbWorkingLocality p a b Work →
        ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
            (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R) ≤ pUp / 48 := by
  obtain ⟨q₀, hq₀, H⟩ := t18o4_badL_of_Q p hQ ha hab
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H⟩ := H D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hAUp Work hloc pUp hpUp Lcap ρ hρ => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H AUp hAUp Work hloc (pUp / 2) (by positivity) Lcap ρ hρ
  refine ⟨ε₀, hε₀, fun εMax₀ hεMax₀ ε hε R hR => ?_⟩
  have h := H (fun _ _ => ∅) εMax₀ hεMax₀
    (fun _ _ _ _ => by rw [measureReal_empty]; positivity) ε hε R hR
  rw [Set.union_empty] at h
  calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
        (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R) ≤ pUp / 2 / 24 := h
    _ = pUp / 48 := by ring

/-! ## §3. The six-way per-label budget and the combined predicate -/

/-- **The combined per-label predicate** of QAUDIT-9 §K‴3 item 4: `t18WorkC7`, O17's occupation event
at `AHo` and the escape event (E), at the label `(z, j)` (radius `64^{j+1}`). -/
def o16c7WorkAll (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO AHo : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (ν mE ε R : ℝ) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) : Prop :=
  t18WorkC7 p D E c aH aO K Θ h z j ∧ h ∈ c7OccEvent p D c K AHo z ((64 : ℝ) ^ (j + 1)) ∧
    h ∈ c7EscEvent p D c ν mE ε R z j

/-- **The six-way budget puts a level into the good levels of the combined predicate**: if at level
`j` every site's union failure `¬ t18WorkC7 ∪ occᶜ ∪ escᶜ` is `≤ q₀` (`escC7_label_failure_union`),
then `j ∈ t18pdbGoodLevels p q₀ (o16c7WorkAll …)`. This is all the per-label budget gives; O4 needs in
addition the locality `T18PDbWorkingLocality p a b (o16c7WorkAll …)` (report, finding B1). -/
theorem o16c7_goodLevel_of_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO AHo : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (ν mE ε R q₀ : ℝ) (j : ℤ)
    (hU : ∀ z : Space p.d, i11Law p (({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
      (c7OccEvent p D c K AHo z ((64 : ℝ) ^ (j + 1)))ᶜ) ∪ (c7EscEvent p D c ν mE ε R z j)ᶜ) ≤
      ENNReal.ofReal q₀) :
    j ∈ t18pdbGoodLevels p q₀ (o16c7WorkAll p D E c aH aO AHo K Θ ν mE ε R) := by
  intro z
  refine le_trans (measure_mono ?_) (hU z)
  intro h hh
  simp only [mem_ofPred_eq, o16c7WorkAll, not_and_or] at hh
  rcases hh with h1 | h2 | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

/-- **The deterministic half of a local escape event**: an escape shell found at a bounded ratio
`s ≤ B·r` (a local event at the label's scale, `r = 64^{j+1}`) is an escape shell of `c7EscEvent` as
soon as `2Br ≤ t18MesoRadius R (c7Nν ε ν)`. (The probabilistic half — the marginal at a fixed ratio
`B` below Lemma 2.9's `q₀(d, a, b)` with `b ≥ 2B·64` — is the open constants question of finding B1.) -/
theorem o16c7_esc_of_local {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ν mE ε R B : ℝ}
    {h : Distribution p.d} {z : Space p.d} {j : ℤ}
    (hB : 2 * (B * (64 : ℝ) ^ (j + 1)) ≤ t18MesoRadius R (c7Nν ε ν))
    (hloc : ∃ s : ℝ, 4 * (64 : ℝ) ^ (j + 1) ≤ s ∧ s ≤ B * (64 : ℝ) ^ (j + 1) ∧
      MiddleShellLowerCrossing (D h).toExtMetric z s
        (mE * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)) :
    h ∈ c7EscEvent p D c ν mE ε R z j := by
  obtain ⟨s, h1, h2, h3⟩ := hloc
  exact ⟨s, h1, le_trans (by linarith) hB, h3⟩

end PositiveQMetric

#print axioms PositiveQMetric.o16c7_allowed_mono
#print axioms PositiveQMetric.o16c7_allowed_of_o11
#print axioms PositiveQMetric.o16c7_hbadW_of_local
#print axioms PositiveQMetric.o16c7_goodLevel_of_union
#print axioms PositiveQMetric.o16c7_esc_of_local
