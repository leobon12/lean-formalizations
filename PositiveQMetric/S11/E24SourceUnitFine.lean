import PositiveQMetric.S11.OscTight

/-!
# Proposition 11.2 at unit scale for the fine field, in the paper's form

Packet PR-SV-11 round 8. PR-SV-10's Proposition 11.2 (`s10br_proposition_11_2`) concerns a fine
field: an `IsFineVersion` below a fixed scale. This file moves `S11UnitProp112PaperMin`'s input
from the actual source field to the source model's fine field below `γ` (`srcFineAt`).

* `src_coarse_tail`: Markov's bound for E-24's coarse supremum, uniform over cutoff, scale and centre
  (`e24_coarse_uniform_mean`).
* `src_actual_fail_subset`: for one cutoff, actual failure with `e^{4ξM} C₀` lies in fine failure
  with `C₀` or in a coarse supremum `≥ M` (`src_events_transfer`).
* `S11UnitProp112PaperFine`: template data plus `paper_fine`, Proposition 11.2 at unit scale for
  the fine field below `γ`, in SV-10.16's cutoff form. Then `toPaperMin` (labels `Θ₀ × ℕ`) and
  `s11Prop112A_of_unitPaperFine`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-- **Markov's bound for the coarse supremum**, uniform over cutoff, scale and centre. -/
theorem src_coarse_tail (p : Parameters) (γ : Scale) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r ε : Scale) (z : Space p.d) (M : ℝ),
      M * srcP.real {ω | M ≤ ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
        |srcE24Coarse p.d (e24SplitScale γ r) p.ρ ε z (z + r.1 • (u : Rd p.d)) ω|} ≤ C := by
  obtain ⟨C, hC, hmean⟩ := e24_coarse_uniform_mean (srcKernel p.d) γ hR
  refine ⟨C, hC, fun r ε z M => ?_⟩
  have hG := srcE24Coarse_isCoarseIncrement p.d (e24SplitScale γ r) p.ρ ε z
  obtain ⟨hint, hle⟩ := hmean srcP (srcW p.d) (srcW_spec p.d) r (mollLaw p.ρ ε) z _ hG
  have hS0 : ∀ ω, 0 ≤ ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
      |srcE24Coarse p.d (e24SplitScale γ r) p.ρ ε z (z + r.1 • (u : Rd p.d)) ω| :=
    fun ω => Real.iSup_nonneg fun u => abs_nonneg _
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS0) hint M).trans hle

/-- **Fine to actual, one cutoff.** Actual failure with `e^{4ξM} C₀` lies in fine failure with
`C₀` or in a coarse supremum `≥ M`. -/
theorem src_actual_fail_subset (p : Parameters) (c ε r : Scale) {R : ℝ} (hR : 0 ≤ R)
    (z : Space p.d) {inner outer : RationalCube p.d} {K : Set (Space p.d)}
    {F : Finset (Fin p.d → ℚ)} {C0 : ℝ≥0} (M : ℝ)
    (hsub : B_band inner outer ∪ K ⊆
      (fun u => z + r.1 • u) '' HigherDimLFPP.Osc.box (0 : Rd p.d) R) :
    {ω | ¬ S11EventsAt p ε (srcField p.d ω) inner outer K F
        (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (2 * M)))) * C0)} ⊆
      {ω | ¬ S11EventsAt p ε (srcFineAt p.d c ω) inner outer K F C0} ∪
        {ω | M ≤ ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
          |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω|} := by
  intro ω hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hcon
  have hG := srcE24Coarse_isCoarseIncrement p.d c p.ρ ε z
  have hbdd : BddAbove (range fun u : HigherDimLFPP.Osc.box (0 : Rd p.d) R =>
      |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω|) := by
    have : CompactSpace (HigherDimLFPP.Osc.box (0 : Rd p.d) R) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 R)
    have hc : Continuous fun u : HigherDimLFPP.Osc.box (0 : Rd p.d) R =>
        |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω| :=
      ((hG.1 ω).comp ((continuous_const (y := z)).add
        ((continuous_const (y := r.1)).smul continuous_subtype_val))).abs
    exact (isCompact_range hc).bddAbove
  have hle : ∀ u : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
      |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω| ≤ M :=
    fun u => (le_ciSup hbdd u).trans hcon.2.le
  refine hω (src_events_transfer p c ε r hR z ω hsub (fun u v => ?_) hcon.1)
  calc _ ≤ |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω| +
        |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (v : Rd p.d)) ω| := abs_sub _ _
    _ ≤ M + M := add_le_add (hle u) (hle v)
    _ = 2 * M := by ring

/-- The unit template lies in the unit box of radius `b1`. -/
theorem unit_bands_subset_box {d : ℕ} {a1 a0 b0 b1 : {r : ℚ // 0 < r}} (h01 : b0.1 ≤ b1.1) :
    B_band (s11AnnularInner a0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) ∪
      B_band (s11AnnularInner a1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) ⊆
      (fun u => (0 : Space d) + (⟨1, one_pos⟩ : Scale).1 • u) ''
        HigherDimLFPP.Osc.box (0 : Rd d) (b1.1 : ℝ) := by
  have h01' : (b0.1 : ℝ) ≤ b1.1 := by exact_mod_cast h01
  intro x hx
  have hb : ∀ k, |x k| ≤ (b1.1 : ℝ) := by
    rcases hx with hx | hx
    · exact fun k => ((mem_unit_band.1 hx).1 k).trans h01'
    · exact (mem_unit_band.1 hx).1
  refine ⟨x, fun k => ?_, by simp⟩
  simpa using hb k

/-- **Proposition 11.2 at unit scale for the fine field, paper form.** The template data of
`S11UnitProp112PaperMin`, a split scale `γ`, and `paper_fine`: Proposition 11.2 at unit scale, in
SV-10.16's cutoff form, for the source model's fine field below `γ` (`srcFineAt`). Owner:
PR-SV-10. -/
structure S11UnitProp112PaperFine (p : Parameters) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  Θ₀ : Type
  C0 : Θ₀ → ℝ≥0
  /-- S11's cutoff range at unit scale: cutoffs `s ≤ s₀`. -/
  s₀ : ℝ
  hs₀ : 0 < s₀
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (ratPt v) (ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  /-- Covariant menus: the menu at `(q, m)` contains the scaled, translated unit menu. -/
  menu_covariant : ∀ q m, ∀ v ∈ menu 0 0, ∃ w ∈ menu q m,
    (dyScale m).1 • ratPt v + ratPt q = ratPt w
  /-- Template condition: the unit menu meets the working set. -/
  menu_meets : ∃ q ∈ menu 0 0, ratPt q ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
    (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))
  /-- The split scale of the fine field. -/
  γ : Scale
  /-- Named input: **Proposition 11.2 at unit scale for the fine field below `γ`**, in SV-10.16's
  cutoff form (the threshold `s₁` may depend on the failure level). Owner: PR-SV-10. -/
  paper_fine : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : Scale, s.1 ≤ s₁ →
    srcP.real {ω | ¬ S11EventsAt p s (srcFineAt p.d (e24SplitScale γ ⟨1, one_pos⟩) ω)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)} ≤ qq

namespace S11UnitProp112PaperFine

variable {p : Parameters} (U : S11UnitProp112PaperFine p)

/-- The actual field's paper form, with labels `Θ₀ × ℕ` and constants `e^{4ξM} C0 θ`. -/
theorem paper_small : ∀ qq : ℝ, 0 < qq → ∃ θ : U.Θ₀ × ℕ, ∃ s₁ : ℝ, 0 < s₁ ∧
    ∀ s : Scale, s.1 ≤ s₁ →
    srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner U.a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter U.b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner U.a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter U.b1 (s11DyadicAnnulus 0 0))) (U.menu 0 0)
      (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (2 * (θ.2 : ℝ))))) * U.C0 θ.1)} ≤ qq := by
  intro qq hqq
  have hR : (0 : ℝ) ≤ (U.b1.1 : ℝ) := by exact_mod_cast U.b1.2.le
  obtain ⟨C, hC, htail⟩ := src_coarse_tail p U.γ hR
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / qq)
  obtain ⟨θ, s₁, hs₁, h⟩ := U.paper_fine (qq / 2) (by positivity)
  refine ⟨(θ, M), s₁, hs₁, fun s hs => ?_⟩
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM' : 2 * C < (M : ℝ) * qq := by rwa [div_lt_iff₀ hqq] at hM
  have ht := htail ⟨1, one_pos⟩ s 0 M
  have hsmall : srcP.real {ω | (M : ℝ) ≤ ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d) (U.b1.1 : ℝ),
      |srcE24Coarse p.d (e24SplitScale U.γ ⟨1, one_pos⟩) p.ρ s 0
        (0 + (⟨1, one_pos⟩ : Scale).1 • (u : Rd p.d)) ω|} ≤ qq / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hMpos]
  calc _ ≤ _ := measureReal_mono (src_actual_fail_subset p (e24SplitScale U.γ ⟨1, one_pos⟩) s
        ⟨1, one_pos⟩ hR 0 (C0 := U.C0 θ) (M : ℝ) (unit_bands_subset_box U.lt01.le))
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ qq / 2 + qq / 2 := add_le_add (h s hs) hsmall
    _ = qq := by ring

/-- `S11UnitProp112PaperMin` from the fine-field form. -/
def toPaperMin : S11UnitProp112PaperMin p where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀ × ℕ
  C0 := fun θ => Real.toNNReal (Real.exp (p.ξ.1 * (2 * (2 * (θ.2 : ℝ))))) * U.C0 θ.1
  s₀ := U.s₀
  hs₀ := U.hs₀
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  menu_covariant := U.menu_covariant
  menu_meets := U.menu_meets
  paper_small := U.paper_small

include U in
/-- **`S11Prop112A` along every cutoff sequence** from Proposition 11.2 at unit scale for the fine
field, in the paper's form. -/
theorem s11Prop112A_of_unitPaperFine {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  U.toPaperMin.s11Prop112A_of_unitPaperMin hε

end S11UnitProp112PaperFine

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.src_coarse_tail
#print axioms PositiveQMetric.S11.src_actual_fail_subset
#print axioms PositiveQMetric.S11.unit_bands_subset_box
#print axioms PositiveQMetric.S11.S11UnitProp112PaperFine.paper_small
#print axioms PositiveQMetric.S11.S11UnitProp112PaperFine.toPaperMin
#print axioms PositiveQMetric.S11.S11UnitProp112PaperFine.s11Prop112A_of_unitPaperFine
