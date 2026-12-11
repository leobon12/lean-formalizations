import PositiveQMetric.S11.E24SourceUnitPaper

/-!
# The compact cutoff range from flat events and oscillation tightness

Packet PR-SV-11 round 8. `S11UnitProp112Paper.range_small` (Proposition 11.2's events at cutoffs in
a compact range `[s₁, s₀]`) follows from two elementary statements:
* `flat_events`: S11's unit-template events hold for the **flat** prelimit metric (zero field) with
  one geometric constant `G`, at every cutoff;
* `osc_tight`: the oscillation of the mollified source field on the template (relative to its
  value at the centre) is tight uniformly over cutoffs in `[s₁, s₀]`.

The proof is the transfer of `s11_events_diff` from the zero distribution, with weight
`e^{ξ (h ∗ ρ_s)}`, plus unbounded constants (`C0_unbounded`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

theorem mollifiedField_zero {d : ℕ} (ρ : Mollifier d) (s : Scale) :
    mollifiedField ρ s (0 : Distribution d) = 0 := by
  ext x
  rfl

/-- **Transfer from the flat metric.** If S11's events hold for the zero distribution with
constant `G`, and the mollified field of `h` stays within `L` of its value at a point `z` on the
band and the working set, the events hold for `h` with constant `e^{2ξL} G`. -/
theorem s11_events_of_flat (p : Parameters) (s : Scale) (h : Distribution p.d)
    {inner outer : RationalCube p.d} {K : Set (Space p.d)} {F : Finset (Fin p.d → ℚ)}
    {G : ℝ≥0} {L : ℝ} (z : Space p.d)
    (hosc : ∀ x ∈ B_band inner outer ∪ K,
      |mollify p.ρ s h x - mollify p.ρ s h z| ≤ L)
    (hflat : S11EventsAt p s 0 inner outer K F G) :
    S11EventsAt p s h inner outer K F (Real.toNNReal (Real.exp (p.ξ.1 * (2 * L))) * G) := by
  have e : ∀ x, (mollifiedField p.ρ s h - mollifiedField p.ρ s 0) x = mollify p.ρ s h x := by
    intro x
    rw [mollifiedField_zero, sub_zero]
    rfl
  refine s11_events_diff p s 0 h (lo := mollify p.ρ s h z - L) (M := 2 * L)
    (fun x hx => ?_) (fun x hx => ?_) hflat
  · rw [e]
    have := hosc x (Or.inl hx)
    linarith [neg_abs_le (mollify p.ρ s h x - mollify p.ρ s h z)]
  · rw [e]
    have := hosc x (Or.inr hx)
    linarith [le_abs_self (mollify p.ρ s h x - mollify p.ρ s h z)]

/-- **Proposition 11.2 at unit scale in the paper's cutoff form**, flat events with a geometric
constant, and tightness of the mollified field's oscillation over compact cutoff ranges. -/
structure S11UnitProp112PaperFlat (p : Parameters) where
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
  /-- Named input: **Proposition 11.2 at unit scale** as SV-10.16 states it: the cutoff threshold
  `s₁` may depend on the failure level. Owner: PR-SV-10. -/
  paper_small : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : Scale, s.1 ≤ s₁ →
    srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)} ≤ qq
  /-- Unbounded constants. -/
  C0_unbounded : ∀ C : ℝ≥0, ∃ θ : Θ₀, C ≤ C0 θ
  /-- Named input: S11's unit-template events for the flat prelimit metric (zero field), with one
  geometric constant, at every cutoff. -/
  flat_events : ∃ G : ℝ≥0, ∀ s : Scale, S11EventsAt p s 0
    (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
    (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) G
  /-- Named input: the oscillation of the mollified source field on the template, relative to the
  centre, is tight uniformly over cutoffs in `[s₁, s₀]`. -/
  osc_tight : ∀ s₁ : ℝ, 0 < s₁ → ∀ qq : ℝ, 0 < qq → ∃ L : ℝ, ∀ s : Scale, s₁ ≤ s.1 → s.1 ≤ s₀ →
    srcP.real {ω | ∃ x ∈ B_band (s11AnnularInner a0 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus 0 0)) ∪
      B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b1 (s11DyadicAnnulus 0 0)),
      L < |mollify p.ρ s (srcField p.d ω) x - mollify p.ρ s (srcField p.d ω) 0|} ≤ qq

namespace S11UnitProp112PaperFlat

variable {p : Parameters} (U : S11UnitProp112PaperFlat p)

/-- **The compact cutoff range** from flat events and oscillation tightness. -/
theorem range_small : ∀ s₁ : ℝ, 0 < s₁ → ∀ qq : ℝ, 0 < qq → ∃ θ : U.Θ₀, ∀ s : Scale,
    s₁ ≤ s.1 → s.1 ≤ U.s₀ → srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner U.a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter U.b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner U.a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter U.b1 (s11DyadicAnnulus 0 0))) (U.menu 0 0) (U.C0 θ)} ≤ qq := by
  intro s₁ hs₁ qq hqq
  obtain ⟨L, hL⟩ := U.osc_tight s₁ hs₁ qq hqq
  obtain ⟨G, hG⟩ := U.flat_events
  obtain ⟨θ, hθ⟩ := U.C0_unbounded (Real.toNNReal (Real.exp (p.ξ.1 * (2 * L))) * G)
  refine ⟨θ, fun s hs hs' => le_trans (measureReal_mono fun ω hω => ?_) (hL s hs hs')⟩
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  exact hω (s11EventsAt_mono p s _ hθ (s11_events_of_flat p s _ 0 hcon (hG s)))

/-- `S11UnitProp112Paper` from the flat form. -/
def toPaper : S11UnitProp112Paper p where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀
  C0 := U.C0
  s₀ := U.s₀
  hs₀ := U.hs₀
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  menu_covariant := U.menu_covariant
  paper_small := U.paper_small
  range_small := U.range_small

include U in
/-- **`S11Prop112A` along every cutoff sequence** from the flat form. -/
theorem s11Prop112A_of_unitPaperFlat {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  U.toPaper.s11Prop112A_of_unitPaper hε

end S11UnitProp112PaperFlat

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11_events_of_flat
#print axioms PositiveQMetric.S11.S11UnitProp112PaperFlat.range_small
#print axioms PositiveQMetric.S11.S11UnitProp112PaperFlat.toPaper
#print axioms PositiveQMetric.S11.S11UnitProp112PaperFlat.s11Prop112A_of_unitPaperFlat
