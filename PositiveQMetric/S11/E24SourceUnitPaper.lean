import PositiveQMetric.S11.E24SourceUnitField

/-!
# Proposition 11.2 in the paper's cutoff form, plus a compact cutoff range

Packet PR-SV-11 round 8. SV-10.16 gives, for every failure level `q`, a label `θ` and a threshold
`s₁(q) > 0` such that the unit-template events fail with probability `≤ q` at every cutoff
`s ≤ s₁(q)` (`paper_small`). `S11Prop112A` has one first allowed index `nmin m` for all labels, so
S11 needs a single cutoff range `s ≤ s₀` for every `q` (`S11UnitProp112Field.unit_actual`). The
difference is the compact range `[s₁, s₀]` (`range_small`). There the mollified field is smooth at
a fixed positive scale, and the events hold with a large constant once its oscillation on the
template is bounded.

`S11UnitProp112Paper.toField` combines the two with labels `Θ₀ × Θ₀` and constants
`max (C0 θ₁) (C0 θ₂)` (monotonicity of S11's events in the constant: `s11EventsAt_mono`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-- S11's events are monotone in the constant. -/
theorem s11EventsAt_mono (p : Parameters) (ε : Scale) (h : Distribution p.d)
    {inner outer : RationalCube p.d} {K : Set (Space p.d)} {F : Finset (Fin p.d → ℚ)}
    {C C' : ℝ≥0} (hCC' : C ≤ C') (hev : S11EventsAt p ε h inner outer K F C) :
    S11EventsAt p ε h inner outer K F C' :=
  s11_events_of_slack p ε h fun δ hδ =>
    ⟨C, by have : (C : ℝ) ≤ C' := by exact_mod_cast hCC'
           linarith, hev⟩

/-- **Proposition 11.2 at unit scale in the paper's cutoff form**, plus the compact cutoff range. -/
structure S11UnitProp112Paper (p : Parameters) where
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
  /-- Named input: **the compact cutoff range** `[s₁, s₀]`, for every `s₁ > 0`. -/
  range_small : ∀ s₁ : ℝ, 0 < s₁ → ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∀ s : Scale, s₁ ≤ s.1 →
    s.1 ≤ s₀ → srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)} ≤ qq

namespace S11UnitProp112Paper

variable {p : Parameters} (U : S11UnitProp112Paper p)

/-- **`S11UnitProp112Field` from the paper's form and the compact cutoff range.** -/
def toField : S11UnitProp112Field p where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀ × U.Θ₀
  C0 := fun θ => max (U.C0 θ.1) (U.C0 θ.2)
  s₀ := U.s₀
  hs₀ := U.hs₀
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  menu_covariant := U.menu_covariant
  unit_actual := by
    intro qq hqq
    obtain ⟨θ₁, s₁, hs₁, h₁⟩ := U.paper_small qq hqq
    obtain ⟨θ₂, h₂⟩ := U.range_small s₁ hs₁ qq hqq
    refine ⟨(θ₁, θ₂), fun s hs => ?_⟩
    rcases le_or_gt s.1 s₁ with hle | hlt
    · refine le_trans (measureReal_mono fun ω hω => ?_) (h₁ s hle)
      exact fun hev => hω (s11EventsAt_mono p s _ (le_max_left _ _) hev)
    · refine le_trans (measureReal_mono fun ω hω => ?_) (h₂ s hlt.le hs)
      exact fun hev => hω (s11EventsAt_mono p s _ (le_max_right _ _) hev)

include U in
/-- **`S11Prop112A` along every cutoff sequence** from the paper's form of Proposition 11.2 and
the compact cutoff range. -/
theorem s11Prop112A_of_unitPaper {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  U.toField.s11Prop112A_of_unitField hε

end S11UnitProp112Paper

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11EventsAt_mono
#print axioms PositiveQMetric.S11.S11UnitProp112Paper.toField
#print axioms PositiveQMetric.S11.S11UnitProp112Paper.s11Prop112A_of_unitPaper
