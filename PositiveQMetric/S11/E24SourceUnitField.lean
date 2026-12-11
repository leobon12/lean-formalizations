import PositiveQMetric.S11.EventLocality

/-!
# The cutoff-free unit-scale input from Proposition 11.2 for the actual field

Packet PR-SV-11 round 8. `S11UnitProp112Field p` holds the template data and **Proposition 11.2 at
unit scale for the source realization of the field** (`srcField`), uniformly over cutoffs
`s ≤ s₀` (`unit_actual`): for every `q > 0` some label `θ` makes the failure probability of S11's
attachment and connector events at most `q`. Everything else is proved:

* the split factor `γ = a1 / (4 srcR)` and the cutoff ratio `s₁ = min s₀ (a1 / (4 (Rρ + 1)))` are
  chosen small against the inner template radius (`hsmall`);
* Lemma 2.9's coarse transfer (`src_fine_small_of_actual`) gives Proposition 11.2 for the fine
  field below `γ`, with labels `Θ₀ × ℕ` and constants `e^{2ξM} C₀(θ)` (`unit_small`);
* `S11UnitProp112Small.toCore` (locality) and `S11UnitProp112Core.toUnit` (measurability) give
  `S11UnitProp112`, hence `S11Prop112A` along every cutoff sequence (`s11Prop112A_of_unitField`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-- **Proposition 11.2 at unit scale for the actual source field** with S11's template data. -/
structure S11UnitProp112Field (p : Parameters) where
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
  /-- The cutoff range of Proposition 11.2 at unit scale: cutoffs `s ≤ s₀`. -/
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
  /-- Named input: **Proposition 11.2 at unit scale** for the source realization of the field,
  uniformly over the cutoffs `s ≤ s₀`. Owner: PR-SV-10. -/
  unit_actual : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∀ s : Scale, s.1 ≤ s₀ →
    srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)} ≤ qq

namespace S11UnitProp112Field

variable {p : Parameters} (U : S11UnitProp112Field p)

theorem exists_moll_radius : ∃ R : ℝ, ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ R :=
  p.ρ.1.hasCompactSupport.isCompact.isBounded.exists_norm_le

/-- A nonnegative support radius of the mollifier. -/
def Rρ (p : Parameters) : ℝ := max (exists_moll_radius (p := p)).choose 0

theorem Rρ_nonneg : 0 ≤ Rρ p := le_max_right _ _

theorem Rρ_spec : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ p := fun z hz =>
  ((exists_moll_radius (p := p)).choose_spec z hz).trans (le_max_left _ _)

theorem a1_pos : (0 : ℝ) < U.a1.1 := by exact_mod_cast U.a1.2

/-- The split factor `γ = a1 / (4 srcR)`. -/
def γ : Scale := ⟨(U.a1.1 : ℝ) / (4 * srcR p.d), div_pos U.a1_pos (by have := srcR_pos p.d; positivity)⟩

/-- The cutoff ratio `s₁ = min s₀ (a1 / (4 (Rρ + 1)))`. -/
def s₁ : ℝ := min U.s₀ ((U.a1.1 : ℝ) / (4 * (Rρ p + 1)))

theorem s₁_pos : 0 < U.s₁ :=
  lt_min U.hs₀ (div_pos U.a1_pos (by have := Rρ_nonneg (p := p); positivity))

theorem hsmall : srcR p.d * U.γ.1 + (Rρ p + 1) * U.s₁ ≤ (U.a1.1 : ℝ) / 2 := by
  have hR := srcR_pos p.d
  have hρ : 0 < Rρ p + 1 := by have := Rρ_nonneg (p := p); linarith
  have h1 : srcR p.d * U.γ.1 = (U.a1.1 : ℝ) / 4 := by
    show srcR p.d * ((U.a1.1 : ℝ) / (4 * srcR p.d)) = _
    field_simp
  have h2 : (Rρ p + 1) * U.s₁ ≤ (U.a1.1 : ℝ) / 4 := by
    have : U.s₁ ≤ (U.a1.1 : ℝ) / (4 * (Rρ p + 1)) := min_le_right _ _
    calc (Rρ p + 1) * U.s₁ ≤ (Rρ p + 1) * ((U.a1.1 : ℝ) / (4 * (Rρ p + 1))) :=
          mul_le_mul_of_nonneg_left this hρ.le
      _ = (U.a1.1 : ℝ) / 4 := by field_simp
  linarith

/-- The unit scale. -/
def unitScale : Scale := ⟨1, one_pos⟩

theorem split_unit : e24SplitScale U.γ unitScale = U.γ := Subtype.ext (mul_one _)

/-- The unit template's band and working set lie in the box `[-b1, b1]^d`. -/
theorem unit_template_subset_box :
    B_band (s11AnnularInner U.a0 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter U.b0 (s11DyadicAnnulus 0 0)) ∪
      B_band (s11AnnularInner U.a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter U.b1 (s11DyadicAnnulus 0 0)) ⊆
      (fun u => (0 : Space p.d) + unitScale.1 • u) ''
        HigherDimLFPP.Osc.box (0 : Rd p.d) (U.b1.1 : ℝ) := by
  intro y hy
  refine ⟨y, ?_, by simp [unitScale]⟩
  have hside : (((s11DyadicAnnulus (0 : Fin p.d → ℚ) 0).2.1.1 : ℚ) : ℝ) = 1 := by
    simp [s11DyadicAnnulus]
  have hb01 : (U.b0.1 : ℝ) ≤ U.b1.1 := by exact_mod_cast U.lt01.le
  have h0 : ∀ i, (ratPt (0 : Fin p.d → ℚ)) i = 0 := fun i => by simp [ratPt]
  intro i
  simp only [PiLp.zero_apply, sub_zero]
  rcases hy with h | h
  · have := (B_band_shell U.a0 U.b0 (s11DyadicAnnulus 0 0) y h).2 i
    rw [hside, mul_one] at this
    have e : (s11DyadicAnnulus (0 : Fin p.d → ℚ) 0).1 = 0 := rfl
    rw [e, h0, sub_zero] at this
    exact this.trans hb01
  · have := (B_band_shell U.a1 U.b1 (s11DyadicAnnulus 0 0) y h).2 i
    rw [hside, mul_one] at this
    have e : (s11DyadicAnnulus (0 : Fin p.d → ℚ) 0).1 = 0 := rfl
    rw [e, h0, sub_zero] at this
    exact this

/-- **Proposition 11.2 for the fine field below `γ`** (Lemma 2.9's coarse transfer). -/
theorem unit_small : ∀ qq : ℝ, 0 < qq → ∃ θ : U.Θ₀ × ℕ, ∀ s : Scale, s.1 ≤ U.s₁ →
    srcP.real {ω | srcFineAt p.d U.γ ω ∉ {h : Distribution p.d | S11EventsAt p s h
      (s11AnnularInner U.a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter U.b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner U.a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter U.b1 (s11DyadicAnnulus 0 0))) (U.menu 0 0)
      (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * U.C0 θ.1)}} ≤ qq := by
  intro qq hqq
  have hb1 : (0 : ℝ) ≤ U.b1.1 := by exact_mod_cast U.b1.2.le
  obtain ⟨θ, M, hθM⟩ := src_fine_small_of_actual p U.γ hb1 (ι := {s : Scale // s.1 ≤ U.s₁})
    (fun _ => unitScale) (fun i => i.1) (fun _ => 0)
    (fun _ => s11AnnularInner U.a0 (s11DyadicAnnulus 0 0))
    (fun _ => s11AnnularOuter U.b0 (s11DyadicAnnulus 0 0))
    (fun _ => B_band (s11AnnularInner U.a1 (s11DyadicAnnulus 0 0))
      (s11AnnularOuter U.b1 (s11DyadicAnnulus 0 0)))
    (fun _ => U.menu 0 0) (fun _ => U.unit_template_subset_box) U.C0
    (fun q hq => by
      obtain ⟨θ, hθ⟩ := U.unit_actual q hq
      exact ⟨θ, fun i => hθ i.1 (i.2.trans (min_le_left _ _))⟩) qq hqq
  refine ⟨(θ, M), fun s hs => ?_⟩
  have h := hθM ⟨s, hs⟩
  simp only [U.split_unit] at h
  exact h

/-- **`S11UnitProp112Small` from Proposition 11.2 for the actual field.** -/
def toSmall : S11UnitProp112Small p where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀ × ℕ
  C0 := fun θ => Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * U.C0 θ.1
  γ := U.γ
  s₀ := U.s₁
  hs₀ := U.s₁_pos
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  menu_covariant := U.menu_covariant
  Rρ := Rρ p
  hRρ0 := Rρ_nonneg
  hRρ := Rρ_spec
  hsmall := U.hsmall
  unit_small := U.unit_small

include U in
/-- **`S11Prop112A` along every cutoff sequence from Proposition 11.2 at unit scale.** -/
theorem s11Prop112A_of_unitField {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  U.toSmall.s11Prop112A_of_unitSmall hε

end S11UnitProp112Field

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.S11UnitProp112Field.hsmall
#print axioms PositiveQMetric.S11.S11UnitProp112Field.unit_small
#print axioms PositiveQMetric.S11.S11UnitProp112Field.toSmall
#print axioms PositiveQMetric.S11.S11UnitProp112Field.s11Prop112A_of_unitField
