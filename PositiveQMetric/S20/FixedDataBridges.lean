import PositiveQMetric.S20.DepthAssembly
import PositiveQMetric.S20.AttachmentMenu

/-!
# SV-20.14 and SV-20.15 outputs as fields of the fixed data of SV-20.16

Proof of Proposition 13.42, paper p. 92, text lines 4859–4887 (SV-20.14, SV-20.15). This
file checks that the outputs of the two proved steps have exactly the form of the
corresponding fields of `S20FixedData` (`DepthAssembly.lean`).

* The four crossing pairs of `S20BracketData`/`S20FixedData` (gap, collector, outer and
  inner exit strips) are pairs of sup-norm spheres. These are compact and disjoint for
  distinct radii (`s20_isCompact_sphere`, `s20_sphere_disjoint`), so
  `exists_baseline_and_local_quantiles` (SV-20.15) applies to the family `s20CrossIn`,
  `s20CrossOut`. On its event, `s20_fixed_crossing_fields` gives the four crossing fields
  `hgap hcoll hout hin`. The collector span cap `S20LocalQuantiles.spanCap` with
  collector `{r ≤ ρc}`, `W = s20W d` and ratio `csh` is literally the field `hspan`.
* `s20_exists_menu_field`: the finite rational menu of SV-20.14
  (`exists_attachment_menu_for_crossing_curves`), with `band = attachmentBand d`, gives the
  field `hmenu` together with menu points that are nonsingular and lie in the band.
* `s20_baseline_fields`: the baseline weight of SV-20.15 (`w₀ = 1` off its compact carrier)
  gives the fields `hw₀supp` and `hw₀sh`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Closed sup-norm balls are compact. -/
theorem s20_isCompact_radLe (r : ℝ) : IsCompact {x : Space d | s20Rad x ≤ r} := by
  have heq : {x : Space d | s20Rad x ≤ r} =
      WithLp.toLp 2 '' Metric.closedBall (0 : Fin d → ℝ) r := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, by simpa [Metric.mem_closedBall, dist_zero_right, s20Rad] using hx,
        WithLp.toLp_ofLp 2 x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [s20Rad, Metric.mem_closedBall, dist_zero_right] using hy
  rw [heq]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_toLp _ _)

/-- Sup-norm spheres are compact. -/
theorem s20_isCompact_sphere (r : ℝ) : IsCompact {x : Space d | s20Rad x = r} :=
  (s20_isCompact_radLe r).of_isClosed_subset
    (isClosed_eq (continuous_s20Rad d) continuous_const) (fun _ hx => le_of_eq hx)

/-- Sup-norm spheres of distinct radii are disjoint. -/
theorem s20_sphere_disjoint {r r' : ℝ} (h : r ≠ r') :
    Disjoint {x : Space d | s20Rad x = r} {x : Space d | s20Rad x = r'} :=
  Set.disjoint_left.mpr fun _ hx hy => h (hx.symm.trans hy)

/-- The inner spheres of the four crossing pairs: gap `r₀`, collector `ρe`, outer exit
`e₁`, inner exit `i₂`. -/
def s20CrossIn (r₀ ρe e₁ i₂ : ℝ) : Fin 4 → Set (Space d) :=
  ![{x | s20Rad x = r₀}, {x | s20Rad x = ρe}, {x | s20Rad x = e₁}, {x | s20Rad x = i₂}]

/-- The outer spheres of the four crossing pairs: `g₁`, `ρc`, `e₂`, `i₁`. -/
def s20CrossOut (g₁ ρc e₂ i₁ : ℝ) : Fin 4 → Set (Space d) :=
  ![{x | s20Rad x = g₁}, {x | s20Rad x = ρc}, {x | s20Rad x = e₂}, {x | s20Rad x = i₁}]

theorem s20_crossIn_compact (r₀ ρe e₁ i₂ : ℝ) (i : Fin 4) :
    IsCompact (s20CrossIn (d := d) r₀ ρe e₁ i₂ i) := by
  fin_cases i <;> exact s20_isCompact_sphere _

theorem s20_crossOut_compact (g₁ ρc e₂ i₁ : ℝ) (i : Fin 4) :
    IsCompact (s20CrossOut (d := d) g₁ ρc e₂ i₁ i) := by
  fin_cases i <;> exact s20_isCompact_sphere _

/-- The four crossing pairs are disjoint when the radii in each pair differ. -/
theorem s20_cross_disjoint {r₀ ρe e₁ i₂ g₁ ρc e₂ i₁ : ℝ} (h0 : r₀ ≠ g₁) (h1 : ρe ≠ ρc)
    (h2 : e₁ ≠ e₂) (h3 : i₂ ≠ i₁) (i : Fin 4) :
    Disjoint (s20CrossIn (d := d) r₀ ρe e₁ i₂ i) (s20CrossOut g₁ ρc e₂ i₁ i) := by
  fin_cases i
  · exact s20_sphere_disjoint h0
  · exact s20_sphere_disjoint h1
  · exact s20_sphere_disjoint h2
  · exact s20_sphere_disjoint h3

/-- SV-20.15 → SV-20.16: on the quantile event of `exists_baseline_and_local_quantiles`
applied to the four sphere pairs, the four crossing fields of `S20FixedData` hold with
`agap acoll aout ain = lower 0, lower 1, lower 2, lower 3`, and the span cap is the field
`hspan` with collector `{r ≤ ρc}`, `W = s20W d` and ratio `csh`. -/
theorem s20_fixed_crossing_fields {E D : ExtMetric (Space d)}
    {r₀ ρe e₁ i₂ g₁ ρc e₂ i₁ : ℝ} {lower : Fin 4 → ℝ} {shells ends : Set (Space d)}
    {csh A : ℝ}
    (hq : S20LocalQuantiles E D (s20CrossIn r₀ ρe e₁ i₂) (s20CrossOut g₁ ρc e₂ i₁) lower
      {x | s20Rad x ≤ ρc} (s20W d) shells ends csh A) :
    (∀ x y, s20Rad x = r₀ → s20Rad y = g₁ → ENNReal.ofReal (lower 0) ≤ D (x, y)) ∧
    (∀ x y, s20Rad x = ρe → s20Rad y = ρc → ENNReal.ofReal (lower 1) ≤ D (x, y)) ∧
    (∀ x y, s20Rad x = e₁ → s20Rad y = e₂ → ENNReal.ofReal (lower 2) ≤ D (x, y)) ∧
    (∀ x y, s20Rad x = i₂ → s20Rad y = i₁ → ENNReal.ofReal (lower 3) ≤ D (x, y)) ∧
    (∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → IsFiniteMeasure μ → NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        D.len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ {x | s20Rad x ≤ ρc}) ∧
            ∃ ha : P a ∈ s20W d, ∃ ht : P t ∈ s20W d,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal (s20W d) (⟨P a, ha⟩, ⟨P t, ht⟩) <
              ENNReal.ofReal csh * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ {x | s20Rad x ≤ ρc} →
          P t ∈ {x | s20Rad x ≤ ρc} → μ (Icc s t) ≤ ENNReal.ofReal A) :=
  ⟨fun x y hx hy => hq.crossing 0 x hx y hy, fun x y hx hy => hq.crossing 1 x hx y hy,
    fun x y hx hy => hq.crossing 2 x hx y hy, fun x y hx hy => hq.crossing 3 x hx y hy,
    hq.spanCap⟩

/-- SV-20.14 → SV-20.16: the finite rational attachment menu gives the field `hmenu` of
`S20FixedData` for `band = attachmentBand d`, with finitely many nonsingular menu points
in the band. -/
theorem s20_exists_menu_field (E : LSCMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    (M : ℝ) {η₀ r₀ r₁ : ℝ} (hη₀ : 0 < η₀)
    (hr₀ : (13 : ℝ) / 5 < r₀) (hr₀₁ : r₀ < r₁) (hr₁ : r₁ < (14 : ℝ) / 5) :
    ∃ menu : Set (Space d), menu.Finite ∧ menu ⊆ attachmentBand d ∧
      (∀ q ∈ menu, E.toExtMetric.Nonsingular q) ∧
      ∀ (Q : ℝ → Space d) (a b : ℝ), E.toExtMetric.IsCurve Q a b →
        MapsTo Q (Icc a b) (attachmentBand d) →
        E.toExtMetric.len Q a b ≤ ENNReal.ofReal M →
        (∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s20Rad (Q s) = r₀ ∧ s20Rad (Q t) = r₁) →
        ∃ u ∈ Icc a b, ∃ q ∈ menu, ∃ hu : Q u ∈ attachmentBand d,
          ∃ hq : q ∈ attachmentBand d,
            E.toExtMetric.internal (attachmentBand d) (⟨Q u, hu⟩, ⟨q, hq⟩) <
              ENNReal.ofReal η₀ := by
  obtain ⟨ports, hports, hmenu⟩ := exists_attachment_menu_for_crossing_curves E hdensity
    hgerm M.toNNReal hη₀ hr₀ hr₀₁ hr₁
  refine ⟨(fun q => HigherDimLFPP.ratPt q) '' (ports : Set (Fin d → ℚ)),
    (ports.finite_toSet.image _), ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hports q hq).1
  · rintro _ ⟨q, hq, rfl⟩
    exact (hports q hq).2
  · intro Q a b hQ hQb hlen hcross
    obtain ⟨u, hu, q, hq, huB, hqB, hacc⟩ := hmenu Q a b hQ hQb hlen hcross
    exact ⟨u, hu, _, ⟨q, hq, rfl⟩, huB, hqB, hacc⟩

/-- SV-20.15 → SV-20.16: the baseline weight of `s20_exists_baseline_weight`
(`w₀ = 1` off the compact carrier `G`) has `tsupport (w₀ - 1) ⊆ G` and equals one on any
set of shells disjoint from `G`. These are the fields `hw₀supp` and `hw₀sh`. -/
theorem s20_baseline_fields {w₀ : Space d → ℝ} {G shells : Set (Space d)} (hG : IsClosed G)
    (hout : ∀ x ∉ G, w₀ x = 1) (hsh : Disjoint shells G) :
    tsupport (fun x => w₀ x - 1) ⊆ G ∧ ∀ x ∈ shells, w₀ x = 1 := by
  refine ⟨closure_minimal (fun x hx => ?_) hG, fun x hx => hout x (disjoint_left.mp hsh hx)⟩
  by_contra hxG
  exact hx (by simp [hout x hxG])

#print axioms s20_isCompact_sphere
#print axioms s20_fixed_crossing_fields
#print axioms s20_exists_menu_field
#print axioms s20_baseline_fields

end PositiveQMetric
