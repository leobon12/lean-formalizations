import PositiveQMetric.S21.TransferFields
import PositiveQMetric.S21.BinEvent

/-!
# SV-21.9 → SV-21.18: the visited bin data for `hout`

On the far menu-data event (menus `ratPt '' W₁`, `ratPt '' W₂`), with the lower-range event,
the working-site upper environment and grid-supported working labels, there are a menu
pair `e ∈ W₁ × W₂`, a class bin `b = (n, j) ∈ s21Bins`, and a site set `V ⊆ U(b)` with
`v₀ (log ε⁻¹)^{-2} ≤ |V| 2^{-n}` — the first conjunct of SV-21.18's `hout` — together with
the endpoint problem, its minimizer and the visited labels (`S21VisitedBinData`), the data
on which SV-21.10–.13 build the output map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- **The visited bin data** of one realization: the endpoint problem of the menu pair `e`
(endpoint sets of the canonical metric), a unit-speed constrained competitor geodesic between
them of length in `[ℓ₀S, A_H S]`, and working labels with pairwise disjoint visit intervals
whose sites in the class bin `b` form `V`. -/
def S21VisitedBinData (p : Parameters) (D E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (η ℓ₀ AH : ℝ) (J : Set ℤ) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : ℕ × ℤ) (V : Finset (Space p.d)) : Prop :=
  ∃ (L : ℝ) (Qp : ℝ → cappedConstraint (0 : Space p.d) 1),
    ℓ₀ * s21Unit p 1 0 g ≤ L ∧ L ≤ AH * s21Unit p 1 0 g ∧
    (Qp 0 : Space p.d) ∈ s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g) ∧
    (Qp L : Space p.d) ∈ s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g) ∧
    ConstrainedGeodesic D (cappedConstraint 0 1) Qp 0 L ∧
    HasUnitSpeedOn (D.pt ∘ fun t => (Qp t : Space p.d)) (Icc 0 L) ∧
    ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      V = (F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
        s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).image Prod.snd

theorem s21Bins_eq {B₀ θ₀ ε : ℝ} (hε : 0 < ε) :
    s21Bins B₀ θ₀ ε = s21DyadicBins B₀ θ₀ ε ×ˢ
      (HigherDimLQGMetric.s4c_scaleWin_finite hε one_pos).toFinset := by
  simp only [s21Bins, s21WinFinset, dif_pos hε]

/-- **The `hout` data on the far event.** -/
theorem s21_visited_bin_data (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η ℓ₀ AH θ₀ CB : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : Finset (Fin p.d → ℚ))
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hCB : 0 < CB)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    (hgrid : ∀ z j, Work z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    (hcount : ((s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card : ℝ) ≤
      CB * (Real.log ε⁻¹) ^ (2 : ℕ))
    (hvmd : S21VisitedMenuDataFar D E (fun r z => s21Unit p r z g) Work 1 C (s21Unit p 1 0 g) η ℓ₀
      AH ρm J V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ : Set (Fin p.d → ℚ)))
      (HigherDimLFPP.ratPt '' (W₂ : Set (Fin p.d → ℚ)))) :
    ∃ e ∈ W₁ ×ˢ W₂, ∃ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
      ∃ V ⊆ s21BinUniverse p.d b,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) /
            (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        S21VisitedBinData p D E g Work η ℓ₀ AH J V₁ V₂ U₁ U₂ e b V := by
  classical
  obtain ⟨q₁, hq₁, q₂, hq₂, L, Qp, hL1, hL2, hQ0, hQL, hgeo, hunit, hcont, hfar, F, hF1, hF2, hF3,
    hF4⟩ := hvmd
  obtain ⟨v₁, hv₁, rfl⟩ := hq₁
  obtain ⟨v₂, hv₂, rfl⟩ := hq₂
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε one_pos
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hε1 : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  obtain ⟨b, hb, hvb, -⟩ := s21_class_bin_of_labels p hQ D E g Work J hC hε hεe hκ hlam ha hℓ₀ hAH
    hθ₀ hCE hJ hρm habsorb hlow henv Qp hL1 hL2 hgeo hunit hcont hfar F hF1 hF3 hF4 hWfin
  rw [← s21Bins_eq hε] at hb hvb
  set cls : ℤ × Space p.d → ℕ × ℤ := fun i => (⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
    s21Unit p 1 0 g)⁻¹⌉₊, i.1) with hcls
  set V := (F.filter (fun i => cls i = b)).image Prod.snd with hV
  have hVcard : V.card = (F.filter (fun i => cls i = b)).card :=
    s21_class_sites_card F cls (fun _ => rfl) b
  refine ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, b, hb, V, ?_, ?_,
    ⟨L, Qp, hL1, hL2, hQ0, hQL, hgeo, hunit, F, hF1, hF2, rfl⟩⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
    have h2 : i.1 = b.2 := by rw [← hib]
    have := hgrid i.2 i.1 (hF1 i hiF).2
    simp only [s21BinUniverse]
    rw [← h2]; exact this
  · have hnb : 0 < (s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card :=
      Finset.card_pos.mpr ⟨b, hb⟩
    rw [hVcard]
    exact s21_class_v_bound (by positivity) hS hCB hε hε1 hnb hcount hvb

end PositiveQMetric

#print axioms PositiveQMetric.s21Bins_eq
#print axioms PositiveQMetric.s21_visited_bin_data
