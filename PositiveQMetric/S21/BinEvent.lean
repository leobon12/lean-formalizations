import PositiveQMetric.S21.VisitedFar
import PositiveQMetric.S21.LabelUpper
import PositiveQMetric.S21.BinGlue
import PositiveQMetric.S21.BinCount

/-!
# SV-21.9: the visited dyadic bin on the far event (radius `1`)

On the far visited menu-data event (`S21VisitedMenuDataFar`), the lower-range event
(sites `‖z‖_∞ ≤ 5`) and the canonical upper-range environment of the working labels
`S21UpperEnv` (all-arm success fraction `≥ 1/2` and own-region crossing about every working
site — part of the working predicate, as in the paper), the visited labels lie in one dyadic
bin with `v₀ (log ε⁻¹)^{-2} ≤ N q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- **The canonical upper-range environment of the working labels** at radius `1`: about every
working site `z` (`Work z j`, `‖z‖_∞ ≤ 5`) at every level `j ∈ W`, at least half of the geometric annuli between `3·64^j` and `ρ'/λ` carry
the all-arm event (coefficient `κ/C`), and the canonical own-region crossing bound holds. -/
def S21UpperEnv (p : Parameters) (E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (C κ lam a ρ' : ℝ) (W : Set ℤ) : Prop :=
  ∀ j ∈ W, ∀ z : Space p.d, cubicalRadius z ≤ 5 → Work z j →
    ∃ (good : ℕ → Bool) (buffer : ℕ → Set (Space p.d)),
      (∀ k, good k → AllArmAnnulus E
        (HigherDimLFPP.DGZ.cbox z (3 * (64 : ℝ) ^ j *
          lam ^ (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℤ) - k)))
        (HigherDimLFPP.DGZ.obox z (lam * (3 * (64 : ℝ) ^ j *
          lam ^ (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℤ) - k))))
        (buffer k) (cappedConstraint (0 : Space p.d) 1) (κ / C)) ∧
      (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℝ) / 2 ≤
        (((Finset.range (⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1)).filter
          (fun k => good k)).card : ℝ)) ∧
      (∀ x y : Space p.d, cubicalRadius (x - z) ≤ (64 : ℝ) ^ j / 2 →
        3 * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y))

/-- **SV-21.9's visited bin on the far event.** -/
theorem s21_bin_of_far_event (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η ℓ₀ AH θ₀ : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space p.d)}
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    (hvmd : S21VisitedMenuDataFar D E (fun r z => s21Unit p r z g) Work 1 C (s21Unit p 1 0 g) η ℓ₀
      AH ρm J V₁ V₂ U₁ U₂ M₁ M₂) :
    ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      ∃ n ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
        7 * ℓ₀ / (48 * AH) / (2 * ((2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) /
          Real.log 2 + 2)) / (Real.log ε⁻¹) ^ 2 ≤
        ((F.filter (fun i => ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
          s21Unit p 1 0 g)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
        ∀ i ∈ F, ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = n →
          (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
          s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g := by
  obtain ⟨q₁, hq₁, q₂, hq₂, L, Q, hL1, hL2, hQ0, hQL, hgeo, hunit, hcont, hfar, F, hF1, hF2, hF3,
    hF4⟩ := hvmd
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hL0 : 0 ≤ L := le_trans (by positivity) hL1
  have hε1 : ε ≤ 1 := hεe.trans (by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
  have hερ : ε ≤ ρm := by nlinarith
  set q := κ / (C - C / 2 + κ) with hqdef
  have hq0 : 0 < q := div_pos hκ (by linarith)
  have hq1 : q ≤ 1 := by rw [hqdef, div_le_one (by linarith)]; linarith
  set θ := Real.log q⁻¹ / (2 * Real.log lam) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (Real.log_nonneg (one_le_inv₀ hq0 |>.mpr hq1))
    (by have := Real.log_pos hlam; positivity)
  refine ⟨F, hF1, ?_⟩
  -- each visited label: window level, site in `‖·‖_∞ ≤ 5`, upper end
  have hlab : ∀ i ∈ F, i.1 ∈ HigherDimLQGMetric.scaleWin ε 1 ∧ cubicalRadius i.2 ≤ 5 ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hjW := hJ (hF1 i hi).1
    have hr0 : (0 : ℝ) < (64 : ℝ) ^ i.1 := zpow_pos (by norm_num) _
    have hrε : (64 : ℝ) ^ i.1 ≤ ε := by have := hjW.2; linarith
    obtain ⟨t, ht, hgoodT, hzt⟩ := hF4 i hi
    have hQt : cubicalRadius ((Q t : Space p.d)) ≤ 4 := by
      have h := (Q t).2.2; rw [sub_zero] at h; linarith
    have hz5 : cubicalRadius i.2 ≤ 5 := by
      have h1 := s21_cubicalRadius_sub_le' (Q t : Space p.d) ((Q t : Space p.d) - i.2)
      rw [show (Q t : Space p.d) - ((Q t : Space p.d) - i.2) = i.2 by abel] at h1
      have : (64 : ℝ) ^ i.1 / 2 ≤ 1 := by linarith
      linarith
    refine ⟨hjW, hz5, ?_⟩
    obtain ⟨good, buffer, hsucc, hdens, hcrossE⟩ := henv i.1 (hF1 i hi).1 i.2 hz5 (hF1 i hi).2
    have hcrossD := s21_cross_of_canonical D E i.2 hC hCE hcrossE
    have hup := s21_label_upper_of_far D E (cappedConstraint (0 : Space p.d) 1) Q
      (ε := κ) (a := a / C) (sz := s21Unit p ((64 : ℝ) ^ i.1) i.2 g) (ρ' := ρm) (ρ₁ := ρm)
      hC hκ hlam hr0 hCE hgeo.1 hunit hcont ht hgoodT i.2 hzt
      (by nlinarith) (by linarith)
      (by have := (hfar t ht).1; linarith) (by have := (hfar t ht).2; linarith)
      good buffer hsucc hcrossD hdens
    have hb := s21_upper_ratio_bound (a := a / C) (s := s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
      (S := s21Unit p 1 0 g) (AH := AH) (q := q) (ρ' := ρm) (ρ₁ := ρm) (θ := θ)
      (by positivity) hq0 hθ0 (by linarith) le_rfl hr0 hrε hL2 hL0 hup
    calc s21Unit p ((64 : ℝ) ^ i.1) i.2 g
        ≤ AH / (a / C * q) * (3 / ρm) ^ θ * ε ^ θ * s21Unit p 1 0 g := hb
      _ ≤ ε ^ θ₀ * s21Unit p 1 0 g := mul_le_mul_of_nonneg_right habsorb hS.le
  have hmass : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g ≤
      ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g := by
    refine le_trans ?_ hF3.le
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  obtain ⟨n, hn, hv, hbin⟩ := s21_visited_bin_of_events_B p hQ hε hεe hθ₀
    (by positivity : 0 < 7 * ℓ₀ / (48 * AH))
    hlow F (fun i hi => (hlab i hi).1) (fun i hi => (hlab i hi).2.1) (fun i hi => (hlab i hi).2.2) hmass
  exact ⟨n, hn, hv, hbin⟩

/-- `s21_bin_of_far_event` with bins `(n, j)` (dyadic unit × radius class): the visited labels of
one radius class carry the mass bound — the shape of SV-21.18's `hout` with `V ⊆ U(n, j)`. -/
theorem s21_class_bin_of_far_event (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η ℓ₀ AH θ₀ : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space p.d)}
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    (hvmd : S21VisitedMenuDataFar D E (fun r z => s21Unit p r z g) Work 1 C (s21Unit p 1 0 g) η ℓ₀
      AH ρm J V₁ V₂ U₁ U₂ M₁ M₂) :
    ∀ hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite,
    ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      ∃ b ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ hWfin.toFinset,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g *
          ((s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ
            hWfin.toFinset).card : ℝ)) ≤
          ((F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
            s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        ∀ i ∈ F, ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
            s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b →
          (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
          s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g := by
  intro hWfin
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  obtain ⟨q₁, hq₁, q₂, hq₂, L, Q, hL1, hL2, hQ0, hQL, hgeo, hunit, hcont, hfar, F, hF1, hF2, hF3,
    hF4⟩ := hvmd
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hL0 : 0 ≤ L := le_trans (by positivity) hL1
  have hε1 : ε ≤ 1 := hεe.trans (by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
  have hερ : ε ≤ ρm := by nlinarith
  set q := κ / (C - C / 2 + κ) with hqdef
  have hq0 : 0 < q := div_pos hκ (by linarith)
  have hq1 : q ≤ 1 := by rw [hqdef, div_le_one (by linarith)]; linarith
  set θ := Real.log q⁻¹ / (2 * Real.log lam) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (Real.log_nonneg (one_le_inv₀ hq0 |>.mpr hq1))
    (by have := Real.log_pos hlam; positivity)
  refine ⟨F, hF1, ?_⟩
  -- each visited label: window level, site in `‖·‖_∞ ≤ 5`, upper end
  have hlab : ∀ i ∈ F, i.1 ∈ HigherDimLQGMetric.scaleWin ε 1 ∧ cubicalRadius i.2 ≤ 5 ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hjW := hJ (hF1 i hi).1
    have hr0 : (0 : ℝ) < (64 : ℝ) ^ i.1 := zpow_pos (by norm_num) _
    have hrε : (64 : ℝ) ^ i.1 ≤ ε := by have := hjW.2; linarith
    obtain ⟨t, ht, hgoodT, hzt⟩ := hF4 i hi
    have hQt : cubicalRadius ((Q t : Space p.d)) ≤ 4 := by
      have h := (Q t).2.2; rw [sub_zero] at h; linarith
    have hz5 : cubicalRadius i.2 ≤ 5 := by
      have h1 := s21_cubicalRadius_sub_le' (Q t : Space p.d) ((Q t : Space p.d) - i.2)
      rw [show (Q t : Space p.d) - ((Q t : Space p.d) - i.2) = i.2 by abel] at h1
      have : (64 : ℝ) ^ i.1 / 2 ≤ 1 := by linarith
      linarith
    refine ⟨hjW, hz5, ?_⟩
    obtain ⟨good, buffer, hsucc, hdens, hcrossE⟩ := henv i.1 (hF1 i hi).1 i.2 hz5 (hF1 i hi).2
    have hcrossD := s21_cross_of_canonical D E i.2 hC hCE hcrossE
    have hup := s21_label_upper_of_far D E (cappedConstraint (0 : Space p.d) 1) Q
      (ε := κ) (a := a / C) (sz := s21Unit p ((64 : ℝ) ^ i.1) i.2 g) (ρ' := ρm) (ρ₁ := ρm)
      hC hκ hlam hr0 hCE hgeo.1 hunit hcont ht hgoodT i.2 hzt
      (by nlinarith) (by linarith)
      (by have := (hfar t ht).1; linarith) (by have := (hfar t ht).2; linarith)
      good buffer hsucc hcrossD hdens
    have hb := s21_upper_ratio_bound (a := a / C) (s := s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
      (S := s21Unit p 1 0 g) (AH := AH) (q := q) (ρ' := ρm) (ρ₁ := ρm) (θ := θ)
      (by positivity) hq0 hθ0 (by linarith) le_rfl hr0 hrε hL2 hL0 hup
    calc s21Unit p ((64 : ℝ) ^ i.1) i.2 g
        ≤ AH / (a / C * q) * (3 / ρm) ^ θ * ε ^ θ * s21Unit p 1 0 g := hb
      _ ≤ ε ^ θ₀ * s21Unit p 1 0 g := mul_le_mul_of_nonneg_right habsorb hS.le
  have hmass : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g ≤
      ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g := by
    refine le_trans ?_ hF3.le
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hε1' : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd0 : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
  have hrange : ∀ i ∈ F, ε ^ B₀ * s21Unit p 1 0 g ≤
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hw := (hlab i hi).1
    have hlow2 : ε ^ 2 ≤ (64 : ℝ) ^ i.1 := by simpa using hw.1
    have hupp : (64 : ℝ) ^ i.1 ≤ ε * 1 := hw.2
    exact ⟨s21_lower_ratio_of_event_B p hQ hε hlow hlow2 (by linarith) (hlab i hi).2.1,
      (hlab i hi).2.2⟩
  obtain ⟨b, hb, hv, hbin⟩ := s21_visited_class_bin F (fun i => s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
    hS (by positivity : 0 < 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g) hε hε1'
    hB₀0 hθ₀ hWfin.toFinset
    (fun i hi => (Set.Finite.mem_toFinset hWfin).mpr (hlab i hi).1) hrange hmass
  exact ⟨b, hb, hv, hbin⟩

/-- The class bin for an explicitly given label family (the data of the far menu event). -/
theorem s21_class_bin_of_labels (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm ℓ₀ AH θ₀ : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    {L : ℝ} (Qp : ℝ → cappedConstraint (0 : Space p.d) 1)
    (hL1 : ℓ₀ * s21Unit p 1 0 g ≤ L) (hL2 : L ≤ AH * s21Unit p 1 0 g)
    (hgeo : ConstrainedGeodesic D (cappedConstraint 0 1) Qp 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (Qp t : Space p.d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Qp t : Space p.d)) (Icc 0 L))
    (hfar : ∀ t ∈ Icc (L / 4) (3 * L / 4),
      2 * ρm * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp 0 : Space p.d)) ∧
      2 * ρm * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp L : Space p.d)))
    (F : Finset (ℤ × Space p.d)) (hF1 : ∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1)
    (hF3 : 7 * L / (48 * AH) < ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
    (hF4 : ∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4),
      S21GoodTime E (cappedConstraint (0 : Space p.d) 1) Qp L C (C / 2) t ∧
      cubicalRadius ((Qp t : Space p.d) - i.2) < (64 : ℝ) ^ i.1 / 2) :
    ∀ hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite,
      ∃ b ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ hWfin.toFinset,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g *
          ((s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ
            hWfin.toFinset).card : ℝ)) ≤
          ((F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
            s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        ∀ i ∈ F, ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
            s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b →
          (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
          s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g := by
  intro hWfin
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hL0 : 0 ≤ L := le_trans (by positivity) hL1
  have hε1 : ε ≤ 1 := hεe.trans (by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
  have hερ : ε ≤ ρm := by nlinarith
  set q := κ / (C - C / 2 + κ) with hqdef
  have hq0 : 0 < q := div_pos hκ (by linarith)
  have hq1 : q ≤ 1 := by rw [hqdef, div_le_one (by linarith)]; linarith
  set θ := Real.log q⁻¹ / (2 * Real.log lam) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (Real.log_nonneg (one_le_inv₀ hq0 |>.mpr hq1))
    (by have := Real.log_pos hlam; positivity)
  -- each visited label: window level, site in `‖·‖_∞ ≤ 5`, upper end
  have hlab : ∀ i ∈ F, i.1 ∈ HigherDimLQGMetric.scaleWin ε 1 ∧ cubicalRadius i.2 ≤ 5 ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hjW := hJ (hF1 i hi).1
    have hr0 : (0 : ℝ) < (64 : ℝ) ^ i.1 := zpow_pos (by norm_num) _
    have hrε : (64 : ℝ) ^ i.1 ≤ ε := by have := hjW.2; linarith
    obtain ⟨t, ht, hgoodT, hzt⟩ := hF4 i hi
    have hQt : cubicalRadius ((Qp t : Space p.d)) ≤ 4 := by
      have h := (Qp t).2.2; rw [sub_zero] at h; linarith
    have hz5 : cubicalRadius i.2 ≤ 5 := by
      have h1 := s21_cubicalRadius_sub_le' (Qp t : Space p.d) ((Qp t : Space p.d) - i.2)
      rw [show (Qp t : Space p.d) - ((Qp t : Space p.d) - i.2) = i.2 by abel] at h1
      have : (64 : ℝ) ^ i.1 / 2 ≤ 1 := by linarith
      linarith
    refine ⟨hjW, hz5, ?_⟩
    obtain ⟨good, buffer, hsucc, hdens, hcrossE⟩ := henv i.1 (hF1 i hi).1 i.2 hz5 (hF1 i hi).2
    have hcrossD := s21_cross_of_canonical D E i.2 hC hCE hcrossE
    have hup := s21_label_upper_of_far D E (cappedConstraint (0 : Space p.d) 1) Qp
      (ε := κ) (a := a / C) (sz := s21Unit p ((64 : ℝ) ^ i.1) i.2 g) (ρ' := ρm) (ρ₁ := ρm)
      hC hκ hlam hr0 hCE hgeo.1 hunit hcont ht hgoodT i.2 hzt
      (by nlinarith) (by linarith)
      (by have := (hfar t ht).1; linarith) (by have := (hfar t ht).2; linarith)
      good buffer hsucc hcrossD hdens
    have hb := s21_upper_ratio_bound (a := a / C) (s := s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
      (S := s21Unit p 1 0 g) (AH := AH) (q := q) (ρ' := ρm) (ρ₁ := ρm) (θ := θ)
      (by positivity) hq0 hθ0 (by linarith) le_rfl hr0 hrε hL2 hL0 hup
    calc s21Unit p ((64 : ℝ) ^ i.1) i.2 g
        ≤ AH / (a / C * q) * (3 / ρm) ^ θ * ε ^ θ * s21Unit p 1 0 g := hb
      _ ≤ ε ^ θ₀ * s21Unit p 1 0 g := mul_le_mul_of_nonneg_right habsorb hS.le
  have hmass : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g ≤
      ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g := by
    refine le_trans ?_ hF3.le
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hε1' : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd0 : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
  have hrange : ∀ i ∈ F, ε ^ B₀ * s21Unit p 1 0 g ≤
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hw := (hlab i hi).1
    have hlow2 : ε ^ 2 ≤ (64 : ℝ) ^ i.1 := by simpa using hw.1
    have hupp : (64 : ℝ) ^ i.1 ≤ ε * 1 := hw.2
    exact ⟨s21_lower_ratio_of_event_B p hQ hε hlow hlow2 (by linarith) (hlab i hi).2.1,
      (hlab i hi).2.2⟩
  obtain ⟨b, hb, hv, hbin⟩ := s21_visited_class_bin F (fun i => s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
    hS (by positivity : 0 < 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g) hε hε1'
    hB₀0 hθ₀ hWfin.toFinset
    (fun i hi => (Set.Finite.mem_toFinset hWfin).mpr (hlab i hi).1) hrange hmass
  exact ⟨b, hb, hv, hbin⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_bin_of_far_event
#print axioms PositiveQMetric.s21_class_bin_of_far_event
#print axioms PositiveQMetric.s21_class_bin_of_labels

namespace PositiveQMetric

/-- **Merging failure sets** (the `htransfer`/`hbad` shape of SV-21.18 with the bin-carrying
event): if `W ⊆ B ∪ V` with `P.real B ≤ p₀`, `P Lo ≤ η₁` and `P Upᶜ ≤ η₂`, then
`W ⊆ (B ∪ Lo ∪ Upᶜ) ∪ (V ∩ Loᶜ ∩ Up)` and the merged failure has real probability
`≤ p₀ + η₁ + η₂`. -/
theorem s21_merge_failures {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {W B V Lo Up : Set Ω} {p₀ η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hW : W ⊆ B ∪ V) (hB : P.real B ≤ p₀) (hLo : P Lo ≤ ENNReal.ofReal η₁)
    (hUp : P Upᶜ ≤ ENNReal.ofReal η₂) :
    W ⊆ (B ∪ Lo ∪ Upᶜ) ∪ (V ∩ Loᶜ ∩ Up) ∧ P.real (B ∪ Lo ∪ Upᶜ) ≤ p₀ + η₁ + η₂ := by
  refine ⟨fun ω hω => ?_, ?_⟩
  · rcases hW hω with hb | hv
    · exact Or.inl (Or.inl (Or.inl hb))
    · by_cases hlo : ω ∈ Lo
      · exact Or.inl (Or.inl (Or.inr hlo))
      by_cases hup : ω ∈ Up
      · exact Or.inr ⟨⟨hv, hlo⟩, hup⟩
      · exact Or.inl (Or.inr hup)
  · have h1 : P.real (B ∪ Lo ∪ Upᶜ) ≤ P.real B + P.real Lo + P.real Upᶜ :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    have h2 : P.real Lo ≤ η₁ := ENNReal.toReal_le_of_le_ofReal hη₁ hLo
    have h3 : P.real Upᶜ ≤ η₂ := ENNReal.toReal_le_of_le_ofReal hη₂ hUp
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_merge_failures

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- **`S21UpperEnv` holds by construction** for the working predicate refined by the upper-range
events: `Work' z j := Work z j ∧ (upper-range events about z at level j)`. -/
theorem s21_upperEnv_of_refined (p : Parameters) (E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (C κ lam a ρ' : ℝ) (W : Set ℤ) :
    S21UpperEnv p E g (fun z j => Work z j ∧
      ∃ (good : ℕ → Bool) (buffer : ℕ → Set (Space p.d)),
        (∀ k, good k → AllArmAnnulus E
          (HigherDimLFPP.DGZ.cbox z (3 * (64 : ℝ) ^ j *
            lam ^ (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℤ) - k)))
          (HigherDimLFPP.DGZ.obox z (lam * (3 * (64 : ℝ) ^ j *
            lam ^ (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℤ) - k))))
          (buffer k) (cappedConstraint (0 : Space p.d) 1) (κ / C)) ∧
        (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℝ) / 2 ≤
          (((Finset.range (⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1)).filter
            (fun k => good k)).card : ℝ)) ∧
        (∀ x y : Space p.d, cubicalRadius (x - z) ≤ (64 : ℝ) ^ j / 2 →
          3 * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
          ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y)))
      C κ lam a ρ' W :=
  fun _ _ _ _ hw => hw.2

end PositiveQMetric

#print axioms PositiveQMetric.s21_upperEnv_of_refined

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- **SV-21.9 → SV-21.18 at one scale `ε`** (radius `1`): from the transfer inclusion into
the far menu-data event (`s21_transfer_fields`), the lower-range bound and the working-site
upper environment, near-maximal capped witnesses lie, outside real probability `p₀ + η`, in the
event on which the visited labels form a dyadic bin with the `v_ε` bound. -/
theorem s21_bin_transfer (p : Parameters) (hQ : 0 ≤ Q p) (D E : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η' ℓ₀ AH θ₀ p₀ η u : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space p.d)}
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hη : 0 ≤ η)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d,
        cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (henv : ∀ g, S21UpperEnv p (E g).toExtMetric g (Work g) C κ lam a ρm J)
    {B : Set (Distribution p.d)} (hB : (normLGFLaw p.d).real B ≤ p₀)
    (hW : {g | CappedWitness (D g).toExtMetric (E g).toExtMetric 0 1 u (s21Unit p 1 0 g) AH} ⊆
      B ∪ {g | S21VisitedMenuDataFar (D g).toExtMetric (E g).toExtMetric (fun r z => s21Unit p r z g)
        (Work g) 1 C (s21Unit p 1 0 g) η' ℓ₀ AH ρm J V₁ V₂ U₁ U₂ M₁ M₂}) :
    ∃ bad : Set (Distribution p.d), (normLGFLaw p.d).real bad ≤ p₀ + η ∧
      {g | CappedWitness (D g).toExtMetric (E g).toExtMetric 0 1 u (s21Unit p 1 0 g) AH} ⊆
        bad ∪ {g | ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work g i.2 i.1) ∧
          ∃ n ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
            7 * ℓ₀ / (48 * AH) / (2 * ((2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) /
              Real.log 2 + 2)) / (Real.log ε⁻¹) ^ 2 ≤
            ((F.filter (fun i => ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
              s21Unit p 1 0 g)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
            ∀ i ∈ F, ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = n →
              (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
              s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g} := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set Lo := {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
  set Cm := {g : Distribution p.d | ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y)}
  have hCm : normLGFLaw p.d Cmᶜ ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]; exact ae_iff.mp hCE
  obtain ⟨hincl, hprob⟩ := s21_merge_failures (normLGFLaw p.d) hη le_rfl hW hB hlow hCm
  refine ⟨B ∪ Lo ∪ Cmᶜ, by linarith, fun g hg => ?_⟩
  rcases hincl hg with hb | ⟨⟨hv, hlo⟩, hcm⟩
  · exact Or.inl hb
  · right
    exact s21_bin_of_far_event p hQ (D g).toExtMetric (E g).toExtMetric g (Work g) J hC hε hεe hκ
      hlam ha hℓ₀ hAH hθ₀ hcm hJ hρm habsorb hlo (henv g) hv

/-- `s21_bin_transfer` with class bins `(n, j)`. -/
theorem s21_class_bin_transfer (p : Parameters) (hQ : 0 ≤ Q p) (D E : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η' ℓ₀ AH θ₀ p₀ η u : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space p.d)}
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hη : 0 ≤ η)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d,
        cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (henv : ∀ g, S21UpperEnv p (E g).toExtMetric g (Work g) C κ lam a ρm J)
    {B : Set (Distribution p.d)} (hB : (normLGFLaw p.d).real B ≤ p₀)
    (hW : {g | CappedWitness (D g).toExtMetric (E g).toExtMetric 0 1 u (s21Unit p 1 0 g) AH} ⊆
      B ∪ {g | S21VisitedMenuDataFar (D g).toExtMetric (E g).toExtMetric (fun r z => s21Unit p r z g)
        (Work g) 1 C (s21Unit p 1 0 g) η' ℓ₀ AH ρm J V₁ V₂ U₁ U₂ M₁ M₂}) :
    ∀ hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite,
    ∃ bad : Set (Distribution p.d), (normLGFLaw p.d).real bad ≤ p₀ + η ∧
      {g | CappedWitness (D g).toExtMetric (E g).toExtMetric 0 1 u (s21Unit p 1 0 g) AH} ⊆
        bad ∪ {g | ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work g i.2 i.1) ∧
          ∃ b ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ hWfin.toFinset,
            7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g *
              ((s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ
                hWfin.toFinset).card : ℝ)) ≤
              ((F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
                s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
            ∀ i ∈ F, ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
                s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b →
              (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
              s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g} := by
  intro hWfin
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set Lo := {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
  set Cm := {g : Distribution p.d | ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y)}
  have hCm : normLGFLaw p.d Cmᶜ ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]; exact ae_iff.mp hCE
  obtain ⟨hincl, hprob⟩ := s21_merge_failures (normLGFLaw p.d) hη le_rfl hW hB hlow hCm
  refine ⟨B ∪ Lo ∪ Cmᶜ, by linarith, fun g hg => ?_⟩
  rcases hincl hg with hb | ⟨⟨hv, hlo⟩, hcm⟩
  · exact Or.inl hb
  · right
    exact s21_class_bin_of_far_event p hQ (D g).toExtMetric (E g).toExtMetric g (Work g) J hC hε hεe
      hκ hlam ha hℓ₀ hAH hθ₀ hcm hJ hρm habsorb hlo (henv g) hv hWfin

end PositiveQMetric

#print axioms PositiveQMetric.s21_bin_transfer
#print axioms PositiveQMetric.s21_class_bin_transfer

namespace PositiveQMetric

/-- **The side conditions of `s21_bin_transfer` hold for all small `ε`** (with `θ₀ = θ/2`,
`θ = log q⁻¹/(2 log λ)`, `q = κ/(C/2+κ)`). -/
theorem s21_bin_constants_small {C κ lam a ρm AH : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hρm : 0 < ρm) (hAH : 0 < AH) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ε ≤ Real.exp (-1) ∧ 3 * ε * lam ≤ ρm ∧
      AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤
      ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) := by
  set q := κ / (C - C / 2 + κ) with hq
  have hq0 : 0 < q := div_pos hκ (by linarith)
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; linarith
  have hl : 0 < Real.log lam := Real.log_pos hlam
  set θ := Real.log q⁻¹ / (2 * Real.log lam) with hθ
  have hθ0 : 0 < θ := div_pos (Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)) (by positivity)
  obtain ⟨ε₁, hε₁, habs⟩ := s21_eps_pow_absorb hθ0
    (by positivity : (0 : ℝ) ≤ AH / (a / C * q) * (3 / ρm) ^ θ)
  refine ⟨min ε₁ (min (Real.exp (-1)) (ρm / (3 * lam))), lt_min hε₁ (lt_min (Real.exp_pos _)
    (by positivity)), fun ε hε hεε => ⟨?_, ?_, ?_⟩⟩
  · exact (hεε.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  · have h := hεε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  · exact habs ε hε (hεε.trans_le (min_le_left _ _))

end PositiveQMetric

#print axioms PositiveQMetric.s21_bin_constants_small

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- **Composability check**: the per-scale output of `s21_transfer_fields` (radius `1`, actual
unit, menus `W₁ ε`, `W₂ ε`, accuracy `ε^b/16`) feeds `s21_bin_transfer` directly. -/
theorem s21_bin_transfer_of_fields (p : Parameters) (hQ : 0 ≤ Q p) (D E : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C ε κ lam a ρm ℓ₀ AH θ₀ p₀ η u b : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hη : 0 ≤ η)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d,
        cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (henv : ∀ g, S21UpperEnv p (E g).toExtMetric g (Work g) C κ lam a ρm J)
    (hfields : ∃ B : Set (Distribution p.d), (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (D g).toExtMetric (E g).toExtMetric 0 1 u
        ((fun R g => s21Unit p R 0 g) 1 g) AH} ⊆
        B ∪ {g | S21VisitedMenuDataFar (D g).toExtMetric (E g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C ((fun R g => s21Unit p R 0 g) 1 g)
          (ε ^ b / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
          (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))}) :
    ∃ bad : Set (Distribution p.d), (normLGFLaw p.d).real bad ≤ p₀ + η ∧
      {g | CappedWitness (D g).toExtMetric (E g).toExtMetric 0 1 u (s21Unit p 1 0 g) AH} ⊆
        bad ∪ {g | ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work g i.2 i.1) ∧
          ∃ n ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
            7 * ℓ₀ / (48 * AH) / (2 * ((2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) /
              Real.log 2 + 2)) / (Real.log ε⁻¹) ^ 2 ≤
            ((F.filter (fun i => ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
              s21Unit p 1 0 g)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
            ∀ i ∈ F, ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = n →
              (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
              s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g} := by
  obtain ⟨B, hB, hW⟩ := hfields
  exact s21_bin_transfer p hQ D E Work J hC hε hεe hκ hlam ha hℓ₀ hAH hθ₀ hη hCE hJ hρm habsorb
    hlow henv hB hW

end PositiveQMetric

#print axioms PositiveQMetric.s21_bin_transfer_of_fields
