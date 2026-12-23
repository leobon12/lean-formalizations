import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindBasic

/-!
# `prop:binding`: Step 8, the path crosses a mark (`Step13`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

theorem intSetDist_le {X : ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)} {x y : Space d} (hx : x ∈ B₁) (hy : y ∈ B₂) :
    intSetDist X U B₁ B₂ ≤ intDist X U x y := by
  unfold intSetDist
  exact iInf₂_le_of_le x hx (iInf₂_le y hy)

theorem step13 : Step13 := by
  intro d hd ξ f D E hξ hD hE hf Z L Rr Lp Rp Jw B₁ B₂ F y₁ y₂ R mu e cm A₂ a₀ hmu he hcm ha₀ hLp hRp hJw hdis hL hR hZc hB₁ hB₂ hF hw hgap ap₁ ap₂ hyy h3a
    P α β hU hZ h1 h2 hAA
  have hc := hU.continuousOn hD
  have hαβ := hU.curve.1
  have hB : 0 < mu * e := mul_pos hmu he
  obtain ⟨t₂, ht₂, ht₂R, hbef⟩ := exists_first hc hRp ⟨β, right_mem_Icc.2 hαβ, hR h2⟩
  obtain ⟨t₁, ht₁, ht₁L, haft⟩ := exists_last (hc.mono (Icc_subset_Icc le_rfl ht₂.2)) hLp ⟨α, left_mem_Icc.2 ht₂.1, hL h1⟩
  have h12 : t₁ < t₂ := lt_of_le_of_ne ht₁.2 fun h' => Set.disjoint_left.1 hdis ht₁L (h' ▸ ht₂R)
  have hsub : Icc t₁ t₂ ⊆ Icc α β := Icc_subset_Icc ht₁.1 ht₂.2
  have hn : ∀ t ∈ Ioo t₁ t₂, P t ∈ Z ∧ P t ∉ Lp ∧ P t ∉ Rp := fun t ht =>
    ⟨hZ (hsub (Ioo_subset_Icc_self ht)), haft t ⟨ht.1, ht.2.le⟩, hbef t ⟨ht₁.1.trans ht.1.le, ht.2⟩⟩
  have hJ : MapsTo P (Icc t₁ t₂) Jw := mapsTo_Icc_of_Ioo h12 (hc.mono hsub) hJw fun t ht => by
    obtain ⟨g1, g2, g3⟩ := hn t ht
    rcases hZc g1 with (h' | h') | h'
    exacts [absurd h' g2, absurd h' g3, h']
  have hmu' : MapsTo P (Icc t₁ t₂) {x | mu ≤ Real.exp (-ξ * f x)} := mapsTo_Icc_of_Ioo h12 (hc.mono hsub)
    (isClosed_le continuous_const (continuous_wt hf)) fun t ht => hw _ (hn t ht).1 (hn t ht).2.1 (hn t ht).2.2
  have hU' := hU.sub ht₁.1 h12.le ht₂.2
  have hG : mu * ((1 + 2 * cm) * e) ≤ t₂ - t₁ := by
    have h3 := hU'.le_duration hf hD hmu'
    have h4 : ENNReal.ofReal ((1 + 2 * cm) * e) ≤ D.len P t₁ t₂ :=
      (hgap.trans (intSetDist_le (hB₁ ⟨hJ (left_mem_Icc.2 h12.le), ht₁L⟩) (hB₂ ⟨hJ (right_mem_Icc.2 h12.le), ht₂R⟩))).trans
        (intDist_le_len hU'.curve (hJ.mono_right hF))
    have h5 := (mul_le_mul' le_rfl h4).trans h3
    rw [← ENNReal.ofReal_mul hmu.le] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h5
  have hcm0 := hcm.1
  have hGB : mu * e + 2 * cm * (mu * e) ≤ t₂ - t₁ := by linarith
  have hcB : 0 < cm * (mu * e) := mul_pos hcm0 hB
  -- the two sides
  obtain ⟨l, hl, σ₁, hσ₁, he₁⟩ := ap₁ P α t₁ (hU.sub le_rfl ht₁.1 (h12.le.trans ht₂.2)) (hZ.mono_left (Icc_subset_Icc le_rfl (h12.le.trans ht₂.2))) h1
    (hJ (left_mem_Icc.2 h12.le)) (by linarith [ht₂.2])
  have hU₂ := (hU.sub ht₂.1 ht₂.2 le_rfl).reverse
  obtain ⟨l', hl', σ₂, hσ₂, he₂⟩ := ap₂ (fun s => P (t₂ + β - s)) t₂ β hU₂ (fun s hs => hZ ⟨by linarith [hs.2, ht₂.1], by linarith [hs.1]⟩)
    (by simpa using h2) (by simpa using hJ (right_mem_Icc.2 h12.le)) (by linarith [ht₁.1])
  refine ⟨σ₁, t₂ + β - σ₂, hσ₁.1, by linarith [hσ₁.2, hσ₂.2], by linarith [hσ₂.1], by linarith [hσ₁.2, hσ₂.2], ?_⟩
  set s₂ := t₂ + β - σ₂ with hs₂
  have hs1 := hσ₁.2; have hs2 := hσ₂.2
  have e1 : 0 ≤ a₀ + cm / 32 * (t₁ - σ₁ + mu * e) := by have := mul_nonneg hcm0.le (show 0 ≤ t₁ - σ₁ + mu * e by linarith); linarith
  have e2 : 0 ≤ a₀ + cm / 32 * (β - σ₂ + mu * e) := by have := mul_nonneg hcm0.le (show 0 ≤ β - σ₂ + mu * e by linarith); linarith
  calc intDist (discMet ξ f E) ringR (P σ₁) (P s₂)
      ≤ intDist (discMet ξ f E) ringR (P σ₁) (y₁ l) + (intDist (discMet ξ f E) ringR (y₁ l) (y₂ l') + intDist (discMet ξ f E) ringR (y₂ l') (P s₂)) :=
        (intDist_triangle _ _ _ _ _).trans (add_le_add le_rfl (intDist_triangle _ _ _ _ _))
    _ ≤ ENNReal.ofReal (a₀ + cm / 32 * (t₁ - σ₁ + mu * e)) + (ENNReal.ofReal (a₀ + mu * e) + ENNReal.ofReal (a₀ + cm / 32 * (β - σ₂ + mu * e))) :=
        add_le_add he₁ (add_le_add (hyy l hl l' hl') (by rw [intDist_comm]; exact he₂))
    _ = ENNReal.ofReal (a₀ + cm / 32 * (t₁ - σ₁ + mu * e) + ((a₀ + mu * e) + (a₀ + cm / 32 * (β - σ₂ + mu * e)))) := by
        rw [← ENNReal.ofReal_add (by linarith) e2, ← ENNReal.ofReal_add e1 (by linarith)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have hD1 : mu * e * (1 + 2 * cm) ≤ s₂ - σ₁ := by linarith
  have hD2 : (1 + cm) * (mu * e) ≤ (1 + cm) / (1 + 2 * cm) * (s₂ - σ₁) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hD1 (show 0 ≤ 1 + cm by linarith)
    linarith
  have hD3 : cm / 32 * ((t₁ - σ₁ + mu * e) + (β - σ₂ + mu * e)) ≤ cm / 16 * (s₂ - σ₁) := by
    have h3 : (t₁ - σ₁ + mu * e) + (β - σ₂ + mu * e) ≤ 2 * (s₂ - σ₁) := by linarith
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ cm / 32 by linarith)
    linarith
  rw [add_mul]
  linarith

end NonposCharge.Proofs.Bind
