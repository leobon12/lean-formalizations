import NonposCharge.Proofs.S09LocC

/-!
# Lemma 9.2 (`lem:locreg`): paths of a locally regular metric

`locallyRegular_paths` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem weylMet_eq {D : ExtMetric (Space d)} {w : Space d → ℝ} (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) :
    weylMet D w = D.weighted w hw hpos := by
  rw [weylMet, dite_eq_left ⟨hw, hpos⟩]

theorem weylMet_isLocallyRegular {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) : IsLocallyRegular (weylMet D w) := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos]
  exact weyl_isLocallyRegular hD hw hpos _

theorem weylMet_curve_iff {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (P : ℝ → Space d) (a b : ℝ) :
    ((weylMet D w).IsCurve P a b ∧ (weylMet D w).len P a b ≠ ∞) ↔ (D.IsCurve P a b ∧ D.len P a b ≠ ∞) := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos]
  constructor
  · rintro ⟨⟨hab, h1⟩, h2⟩
    have h := (D.rectifiable_weighted_iff w (hw.comp hD.continuous_val) hpos hab).1 ⟨h1, h2⟩
    exact ⟨⟨hab, h.1⟩, h.2⟩
  · rintro ⟨⟨hab, h1⟩, h2⟩
    have h := (D.rectifiable_weighted_iff w (hw.comp hD.continuous_val) hpos hab).2 ⟨h1, h2⟩
    exact ⟨⟨hab, h.1⟩, h.2⟩

theorem weylMet_len {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (P : ℝ → Space d) (a b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) :
    (weylMet D w).len P a b = arcIntegral D w P hP hL := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos, D.len_weighted w _ hpos hP.2]
  exact (lintegral_arclength_eq_weightedLength (v := w ∘ D.val) hP.1 hP.2 hL
    ((hw.comp hD.continuous_val).comp_continuousOn hP.2)).symm

theorem weylMet_weylMet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w w' : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (hw' : Continuous w') (hpos' : ∀ x, 0 < w' x) :
    weylMet (weylMet D w) w' = weylMet D fun x => w' x * w x := by
  have h1 := hw.comp hD.continuous_val
  have h2 := hw'.comp hD.continuous_val
  have h3 : Continuous (w' ∘ (D.weighted w h1 hpos).val) := h2.comp (D.continuous_from_weighted w h1 hpos)
  have h4 : Continuous ((fun x => w' x * w x) ∘ D.val) := h2.mul h1
  rw [weylMet_eq h1 hpos, weylMet_eq h3 hpos', weylMet_eq h4 fun x => mul_pos (hpos' x) (hpos x)]
  exact D.weighted_comp w w' h1 h2 hpos hpos'

set_option linter.unusedVariables false in
/-- **Lemma 9.2** (`lem:locreg`), paths of a locally regular metric. The assumption `3 ≤ d` is not used. -/
theorem locallyRegular_paths (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    (∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b → ContinuousOn P (Icc a b) ∧
      (D.len P a b ≠ ∞ → ∃ (Q : ℝ → Space d) (σ : ℝ → ℝ), D.IsCurve Q 0 (D.len P a b).toReal ∧
        MonotoneOn σ (Icc a b) ∧ σ '' Icc a b = Icc 0 (D.len P a b).toReal ∧ EqOn P (Q ∘ σ) (Icc a b) ∧
        ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ (D.len P a b).toReal → D.len Q s s' = ENNReal.ofReal (s' - s))) ∧
    (∀ F : Set (Space d), IsCompact F → ∀ (P : ℕ → ℝ → Space d) (l : ℕ → ℝ) (l₀ : ℝ), (∀ n, 0 ≤ l n) →
      (∀ n, MapsTo (P n) (Icc 0 (l n)) F) →
      (∀ n, ∀ s ∈ Icc 0 (l n), ∀ s' ∈ Icc 0 (l n), D (P n s, P n s') ≤ ENNReal.ofReal |s - s'|) →
      Tendsto l atTop (𝓝 l₀) → ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d), StrictMono φ ∧
        TendstoUniformlyOn (fun n s => P (φ n) (min s (l (φ n)))) Q atTop (Icc 0 l₀) ∧
        (∀ s ∈ Icc 0 l₀, ∀ s' ∈ Icc 0 l₀, D (Q s, Q s') ≤ ENNReal.ofReal |s - s'|) ∧
        Tendsto (fun n => P (φ n) (l (φ n))) atTop (𝓝 (Q l₀)) ∧ D.len Q 0 l₀ ≤ ENNReal.ofReal l₀) ∧
    (∀ F : Set (Space d), IsCompact F →
      (∀ x y : Space d, intDist D F x y < ∞ → ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ MapsTo P (Icc a b) F ∧
        P a = x ∧ P b = y ∧ D.len P a b = intDist D F x y) ∧
      ∀ G : ℕ → Set (Space d), (∀ n, IsCompact (G n)) → Antitone G → ⋂ n, G n = F →
        (∀ (x y : ℕ → Space d) (x₀ y₀ : Space d), (∀ n, x n ∈ G n) → (∀ n, y n ∈ G n) → Tendsto x atTop (𝓝 x₀) →
          Tendsto y atTop (𝓝 y₀) → intDist D F x₀ y₀ ≤ liminf (fun n => intDist D (G n) (x n) (y n)) atTop) ∧
        ∀ (A B : ℕ → Set (Space d)), (∀ n, IsCompact (A n) ∧ A n ⊆ G n) → (∀ n, IsCompact (B n) ∧ B n ⊆ G n) →
          Antitone A → Antitone B →
          Tendsto (fun n => intSetDist D (G n) (A n) (B n)) atTop (𝓝 (intSetDist D F (⋂ n, A n) (⋂ n, B n)))) ∧
    ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) →
      IsLocallyRegular (weylMet D w) ∧ (∀ p, weylMet D w p = weyl D w p) ∧
      (∀ (P : ℝ → Space d) (a b : ℝ), ((weylMet D w).IsCurve P a b ∧ (weylMet D w).len P a b ≠ ∞) ↔
        (D.IsCurve P a b ∧ D.len P a b ≠ ∞)) ∧
      (∀ (P : ℝ → Space d) (a b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞),
        (weylMet D w).len P a b = arcIntegral D w P hP hL) ∧
      ∀ w' : Space d → ℝ, Continuous w' → (∀ x, 0 < w' x) →
        weylMet (weylMet D w) w' = weylMet D fun x => w' x * w x :=
  ⟨fun _ _ _ hP => ⟨isCurve_continuousOn hD hP, exists_length_param D hP⟩,
    fun _ hF P l l₀ hl hPF hP hlim => limit_paths hD hF P l l₀ hl hPF hP hlim,
    fun _ hF => ⟨fun _ _ h => exists_geodesic_compact hD hF h, fun _ hG hanti hGF =>
      ⟨fun _ _ _ _ _ _ hx hy => intDist_le_liminf hD hG hanti hGF hx hy,
        fun _ _ hA hB hA' hB' => tendsto_intSetDist hD hG hanti hGF (fun n => (hA n).1) (fun n => (hB n).1) hA' hB'⟩⟩,
    fun _ hw hpos => ⟨weylMet_isLocallyRegular hD hw hpos, hD.weylMet_apply hw hpos, weylMet_curve_iff hD hw hpos,
      weylMet_len hD hw hpos, fun _ hw' hpos' => weylMet_weylMet hD hw hpos hw' hpos'⟩⟩

end NonposCharge.Proofs
