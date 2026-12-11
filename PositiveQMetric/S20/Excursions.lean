import PositiveQMetric.S20.Bracketing

/-!
# Exterior excursions of a short middle (SV-20.18–SV-20.19)

Paper p. 94, text lines 4909–4920. For a locally dominated chronological path, a
subsegment whose interior avoids the closed tube carries weight at least `a₀` in its
interior, so its original length is at most its chronological mass divided by `a₀`
(`s20_excursion_len`; the endpoints, where the weight may drop to `λ`, are handled by the
continuity of the length function, `s20_len_approx`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- Inner subsegments exhaust the length of a finite-length metric curve. -/
theorem s20_len_approx {X : Type*} (E : ExtMetric X) {P : ℝ → X} {a b : ℝ}
    (hP : E.IsCurve P a b) (hfin : E.len P a b ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ, a ≤ u → u < a + δ → b - δ < v → v ≤ b → u ≤ v →
      E.len P a b ≤ E.len P u v + ENNReal.ofReal ε := by
  set σ := variationOnFromTo (E.pt ∘ P) (Icc a b) a with hσ
  have hσc : ContinuousOn σ (Icc a b) :=
    HigherDimLQGMetric.continuousOn_variationOnFromTo hP.1 hP.2 hfin
  have hσt : ∀ t ∈ Icc a b, σ t = (E.len P a t).toReal := fun t ht => by
    rw [hσ, variationOnFromTo.eq_of_le _ _ ht.1,
      inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)]
    rfl
  have hσa : σ a = 0 := variationOnFromTo.self _ _ _
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.mp (hσc a ⟨le_rfl, hP.1⟩) (ε / 2)
    (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousWithinAt_iff.mp (hσc b ⟨hP.1, le_rfl⟩) (ε / 2)
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u v hu hu' hv hv' huv => ?_⟩
  have huI : u ∈ Icc a b := ⟨hu, huv.trans hv'⟩
  have hvI : v ∈ Icc a b := ⟨hu.trans huv, hv'⟩
  have hσu : σ u < ε / 2 := by
    have := h₁ huI (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_left δ₁ δ₂])
    rw [Real.dist_eq, hσa, sub_zero] at this
    exact (abs_lt.mp this).2
  have hσv : σ b - σ v < ε / 2 := by
    have := h₂ hvI (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [min_le_right δ₁ δ₂])
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).1
    linarith
  have hau : E.len P a u ≠ ∞ := ne_top_of_le_ne_top hfin (curveLength_mono _ le_rfl huI.2)
  have hvb : E.len P v b ≠ ∞ := ne_top_of_le_ne_top hfin (curveLength_mono _ hvI.1 le_rfl)
  have hav : E.len P a v ≠ ∞ := ne_top_of_le_ne_top hfin (curveLength_mono _ le_rfl hv')
  have hsplit : E.len P a b = E.len P a u + E.len P u v + E.len P v b := by
    rw [E.len_add P hu huv, E.len_add P (hu.trans huv) hv']
  have hσb : σ b = σ v + (E.len P v b).toReal := by
    rw [hσt b ⟨hP.1, le_rfl⟩, hσt v hvI, ← ENNReal.toReal_add hav hvb, E.len_add P hvI.1 hv']
  rw [hσt u huI] at hσu
  rw [hsplit]
  calc E.len P a u + E.len P u v + E.len P v b
      = E.len P u v + (E.len P a u + E.len P v b) := by ring
    _ ≤ E.len P u v + ENNReal.ofReal ε := by
      gcongr
      rw [← ENNReal.ofReal_toReal hau, ← ENNReal.ofReal_toReal hvb,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      linarith

/-- An excursion whose interior carries weight at least `m` has original length at most
its chronological mass divided by `m`. -/
theorem s20_excursion_len {X : Type*} (D : ExtMetric X) {w : X → ℝ} {U : Set X}
    {P : ℝ → X} {μ : Measure ℝ} (hadm : S20.ChronologicalAdmissible D w U P μ)
    {lam m : ℝ} (hlam : 0 < lam) (hwlo : ∀ x, lam ≤ w x) (hm : 0 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hU : MapsTo P (Icc a b) U)
    (hw : ∀ t ∈ Ioo a b, m ≤ w (P t)) :
    ENNReal.ofReal m * D.len P a b ≤ μ (Icc a b) := by
  have hD : D.IsCurve P a b := s20_isCurve_of_admissible D hadm hlam ha hab.le hb hU
    (fun t _ => hwlo _)
  have hfinμ : μ (Icc a b) ≠ ∞ := by
    haveI := hadm.1
    exact measure_ne_top _ _
  have hfin : D.len P a b ≠ ∞ := by
    have h := s20_len_le_of_admissible D hadm ha hab.le hb hU (fun t _ => hwlo (P t))
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne'] at h
    exact hfinμ (top_le_iff.mp h)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  set ε' : ℝ := (ε : ℝ) / (m + 1) with hε'
  have hε'pos : 0 < ε' := div_pos (by exact_mod_cast hε) (by linarith)
  obtain ⟨δ, hδ, happrox⟩ := s20_len_approx D hD hfin hε'pos
  set κ : ℝ := min δ ((b - a) / 2) / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < min δ ((b - a) / 2) := lt_min hδ (by linarith)
    linarith
  have hκδ : κ < δ := by
    have : min δ ((b - a) / 2) ≤ δ := min_le_left _ _
    linarith
  have hκab : κ < (b - a) / 2 := by
    have : min δ ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
    linarith
  have hlen := happrox (a + κ) (b - κ) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hinner : ENNReal.ofReal m * D.len P (a + κ) (b - κ) ≤ μ (Icc a b) :=
    (s20_len_le_of_admissible D hadm (by linarith) (by linarith) (by linarith)
      (fun t ht => hU ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => hw t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans
      (measure_mono (Icc_subset_Icc (by linarith) (by linarith)))
  calc ENNReal.ofReal m * D.len P a b
      ≤ ENNReal.ofReal m * (D.len P (a + κ) (b - κ) + ENNReal.ofReal ε') :=
        mul_le_mul_right hlen _
    _ = ENNReal.ofReal m * D.len P (a + κ) (b - κ) + ENNReal.ofReal (m * ε') := by
        rw [mul_add, ENNReal.ofReal_mul hm]
    _ ≤ μ (Icc a b) + ε := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        rw [hε', mul_div_assoc']
        rw [div_le_iff₀ (by linarith)]
        nlinarith [NNReal.coe_nonneg ε]

#print axioms s20_len_approx
#print axioms s20_excursion_len

end PositiveQMetric
