import NonposCharge.Defs.S02

/-!
# Lemma 2.25 (`lem:arms`)

Among the pairs of times `(a,b)` with `|P a - z|_∞ ≤ r₁` and `|P b - z|_∞ ≥ r₂` take one for which `|a - b|` is minimal.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- One-dimensional form: `a` is a time with value `r₁`, `b` a time with value `r₂`, in any order. -/
theorem exists_crossing_times {g : ℝ → ℝ} {u v r₁ r₂ : ℝ} (hg : ContinuousOn g (Icc u v)) (hr : r₁ < r₂)
    (h₁ : ∃ t ∈ Icc u v, g t ≤ r₁) (h₂ : ∃ t ∈ Icc u v, r₂ ≤ g t) :
    ∃ a ∈ Icc u v, ∃ b ∈ Icc u v, a ≠ b ∧ g a = r₁ ∧ g b = r₂ ∧ ∀ t ∈ uIcc a b, r₁ ≤ g t ∧ g t ≤ r₂ := by
  have hK₁ : IsCompact (Icc u v ∩ g ⁻¹' Iic r₁) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hK₂ : IsCompact (Icc u v ∩ g ⁻¹' Ici r₂) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t₁, ht₁, h₁⟩ := h₁
  obtain ⟨t₂, ht₂, h₂⟩ := h₂
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hga⟩, hb, hgb⟩, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn
    ⟨(t₁, t₂), ⟨ht₁, h₁⟩, ht₂, h₂⟩ (f := fun p : ℝ × ℝ => |p.1 - p.2|) (by fun_prop)
  simp only [mem_preimage, mem_Iic, mem_Ici] at ha hga hb hgb
  have hsub : uIcc a b ⊆ Icc u v := uIcc_subset_Icc ha hb
  have hgab : ContinuousOn g (uIcc a b) := hg.mono hsub
  -- a time between `a` and `b` with value `≤ r₁` is `a`, one with value `≥ r₂` is `b`
  have k₁ : ∀ t ∈ uIcc a b, g t ≤ r₁ → t = a := by
    intro t ht hgt
    have h : |a - b| ≤ |t - b| := hmin (a := (t, b)) ⟨⟨hsub ht, hgt⟩, hb, hgb⟩
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at ht
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [ht.2])] at h
      exact le_antisymm (by linarith) ht.1
    · rw [uIcc_of_ge hab] at ht
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [ht.1])] at h
      exact le_antisymm ht.2 (by linarith)
  have k₂ : ∀ t ∈ uIcc a b, r₂ ≤ g t → t = b := by
    intro t ht hgt
    have h : |a - b| ≤ |a - t| := hmin (a := (a, t)) ⟨⟨ha, hga⟩, hsub ht, hgt⟩
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at ht
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [ht.1])] at h
      exact le_antisymm ht.2 (by linarith)
    · rw [uIcc_of_ge hab] at ht
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [ht.2])] at h
      exact le_antisymm (by linarith) ht.1
  have hivt : uIcc (g a) (g b) ⊆ g '' uIcc a b := intermediate_value_uIcc hgab
  have hle : g a ≤ g b := by linarith
  have ga : g a = r₁ := by
    obtain ⟨c, hc, hgc⟩ := hivt (uIcc_of_le hle ▸ ⟨hga, by linarith⟩ : r₁ ∈ uIcc (g a) (g b))
    rw [← k₁ c hc hgc.le, hgc]
  have gb : g b = r₂ := by
    obtain ⟨c, hc, hgc⟩ := hivt (uIcc_of_le hle ▸ ⟨by linarith, hgb⟩ : r₂ ∈ uIcc (g a) (g b))
    rw [← k₂ c hc hgc.ge, hgc]
  refine ⟨a, ha, b, hb, ?_, ga, gb, fun t ht => ⟨?_, ?_⟩⟩
  · rintro rfl; linarith
  · by_contra h
    exact h (by rw [k₁ t ht (not_le.1 h).le, ga])
  · by_contra h
    exact h (by rw [k₂ t ht (not_le.1 h).le, gb])

/-- **Lemma 2.25** (`lem:arms`). -/
theorem exists_arm {P : ℝ → Space d} {u v : ℝ} (hP : ContinuousOn P (Icc u v)) (z : Space d) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (h₁ : ∃ t ∈ Icc u v, P t ∈ cbox z r₁) (h₂ : ∃ t ∈ Icc u v, P t ∉ obox z r₂) :
    ∃ a ∈ Icc u v, ∃ b ∈ Icc u v, IsArm P z r₁ r₂ a b := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  set g : ℝ → ℝ := fun t => ‖fun i => P t i - z i‖ with hgdef
  have hg : ContinuousOn g (Icc u v) :=
    (continuousOn_pi.2 fun i => ((PiLp.continuous_apply 2 _ i).comp_continuousOn hP).sub continuousOn_const).norm
  have hc : ∀ {r : ℝ}, 0 < r → ∀ t, P t ∈ cbox z r ↔ g t ≤ r := fun hr t => by
    rw [hgdef]; simp only [pi_norm_le_iff_of_nonneg hr.le, Real.norm_eq_abs]; rfl
  have ho : ∀ {r : ℝ}, 0 < r → ∀ t, P t ∈ obox z r ↔ g t < r := fun hr t => by
    rw [hgdef]; simp only [pi_norm_lt_iff hr, Real.norm_eq_abs]; rfl
  have hl : ∀ {r : ℝ}, 0 < r → ∀ t, g t = r → P t ∈ lsph z r := fun hr t h =>
    ⟨(hc hr t).2 h.le, fun h' => ((ho hr t).1 h').ne h⟩
  obtain ⟨a, ha, b, hb, hab, ga, gb, H⟩ := exists_crossing_times hg hr
    (h₁.imp fun t h => ⟨h.1, (hc hr₁ t).1 h.2⟩)
    (h₂.imp fun t h => ⟨h.1, not_lt.1 fun h' => h.2 ((ho hr₂ t).2 h')⟩)
  have H' : ∀ t ∈ uIcc a b, P t ∈ cbox z r₂ \ obox z r₁ := fun t ht =>
    ⟨(hc hr₂ t).2 (H t ht).2, fun h => ((ho hr₁ t).1 h).not_ge (H t ht).1⟩
  rcases hab.lt_or_gt with h | h
  · exact ⟨a, ha, b, hb, h, uIcc_of_le h.le ▸ H', .inl ⟨hl hr₁ a ga, hl hr₂ b gb⟩⟩
  · exact ⟨b, hb, a, ha, h, uIcc_of_ge h.le ▸ H', .inr ⟨hl hr₂ b gb, hl hr₁ a ga⟩⟩

end NonposCharge.Proofs
