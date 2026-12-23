import NonposCharge.Defs.S11Con
import NonposCharge.Proofs.S09Loc
import NonposCharge.Proofs.S09Cert

/-!
# Lemma 11.8 (`lem:solid`), first part: weights and first level points

`exists_first_level`: the first time at which a function on an interval takes the value `τ` is monotone in `τ`, hence measurable.
`weylMet_len_facts`: the length of a path for `w · D` controls its `D`-length and its `D`-length in a set where `w ≥ 1`.
`intDist_weylMet_le`: internal distances of `w · E` in a set where `w ≤ c`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The first level times of a continuous function `u` with `u s = α`, `u s' = β`, extended to a measurable function on `ℝ`. -/
theorem exists_first_level {u : ℝ → ℝ} {s s' α β : ℝ} (hss : s ≤ s') (hc : ContinuousOn u (Icc s s')) (hα : u s = α)
    (hβ : u s' = β) (hab : α ≤ β) : ∃ T : ℝ → ℝ, Measurable T ∧ (∀ τ, T τ ∈ Icc s s') ∧
      ∀ τ ∈ Icc α β, u (T τ) = τ ∧ ∀ t ∈ Ico s (T τ), u t ≠ τ := by
  set S : ℝ → Set ℝ := fun τ => Icc s s' ∩ u ⁻¹' {τ} with hS
  have hcomp : ∀ τ, IsCompact (S τ) := fun τ =>
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : ∀ τ ∈ Icc α β, (S τ).Nonempty := fun τ hτ => by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc hss hc (by rwa [hα, hβ])
    exact ⟨t, ht, h⟩
  have hmem : ∀ τ ∈ Icc α β, sInf (S τ) ∈ S τ := fun τ hτ => (hcomp τ).sInf_mem (hne τ hτ)
  have hle : ∀ τ, ∀ t ∈ S τ, sInf (S τ) ≤ t := fun τ t ht => csInf_le (hcomp τ).bddBelow ht
  have hmono : Monotone fun τ : Icc α β => sInf (S τ) := by
    rintro ⟨τ, hτ⟩ ⟨τ', hτ'⟩ h
    have h : τ ≤ τ' := h
    have h1 := hmem τ' hτ'
    have h2 : u (sInf (S τ')) = τ' := h1.2
    obtain ⟨t, ht, h3⟩ := intermediate_value_Icc h1.1.1 (hc.mono (Icc_subset_Icc le_rfl h1.1.2))
      (show τ ∈ Icc (u s) (u (sInf (S τ'))) by rw [hα, h2]; exact ⟨hτ.1, h⟩)
    exact (hle τ t ⟨⟨ht.1, ht.2.trans h1.1.2⟩, h3⟩).trans ht.2
  refine ⟨fun τ => sInf (S (projIcc α β hab τ)), hmono.measurable.comp continuous_projIcc.measurable,
    fun τ => (hmem _ (projIcc α β hab τ).2).1, fun τ hτ => ?_⟩
  beta_reduce
  rw [projIcc_of_mem hab hτ]
  refine ⟨(hmem τ hτ).2, fun t ht h => ?_⟩
  exact absurd (hle τ t ⟨⟨ht.1, ht.2.le.trans (hmem τ hτ).1.2⟩, h⟩) (not_le.2 ht.2)

/-- `D`-lengths of a `D`-path `P` whose length for `w · D` is `c`, `w ≥ m` on `P`. -/
theorem weylMet_len_facts {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {m : ℝ} (hm : 0 < m) (hmw : ∀ x, m ≤ w x) {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b)
    {c : ℝ} (hc : (weylMet D w).len P a b = ENNReal.ofReal c) :
    D.len P a b ≤ ENNReal.ofReal (m⁻¹ * c) ∧ ∀ hL : D.len P a b ≠ ∞, ∀ V : Set (Space d),
      (∀ t ∈ Icc a b, P t ∈ V → 1 ≤ w (P t)) → lenIn D P hP hL V ≤ ENNReal.ofReal c := by
  constructor
  · have h1 := hc
    rw [weylMet_eq (hw.comp hD.continuous_val) hpos, D.len_weighted w _ hpos hP.2] at h1
    have h2 : ENNReal.ofReal m * D.len P a b ≤ D.weightedLen w P a b :=
      ofReal_mul_curveLength_le_weightedLength hP.1 fun t _ => hmw _
    rw [h1] at h2
    calc D.len P a b = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m * D.len P a b) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hm).le, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal c := mul_le_mul' le_rfl h2
      _ = _ := (ENNReal.ofReal_mul (inv_pos.2 hm).le).symm
  · intro hL V hV
    rw [← hc, weylMet_len hD hw hpos P a b hP hL]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
    by_cases h : P t ∈ V
    · rw [indicator_of_mem h]; exact hV t (Ioc_subset_Icc_self ht) h
    · rw [indicator_of_notMem h]; exact (hpos _).le

/-- No membership of `x, y` is needed: otherwise the right side is `∞`. -/
theorem intDist_weylMet_le {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {U : Set (Space d)} {M : ℝ} (hM : 0 < M) (hU : ∀ x ∈ U, w x ≤ M) (x y : Space d) :
    intDist (weylMet E w) U x y ≤ ENNReal.ofReal M * intDist E U x y := by
  rcases eq_or_ne (intDist E U x y) ∞ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hM).ne']; exact le_top
  obtain ⟨l, P, hl, hPU, h0, h1, -, -⟩ := exists_unit_path (lt_top_iff_ne_top.2 h)
  have hx : x ∈ U := h0 ▸ hPU ⟨le_rfl, hl⟩
  have hy : y ∈ U := h1 ▸ hPU ⟨hl, le_rfl⟩
  rw [weylMet_eq (hw.comp hE.continuous_val) hpos]
  have h1 := E.internal_weighted w (hw.comp hE.continuous_val) hpos U ⟨x, hx⟩ ⟨y, hy⟩
  have h2 := E.weightedDistOn_mono_weight U (w := w) (v := fun _ => M) hU (x, y)
  have h3 := E.weightedDistOn_const U hM ⟨x, hx⟩ ⟨y, hy⟩
  exact (h1.le.trans h2).trans h3.le

theorem intDist_anti (D : ExtMetric (Space d)) {U V : Set (Space d)} (h : U ⊆ V) (x y : Space d) :
    intDist D V x y ≤ intDist D U x y := internalEDist_anti (image_mono h) _ _

theorem intDist_symm (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : intDist D U x y = intDist D U y x :=
  internalEDist_comm _ _ _

theorem intDist_tri (D : ExtMetric (Space d)) (U : Set (Space d)) (x y z : Space d) :
    intDist D U x z ≤ intDist D U x y + intDist D U y z := internalEDist_triangle _ _ _ _

theorem gFun_anti (ξ q : ℝ) (η : ℕ → Space d → ℝ) {i l : ℕ} (h : l ≤ i) (x : Space d) :
    gFun ξ q η ⊤ i x ≤ gFun ξ q η ⊤ l x := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : i ≤ k
  · simp [hk, h.trans hk]
  · simp [hk]

theorem measurable_gFun (ξ q : ℝ) {η : ℕ → Space d → ℝ} (hη : ∀ l, Continuous (η l)) (i : ℕ) :
    Measurable (gFun ξ q η ⊤ i) := by
  refine Measurable.tsum fun k => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hη k)))).measurable
  · exact measurable_const

end NonposCharge.Proofs
