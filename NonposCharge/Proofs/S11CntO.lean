import NonposCharge.Proofs.S11CntN

/-!
# Proposition 11.17 (`prop:count`), part C3: restoration and binding bumps at a sub-label, in the original coordinates
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con
open NonposCharge.Proofs.Bind (UnitPath)

variable {d : ℕ}

theorem exists_least {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {C : Set (Space d)} (hC : IsClosed C) (h : ∃ s ∈ Icc a b, P s ∈ C) :
    ∃ s, IsLeast {s | s ∈ Icc a b ∧ P s ∈ C} s :=
  (isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left : IsCompact (Icc a b ∩ P ⁻¹' C)).exists_isLeast h

theorem exists_greatest {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {C : Set (Space d)} (hC : IsClosed C) (h : ∃ s ∈ Icc a b, P s ∈ C) :
    ∃ s, IsGreatest {s | s ∈ Icc a b ∧ P s ∈ C} s :=
  (isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left : IsCompact (Icc a b ∩ P ⁻¹' C)).exists_isGreatest h

theorem mem_pull {r : PosReal} {z x : Space d} {k : ℝ} : (affE r z).symm x ∈ cbox 0 k ↔ x ∈ cbox z (k * r) := by
  have := affE_mem_cbox (r := r) (z := z) (x := (affE r z).symm x) (ρ := k)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem mul_cancel_le {s : PosReal} {A : ℝ≥0∞} {B : ℝ} (h : ENNReal.ofReal (s⁻¹ : PosReal) * A ≤ ENNReal.ofReal B) : A ≤ ENNReal.ofReal (s * B) := by
  have hs : (0 : ℝ) < s := s.2
  rw [Positive.coe_inv, ENNReal.ofReal_inv_of_pos hs, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.ofReal_mul hs.le] at h
  exact h

theorem vol_affine {s : PosReal} {a b : ℝ} {S T : Set ℝ} (h : ENNReal.ofReal b ≤ volume T) (hT : ∀ t ∈ T, a + s * t ∈ S) : ENNReal.ofReal (s * b) ≤ volume S := by
  have hs : (0 : ℝ) < s := s.2
  have h1 : volume ((fun t : ℝ => a + s * t) ⁻¹' S) = ENNReal.ofReal (s⁻¹ : PosReal) * volume S := by
    have : (fun t : ℝ => a + s * t) ⁻¹' S = (fun t => (s : ℝ) * t) ⁻¹' ((fun t => a + t) ⁻¹' S) := rfl
    rw [this, Real.volume_preimage_mul_left hs.ne', measure_preimage_add, Positive.coe_inv, abs_of_pos (inv_pos.2 hs)]
  have h2 := h.trans (measure_mono (t := (fun t : ℝ => a + s * t) ⁻¹' S) hT)
  rw [h1, Positive.coe_inv, ENNReal.ofReal_inv_of_pos hs, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hs).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' hs.le, mul_comm] at h2
  exact h2

theorem affE_pb (r s : PosReal) (z : Space d) (P : ℝ → Space d) (a t : ℝ) : affE r z (pb r s z P a t) = P (a + s * t) := (affE r z).apply_symm_apply _

/-- `[0,(L-a)/s]` and `[a,L]`. -/
theorem time_mem {s : PosReal} {a L t : ℝ} : t ∈ Icc 0 ((L - a) / s) ↔ a + s * t ∈ Icc a L := by
  have hs : (0 : ℝ) < s := s.2
  rw [mem_Icc, mem_Icc, le_div_iff₀ hs]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by by_contra h; nlinarith, by linarith⟩

variable {ξ : ℝ} {X E : ExtMetric (Space d)} {P : ℝ → Space d} {a L : ℝ} {r s : PosReal} {z : Space d} {f h : Space d → ℝ} {U : Set (Space d)}

/-- Lemma 11.7 at a sub-label. -/
theorem cell_restore (hξ : 0 < ξ) (hf : NonposCharge.IsBump f) (hh : IsWt h) (hX : IsLocallyRegular X) (he : ∀ x ∈ cbox z (16 * r), h x = f ((affE r z).symm x))
    (hP : UnitPath ξ h X P a L) (h0 : P a ∉ cbox z (8 * r)) (hL : P L ∉ cbox z (8 * r)) (hm : ∃ t ∈ Icc a L, P t ∈ cbox z (6.5 * r)) (hU : cbox z (8 * r) ⊆ U) {As b₁ : ℝ}
    (hres : ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), NonposCharge.IsBump f → IsAdmissible ξ f (affMet s⁻¹ r z X) P T →
      ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm → IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp →
      ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist (affMet s⁻¹ r z E) (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5}) :
    ∃ s₁ s₂ : ℝ, a ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ L ∧ (∀ t ∈ Icc a L, P t ∈ cbox z (6.5 * r) → s₁ ≤ t ∧ t ≤ s₂) ∧ P s₁ ∈ cbox z (8 * r) ∧ P s₂ ∈ cbox z (8 * r) ∧
      intDist E U (P s₁) (P s₂) ≤ ENNReal.ofReal ((s₂ - s₁) + s * As) ∧ ENNReal.ofReal (s * b₁) ≤ volume {t | t ∈ Icc a L ∧ P t ∈ cbox z (8 * r)} := by
  have hs : (0 : ℝ) < s := s.2
  have hadm := adm_of_run (s := s) hξ hf hh hX he hP h0 hL hm
  have hcl : IsClosed (cbox (0 : Space d) 6.5) := HigherDimLFPP.DGZ.isClosed_cbox _ _
  obtain ⟨τ, hτ, hτm⟩ := hadm.meets
  obtain ⟨τm, hm1⟩ := exists_least hadm.continuousOn hcl ⟨τ, hτ, hτm⟩
  obtain ⟨τp, hp1⟩ := exists_greatest hadm.continuousOn hcl ⟨τ, hτ, hτm⟩
  obtain ⟨σm, e1, σp, e2, e3, e4, e5, e6, -⟩ := hres f _ _ hf hadm τm τp hm1 hp1
  have hle : τm ≤ τp := hm1.2 hp1.1
  have hT : ∀ t, pb r s z P a t ∈ cbox 0 6.5 ↔ P (a + s * t) ∈ cbox z (6.5 * r) := fun t => mem_pull
  refine ⟨a + s * σm, a + s * σp, by nlinarith [e1.1], by nlinarith [e1.2, e2.1], (time_mem.1 ⟨by linarith [e1.1, e1.2, e2.1], e2.2⟩).2, fun t ht hPt => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : a + s * ((t - a) / s) = t := by field_simp; ring
    have h2 : (t - a) / s ∈ Icc 0 ((L - a) / s) := time_mem.2 (by rw [h1]; exact ht)
    have h3 : pb r s z P a ((t - a) / s) ∈ cbox 0 6.5 := (hT _).2 (by rw [h1]; exact hPt)
    have h4 := e1.2.trans (hm1.2 ⟨h2, h3⟩)
    have h5 := (hp1.2 ⟨h2, h3⟩).trans e2.1
    rw [← h1]
    constructor <;> nlinarith
  · exact mem_pull.1 e3.1
  · exact mem_pull.1 e4.1
  · rw [affMet_intDist, affE_pb, affE_pb] at e5
    have h1 := mul_cancel_le e5
    have hsub : affE r z '' (cbox 0 8 \ obox 0 6.9) ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩; exact hU (affE_mem_cbox.2 hx.1)
    refine (Bind.intDist_anti E hsub _ _).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith [e1.2, e2.1]
  · refine vol_affine e6 (a := a) fun t ht => ⟨time_mem.1 ⟨e1.1.trans ht.1.1, ht.1.2.trans hm1.1.1.2⟩, ?_⟩
    have h1 : pb r s z P a t ∈ cbox 0 8 := fun i => (ht.2.1 i).trans (by norm_num)
    exact mem_pull.1 h1

theorem tsupport_bump (hf : NonposCharge.IsBump f) : tsupport f ⊆ cbox 0 6.5 := by
  refine closure_minimal (fun x hx => ?_) (HigherDimLFPP.DGZ.isClosed_cbox _ _)
  by_contra h
  exact hx (hf.zero_off x fun h' => h fun i => (h'.2 i).le)

/-- A binding bump at a sub-label. -/
theorem cell_binding (hξ : 0 < ξ) (hh : IsWt h) (hX : IsLocallyRegular X) (hE : IsLocallyRegular E) (he : ∀ x ∈ cbox z (16 * r), h x = f ((affE r z).symm x))
    (hP : UnitPath ξ h X P a L) (h0 : P a ∉ cbox z (8 * r)) (hL : P L ∉ cbox z (8 * r)) (hm : ∃ t ∈ Icc a L, (affE r z).symm (P t) ∈ tsupport f) (hU : cbox z (8 * r) ⊆ U) {c b ε : ℝ}
    (hb : IsBinding ξ f c b ε (affMet s⁻¹ r z X) (affMet s⁻¹ r z E)) :
    (∃ s₁ s₂ : ℝ, a ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ L ∧ intDist (discMet ξ (fun x => f ((affE r z).symm x)) E) U (P s₁) (P s₂) ≤ ENNReal.ofReal (c * (s₂ - s₁)) ∧
      ENNReal.ofReal (s * b) ≤ volume {t | t ∈ Icc s₁ s₂ ∧ (affE r z).symm (P t) ∈ (ringR : Set (Space d))}) ∨
    ∃ s₁ s₂ : ℝ, a ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ L ∧ (∀ t ∈ Icc a L, (affE r z).symm (P t) ∈ tsupport f → s₁ ≤ t ∧ t ≤ s₂) ∧ P s₂ ∈ cbox z (8 * r) ∧
      intDist E U (P s₁) (P s₂) ≤ ENNReal.ofReal (s * ε) := by
  have hs : (0 : ℝ) < s := s.2
  have hf := hb.bump
  have hm' : ∃ t ∈ Icc a L, P t ∈ cbox z (6.5 * r) := hm.imp fun t ht => ⟨ht.1, mem_pull.1 (tsupport_bump hf ht.2)⟩
  have hadm := adm_of_run (s := s) hξ hf hh hX he hP h0 hL hm'
  have hsub : affE r z '' (ringR : Set (Space d)) ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact hU (affE_mem_cbox.2 hx.1)
  have hex : ∃ t ∈ Icc 0 ((L - a) / s), pb r s z P a t ∈ tsupport f := by
    obtain ⟨t, ht, hPt⟩ := hm
    have h1 : a + s * ((t - a) / s) = t := by field_simp; ring
    exact ⟨(t - a) / s, time_mem.2 (by rw [h1]; exact ht), by rw [pb, h1]; exact hPt⟩
  obtain ⟨tm, hm1⟩ := exists_least hadm.continuousOn (isClosed_tsupport f) hex
  obtain ⟨tp, hp1⟩ := exists_greatest hadm.continuousOn (isClosed_tsupport f) hex
  have hle : tm ≤ tp := hm1.2 hp1.1
  rcases hb.alt _ _ hadm tm tp hm1 hp1 with ⟨σ₁, σ₂, e1, e2, e3, -, -, e6, e7⟩ | ⟨σ₁, σ₂, e1, e2, e3, e4, -, e6, e7⟩
  · refine Or.inl ⟨a + s * σ₁, a + s * σ₂, by nlinarith, by nlinarith, (time_mem.1 ⟨e1.trans e2.le, e3⟩).2, ?_, ?_⟩
    · rw [disc_aff (isWt_bump hf) hE, affMet_intDist, affE_pb, affE_pb] at e6
      refine (Bind.intDist_anti _ hsub _ _).trans ((mul_cancel_le e6).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    · exact vol_affine e7 (a := a) fun t ht => ⟨⟨by nlinarith [ht.1.1], by nlinarith [ht.1.2]⟩, ht.2⟩
  · refine Or.inr ⟨a + s * σ₁, a + s * σ₂, by nlinarith, by nlinarith, (time_mem.1 ⟨by linarith, e4⟩).2, fun t ht hPt => ?_, mem_pull.1 e6.1, ?_⟩
    · have h1 : a + s * ((t - a) / s) = t := by field_simp; ring
      have h2 : (t - a) / s ∈ Icc 0 ((L - a) / s) := time_mem.2 (by rw [h1]; exact ht)
      have h3 : pb r s z P a ((t - a) / s) ∈ tsupport f := by rw [pb, h1]; exact hPt
      have h4 := e2.trans (hm1.2 ⟨h2, h3⟩)
      have h5 := (hp1.2 ⟨h2, h3⟩).trans e3
      rw [← h1]
      constructor <;> nlinarith
    · rw [affMet_intDist, affE_pb, affE_pb] at e7
      exact (Bind.intDist_anti _ hsub _ _).trans (mul_cancel_le e7)

end NonposCharge.Proofs.Cnt
