import NonposCharge.Proofs.S11CntQ
import NonposCharge.Proofs.S11ExtC

/-!
# Proposition 11.17 (`prop:count`), Step 3: the gain at one contracted sub-label
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

variable {d : ℕ}

/-- An arm across `{5r ≤ |x - z| ≤ 6r}`, from inside to outside. -/
theorem exists_out_arm {P : ℝ → Space d} {t l : ℝ} (hc : ContinuousOn P (Icc t l)) (htl : t ≤ l) {z : Space d} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (ht : P t ∈ cbox z r₁) (hl : P l ∉ obox z r₂) :
    ∃ a b : ℝ, t ≤ a ∧ a < b ∧ b ≤ l ∧ (∀ s ∈ Icc a b, P s ∈ cbox z r₂ \ obox z r₁) ∧ P a ∈ lsph z r₁ ∧ P b ∈ lsph z r₂ := by
  have hK : IsCompact {s | s ∈ Icc t l ∧ P s ∈ (obox z r₂)ᶜ} :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox z r₂).isClosed_compl) fun _ h => h.1
  obtain ⟨b, ⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hK.exists_isLeast ⟨l, ⟨htl, le_rfl⟩, hl⟩
  obtain ⟨a', ha', b', hb', hab, hin, hends⟩ := exists_arm (hc.mono (Icc_subset_Icc le_rfl hb2)) z hr₁ hr ⟨t, ⟨le_rfl, hb1⟩, ht⟩ ⟨b, ⟨hb1, le_rfl⟩, hb3⟩
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a', b', ha'.1, hab, hb'.2.trans hb2, hin, h1, h2⟩
  · have h3 : b ≤ a' := hb4 ⟨⟨ha'.1, ha'.2.trans hb2⟩, h1.2⟩
    exact absurd (hab.trans_le hb'.2) (not_lt.2 h3)

/-- (11.10) in the coordinates of the window. -/
theorem gain_of_contract {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {v : ℕ → TestNoise d} (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) {AP ℓ₀ ε₀ : ℝ} {M : ℕ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D)
    {P : ℝ → Space d} {l : ℝ} (hP : IsLengthParam D P l) {r s : PosReal} {z : Space d} (hM : IsContracted K ξ v AP ℓ₀ ε₀ M (affMet s⁻¹ r z D) (affMet s⁻¹ r z E))
    {t : ℝ} (ht : t ∈ Icc 0 l) (htz : P t ∈ cbox z (5 * r)) (hl : P l ∉ obox z (6 * r)) (hT : visitSpan P l z (8 * r) ≤ AP * s) :
    ∃ i ≤ M, IsBinding ξ ((v i).T K) (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ (affMet s⁻¹ r z D) (affMet s⁻¹ r z E) ∧
      1 / 2 * ℓ₀ * s ≤ ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * (v i).T K ((affE r z).symm (P t)))) := by
  have hs : (0 : ℝ) < s := s.2
  have hr : (0 : ℝ) < r := r.2
  have hc : ContinuousOn P (Icc 0 l) := isCurve_continuousOn hD hP.1
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := exists_out_arm (hc.mono (Icc_subset_Icc ht.1 le_rfl)) ht.2 (by positivity) (by linarith : 5 * (r : ℝ) < 6 * r) htz hl
  have ha0 : 0 ≤ a := ht.1.trans h1
  obtain ⟨α, β, hsp⟩ := exists_span hc ht (cube_mono (by norm_num : (5 : ℝ) ≤ 8) htz)
  have hα : α ≤ a := hsp.first.2 ⟨⟨ha0, h2.le.trans h3⟩, cube_mono (by norm_num : (5 : ℝ) ≤ 8) h5.1⟩
  have hβ : b ≤ β := hsp.last.2 ⟨⟨ha0.trans h2.le, h3⟩, cube_mono (by norm_num : (6 : ℝ) ≤ 8) h6.1⟩
  have hspan : b - a ≤ AP * s := by have := hsp.span; linarith
  have hmap : MapsTo (fun t => a + s * t) (Icc 0 ((b - a) / s)) (Icc a b) := fun t ht => by
    have h1 := (le_div_iff₀ hs).1 ht.2
    exact ⟨by nlinarith [ht.1], by nlinarith⟩
  have hend : a + s * ((b - a) / s) = b := by field_simp; ring
  have hpos : 0 < (b - a) / s := div_pos (by linarith) hs
  have hsub : Icc a b ⊆ Icc 0 l := Icc_subset_Icc ha0 h3
  have hcomp : affE r z ∘ pb r s z P a = fun t => P (a + s * t) := funext fun t => (affE r z).apply_symm_apply _
  have memo : ∀ (x : Space d) (k : ℝ), (affE r z).symm x ∈ obox 0 k ↔ x ∈ obox z (k * r) := fun x k => by
    have := affE_mem_obox (r := r) (z := z) (x := (affE r z).symm x) (ρ := k)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hcl : InLevelClass (affMet s⁻¹ r z D) AP ((b - a) / s) (pb r s z P a) := by
    refine ⟨hpos, (div_le_iff₀ hs).2 hspan, affMet_isCurve ?_, fun t ht => ?_, ?_, ?_, fun u w hu huw hw => ?_⟩
    · rw [hcomp]
      exact ⟨hpos.le, (hP.1.2.mono hsub).comp (by fun_prop) hmap⟩
    · have := h4 _ (hmap ht)
      exact ⟨mem_pull.2 this.1, fun h => this.2 ((memo _ _).1 h)⟩
    · have e : pb r s z P a 0 = (affE r z).symm (P a) := by rw [pb, mul_zero, add_zero]
      rw [e]; exact ⟨mem_pull.2 h5.1, fun h => h5.2 ((memo _ _).1 h)⟩
    · have e : pb r s z P a ((b - a) / s) = (affE r z).symm (P b) := by rw [pb, hend]
      rw [e]; exact ⟨mem_pull.2 h6.1, fun h => h6.2 ((memo _ _).1 h)⟩
    · have hu' := hmap ⟨hu, huw.trans hw⟩
      have hw' := hmap ⟨hu.trans huw, hw⟩
      rw [affMet_len, hcomp, len_affine D P a s hs, hP.2 _ _ (ha0.trans hu'.1) (by nlinarith) (hw'.2.trans h3), ← ENNReal.ofReal_mul (s⁻¹).2.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Positive.coe_inv]; field_simp; ring
  obtain ⟨i, hi, hbind, hgain⟩ := hM _ _ hcl
  refine ⟨i, hi, hbind, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => 1 - Real.exp (-ξ * (v i).T K ((affE r z).symm (P t))) := ⟨_, rfl⟩
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    rw [hg]
    have : Real.exp (-ξ * (v i).T K ((affE r z).symm (P t))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [(hv i).nonneg ((affE r z).symm (P t))])
    dsimp only; linarith
  have hgc : ContinuousOn g (Icc 0 l) := by
    rw [hg]
    have h7 : ContinuousOn (fun t => (v i).T K ((affE r z).symm (P t))) (Icc 0 l) := ((hv i).continuous.comp (continuous_symm_affE r z)).comp_continuousOn hc
    exact continuousOn_const.sub (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h7))
  have h0l : (0 : ℝ) ≤ l := ht.1.trans ht.2
  have e1 : ∫ t in (0 : ℝ)..(b - a) / s, g (a + s * t) = (s : ℝ)⁻¹ * ∫ t in a..b, g t := by
    have := intervalIntegral.integral_comp_add_mul (a := 0) (b := (b - a) / s) g hs.ne' a
    rw [this, mul_zero, add_zero, hend, smul_eq_mul]
  have e2 : ∫ t in a..b, g t ≤ ∫ t in (0 : ℝ)..l, g t := intervalIntegral.integral_mono_interval ha0 h2.le h3 (Eventually.of_forall hg0) (hgc.intervalIntegrable_of_Icc h0l)
  have e3 : 1 / 2 * ℓ₀ ≤ (s : ℝ)⁻¹ * ∫ t in a..b, g t := by rw [← e1, hg]; exact hgain
  rw [inv_mul_eq_div, le_div_iff₀ hs] at e3
  have e4 : (∫ t in (0 : ℝ)..l, g t) = ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * (v i).T K ((affE r z).symm (P t)))) := by rw [hg]
  rw [← e4]
  exact e3.trans e2

end NonposCharge.Proofs.Cnt
