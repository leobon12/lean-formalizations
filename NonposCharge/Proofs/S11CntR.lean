import NonposCharge.Proofs.S11CntQ
import NonposCharge.Proofs.S11Ext

/-!
# Proposition 11.17 (`prop:count`), part C6: the sizes of `Vis` and `Act`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con

variable {d : ℕ} {r : PosReal} {D E : ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)}

theorem isClosed_ringR : IsClosed (ringR : Set (Space d)) := (HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem tp_count (hd : 2 ≤ d) (hD : IsLocallyRegular D) (hle : ∀ p, E p ≤ D p) (hU : IsCompact U) (hUA : U ⊆ annA)
    (h1 : IsCompact B₁) (h2 : IsCompact B₂) {𝒵 : Finset (Space d)} (hs : Sep r 𝒵) {u b₁ AQ e : ℝ} {M n₁ : ℕ} (hu : 0 < u) (hb₁ : 0 < b₁) (hAQ : 0 ≤ AQ) (he : 0 ≤ e) (hM : 2 ≤ M) :
    ∃ Vis Act : Finset (Space d), (Vis.card : ℝ) ≤ AQ / (u * b₁) ∧ (Act.card : ℝ) ≤ 5 * M ^ 2 * e / u ∧
      ∀ Z ⊆ 𝒵, TP D E U B₁ B₂ r u b₁ AQ e M n₁ Z → Z ⊆ Vis ∧ n₁ ≤ (Z ∩ Act).card := by
  classical
  have hM0 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  by_cases hex : ∃ Z ⊆ 𝒵, TP D E U B₁ B₂ r u b₁ AQ e M n₁ Z
  swap
  · refine ⟨∅, ∅, by simp; positivity, by simp; positivity, fun Z hZ hT => absurd ⟨Z, hZ, hT⟩ hex⟩
  obtain ⟨Z₀, -, hT₀⟩ := hex
  obtain ⟨P, l, hP⟩ := exists_geo hd hD hU hUA h1 h2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT₀.1)
  have hl0 : 0 ≤ l := hP.curve.1
  have hl : l ≤ AQ := (ENNReal.ofReal_le_ofReal_iff hAQ).1 (hP.eq ▸ hT₀.1)
  have hcont : ContinuousOn P (Icc 0 l) := isCurve_continuousOn hD hP.curve
  refine ⟨𝒵.filter fun z => ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)}, 𝒵.filter fun z => ActP E U r u M P l z, ?_, ?_, fun Z hZ hT => ?_⟩
  · set V := 𝒵.filter fun z => ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)} with hV
    have hub : 0 < u * b₁ := by positivity
    have hm : ∀ z ∈ V, MeasurableSet {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)} := fun z _ =>
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isClosed_cbox z (8 * r))).measurableSet
    have k1 : (V.card : ℝ≥0∞) * ENNReal.ofReal (u * b₁) ≤ ENNReal.ofReal l := by
      calc (V.card : ℝ≥0∞) * ENNReal.ofReal (u * b₁) = ∑ _z ∈ V, ENNReal.ofReal (u * b₁) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ V, volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)} := Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
        _ = volume (⋃ z ∈ V, {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)}) := (measure_biUnion_finset (fun z hz z' hz' hne => disjoint_left.2 fun t ht ht' =>
            disjoint_left.1 (hs z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hne) (cube_mono (by norm_num) ht.2) (cube_mono (by norm_num) ht'.2)) hm).symm
        _ ≤ volume (Icc 0 l) := measure_mono (iUnion₂_subset fun z _ t ht => ht.1)
        _ = _ := by rw [Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff hl0] at k1
    rw [le_div_iff₀ hub]
    exact k1.trans hl
  · set S := 𝒵.filter fun z => ActP E U r u M P l z with hS
    have hact : ∀ z ∈ S, ActP E U r u M P l z := fun z hz => (Finset.mem_filter.1 hz).2
    choose! s₁ s₂ e1 e2 e3 e4 e5 using hact
    have hR : ∀ z x, (affE r z).symm x ∈ (ringR : Set (Space d)) → x ∈ cbox z (16 * r) := fun z x hx => cube_mono (by norm_num) (mem_pull.1 hx.1)
    have h := act_count (I := fun a b => intDist E U (P a) (P b)) (fun a b c => Bind.intDist_triangle E U _ _ _) hl0 (fun a b ha hab hb => Ext.intDist_le_time (fun x y => hle (x, y)) hP.param hP.maps ha hab hb)
      (s₁ := s₁) (s₂ := s₂) (R := fun z => {t | (affE r z).symm (P t) ∈ (ringR : Set (Space d))}) (F := S) (c := 1 / (M : ℝ)) (β := u / M) (δ := e)
      ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩ ((hT₀.2 P l hP).1.trans (Bind.intSetDist_le hP.start hP.stop))
      (fun z hz => ⟨e1 z hz, e2 z hz, e3 z hz, e4 z hz, e5 z hz⟩)
      (fun z _ => (((continuous_symm_affE r z).comp_continuousOn hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_ringR).measurableSet)
      (fun z hz z' hz' hne => disjoint_left.2 fun t ht ht' => disjoint_left.1 (hs z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hne) (hR _ _ ht) (hR _ _ ht'))
    rw [le_div_iff₀ hu]
    have h' : (S.card : ℝ) * (u / M) * M ≤ 5 * e / (1 / M) * M := mul_le_mul_of_nonneg_right h (by positivity)
    have e6 : (S.card : ℝ) * (u / M) * M = S.card * u := by field_simp
    have e7 : 5 * e / (1 / (M : ℝ)) * M = 5 * M ^ 2 * e := by field_simp
    rw [e6, e7] at h'
    exact h'
  · obtain ⟨-, h3, S, hSZ, h4, h5⟩ := hT.2 P l hP
    refine ⟨fun z hz => Finset.mem_filter.2 ⟨hZ hz, h3 z hz⟩, h4.trans (Finset.card_le_card fun z hz => ?_)⟩
    exact Finset.mem_inter.2 ⟨hSZ hz, Finset.mem_filter.2 ⟨hZ (hSZ hz), h5 z hz⟩⟩

end NonposCharge.Proofs.Cnt
