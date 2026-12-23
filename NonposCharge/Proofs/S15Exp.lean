import NonposCharge.Proofs.S15ExpUp
import NonposCharge.Proofs.S15Epi

/-!
# Lemma 15.5 (`lem:exp3`): exponents of the medians

The median lies between the bounds of Lemmas 15.3 and 15.4. For `(C_a,S_b)` the upper bound is the one for `C_a` and the complement of `C_b` (`eq:crossball`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The lower median lies in `[l,h]` if `P[X < l] < 1/2` and `P[X > h] < 1/2`. -/
theorem lowerMed_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) {l h : ℝ≥0∞}
    (hl : P {ω | X ω < l} < 2⁻¹) (hh : P {ω | h < X ω} < 2⁻¹) : l ≤ lowerMed P X ∧ lowerMed P X ≤ h := by
  constructor
  · by_contra hlt
    exact absurd ((half_le_measure_le_lowerMed (P := P) hX).trans (measure_mono fun ω (hω : X ω ≤ _) => hω.trans_lt (not_le.1 hlt))) (not_le.2 hl)
  · refine sInf_le (show 2⁻¹ ≤ P {ω | X ω ≤ h} from ?_)
    have h1 : {ω | X ω ≤ h} = {ω | h < X ω}ᶜ := by ext ω; simp
    rw [h1, prob_compl_eq_one_sub (measurableSet_lt measurable_const hX), ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left hh.le 1

/-- The exponent of the median of `D_{h^p_t}(A,B)`, if the upper bound of Lemma 15.4 holds for `A`, `B`. -/
theorem median_exponent_of_upper (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d)
    {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty) (hAB : Disjoint A B)
    (hup : ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ => P {ω | ENNReal.ofReal (ε ^ (chi K ξ - δ)) < setDist (S.distE pin ξ ε ω) A B}) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => Real.log (S.medDist pin ξ ε A B) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * charge K ξ - 1)) := by
  have := S.isProbabilityMeasure
  have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := by simp
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos, (hup (e / 2) (half_pos he)).eventually_lt_const hhalf,
    (setDist_lower_exponent hd hξ S pin hA hB hA' hB' hAB (half_pos he)).eventually_lt_const hhalf] with ε hε h1 h2
  obtain ⟨h3, h4⟩ := lowerMed_mem (S.measurable_setDist_distE pin ξ ε A B) h2 h1
  rw [← S.ofReal_medDist pin ξ ε hA' hB'] at h3 h4
  have hm := S.medDist_pos pin ξ ε hA hB hA' hB' hAB
  have h5 := Real.log_le_log (Real.rpow_pos_of_pos hε.1 _) ((ENNReal.ofReal_le_ofReal_iff hm.le).1 h3)
  have h6 := Real.log_le_log hm ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos hε.1 _).le).1 h4)
  rw [Real.log_rpow hε.1] at h5 h6
  have hL : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  have hchi : chi K ξ = 1 - ξ * charge K ξ := rfl
  rw [hchi] at h5 h6
  rw [one_div, Real.log_inv, Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) (half_lt_self he)
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ (neg_pos.2 hL)]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (neg_pos.2 hL)]
    linarith

/-- **Lemma 15.5** (`lem:exp3`). -/
theorem median_exponents (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    (∀ A B : Set (Space d), IsSolid A → IsSolid B → Disjoint A B →
      Tendsto (fun ε : ℝ => Real.log (S.medDist pin ξ ε A B) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * charge K ξ - 1))) ∧
    ∀ a b : ℝ, 0 < a → a < b → Tendsto (fun ε : ℝ => Real.log (S.medDist pin ξ ε (HigherDimLFPP.DGZ.cbox 0 a) (HigherDimLQGMetric.DGZ.lsph 0 b)) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (ξ * charge K ξ - 1)) := by
  have hd0 : 0 < d := by omega
  refine ⟨fun A B hA hB hAB => median_exponent_of_upper hd hξ S pin hA.1 hB.1 (hA.2.mono interior_subset) (hB.2.mono interior_subset) hAB
    fun δ hδ => setDist_upper_exponent hd hξ S pin hA.2 hB.2 hδ, fun a b ha hab => ?_⟩
  refine median_exponent_of_upper hd hξ S pin (isCompact_cbox 0 a) (isCompact_lsph 0 b) (cbox_nonempty ha.le) (lsph_nonempty hd0 (ha.trans hab).le)
    (disjoint_cbox_lsph hab) fun δ hδ => ?_
  have hint : (interior (cbox (0 : Space d) a)).Nonempty :=
    ⟨0, interior_maximal (HigherDimLFPP.DGZ.obox_subset_cbox 0 a) (HigherDimLFPP.DGZ.isOpen_obox 0 a) fun i => by simpa using ha⟩
  have hext : (interior (cbox (0 : Space d) b)ᶜ).Nonempty := by
    rw [(HigherDimLFPP.DGZ.isClosed_cbox 0 b).isOpen_compl.interior_eq]
    obtain ⟨y, hy⟩ := HigherDimLQGMetric.DGZ.lsph_nonempty hd0 (0 : Space d) (show 0 ≤ b + 1 by linarith)
    exact ⟨y, fun h => hy.2 fun i => (h i).trans_lt (by linarith)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (setDist_upper_exponent hd hξ S pin hint hext hδ) (fun _ => zero_le) fun ε => ?_
  refine measure_mono (ofPred_subset_ofPred.2 fun ω hω => hω.trans_le ?_)
  exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => crossT_plDist_le hd ξ (S.hcut pin ε ω) ha hab hx hy

end NonposCharge.Proofs
