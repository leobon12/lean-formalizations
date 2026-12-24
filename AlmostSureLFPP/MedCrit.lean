import AlmostSureLFPP.SkelD1

/-!
# J17: medians and units

* `crit`: criterion for a unique median (`Z v`, `v ∈ ℝ`, continuous, `→ ∞`, equivalent laws), for almost everywhere measurable variables.
* `quantile_tendsto`: if `X_i → X₀` in probability in `[0,∞]` and `X₀` has one median only, EVERY choice of medians of `X_i` converges to it.
* `ratio_tendsto`: if also `b_i X_i → X'` in probability, then `b_i → Med X' / Med X₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Med

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A continuous function with values `≤ s` at `0` and limit `∞` takes a value in `(s,t)` at a rational time. -/
theorem exists_rat_mem {f : ℝ → ℝ≥0∞} (hf : Continuous f) (hlim : Tendsto f atTop (𝓝 ∞)) {s t : ℝ≥0∞} (hst : s < t) (h0 : f 0 ≤ s) : ∃ r : ℚ, f r ∈ Ioo s t := by
  obtain ⟨c, hsc, hct⟩ := exists_between hst
  obtain ⟨v, hv⟩ := (hlim.eventually (lt_mem_nhds (hct.trans_le le_top))).exists
  obtain ⟨u, rfl⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h0.trans hsc.le⟩ ⟨v, hv.le⟩
  exact Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.preimage hf) ⟨u, hsc, hct⟩

/-- **Criterion for a unique median.** Only the null sets of the laws at rational `v` are compared with those of the law of `Z 0`. -/
theorem crit [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ≥0∞} (hZ : ∀ v, AEMeasurable (Z v) P) (h0 : ∀ᵐ ω ∂P, 0 < Z 0 ω ∧ Z 0 ω < ∞)
    (hc : ∀ᵐ ω ∂P, Continuous (fun v => Z v ω) ∧ Tendsto (fun v => Z v ω) atTop (𝓝 ∞)) (hac : ∀ r : ℚ, P.map (Z r) ≪ P.map (Z 0)) :
    Skel.UniqMed P (Z 0) ∧ 0 < lowerMed P (Z 0) ∧ lowerMed P (Z 0) < ∞ := by
  have e := (hZ 0).ae_eq_mk
  have hhalf : 2⁻¹ ≤ P {ω | Z 0 ω ≤ lowerMed P (Z 0)} := by
    rw [lowerMed_congr e]
    refine (half_le_measure_le_lowerMed (hZ 0).measurable_mk).trans_eq (measure_congr ?_)
    filter_upwards [e] with ω hω
    exact propext (by rw [hω])
  refine ⟨fun m hm => ?_, ?_, lowerMed_lt_top (h0.mono fun _ h => h.2)⟩
  · have hle : lowerMed P (Z 0) ≤ m := sInf_le hm.1
    refine (hle.eq_or_lt.resolve_right fun hlt => ?_).symm
    have hI : NullMeasurableSet {ω | m ≤ Z 0 ω} P := (hZ 0).nullMeasurableSet_preimage measurableSet_Ici
    -- no mass between the two medians
    have h1 : P {ω | Z 0 ω ∈ Ioo (lowerMed P (Z 0)) m} = 0 := by
      have hd : Disjoint {ω | Z 0 ω ≤ lowerMed P (Z 0)} {ω | m ≤ Z 0 ω} := disjoint_left.2 fun ω h h' => (hlt.trans_le (le_trans h' h)).false
      have h2 : 1 ≤ P ({ω | Z 0 ω ≤ lowerMed P (Z 0)} ∪ {ω | m ≤ Z 0 ω}) := by
        rw [measure_union₀ hI hd.aedisjoint, ← ENNReal.inv_two_add_inv_two]
        exact add_le_add hhalf (by simpa only [ENNReal.one_sub_inv_two] using hm.2)
      have hU : NullMeasurableSet ({ω | Z 0 ω ≤ lowerMed P (Z 0)} ∪ {ω | m ≤ Z 0 ω}) P := ((hZ 0).nullMeasurableSet_preimage measurableSet_Iic).union hI
      refine measure_mono_null (fun ω hω => ?_) ((prob_compl_eq_zero_iff₀ hU).2 (le_antisymm prob_le_one h2))
      exact fun h => h.elim (fun h => (not_le.2 hω.1) h) fun h => (not_le.2 hω.2) h
    have h2 : ∀ᵐ ω ∂P, ∀ r : ℚ, Z r ω ∉ Ioo (lowerMed P (Z 0)) m := ae_all_iff.2 fun r => by
      have h3 : P.map (Z 0) (Ioo (lowerMed P (Z 0)) m) = 0 := by rw [Measure.map_apply_of_aemeasurable (hZ 0) measurableSet_Ioo]; exact h1
      have h4 := hac r h3
      rw [Measure.map_apply_of_aemeasurable (hZ r) measurableSet_Ioo] at h4
      exact measure_eq_zero_iff_ae_notMem.1 h4
    have h3 : P {ω | Z 0 ω ≤ lowerMed P (Z 0)} = 0 := measure_eq_zero_iff_ae_notMem.2 <| by
      filter_upwards [h2, hc] with ω h4 h5 h6
      obtain ⟨r, hr⟩ := exists_rat_mem h5.1 h5.2 hlt h6
      exact h4 r hr
    rw [h3] at hhalf
    exact absurd hhalf (by simp)
  · rw [lowerMed_congr e]
    refine lowerMed_pos (hZ 0).measurable_mk ?_
    filter_upwards [e, h0] with ω h1 h2
    exact h1 ▸ h2.1

/-- **Every choice of medians converges**, along any filter; no measurability is needed. -/
theorem quantile_tendsto {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {X₀ : Ω → ℝ≥0∞} (h : TendstoInProb P X l X₀) (hu : Skel.UniqMed P X₀) (hX₀ : 2⁻¹ ≤ P {ω | X₀ ω ≤ lowerMed P X₀})
    {m : ι → ℝ≥0∞} (hm : ∀ i, IsQuantileOf P (X i) 2⁻¹ (m i)) : Tendsto m l (𝓝 (lowerMed P X₀)) := by
  have half : ∀ {x : ℝ≥0∞}, x < 2⁻¹ → ∀ {u : ι → ℝ≥0∞}, Tendsto u l (𝓝 0) → ∀ᶠ i in l, x + u i < 2⁻¹ := fun {x} hx {u} hu => by
    have : Tendsto (fun i => x + u i) l (𝓝 (x + 0)) := tendsto_const_nhds.add hu
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds hx)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', h1, h2⟩ := exists_between ha
    have h3 : P {ω | X₀ ω ≤ a'} < 2⁻¹ := not_le.1 fun h' => (not_le.2 h2) (sInf_le h')
    have h4 := h {p | a < p.1 ∨ p.2 < a'} ((isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_snd continuous_const)) fun e => (lt_or_ge a e).imp id fun he => he.trans_lt h1
    filter_upwards [half h3 h4] with i hi
    refine not_le.1 fun hle => (hi.trans_le (hm i).1).not_ge ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
    rcases le_or_gt (X₀ ω) a' with h5 | h5
    · exact Or.inl h5
    · exact Or.inr fun h6 => h6.elim (fun h7 => (h7.trans_le (le_trans hω hle)).false) fun h7 => (h7.trans h5).false
  · obtain ⟨b', h1, h2⟩ := exists_between hb
    have h3 : P {ω | b' ≤ X₀ ω} < 2⁻¹ := not_le.1 fun h' => h1.ne' <| hu b' ⟨hX₀.trans (measure_mono fun ω hω => le_trans hω h1.le), by rwa [ENNReal.one_sub_inv_two]⟩
    have h4 := h {p | b' < p.2 ∨ p.1 < b} ((isOpen_lt continuous_const continuous_snd).union (isOpen_lt continuous_fst continuous_const)) fun e => (lt_or_ge b' e).imp id fun he => he.trans_lt h2
    filter_upwards [half h3 h4] with i hi
    have h5 := (hm i).2
    rw [ENNReal.one_sub_inv_two] at h5
    refine not_le.1 fun hle => (hi.trans_le h5).not_ge ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
    rcases le_or_gt b' (X₀ ω) with h6 | h6
    · exact Or.inl h6
    · exact Or.inr fun h7 => h7.elim (fun h8 => (h8.trans h6).false) fun h8 => (h8.trans_le (le_trans hle hω)).false

/-- **Limits of units**: `X_i → X₀` and `b_i X_i → X'` in probability, both limits with one median, that of `X₀` in `(0,∞)`: then `b_i → Med X' / Med X₀`. (If `X' = b X₀`, the limit is `b`: `ratio_tendsto_const`.) -/
theorem ratio_tendsto [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {X₀ X' : Ω → ℝ≥0∞} (hX₀ : Measurable X₀) (hX' : Measurable X') {b : ι → ℝ≥0∞} (hb0 : ∀ i, b i ≠ 0) (hb : ∀ i, b i ≠ ∞)
    (h : TendstoInProb P X l X₀) (h' : TendstoInProb P (fun i ω => b i * X i ω) l X') (hu : Skel.UniqMed P X₀) (hu' : Skel.UniqMed P X') (h0 : 0 < lowerMed P X₀) (h1 : lowerMed P X₀ < ∞) :
    Tendsto b l (𝓝 (lowerMed P X' / lowerMed P X₀)) := by
  have h2 := NonposCharge.Proofs.lowerMed_tendsto hX₀ h hu
  have h3 := NonposCharge.Proofs.lowerMed_tendsto hX' h' hu'
  simp only [lowerMed_mul (hb0 _) (hb _)] at h3
  refine (ENNReal.Tendsto.div h3 (Or.inr h0.ne') h2 (Or.inl h1.ne)).congr' ?_
  filter_upwards [h2.eventually (lt_mem_nhds h0), h2.eventually (gt_mem_nhds h1)] with i h4 h5
  exact ENNReal.mul_div_cancel_right h4.ne' h5.ne

theorem ratio_tendsto_const [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {X₀ : Ω → ℝ≥0∞} (hX₀ : Measurable X₀) {b : ι → ℝ≥0∞} (hb0 : ∀ i, b i ≠ 0) (hb : ∀ i, b i ≠ ∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (h : TendstoInProb P X l X₀) (h' : TendstoInProb P (fun i ω => b i * X i ω) l fun ω => c * X₀ ω) (hu : Skel.UniqMed P X₀) (h0 : 0 < lowerMed P X₀) (h1 : lowerMed P X₀ < ∞) : Tendsto b l (𝓝 c) := by
  have key : ∀ x m : ℝ≥0∞, (c * x ≤ m ↔ x ≤ c⁻¹ * m) ∧ (m ≤ c * x ↔ c⁻¹ * m ≤ x) := fun x m => by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc), ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc), mul_comm x c]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hu' : Skel.UniqMed P fun ω => c * X₀ ω := fun m hm => by
    have h2 := hu (c⁻¹ * m) ⟨by simpa only [key] using hm.1, by simpa only [key] using hm.2⟩
    rw [lowerMed_mul hc0 hc, ← h2, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]
  have h3 := ratio_tendsto hX₀ (hX₀.const_mul c) hb0 hb h h' hu hu' h0 h1
  rwa [lowerMed_mul hc0 hc, ENNReal.mul_div_cancel_right h0.ne' h1.ne] at h3

end AlmostSureLFPP.Med
