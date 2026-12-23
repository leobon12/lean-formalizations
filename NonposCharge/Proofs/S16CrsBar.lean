import NonposCharge.Proofs.S16CrsAll
import NonposCharge.Proofs.S02PathArm

/-!
# Proposition 16.9 (`prop:barriers`): barriers

`𝖳_r(z)` is a Borel function of `h`, so Lemma 16.8(c) holds on every probability space by the equality of the laws of `h`. Lemma 16.1 is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- A path from `C_r(z)` to the complement of `C_{2r}(z)` meets `∂C_{2r}(z)`. -/
theorem setDist_le_of_length {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {r : ℝ} (hr : 0 < r) {z x y : Space d}
    (hx : x ∈ cbox z r) (hy : y ∉ cbox z (2 * r)) : setDist D (cbox z r) (lsph z (2 * r)) ≤ D (x, y) := by
  rw [← hD.isLength x y, internalEDist]
  refine le_iInf fun γ => ?_
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : D.IsCurve Q 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  change _ ≤ D.len Q 0 1
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  obtain ⟨a, ha, b, hb, h⟩ := exists_arm (isCurve_continuousOn hD hQ) z hr (by linarith : r < 2 * r) ⟨0, by simp, by rwa [hQ0]⟩
    ⟨1, by simp, by rw [hQ1]; exact fun h => hy (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)⟩
  obtain ⟨t, ht, hts⟩ : ∃ t ∈ Icc (0 : ℝ) 1, Q t ∈ lsph z (2 * r) := by
    rcases h.2.2 with h | h
    · exact ⟨b, hb, h.2⟩
    · exact ⟨a, ha, h.1⟩
  calc _ ≤ D (Q 0, Q t) := by rw [hQ0]; exact iInf₂_le_of_le x hx (iInf₂_le (Q t) hts)
    _ ≤ D.len Q 0 t := D.le_len Q ht.1
    _ ≤ D.len Q 0 1 := curveLength_mono (D.pt ∘ Q) le_rfl ht.2

/-- `E = c D` has the same singular points. -/
theorem isSingular_of_scale {D E : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ p, E p = ENNReal.ofReal c * D p) {z : Space d}
    (hz : IsSingular D z) : IsSingular E z := fun y hy => by
  rw [h, hz y hy, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']

theorem boundedSets_of_scale {D E : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ p, E p = ENNReal.ofReal c * D p)
    (hD : BoundedSetsBounded D) : BoundedSetsBounded E := fun A ⟨L, hL⟩ => by
  refine hD A ⟨L / c.toNNReal, fun x hx y hy => ?_⟩
  have h1 := hL x hx y hy
  rw [h, mul_comm] at h1
  rw [ENNReal.coe_div (Real.toNNReal_pos.2 hc).ne']
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top)).2 h1

theorem tendsto_barrier {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (fun i : ℕ => ENNReal.ofReal (Real.exp (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ)))) atTop (𝓝 ∞) :=
  ENNReal.tendsto_ofReal_nhds_top.2 (Real.tendsto_exp_atTop.comp (tendsto_quarter.const_mul_atTop (half_pos hξ)))

/-- (a) for one outcome. -/
theorem isSingular_of_crossings {ξ : ℝ} (hξ : 0 < ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {z : Space d}
    (h : ∃ᶠ i : ℕ in atTop, ENNReal.ofReal (Real.exp (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))) ≤
      setDist D (cbox z ((2 : ℝ) ^ (-(i : ℝ)))) (lsph z (2 * (2 : ℝ) ^ (-(i : ℝ))))) : IsSingular D z := fun y hy => by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ z j := by
    by_contra hno
    push Not at hno
    exact hy (by ext j; exact hno j)
  have h1 : Tendsto (fun i : ℕ => 2 * (2 : ℝ) ^ (-(i : ℝ))) atTop (𝓝 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h2
    refine h2.congr fun i => ?_
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  have h3 := h1.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hj))
  have h4 := (tendsto_barrier hξ).eventually_const_lt (lt_top_iff_ne_top.2 hne)
  obtain ⟨i, h5, h6, h7⟩ := (h.and_eventually (h3.and h4)).exists
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ)) := by positivity
  exact absurd (h5.trans (setDist_le_of_length hD hr (x := z) (fun k => by simpa using hr.le) fun hy' => absurd (hy' j) (not_le.2 h6))) (not_le.2 h7)

/-- (b) for one outcome. -/
theorem boundedSets_of_crossings {ξ : ℝ} (hξ : 0 < ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D)
    (h : ∃ᶠ i : ℕ in atTop, ENNReal.ofReal (Real.exp (ξ / 2 * (i : ℝ) ^ (1 / 4 : ℝ))) ≤
      setDist D (cbox 0 ((2 : ℝ) ^ i)) (lsph 0 (2 * (2 : ℝ) ^ i))) : BoundedSetsBounded D := fun A ⟨L, hL⟩ => by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact Bornology.isBounded_empty
  have h3 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop ‖a‖
  have h4 := (tendsto_barrier hξ).eventually_const_lt (ENNReal.coe_lt_top (r := L))
  obtain ⟨i, h5, h6, h7⟩ := (h.and_eventually (h3.and h4)).exists
  refine (isCompact_cbox (0 : Space d) (2 * (2 : ℝ) ^ i)).isBounded.subset fun b hb => ?_
  by_contra hno
  have ha' : a ∈ cbox (0 : Space d) ((2 : ℝ) ^ i) := fun k => by simpa using (PiLp.norm_apply_le a k).trans h6
  exact absurd ((h5.trans (setDist_le_of_length hD (by positivity) ha' hno)).trans (hL a ha b hb)) (not_le.2 h7)

section

variable [NeZero d] {K : NoiseKernel d}

/-- Transfer of the crossings from `Type` to any universe. -/
theorem crossings_transfer (hd : 3 ≤ d) {ξ q : ℝ} {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ q X)
    (z : Space d) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞)
    (h : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, b i ≤ S.crossAt X (r i) z ω)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, b i ≤ S.crossAt X (r i) z ω := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  have hE : MeasurableSet {g : Distribution d | ∃ᶠ i : ℕ in atTop, b i ≤ setDist (X g) (cbox z (r i)) (lsph z (2 * r i))} := by
    simp only [frequently_atTop, ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le measurable_const
      ((measurable_setDist (isCompact_cbox _ _) (isCompact_lsph _ _)).comp hX.measurable))
  rw [ae_iff]
  exact (prob_h_eq hd S S₀ hE.compl).trans (ae_iff.1 (h S₀))

/-- `X_{h^pin}` is a multiple of `X_h`, on every probability space. -/
theorem ae_hp_scale (hd : 3 ≤ d) {ξ q : ℝ} {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ q X)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ p, (X (S.hp pin ω)).toExtMetric p = ENNReal.ofReal c * (X (S.h ω)).toExtMetric p := by
  have := S.isProbabilityMeasure
  have h1 := IsLGFPlusCont.of_type hd K (fun g => ∀ (c : ℝ) (x y : Space d),
    X (addConst g c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * X g (x, y)) (fun P _ η hη => hX.addConst P η hη) P (S.hp .sphere) (S.isLGFPlusCont_hp .sphere)
  filter_upwards [h1] with ω h
  refine ⟨_, Real.exp_pos (ξ * (S.pinConst .sphere ω - S.pinConst pin ω)), fun ⟨x, y⟩ => ?_⟩
  have e : S.hp pin ω = addConst (S.hp .sphere ω) (S.pinConst .sphere ω - S.pinConst pin ω) := by
    rw [S.hp_eq pin, S.hp_eq .sphere, addConst_addConst']
    congr 1; ring
  rw [e]
  exact h _ x y

theorem ae_locallyRegular_h (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ q X)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) : ∀ᵐ ω ∂P, IsLocallyRegular (X (S.hp pin ω)).toExtMetric := by
  have := S.isProbabilityMeasure
  exact IsLGFPlusCont.of_type hd K (fun g => IsLocallyRegular (X g).toExtMetric)
    (fun P _ η hη => axioms_locallyRegular hd hξ hX P η hη) P (S.hp pin) (S.isLGFPlusCont_hp pin)

end

/-- **Proposition 16.9** (`prop:barriers`), barriers, for the field with any pinning. -/
theorem barriers [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    (∀ z : Space d, ∀ᵐ ω ∂P, IsSingular (X (S.hp pin ω)).toExtMetric z) ∧
    (charge K ξ = 0 → ∀ᵐ ω ∂P, BoundedSetsBounded (X (S.hp pin ω)).toExtMetric) := by
  constructor
  · intro z
    filter_upwards [crossings_transfer hd hX z (fun i => (2 : ℝ) ^ (-(i : ℝ))) _ (fun S => ((crossings_all_scales hd hξ hq hX).2 S).2.1 z) S,
      ae_hp_scale hd hX S pin, ae_locallyRegular_h hd hξ hX S .sphere] with ω h1 ⟨c, hc, h2⟩ h3
    exact isSingular_of_scale hc h2 (isSingular_of_crossings hξ h3 h1)
  · intro hq0
    filter_upwards [crossings_transfer hd hX 0 (fun i => (2 : ℝ) ^ i) _ (fun S => ((crossings_all_scales hd hξ hq hX).2 S).2.2 hq0) S,
      ae_hp_scale hd hX S pin, ae_locallyRegular_h hd hξ hX S .sphere] with ω h1 ⟨c, hc, h2⟩ h3
    exact boundedSets_of_scale hc h2 (boundedSets_of_crossings hξ h3 h1)

end NonposCharge.Proofs
