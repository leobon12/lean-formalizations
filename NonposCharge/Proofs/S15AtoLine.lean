import NonposCharge.Proofs.S15Shf
import NonposCharge.Proofs.S15EpiCross
import NonposCharge.Proofs.S15Lev

/-!
# Lines `s ↦ h^p + s(φ - p(φ))` (preparation of Lemmas 15.19 and 15.20)

* `Pinning.meas`: the pinning is the integral of a probability measure `μ_p` for continuous functions.
* `lineT D g ψ a b s = D_{g + sψ}(C_a,S_b)`. For almost every `g = h^p` it is positive, finite and continuous in `s` (`eq:linecont`).
* `line_null_iff`: Fubini and Lemma 15.18: `P[h^p ∈ A] = 0` if and only if almost every line spends time zero in `A`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-! ### The pinning measure -/

/-- The measure `μ_p`: `ϱ dx`, or the uniform measure of the unit sphere. -/
def pinMeas : Pinning d → Measure (Space d)
  | .density ϱ _ _ => volume.withDensity fun x => ENNReal.ofReal (ϱ x)
  | .sphere => unitSphereProb d

theorem isProbabilityMeasure_pinMeas (hd : 3 ≤ d) (pin : Pinning d) : IsProbabilityMeasure (pinMeas pin) := by
  cases pin with
  | density ϱ h0 h1 =>
    refine ⟨?_⟩
    rw [pinMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (ϱ.continuous.integrable_of_hasCompactSupport ϱ.hasCompactSupport) (Eventually.of_forall h0), h1, ENNReal.ofReal_one]
  | sphere => exact isProbabilityMeasure_unitSphereProb (by omega)

theorem value_ofCont (pin : Pinning d) (f : C(Space d, ℝ)) : pin.value (ofCont f) = ∫ x, f x ∂(pinMeas pin) := by
  cases pin with
  | density ϱ h0 h1 =>
    change ofCont f ϱ = _
    rw [ofCont_apply, pinMeas, integral_withDensity_eq_integral_toReal_smul ϱ.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]
  | sphere =>
    change sphereAvg (ofCont f) 1 0 = _
    rw [sphereAvg_ofCont]
    simp only [zero_add, one_smul]
    rfl

/-- There is a sphere all of whose neighbourhoods have positive mass. -/
theorem exists_charged_sphere (hd : 3 ≤ d) (pin : Pinning d) :
    ∃ (z : Space d) (r : ℝ), 0 < r ∧ ∀ w ∈ Metric.sphere z r, ∀ δ : ℝ, 0 < δ → 0 < pinMeas pin (Metric.ball w δ) := by
  cases pin with
  | density ϱ h0 h1 =>
    obtain ⟨z, hz⟩ : ∃ z, 0 < ϱ z := by
      by_contra h
      push Not at h
      have h2 : ∀ x, ϱ x = 0 := fun x => le_antisymm (h x) (h0 x)
      simp [h2] at h1
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const ϱ.continuous) z hz
    refine ⟨z, r / 2, half_pos hr, fun w hw δ hδ => ?_⟩
    have hwz : w ∈ Metric.ball z r := by rw [Metric.mem_ball, Metric.mem_sphere.1 hw]; linarith
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [pinMeas, withDensity_apply _ Metric.isOpen_ball.measurableSet, lintegral_eq_zero_iff ϱ.continuous.measurable.ennreal_ofReal] at h
    have h3 := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 h
    have h4 : volume (Metric.ball w δ ∩ Metric.ball z r) = 0 := by
      refine measure_mono_null (fun x hx => ?_) h3
      intro h5
      have h6 : ENNReal.ofReal (ϱ x) = 0 := h5 hx.1
      exact absurd (ENNReal.ofReal_eq_zero.1 h6) (not_le.2 (hsub hx.2))
    exact ((Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume ⟨w, Metric.mem_ball_self hδ, hwz⟩).ne' h4
  | sphere =>
    refine ⟨0, 1, one_pos, fun w hw δ hδ => ?_⟩
    have hne : Nontrivial (Space d) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
    change 0 < unitSphereProb d (Metric.ball w δ)
    rw [unitSphereProb, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) ?_
    exact ((Metric.isOpen_ball.preimage continuous_subtype_val).measure_pos _ ⟨⟨w, hw⟩, Metric.mem_ball_self hδ⟩).ne'

/-- Smooth functions between a compact set and a bounded open neighbourhood. -/
theorem exists_test_bump {A O : Set (Space d)} (hA : IsCompact A) (hO : IsOpen O) (hb : Bornology.IsBounded O) (h : A ⊆ O) :
    ∃ φ : Test d, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ (∀ x ∈ A, φ x = 1) ∧ ∀ x, x ∉ O → φ x = 0 := by
  obtain ⟨f, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ (Space d)) hO.isClosed_compl hA.isClosed
    (disjoint_left.2 fun x hx hx' => hx (h hx'))
  have hc : HasCompactSupport (f : Space d → ℝ) := by
    refine HasCompactSupport.intro hb.isCompact_closure fun x hx => h0 fun h' => hx (subset_closure h')
  exact ⟨⟨f, f.contMDiff.contDiff, hc, subset_univ _⟩, fun x => (h2 x).1, fun x => (h2 x).2, fun x hx => h1 hx, fun x hx => h0 hx⟩

/-! ### Comparison of weights -/

theorem crossT_le_mul {E E' : Space d × Space d → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (h : ∀ p, E p ≤ c * E' p) (a b : ℝ) :
    crossT E a b ≤ c * crossT E' a b := by
  rw [crossT, crossT, setDist_eq_iInf_prod, setDist_eq_iInf_prod]
  simp only [ENNReal.mul_iInf_of_ne hc0 hc]
  exact iInf₂_mono fun p _ => h p

theorem weyl_le_mul (D : ExtMetric (Space d)) {w w' : Space d → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ x, w' x ≤ c * w x) (p : Space d × Space d) :
    weyl D w' p ≤ ENNReal.ofReal c * weyl D w p := by
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_weyl fun P a b hP hL ha hb => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  have h1 := weyl_le D w' hP hL
  rw [ha, hb] at h1
  refine h1.trans ?_
  unfold arcIntegral
  rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (h _)

/-! ### Lines -/

/-- `s ↦ D_{g + sψ}(C_a,S_b)` -/
def lineT (D : Distribution d → LSCMetric (Space d)) (g : Distribution d) (ψ : C(Space d, ℝ)) (a b s : ℝ) : ℝ≥0∞ :=
  crossT (D (addFun g (s • ψ))) a b

/-- What is needed of one outcome: (A3) for all functions at once and local regularity. -/
structure GoodOutcome (ξ : ℝ) (D : Distribution d → LSCMetric (Space d)) (g : Distribution d) : Prop where
  weyl_eq : ∀ (f : C(Space d, ℝ)) (p : Space d × Space d), D (addFun g f) p = weyl (D g).toExtMetric (fun z => Real.exp (ξ * f z)) p
  regular : IsLocallyRegular (D g).toExtMetric

theorem ae_goodOutcome [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) : ∀ᵐ ω ∂P, GoodOutcome ξ D (S.hp pin ω) := by
  have := S.isProbabilityMeasure
  refine IsLGFPlusCont.of_type hd K (GoodOutcome ξ D) (fun P _ η hη => ?_) P (S.hp pin) (S.isLGFPlusCont_hp pin)
  filter_upwards [hD.weyl P η hη, axioms_locallyRegular hd hξ hD P η hη] with ω h1 h2
  exact ⟨fun f p => h1 f p.1 p.2, h2⟩

section Line

variable {ξ : ℝ} {D : Distribution d → LSCMetric (Space d)} {g : Distribution d}

theorem lineT_zero (ψ : C(Space d, ℝ)) (a b : ℝ) : lineT D g ψ a b 0 = crossT (D g) a b := by
  rw [lineT, zero_smul, addFun_zero]

theorem lineT_shift (ψ : C(Space d, ℝ)) (a b s t : ℝ) : lineT D (addFun g (s • ψ)) ψ a b t = lineT D g ψ a b (s + t) := by
  rw [lineT, lineT, addFun_addFun, add_smul]

/-- `eq:linecont` -/
theorem GoodOutcome.lineT_le (h : GoodOutcome ξ D g) (hξ : 0 < ξ) {ψ : C(Space d, ℝ)} {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) (a b s t : ℝ) :
    lineT D g ψ a b t ≤ ENNReal.ofReal (Real.exp (ξ * M * |t - s|)) * lineT D g ψ a b s := by
  refine crossT_le_mul (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top (fun p => ?_) a b
  rw [h.weyl_eq, h.weyl_eq]
  refine weyl_le_mul _ (Real.exp_pos _) (fun x => ?_) p
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  have h1 : (t - s) * ψ x ≤ |t - s| * M := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))
  nlinarith

theorem GoodOutcome.lineT_lt_top (h : GoodOutcome ξ D g) (hξ : 0 < ξ) {ψ : C(Space d, ℝ)} {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) {a b : ℝ}
    (hT : crossT (D g) a b < ∞) (s : ℝ) : lineT D g ψ a b s < ∞ := by
  refine (h.lineT_le hξ hM a b 0 s).trans_lt ?_
  rw [lineT_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT

theorem GoodOutcome.continuous_lineT (h : GoodOutcome ξ D g) (hξ : 0 < ξ) {ψ : C(Space d, ℝ)} {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) {a b : ℝ}
    (hT : crossT (D g) a b < ∞) : Continuous (lineT D g ψ a b) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have hs := h.lineT_lt_top hξ hM hT s
  have h1 : Tendsto (fun t => ENNReal.ofReal (Real.exp (ξ * M * |t - s|))) (𝓝 s) (𝓝 1) := by
    have : Continuous fun t : ℝ => ENNReal.ofReal (Real.exp (ξ * M * |t - s|)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using this.tendsto s
  have h2 : Tendsto (fun t => ENNReal.ofReal (Real.exp (ξ * M * |t - s|)) * lineT D g ψ a b s) (𝓝 s) (𝓝 (lineT D g ψ a b s)) := by
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hs.ne)
  have h3 : Tendsto (fun t => (ENNReal.ofReal (Real.exp (ξ * M * |t - s|)))⁻¹ * lineT D g ψ a b s) (𝓝 s) (𝓝 (lineT D g ψ a b s)) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_inv_iff.2 h1) (Or.inr hs.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 h2 (fun t => ?_) fun t => h.lineT_le hξ hM a b s t
  have h4 := h.lineT_le hξ hM a b t s
  rw [abs_sub_comm] at h4
  have h0 : ENNReal.ofReal (Real.exp (ξ * M * |t - s|)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  exact (ENNReal.inv_mul_le_iff h0 ENNReal.ofReal_ne_top).2 h4

end Line

/-- `φ - p(φ)` is bounded. -/
theorem exists_pinShift_bound (pin : Pinning d) (φ : Test d) : ∃ M : ℝ, ∀ x, |pinShift pin φ x| ≤ M := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  refine ⟨C + |pin.value (ofCont (testC φ))|, fun x => ?_⟩
  exact (abs_sub _ _).trans (add_le_add_left (hC x) _)

theorem measurable_lineShift (ψ : C(Space d, ℝ)) : Measurable fun x : Distribution d × ℝ => addFun x.1 (x.2 • ψ) := by
  refine HigherDimLQGMetric.Measurable.addFun measurable_fst (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  exact measurable_snd.mul_const _

/-- `P[h^p ∈ A] = 0` if and only if almost surely `{s : h^p + s(φ - p(φ)) ∈ A}` has Lebesgue measure zero. -/
theorem line_null_iff [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (φ : Test d)
    {A : Set (Distribution d)} (hA : MeasurableSet A) :
    P {ω | S.hp pin ω ∈ A} = 0 ↔ ∀ᵐ ω ∂P, volume {s : ℝ | addFun (S.hp pin ω) (s • pinShift pin φ) ∈ A} = 0 := by
  have := S.isProbabilityMeasure
  have hm : Measurable fun x : Ω × ℝ => addFun (S.hp pin x.1) (x.2 • pinShift pin φ) :=
    (measurable_lineShift (pinShift pin φ)).comp (((S.measurable_hp pin).comp measurable_fst).prodMk measurable_snd)
  have hE : MeasurableSet {x : Ω × ℝ | addFun (S.hp pin x.1) (x.2 • pinShift pin φ) ∈ A} := hm hA
  have hs : ∀ s : ℝ, P {ω | addFun (S.hp pin ω) (s • pinShift pin φ) ∈ A} = 0 ↔ P {ω | S.hp pin ω ∈ A} = 0 := fun s => by
    have h := law_shift_equiv hd S pin φ s
    have hm' : Measurable fun ω => addFun (S.hp pin ω) (s • pinShift pin φ) := hm.comp (measurable_id.prodMk measurable_const)
    have e1 := Measure.map_apply (μ := P) hm' hA
    have e2 := Measure.map_apply (μ := P) (S.measurable_hp pin) hA
    change P (_ ⁻¹' A) = 0 ↔ P (_ ⁻¹' A) = 0
    rw [← e1, ← e2]
    exact ⟨fun h' => h.2 h', fun h' => h.1 h'⟩
  constructor
  · intro h
    have hE' : MeasurableSet (Prod.swap ⁻¹' {x : Ω × ℝ | addFun (S.hp pin x.1) (x.2 • pinShift pin φ) ∈ A}) := measurable_swap hE
    exact ae_section_null hE'.nullMeasurableSet (μ := volume) (ν := P) (Eventually.of_forall fun s => (hs s).2 h)
  · intro h
    obtain ⟨s, h1⟩ := (ae_section_null hE.nullMeasurableSet (μ := P) (ν := volume) h).exists
    exact (hs s).1 h1

end NonposCharge.Proofs
