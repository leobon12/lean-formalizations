import NonposCharge.Defs.S16
import NonposCharge.Proofs.S14Tai
import NonposCharge.Proofs.S02Pin

/-!
# Lemma 16.8 (`lem:crosstail`), parts (a) and (b): crossings at one scale

The constants of (a) are chosen on one fixed setup; the law of `𝖳_1(0)`, a Borel function of `h`, is the same for all setups.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `∫_P w d len_D ≥ c len_D(P)` if `w ≥ c` on `P`. -/
theorem le_arcIntegral_of_le (D : ExtMetric (Space d)) {w : Space d → ℝ} {Q : ℝ → Space d} {a b c : ℝ} (hQ : D.IsCurve Q a b)
    (hL : D.len Q a b ≠ ∞) (h : ∀ t ∈ Icc a b, c ≤ w (Q t)) : ENNReal.ofReal c * D.len Q a b ≤ arcIntegral D w Q hQ hL := by
  have h1 : ∀ᵐ t ∂(curveArclengthMeasure (D.pt ∘ Q) hQ.1 hQ.2 hL), ENNReal.ofReal c ≤ ENNReal.ofReal (w (Q t)) := by
    unfold curveArclengthMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))
  refine le_trans ?_ (lintegral_mono_ae h1)
  rw [lintegral_const]
  exact le_of_eq (congrArg _ (curveArclengthMeasure_univ (D.pt ∘ Q) hQ.1 hQ.2 hL).symm)

/-- The deterministic step of (a). -/
theorem crossing_weight_ge {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {G : Space d → ℝ} (hGc : Continuous G) {M : ℝ}
    (hG : ∀ x ∈ cbox (0 : Space d) 2, |G x| ≤ M) :
    ENNReal.ofReal (Real.exp (-(ξ * M))) * (⨅ x ∈ cbox (0 : Space d) 1, ⨅ y ∈ (obox x 1)ᶜ, D (x, y)) ≤
      setDist (weylMet D fun x => Real.exp (ξ * G x)) (cbox 0 1) (lsph 0 2) := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  have hwc : Continuous fun x => Real.exp (ξ * G x) := by fun_prop
  have hw0 : ∀ x, 0 < Real.exp (ξ * G x) := fun _ => Real.exp_pos _
  have hy1 : y ∉ obox x 1 := fun h => by
    obtain ⟨-, i, hi⟩ := mem_lsph_iff.1 hy
    have h1 : |y i - x i| < 1 := h i
    have h2 : |x i - (0 : Space d) i| ≤ 1 := hx i
    have h3 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
    rw [sub_add_sub_cancel, hi] at h3
    linarith
  have hlen := (weylMet_isLocallyRegular hD hwc hw0).isLength
  set D' := weylMet D fun x => Real.exp (ξ * G x) with hD'
  rw [← hlen x y, internalEDist]
  refine le_iInf fun γ => ?_
  set Q : ℝ → Space d := D'.val ∘ γ.1.extend with hQd
  have hQ : D'.IsCurve Q 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  change _ ≤ D'.len Q 0 1
  by_cases hL : D'.len Q 0 1 = ∞
  · rw [hL]; exact le_top
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  obtain ⟨hQD, hLD⟩ := (weylMet_curve_iff hD hwc hw0 Q 0 1).1 ⟨hQ, hL⟩
  obtain ⟨τ, hτ, hτ0, hτs, hmap⟩ := exists_exit_cube one_pos (isCurve_continuousOn hD hQD) hQ0 (by rwa [hQ1])
  have hQ' : D.IsCurve Q 0 τ := ⟨hτ.1, hQD.2.mono (Icc_subset_Icc_right hτ.2)⟩
  have hL' : D.len Q 0 τ ≠ ∞ := ne_top_of_le_ne_top hLD (curveLength_mono (D.pt ∘ Q) le_rfl hτ.2)
  have h2 : ∀ t ∈ Icc 0 τ, Real.exp (-(ξ * M)) ≤ Real.exp (ξ * G (Q t)) := fun t ht => by
    have h3 : Q t ∈ cbox (0 : Space d) 2 := fun i => by
      have h4 : |Q t i - x i| ≤ 1 := hmap ht i
      have h5 : |x i - (0 : Space d) i| ≤ 1 := hx i
      have h6 := abs_add_le (Q t i - x i) (x i - (0 : Space d) i)
      rw [sub_add_sub_cancel] at h6
      linarith
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 (hG _ h3)).1 hξ
    exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ ENNReal.ofReal (Real.exp (-(ξ * M))) * D (Q 0, Q τ) := by
        gcongr
        exact (iInf₂_le x hx).trans ((iInf₂_le (Q τ) hτs.2).trans (by rw [hQ0]))
    _ ≤ ENNReal.ofReal (Real.exp (-(ξ * M))) * D.len Q 0 τ := by gcongr; exact D.le_len Q hτ.1
    _ ≤ arcIntegral D _ Q hQ' hL' := le_arcIntegral_of_le D hQ' hL' h2
    _ = D'.len Q 0 τ := (weylMet_len hD hwc hw0 Q 0 τ hQ' hL').symm
    _ ≤ D'.len Q 0 1 := curveLength_mono (D'.pt ∘ Q) le_rfl hτ.2

/-- `D ↦ D(A,B)` is a Borel function, for compact `A`, `B`. -/
theorem measurable_setDist {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) :
    Measurable fun D : LSCMetric (Space d) => setDist D A B := by
  simp only [setDist_eq_iInf_prod]
  exact measurable_iInf_compact (hA.prod hB)

/-- Change of variables in the infimum. -/
theorem setDist_scale (D : Space d × Space d → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (z : Space d) :
    setDist D (cbox z r) (lsph z (2 * r)) = setDist (fun p => D (r • p.1 + z, r • p.2 + z)) (cbox 0 1) (lsph 0 2) := by
  have hc : ∀ u : Space d, ∀ i, |(r • u + z) i - z i| = r * |u i - (0 : Space d) i| := fun u i => by
    simp [abs_mul, abs_of_pos hr]
  have h1 : ∀ u : Space d, r • u + z ∈ cbox z r ↔ u ∈ cbox (0 : Space d) 1 := fun u =>
    forall_congr' fun i => by rw [hc]; exact mul_le_iff_le_one_right hr
  have h2 : ∀ u : Space d, r • u + z ∈ lsph z (2 * r) ↔ u ∈ lsph (0 : Space d) 2 := fun u => by
    simp only [mem_lsph_iff, hc]
    refine and_congr (forall_congr' fun i => ?_) (exists_congr fun i => ?_)
    · rw [mul_comm r]; exact mul_le_mul_iff_left₀ hr
    · rw [mul_comm r]; exact mul_left_inj' hr.ne'
  have h3 : ∀ x : Space d, r • (r⁻¹ • (x - z)) + z = x := fun x => by rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  refine le_antisymm (le_iInf₂ fun u hu => le_iInf₂ fun v hv => iInf₂_le_of_le _ ((h1 u).2 hu) (iInf₂_le _ ((h2 v).2 hv)))
    (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
  have h4 := iInf₂_le_of_le (f := fun u (_ : u ∈ cbox (0 : Space d) 1) => ⨅ v ∈ lsph (0 : Space d) 2, D (r • u + z, r • v + z)) (r⁻¹ • (x - z))
    ((h1 _).1 (by rwa [h3])) (iInf₂_le (r⁻¹ • (y - z)) ((h2 _).1 (by rwa [h3])))
  rwa [h3, h3] at h4

variable [NeZero d] {K : NoiseKernel d}

/-- The law of `𝖳_1(0)`, and of every Borel function of `h`, is the same for all setups. -/
theorem prob_h_eq (hd : 3 ≤ d) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P')
    {E : Set (Distribution d)} (hE : MeasurableSet E) : P {ω | S.h ω ∈ E} = P' {ω | S'.h ω ∈ E} := by
  have h : P.map (S.hp .sphere) E = P'.map (S'.hp .sphere) E := by rw [S.map_hp_eq hd S' .sphere]
  rwa [Measure.map_apply (S.measurable_hp .sphere) hE, Measure.map_apply (S'.measurable_hp .sphere) hE] at h

theorem measurable_crossAt {ξ q : ℝ} {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ q X)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r : ℝ) (z : Space d) : Measurable (S.crossAt X r z) :=
  (measurable_setDist (isCompact_cbox z r) (isCompact_lsph z (2 * r))).comp (hX.measurable.comp (S.measurable_hp .sphere))

/-- The two tails together. -/
theorem two_tails {c₁ c₂ C₁ C₂ ξ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hξ : 0 < ξ) {v : ℝ} (hv : 0 ≤ v) :
    C₁ * Real.exp (-c₁ * (v / 2) ^ 2 / Real.log (v / 2 + 2)) + C₂ * Real.exp (-c₂ * (v / (2 * ξ)) ^ 2) ≤
      (C₁ + C₂) * Real.exp (-(min (c₁ / 4) (c₂ / (4 * ξ ^ 2) * Real.log 2)) * v ^ 2 / Real.log (v + 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 : Real.log 2 ≤ Real.log (v / 2 + 2) := Real.log_le_log two_pos (by linarith)
  have h1 : Real.log (v / 2 + 2) ≤ Real.log (v + 2) := Real.log_le_log (by linarith) (by linarith)
  have hl : 0 < Real.log (v + 2) := by linarith
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  set c := min (c₁ / 4) (c₂ / (4 * ξ ^ 2) * Real.log 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have e1 : c * v ^ 2 / Real.log (v + 2) ≤ c₁ * (v / 2) ^ 2 / Real.log (v / 2 + 2) :=
    div_le_div₀ (by positivity) (by have := mul_le_mul_of_nonneg_right (min_le_left (c₁ / 4) (c₂ / (4 * ξ ^ 2) * Real.log 2)) hv2; linarith)
      (by linarith) h1
  have e2 : c * v ^ 2 / Real.log (v + 2) ≤ c₂ * (v / (2 * ξ)) ^ 2 := by
    rw [div_le_iff₀ hl]
    calc c * v ^ 2 ≤ c₂ / (4 * ξ ^ 2) * Real.log 2 * v ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hv2
      _ = c₂ * (v / (2 * ξ)) ^ 2 * Real.log 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h0.trans h1) (by positivity)
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂)
  · rw [neg_mul, neg_mul, neg_div, neg_div]; exact neg_le_neg e1
  · rw [neg_mul, neg_mul, neg_div]; exact neg_le_neg e2

/-- **Lemma 16.8(a)**, on every probability space. -/
theorem crossing_tail (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | S.crossAt X 1 0 ω < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := axioms_escape_tail hd K hξ hq hX (cbox 0 1) 1 (isCompact_cbox _ _).isBounded one_pos
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := sv01_11_correction_gaussianTail (by omega) S₀.whiteNoise S₀.isPrePinned S₀.coarse (isCompact_cbox (0 : Space d) 2)
  refine ⟨min (c₁ / 4) (c₂ / (4 * ξ ^ 2) * Real.log 2), C₁ + C₂, lt_min (by positivity) (mul_pos (by positivity) (Real.log_pos one_lt_two)),
    by positivity, fun {Ω} _ {P} S v hv => ?_⟩
  have hE : MeasurableSet {g : Distribution d | setDist (X g) (cbox 0 1) (lsph 0 (2 * 1)) < ENNReal.ofReal (Real.exp (-v))} :=
    measurableSet_lt ((measurable_setDist (isCompact_cbox _ _) (isCompact_lsph _ _)).comp hX.measurable) measurable_const
  refine (prob_h_eq hd S S₀ hE).trans_le ?_
  refine (measure_mono_ae (t := {ω | ⨅ x ∈ cbox (0 : Space d) 1, ⨅ y ∈ (obox x 1)ᶜ, S₀.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-(v / 2)))} ∪
    {ω | v / (2 * ξ) < compactCoarseSup (fun x ω => S₀.g ω x) S₀.coarse.continuous (cbox 0 2) (isCompact_cbox _ _) ω +
      |sphereAvg (fineCoarseSum S₀.Hfine S₀.g ω) 1 0|}) ?_).trans ((measure_union_le _ _).trans ((add_le_add (h₁ S₀ _ (by linarith)) (h₂ _ (by positivity))).trans ?_))
  · filter_upwards [ae_weylMet hd hξ hX S₀, ae_isLocallyRegular_barMet hd hξ hX S₀] with ω hw hreg hω
    by_contra hno
    have hno1 : ENNReal.ofReal (Real.exp (-(v / 2))) ≤ ⨅ x ∈ cbox (0 : Space d) 1, ⨅ y ∈ (obox x 1)ᶜ, S₀.barMet X ω (x, y) :=
      not_lt.1 fun h => hno (Or.inl h)
    have hno2 : compactCoarseSup (fun x ω => S₀.g ω x) S₀.coarse.continuous (cbox 0 2) (isCompact_cbox _ _) ω +
        |sphereAvg (fineCoarseSum S₀.Hfine S₀.g ω) 1 0| ≤ v / (2 * ξ) := not_lt.1 fun h => hno (Or.inr h)
    have hG : ∀ x ∈ cbox (0 : Space d) 2, |S₀.G ω x| ≤ v / (2 * ξ) := fun x hx => by
      have : CompactSpace (cbox (0 : Space d) 2) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
      have h1 : |S₀.g ω x| ≤ compactCoarseSup (fun x ω => S₀.g ω x) S₀.coarse.continuous (cbox 0 2) (isCompact_cbox _ _) ω :=
        ContinuousMap.norm_coe_le_norm (⟨fun x : cbox (0 : Space d) 2 => S₀.g ω x.1, (S₀.coarse.continuous ω).comp continuous_subtype_val⟩ : C(_, ℝ)) ⟨x, hx⟩
      exact (abs_sub _ _).trans ((add_le_add h1 le_rfl).trans hno2)
    have h3 := crossing_weight_ge hξ.le hreg (S₀.G ω).continuous hG
    rw [← hw (S₀.G ω)] at h3
    refine absurd (hω : setDist (X (S₀.h ω)) (cbox 0 1) (lsph 0 (2 * 1)) < _) (not_lt.2 ?_)
    rw [mul_one]
    refine le_trans ?_ h3
    calc ENNReal.ofReal (Real.exp (-v)) = ENNReal.ofReal (Real.exp (-(ξ * (v / (2 * ξ))))) * ENNReal.ofReal (Real.exp (-(v / 2))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; field_simp; ring
      _ ≤ _ := by gcongr
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (two_tails hc₁ hc₂ hC₁ hC₂ hξ hv)

omit [NeZero d] in
theorem addConst_addConst' (g : Distribution d) (a b : ℝ) : addConst (addConst g a) b = addConst g (a + b) := by
  change g + ofCont _ + ofCont _ = g + ofCont _
  rw [add_assoc, ← ofCont_add]
  congr 2

/-- **Lemma 16.8(b)**. -/
theorem crossing_law (hd : 3 ≤ d) {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r : ℝ) (z : Space d) (hr : 0 < r) :
    P.map (fun ω => ENNReal.ofReal (r ^ (-(ξ * charge K ξ)) * Real.exp (-ξ * sphereAvg (S.h ω) r z)) * S.crossAt X r z ω) = P.map (S.crossAt X 1 0) := by
  have := S.isProbabilityMeasure
  set c := -Real.logb 2 r with hc
  have hrc : (2 : ℝ) ^ (-c) = r := by rw [hc, neg_neg, Real.rpow_logb two_pos (by norm_num) hr]
  obtain ⟨S', hS'⟩ := Setup.exists_setup (noise_scaling hd S c z (LinearIsometryEquiv.refl ℝ (Space d))).1 K
  have h1 := (pinned_scaling hd S c z S' hS').1
  rw [hrc] at h1
  have h2 : (fun ω => ENNReal.ofReal (r ^ (-(ξ * charge K ξ)) * Real.exp (-ξ * sphereAvg (S.h ω) r z)) * S.crossAt X r z ω) =ᵐ[P] S'.crossAt X 1 0 := by
    filter_upwards [h1, hX.covariance P S.h (S.isLGFPlusCont_hp .sphere) r hr z, hX.addConst P S'.h (S'.isLGFPlusCont_hp .sphere)] with ω e1 e2 e3
    have e4 : ∀ p : Space d × Space d, X (S.h ω) (r • p.1 + z, r • p.2 + z) =
        ENNReal.ofReal (Real.exp (ξ * (sphereAvg (S.h ω) r z + charge K ξ * Real.log r))) * X (S'.h ω) p := fun p => by
      rw [e2, e1, addConst_addConst', e3]
    rw [Setup.crossAt, setDist_scale _ hr, funext e4, setDist_mul _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add, Setup.crossAt, mul_one]
    rw [show Real.log r * -(ξ * charge K ξ) + -ξ * sphereAvg (S.h ω) r z + ξ * (sphereAvg (S.h ω) r z + charge K ξ * Real.log r) = 0 by ring,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [Measure.map_congr h2]
  have hm := (measurable_setDist (isCompact_cbox (0 : Space d) 1) (isCompact_lsph (0 : Space d) (2 * 1))).comp hX.measurable
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply (measurable_crossAt hX S' 1 0) hE, Measure.map_apply (measurable_crossAt hX S 1 0) hE]
  exact prob_h_eq hd S' S (hm hE)

end NonposCharge.Proofs
