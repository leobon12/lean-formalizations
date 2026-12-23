import NonposCharge.Proofs.S16PolFld
import NonposCharge.Proofs.S16PolShl

/-!
# Lemma 16.13 (`lem:polarcell`): one cell

`cell_estimate` is the Gaussian computation. The moment used is `E e^{2aV}`; `Φ(H_m)` and `𝖳'` need not be independent for it, only `H_m(z)` and the pair `(Φ(H_m), 𝖳')`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

/-- `P[min{Z,0} ≤ -at + V] ≤ (a√t)^{-1} e^{-a²t/2} (3M+2)` if `Z` is centered Gaussian with variance `t`, independent of `V`, and `E e^{2aV} ≤ M`. -/
theorem cell_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z V : Ω → ℝ} (hZ : Measurable Z)
    (hV : Measurable V) (hi : IndepFun Z V P) {a : ℝ} {t : ℝ≥0} (ha : 0 < a) (ht : 0 < t) (hlaw : P.map Z = gaussianReal 0 t) {M : ℝ}
    (hM : 0 < M) (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * a * V ω)) ∂P ≤ ENNReal.ofReal M) :
    P {ω | min (Z ω) 0 ≤ -(a * t) + V ω} ≤ ENNReal.ofReal ((a * √t)⁻¹ * Real.exp (-(a ^ 2 / 2 * t)) * (3 * M + 2)) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  have hss : √(t : ℝ) * √t = t := Real.mul_self_sqrt ht0.le
  set e : ℝ := Real.exp (-(a ^ 2 / 2 * t)) with he
  set k : ℝ := (a * √t)⁻¹ with hk
  have hk0 : 0 < k := by positivity
  have he0 : 0 < e := Real.exp_pos _
  -- `V` large
  have h1 : P {ω | a * t / 2 < V ω} ≤ ENNReal.ofReal (k * e * M) := by
    have h2 : ENNReal.ofReal (Real.exp (a ^ 2 * t)) * P {ω | a * t / 2 < V ω} ≤ ENNReal.ofReal M := by
      refine le_trans ?_ ((mul_meas_ge_le_lintegral (by fun_prop : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * a * V ω)))
        (ENNReal.ofReal (Real.exp (a ^ 2 * t)))).trans hexp)
      refine mul_le_mul' le_rfl (measure_mono fun ω hω => ?_)
      have hω' : a * t / 2 < V ω := hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
    have h3 : e ≤ k := by
      have h4 : a * √t ≤ Real.exp (a ^ 2 / 2 * t) := by
        have := Real.add_one_le_exp (a ^ 2 / 2 * t)
        nlinarith [sq_nonneg (a * √t - 1)]
      rw [he, hk, Real.exp_neg]
      exact inv_anti₀ (by positivity) h4
    have h5 : Real.exp (-(a ^ 2 * t)) = e * e := by rw [he, ← Real.exp_add]; congr 1; ring
    calc P {ω | a * t / 2 < V ω} = ENNReal.ofReal (Real.exp (-(a ^ 2 * t))) * (ENNReal.ofReal (Real.exp (a ^ 2 * t)) * P {ω | a * t / 2 < V ω}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 * t))) * ENNReal.ofReal M := mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (e * e * M) := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, h5]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  -- `V` small
  let E : Set (ℝ × ℝ) := {p | p.2 ≤ a * t / 2 ∧ p.1 ≤ -(a * t - p.2)}
  have hE : MeasurableSet E := (measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_fst (by fun_prop))
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hZ.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hV.aemeasurable).2 inferInstance
  have h6 : P {ω | (Z ω, V ω) ∈ E} ≤ ENNReal.ofReal (k * e * (2 * M + 2)) := by
    have h7 : P {ω | (Z ω, V ω) ∈ E} = ∫⁻ ω, P.map Z ((fun z => (z, V ω)) ⁻¹' E) ∂P := by
      have h8 := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hV.aemeasurable).1 hi
      have h9 : P {ω | (Z ω, V ω) ∈ E} = P.map (fun ω => (Z ω, V ω)) E := (Measure.map_apply (hZ.prodMk hV) hE).symm
      rw [h9, h8, Measure.prod_apply_symm hE, lintegral_map (measurable_measure_prodMk_right hE) hV]
    have h10 : ∀ v : ℝ, P.map Z ((fun z => (z, v)) ⁻¹' E) ≤ ENNReal.ofReal (2 * k * e) * (1 + ENNReal.ofReal (Real.exp (2 * a * v))) := fun v => by
      by_cases hv : v ≤ a * t / 2
      · have hx : 0 < a * t - v := by nlinarith [mul_pos ha ht0]
        have h11 : (fun z => (z, v)) ⁻¹' E ⊆ Iic (-(a * t - v)) := fun z hz => hz.2
        refine (measure_mono h11).trans ?_
        rw [hlaw]
        refine (gaussian_lower_tail ht.ne' hx).trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h12 : √(t : ℝ) / (a * t - v) ≤ 2 * k := by
          have h12' : 2 * k = √t / (a * t / 2) := by
            rw [hk]; field_simp; nlinarith [hss]
          rw [h12']
          exact div_le_div_of_nonneg_left hst.le (by positivity) (by linarith)
        have h13 : Real.exp (-(a * t - v) ^ 2 / (2 * t)) ≤ e * Real.exp (a * v) := by
          rw [he, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : -(a * t - v) ^ 2 / (2 * t) = -(a ^ 2 / 2 * t) + a * v - v ^ 2 / (2 * t) := by field_simp; ring
          rw [this]
          have : 0 ≤ v ^ 2 / (2 * t) := by positivity
          linarith
        have h14 : Real.exp (a * v) ≤ 1 + Real.exp (2 * a * v) := by
          have : Real.exp (2 * a * v) = Real.exp (a * v) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [this]; nlinarith [sq_nonneg (Real.exp (a * v) - 1), Real.exp_pos (a * v)]
        calc _ ≤ 2 * k * (e * Real.exp (a * v)) := by gcongr
          _ ≤ 2 * k * (e * (1 + Real.exp (2 * a * v))) := by gcongr
          _ = _ := by ring
      · have : (fun z => (z, v)) ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun z hz => hv hz.1
        rw [this, measure_empty]; exact bot_le
    rw [h7]
    refine (lintegral_mono fun ω => h10 (V ω)).trans ?_
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl hexp)).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hM.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  calc P {ω | min (Z ω) 0 ≤ -(a * t) + V ω} ≤ P ({ω | a * t / 2 < V ω} ∪ {ω | (Z ω, V ω) ∈ E}) := by
        refine measure_mono fun ω hω => ?_
        have hω : min (Z ω) 0 ≤ -(a * t) + V ω := hω
        rcases lt_or_ge (a * t / 2) (V ω) with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rcases min_le_iff.1 hω with h2 | h2
          · change Z ω ≤ _; linarith
          · nlinarith [mul_pos ha ht0]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 h6)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

variable {d : ℕ}

/-- The event of Lemma 16.13 in terms of `Z = H_m(z)`, `Φ(H_m)` and `𝖳'`. -/
theorem cell_event {ξ a t L φ Z : ℝ} (hξ : 0 < ξ) (hL : 0 < L) {T I C : ℝ≥0∞} (hT : 0 < T)
    (hI : ENNReal.ofReal (Real.exp (ξ * (min Z 0 - φ))) ≤ I) (hC : ENNReal.ofReal (Real.exp (ξ * (a * t))) * T ≤ C)
    (h : I * C ≤ ENNReal.ofReal L) : min Z 0 ≤ -(a * t) + (φ + (ξ⁻¹ * Real.log L + ξ⁻¹ * -Real.log T.toReal)) := by
  have h1 : ENNReal.ofReal (Real.exp (ξ * (min Z 0 - φ + a * t))) * T ≤ ENNReal.ofReal L := by
    refine le_trans ?_ ((mul_le_mul' hI hC).trans h)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  have h2 : T ≠ ∞ := fun hh => by
    rw [hh, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  have h3 : 0 < T.toReal := ENNReal.toReal_pos hT.ne' h2
  rw [← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff hL.le] at h1
  have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) h3) h1
  rw [Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp] at h4
  have h5 : min Z 0 - φ + a * t ≤ ξ⁻¹ * (Real.log L - Real.log T.toReal) := by
    rw [inv_mul_eq_div, le_div_iff₀ hξ]; linarith
  rw [mul_sub] at h5
  linarith

/-- **Lemma 16.13** (`lem:polarcell`). -/
theorem one_cell [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (m : ℕ), 1 ≤ m →
      P {ω | (⨅ u ∈ cbox z (3 * (2 : ℝ) ^ (-(m : ℝ))), ENNReal.ofReal (Real.exp (ξ * S.H 0 m u ω))) * S.cellCross ξ X m z ω ≤ ENNReal.ofReal L} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(charge K ξ ^ 2 / 2 * m)) * (m : ℝ) ^ (-(1 / 2) : ℝ)) := by
  set a : ℝ := -charge K ξ with ha
  have ha0 : 0 < a := neg_pos.2 hq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Cs, hCs, hfield⟩ := coarse_field_lower.{0} hd K
  obtain ⟨CΦ, hCΦ, hΦ⟩ := hfield (2 * (2 * a)) (by positivity)
  obtain ⟨c, CT, hc, hCT, htail⟩ := exists_shell_tail hd K hξ hq.le hX
  obtain ⟨CU, hCU, hU⟩ := exists_exp_moment_log.{0} hc hCT (q := 2 * (2 * a) * ξ⁻¹) (by positivity)
  set M : ℝ := CΦ + Real.exp (2 * (2 * a) * (ξ⁻¹ * Real.log L)) * CU with hMd
  have hM : 0 < M := by positivity
  set C₁ : ℝ := (a * √(Real.log 2))⁻¹ * (3 * M + 2) with hC₁
  set C₂ : ℝ := Real.exp (a ^ 2 / 2 * Cs) * √(Cs / Real.log 2) with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun {Ω} _ {P} S z m hm => ?_⟩
  have := S.isProbabilityMeasure
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (2 : ℝ) ^ (-(charge K ξ ^ 2 / 2 * m)) = Real.exp (-(a ^ 2 / 2 * (m * Real.log 2))) := by
    rw [Real.rpow_def_of_pos two_pos, ha]; congr 1; ring
  have hsq : (m : ℝ) ^ (-(1 / 2) : ℝ) = (√(m : ℝ))⁻¹ := by rw [Real.rpow_neg hm0, Real.sqrt_eq_rpow]
  rw [hpow, hsq]
  set g : ℝ := Real.exp (-(a ^ 2 / 2 * (m * Real.log 2))) with hg
  have hg0 : 0 < g := Real.exp_pos _
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm1
  rcases lt_or_ge (m * Real.log 2) Cs with hsmall | hlarge
  · -- finitely many `m`
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : √(m : ℝ) ≤ √(Cs / Real.log 2) := Real.sqrt_le_sqrt ((le_div_iff₀ hl2).2 hsmall.le)
    have h2 : 1 ≤ Real.exp (a ^ 2 / 2 * Cs) * g := by
      rw [hg, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hsmall.le (show 0 ≤ a ^ 2 / 2 by positivity)
      linarith
    have h3 : 1 ≤ √(Cs / Real.log 2) * (√(m : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hsm]; exact h1
    calc (1 : ℝ) ≤ (Real.exp (a ^ 2 / 2 * Cs) * g) * (√(Cs / Real.log 2) * (√(m : ℝ))⁻¹) := one_le_mul_of_one_le_of_one_le h2 h3
      _ = C₂ * g * (√(m : ℝ))⁻¹ := by rw [hC₂]; ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨Φ, hΦm, hΦ0, hΦi, hΦe, hΦl⟩ := hΦ S z m hm
    obtain ⟨F, hF⟩ := exists_fineVersion_zoom S z m
    set T : Ω → ℝ≥0∞ := fun ω => shellD (X (F ω)).toExtMetric with hTd
    have hTm : Measurable T := measurable_shellD.comp (hX.measurable.comp hF.measurable)
    set U : Ω → ℝ := fun ω => -Real.log (T ω).toReal with hUd
    have hUm : Measurable U := (Real.measurable_log.comp hTm.ennreal_toReal).neg
    have hZm : Measurable (S.H 0 m z) := S.measurable_H hm0 z
    have hΦSm : Measurable fun ω => Φ (S.sharp m ω) := hΦm.comp (S.measurable_sharp m)
    set V : Ω → ℝ := fun ω => Φ (S.sharp m ω) + (ξ⁻¹ * Real.log L + ξ⁻¹ * U ω) with hVd
    have hVm : Measurable V := hΦSm.add ((hUm.const_mul _).const_add _)
    have hind : IndepFun (S.H 0 m z) V P := by
      have h1 := (zoom_indep S z m hF).comp (φ := fun f : C(Space d, ℝ) => (f z, Φ f))
        (ψ := fun D : Distribution d => shellD (X D).toExtMetric)
        ((ContinuousEvalConst.continuous_eval_const z).measurable.prodMk hΦm) (measurable_shellD.comp hX.measurable)
      have h2 := indepFun_regroup hZm hΦSm hTm h1 hΦi
      exact h2.comp (φ := id) (ψ := fun p : ℝ × ℝ≥0∞ => p.1 + (ξ⁻¹ * Real.log L + ξ⁻¹ * -Real.log p.2.toReal)) measurable_id (by fun_prop)
    have hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * a * V ω)) ∂P ≤ ENNReal.ofReal M := by
      refine (lintegral_exp_add_le hΦSm (2 * a)).trans ?_
      rw [hMd, ENNReal.ofReal_add hCΦ.le (by positivity)]
      refine add_le_add hΦe ?_
      have h1 : ∀ ω, ENNReal.ofReal (Real.exp (2 * (2 * a) * (ξ⁻¹ * Real.log L + ξ⁻¹ * U ω))) =
          ENNReal.ofReal (Real.exp (2 * (2 * a) * (ξ⁻¹ * Real.log L))) * ENNReal.ofReal (Real.exp (2 * (2 * a) * ξ⁻¹ * U ω)) := fun ω => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      simp only [h1]
      rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' le_rfl (hU hUm (htail S z m F hF))
    let t : ℝ≥0 := ⟨m * Real.log 2, by positivity⟩
    have ht0 : 0 < t := show (0 : ℝ) < m * Real.log 2 by positivity
    have hlaw : P.map (S.H 0 m z) = gaussianReal 0 t := by
      rw [((S.band_le hm0).hasLaw S.whiteNoise z).map_eq]
      congr 1
      have h1 : ‖HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(m : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) z‖ ^ 2 = m * Real.log 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have h2 := S.bandCov_eq_inner hm0 z z
        rw [bandCov_self S hm0, sub_zero] at h2
        exact h2.symm
      rw [h1]
      exact Real.toNNReal_of_nonneg _
    have hest := cell_estimate hZm hVm hind ha0 ht0 hlaw hM hexp
    refine (measure_mono_ae ?_).trans (hest.trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hΦl hlarge, cellCross_ge hd hξ hq.le hX S z m hF] with ω h1 h2 h3
      refine cell_event hξ hL (shellD_pos (X (F ω))) (le_iInf₂ fun u hu => ?_) h2 h3
      set s : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hs
      have hs0 : 0 < s := scale_pos _
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le))
      have h4 := h1 (s⁻¹ • (u - z)) (mem_cbox_zero.2 fun i => by
        rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0, mul_comm]
        exact hu i)
      rwa [smul_inv_smul₀ hs0.ne', add_sub_cancel] at h4
    · have h1 : √(t : ℝ) = √(m : ℝ) * √(Real.log 2) := Real.sqrt_mul hm0 _
      have h2 : Real.exp (-(a ^ 2 / 2 * (t : ℝ))) = g := rfl
      rw [h1, h2]
      calc (a * (√(m : ℝ) * √(Real.log 2)))⁻¹ * g * (3 * M + 2) = C₁ * g * (√(m : ℝ))⁻¹ := by
            rw [hC₁, mul_inv, mul_inv, mul_inv]; ring
        _ ≤ _ := by gcongr; linarith

end NonposCharge.Proofs
