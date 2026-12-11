import ConformalDimension.Radial.FreshStartDoob
import ConformalDimension.Radial.FreshStartClock

/-!
# Fresh start (blueprint B, §B3): one-interval decay (Proposition B3.3, constant K1)

Setting: `V ~ driftBMLaw a 0`, `a > 0`, `ξ > 0`, `y > 0`; `x(ℓ) = (e^{ξℓ} − 1)/(ξ² y)` (`levelX`), `τ(ℓ)` (`fwdTau`),
`Y_ℓ` (`fwdY`). Fix `0 < p' < p`, `λ' = λ_a(p')`, `ν' = λ'/ξ`.

* (i) `lintegral_exp_neg_fwdTau_le`: `E e^{−p τ(ℓ)} ≤ K₀' x(ℓ)^{−ν'}` (`ℓ > 0`), `K₀' = p Γ(ν'+1) (1/(p − p'))^{ν'+1}`
  (`decayK0`; the blueprint's `p Γ(ν'+1)(p − p')^{−ν'−1}`);
* (ii) `lintegral_exp_neg_fwdTau_mul_fwdY_rpow_le`: `E[e^{−p τ(ℓ)} Y_ℓ^{ν'}] ≤ e^{−λ' ℓ} y^{ν'}` (`ℓ ≥ 0`, any
  `p ≥ p' > 0`);
* (iii) `lintegral_decay_le`: `E[e^{−p τ(ℓ)} (1 + Y_ℓ^{ν'})] ≤ K₁ e^{−λ' ℓ} y^{ν'}` (`ℓ ≥ 1`),
  `K₁ = 1 + K₀' ξ^{2ν'} (1 − e^{−ξ})^{−ν'}` (`decayK1`).

Proofs as in the blueprint: (i) weak Doob (B3.2) for `max V` and the layer-cake formula; (ii) optional stopping for
`M^{λ'}` at the stopping time `τ(ℓ)` (B3.1(c)); (iii) `x(ℓ)^{−ν'} ≤ ξ^{2ν'} (1 − e^{−ξ})^{−ν'} e^{−λ'ℓ} y^{ν'}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-- The level `x(ℓ) = (e^{ξℓ} − 1)/(ξ² y)` of `A` at which `τ(ℓ)` is the hitting time. -/
noncomputable def levelX (ξ y ℓ : ℝ) : ℝ := (Real.exp (ξ * ℓ) - 1) / (ξ ^ 2 * y)

/-- `K₀' = p Γ(ν'+1) (1/(p − p'))^{ν'+1}`, `ν' = λ_a(p')/ξ`. -/
noncomputable def decayK0 (a ξ p p' : ℝ) : ℝ :=
  p * Real.Gamma (lamA a p' / ξ + 1) * (1 / (p - p')) ^ (lamA a p' / ξ + 1)

/-- `K₁ = 1 + K₀' ξ^{2ν'} (1 − e^{−ξ})^{−ν'}`. -/
noncomputable def decayK1 (a ξ p p' : ℝ) : ℝ :=
  1 + decayK0 a ξ p p' * ξ ^ (2 * (lamA a p' / ξ)) * (1 - Real.exp (-ξ)) ^ (-(lamA a p' / ξ))

theorem levelX_pos {ξ y ℓ : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hℓ : 0 < ℓ) : 0 < levelX ξ y ℓ := by
  unfold levelX
  have : 1 < Real.exp (ξ * ℓ) := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (mul_pos hξ hℓ)
  exact div_pos (by linarith) (by positivity)

theorem decayK0_nonneg {a ξ p p' : ℝ} (ha : 0 ≤ a) (hξ : 0 < ξ) (hp' : 0 < p') (hpp : p' < p) :
    0 ≤ decayK0 a ξ p p' := by
  unfold decayK0
  have hν : 0 ≤ lamA a p' / ξ := div_nonneg (lamA_pos ha hp').le hξ.le
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < lamA a p' / ξ + 1)
  have hr : 0 ≤ (1 / (p - p')) ^ (lamA a p' / ξ + 1) := Real.rpow_nonneg (by
    have : 0 < p - p' := by linarith
    positivity) _
  have : 0 < p := hp'.trans hpp
  positivity

/-! ### Pathwise: `A_t ≤ t e^{ξ max_{[0,t]} V}` -/

theorem exists_le_of_le_fwdA {ξ : ℝ} (hξ : 0 < ξ) (V : C(ℝ≥0, ℝ)) {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (h : x ≤ fwdA ξ V t) : ∃ r : ℝ≥0, r ≤ t.toNNReal ∧ ξ⁻¹ * Real.log (x / t) ≤ V r := by
  have hc : Continuous fun s : ℝ => V s.toNNReal := V.continuous.comp continuous_real_toNNReal
  obtain ⟨s, hs, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_isMaxOn (nonempty_Icc.2 ht.le)
    hc.continuousOn
  refine ⟨s.toNNReal, Real.toNNReal_le_toNNReal hs.2, ?_⟩
  have hA : fwdA ξ V t ≤ t * Real.exp (ξ * V s.toNNReal) := by
    have h1 : fwdA ξ V t ≤ ∫ _ in (0 : ℝ)..t, Real.exp (ξ * V s.toNNReal) :=
      intervalIntegral.integral_mono_on ht.le ((continuous_expFwd ξ V).intervalIntegrable _ _)
        intervalIntegrable_const fun r hr => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmax hr) hξ.le)
    simpa using h1
  have h1 : x / t ≤ Real.exp (ξ * V s.toNNReal) := by
    rw [div_le_iff₀ ht]; linarith [mul_comm t (Real.exp (ξ * V s.toNNReal))]
  have h2 : Real.log (x / t) ≤ ξ * V s.toNNReal := by
    rw [← Real.log_exp (ξ * V s.toNNReal)]
    exact Real.log_le_log (div_pos hx ht) h1
  rw [inv_mul_le_iff₀ hξ]
  exact h2

/-! ### (i) -/

/-- `P(τ(ℓ) ≤ t) ≤ e^{p' t} (t/x(ℓ))^{ν'}` for `t > 0`, `ℓ > 0`. -/
theorem driftBMLaw_fwdTau_le_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {p' : ℝ} (hp' : 0 < p')
    {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (ht : 0 < t) :
    driftBMLaw a 0 {V | fwdTau ξ y V ℓ ≤ t} ≤
      ENNReal.ofReal (Real.exp (p' * t) * (t / levelX ξ y ℓ) ^ (lamA a p' / ξ)) := by
  have hx := levelX_pos hξ hy hℓ
  set h := ξ⁻¹ * Real.log (levelX ξ y ℓ / t)
  have hsub : {V : C(ℝ≥0, ℝ) | fwdTau ξ y V ℓ ≤ t} ≤ᵐ[driftBMLaw a 0] {V | ∃ r ≤ t.toNNReal, h ≤ V r} := by
    filter_upwards [ae_hitsLevel ha hξ hy] with V hV hτ
    have hC := (fwdTau_le_iff hξ hy (hV ℓ) ht.le).1 hτ
    have hA : levelX ξ y ℓ ≤ fwdA ξ V t := by
      rw [levelX, div_le_iff₀ (by positivity)]
      linarith [mul_comm (fwdA ξ V t) (ξ ^ 2 * y)]
    exact exists_le_of_le_fwdA hξ V ht hx hA
  refine (measure_mono_ae hsub).trans ((driftBMLaw_exists_ge_le ha.le hp' t.toNNReal h).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [Real.coe_toNNReal _ ht.le, Real.rpow_def_of_pos (div_pos ht hx), ← Real.exp_add]
  congr 1
  have e : t / levelX ξ y ℓ = (levelX ξ y ℓ / t)⁻¹ := (inv_div _ _).symm
  rw [e, Real.log_inv]
  simp only [h]
  field_simp
  ring

/-- Layer cake for `e^{−pτ}`: `E e^{−pτ} ≤ ∫_0^∞ p e^{−pt} P(τ ≤ t) dt` for measurable `τ ≥ 0`. -/
theorem lintegral_exp_neg_mul_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {τ : Ω → ℝ}
    (hτm : Measurable τ) (hτ : ∀ ω, 0 ≤ τ ω) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * τ ω)) ∂P ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (p * Real.exp (-p * t)) * P {ω | τ ω ≤ t} := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (p * Real.exp (-p * t))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-p * τ ω)) ≤
      ∫⁻ t in Ioi 0, {s : ℝ | τ ω ≤ s}.indicator f t := by
    intro ω
    have hI : ∫ t in Ioi (τ ω), p * Real.exp (-p * t) = Real.exp (-p * τ ω) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hp)]
      field_simp
    have hint : IntegrableOn (fun t => p * Real.exp (-p * t)) (Ioi (τ ω)) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) (τ ω)).const_mul p
    rw [← hI, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun t => ?_
    by_cases ht : τ ω < t
    · have ht0 : 0 < t := (hτ ω).trans_lt ht
      simp [indicator, ht, ht0, ht.le, f]
    · simp [indicator, ht]
  have hmeas : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => (Ioi (0 : ℝ)).indicator
      ({s : ℝ | τ ω ≤ s}.indicator f) t) := by
    have hS : MeasurableSet {q : Ω × ℝ | τ q.1 ≤ q.2} := measurableSet_le (hτm.comp measurable_fst) measurable_snd
    have h1 : Measurable fun q : Ω × ℝ => {q : Ω × ℝ | τ q.1 ≤ q.2}.indicator (fun q => f q.2) q :=
      (hf.comp measurable_snd).indicator hS
    have h2 := h1.indicator (s := Prod.snd ⁻¹' Ioi (0 : ℝ)) (measurable_snd measurableSet_Ioi)
    have e : (Function.uncurry fun (ω : Ω) (t : ℝ) => (Ioi (0 : ℝ)).indicator
        ({s : ℝ | τ ω ≤ s}.indicator f) t) = (Prod.snd ⁻¹' Ioi (0 : ℝ)).indicator
          (fun q : Ω × ℝ => {q : Ω × ℝ | τ q.1 ≤ q.2}.indicator (fun q => f q.2) q) := by
      funext q
      simp only [Function.uncurry, indicator, mem_ofPred_eq, mem_preimage, mem_Ioi]
    rw [e]; exact h2
  have hinner : ∀ t : ℝ, ∫⁻ ω, {s : ℝ | τ ω ≤ s}.indicator f t ∂P = f t * P {ω | τ ω ≤ t} := by
    intro t
    have e : ∀ ω, {s : ℝ | τ ω ≤ s}.indicator f t = {ω | τ ω ≤ t}.indicator (fun _ => f t) ω := by
      intro ω; simp only [indicator, mem_ofPred_eq]
    simp_rw [e]
    exact lintegral_indicator_const (measurableSet_le hτm measurable_const) _
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * τ ω)) ∂P
      ≤ ∫⁻ ω, (∫⁻ t in Ioi 0, {s : ℝ | τ ω ≤ s}.indicator f t) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, (∫⁻ t, (Ioi (0 : ℝ)).indicator ({s : ℝ | τ ω ≤ s}.indicator f) t) ∂P := by
        simp_rw [← lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ t, (∫⁻ ω, (Ioi (0 : ℝ)).indicator ({s : ℝ | τ ω ≤ s}.indicator f) t ∂P) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t, (Ioi (0 : ℝ)).indicator (fun t => f t * P {ω | τ ω ≤ t}) t := by
        refine lintegral_congr fun t => ?_
        by_cases ht : 0 < t
        · simp only [indicator_of_mem (mem_Ioi.2 ht)]
          exact hinner t
        · simp [indicator, ht]
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (p * Real.exp (-p * t)) * P {ω | τ ω ≤ t} := by
        rw [lintegral_indicator measurableSet_Ioi]

/-- **Proposition B3.3 (i)**: for `ℓ > 0`, `E e^{−p τ(ℓ)} ≤ K₀' x(ℓ)^{−ν'}`. -/
theorem lintegral_exp_neg_fwdTau_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {p p' : ℝ}
    (hp' : 0 < p') (hpp : p' < p) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ)) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (decayK0 a ξ p p' * levelX ξ y ℓ ^ (-(lamA a p' / ξ))) := by
  set ν := lamA a p' / ξ with hνdef
  set x := levelX ξ y ℓ with hxdef
  have hp : 0 < p := hp'.trans hpp
  have hx : 0 < x := levelX_pos hξ hy hℓ
  have hν : 0 ≤ ν := div_nonneg (lamA_pos ha.le hp').le hξ.le
  have hr : 0 < p - p' := sub_pos.2 hpp
  refine (lintegral_exp_neg_mul_le _ (measurable_fwdTau ξ y ℓ) (fun V => fwdTau_nonneg) hp).trans ?_
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (p * Real.exp (-p * t)) *
      driftBMLaw a 0 {V | fwdTau ξ y V ℓ ≤ t} ≤
      ENNReal.ofReal (p * x ^ (-ν)) * ENNReal.ofReal (t ^ (ν + 1 - 1) * Real.exp (-((p - p') * t))) := by
    intro t ht
    have ht' : 0 < t := ht
    have hb := driftBMLaw_fwdTau_le_le ha hξ hy hp' hℓ ht' (a := a) (p' := p')
    rw [← hνdef, ← hxdef] at hb
    refine (mul_le_mul' (le_refl (ENNReal.ofReal (p * Real.exp (-p * t)))) hb).trans (le_of_eq ?_)
    have h1 : 0 ≤ p * Real.exp (-p * t) := by positivity
    have h2 : 0 ≤ p * x ^ (-ν) := mul_nonneg hp.le (Real.rpow_nonneg hx.le _)
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
    congr 1
    rw [Real.div_rpow ht'.le hx.le, Real.rpow_neg hx.le, add_sub_cancel_right]
    have : Real.exp (-((p - p') * t)) = Real.exp (-p * t) * Real.exp (p' * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    field_simp
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ν + 1) (r := p - p') (by linarith) hr
  have hGpos : 0 < (1 / (p - p')) ^ (ν + 1) * Real.Gamma (ν + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  have hint : IntegrableOn (fun t : ℝ => t ^ (ν + 1 - 1) * Real.exp (-((p - p') * t))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hG]; exact hGpos.ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ (ν + 1 - 1) * Real.exp (-((p - p') * t)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hG,
    ← ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg hx.le _))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold decayK0
  rw [← hνdef]
  ring

/-! ### (ii) -/

/-- **Proposition B3.3 (ii)**: for `p ≥ p' > 0` and every `ℓ`, `E[e^{−p τ(ℓ)} Y_ℓ^{ν'}] ≤ e^{−λ' ℓ} y^{ν'}`. -/
theorem lintegral_exp_neg_fwdTau_mul_fwdY_rpow_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y)
    {p p' : ℝ} (hp' : 0 < p') (hpp : p' ≤ p) (ℓ : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * fwdY ξ y V ℓ ^ (lamA a p' / ξ)) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (Real.exp (-(lamA a p' * ℓ)) * y ^ (lamA a p' / ξ)) := by
  set lam := lamA a p' with hlam
  set ν := lam / ξ with hνdef
  have hrate : expRate a lam = p' := expRate_lamA (by positivity)
  have hM := lintegral_expMart_stopped_le a lam (isStoppingTime_fwdTauE hξ hy ℓ) (ae_fwdTauE_ne_top ha hξ hy ℓ)
  have hc : 0 ≤ Real.exp (-(lam * ℓ)) * y ^ ν := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _)
  calc ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * fwdY ξ y V ℓ ^ ν) ∂(driftBMLaw a 0)
      ≤ ∫⁻ V, ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) *
          ENNReal.ofReal (expMart a lam (fwdTauE ξ y ℓ V).toNNReal V) ∂(driftBMLaw a 0) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_hitsLevel ha hξ hy] with V hV
        rw [← ENNReal.ofReal_mul hc, fwdTauE_toNNReal (hV ℓ)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hτ : 0 ≤ fwdTau ξ y V ℓ := fwdTau_nonneg
        set τ := fwdTau ξ y V ℓ
        set v := V τ.toNNReal
        rw [expMart, hrate, Real.coe_toNNReal _ hτ, fwdY, Real.mul_rpow hy.le (Real.exp_pos _).le,
          ← Real.exp_mul]
        have e1 : ξ * (v - ℓ) * ν = lam * (v - ℓ) := by
          simp only [hνdef]; field_simp
        rw [e1]
        have hyν : 0 ≤ y ^ ν := Real.rpow_nonneg hy.le _
        calc Real.exp (-p * τ) * (y ^ ν * Real.exp (lam * (v - ℓ)))
            = y ^ ν * Real.exp (-p * τ + lam * (v - ℓ)) := by rw [Real.exp_add]; ring
          _ ≤ y ^ ν * Real.exp (-(lam * ℓ) + (lam * v - p' * τ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hyν
          _ = Real.exp (-(lam * ℓ)) * y ^ ν * Real.exp (lam * v - p' * τ) := by rw [Real.exp_add]; ring
    _ = ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) *
          ∫⁻ V, ENNReal.ofReal (expMart a lam (fwdTauE ξ y ℓ V).toNNReal V) ∂(driftBMLaw a 0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) * 1 := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) := mul_one _

/-! ### (iii) -/

/-- `x(ℓ)^{−ν} ≤ ξ^{2ν} (1 − e^{−ξ})^{−ν} e^{−ξνℓ} y^ν` for `ℓ ≥ 1`, `ν ≥ 0`. -/
theorem levelX_rpow_neg_le {ξ y ℓ ν : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hℓ : 1 ≤ ℓ) (hν : 0 ≤ ν) :
    levelX ξ y ℓ ^ (-ν) ≤ ξ ^ (2 * ν) * (1 - Real.exp (-ξ)) ^ (-ν) * (Real.exp (-(ξ * ν * ℓ)) * y ^ ν) := by
  have hE : 0 < Real.exp (ξ * ℓ) := Real.exp_pos _
  have hc : 0 < 1 - Real.exp (-ξ) := by
    have : Real.exp (-ξ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  have hD : Real.exp (ξ * ℓ) * (1 - Real.exp (-ξ)) ≤ Real.exp (ξ * ℓ) - 1 := by
    have : 1 ≤ Real.exp (ξ * ℓ) * Real.exp (-ξ) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    nlinarith
  have hDpos : 0 < Real.exp (ξ * ℓ) * (1 - Real.exp (-ξ)) := mul_pos hE hc
  have hDpos' : 0 < Real.exp (ξ * ℓ) - 1 := hDpos.trans_le hD
  have hq : 0 < ξ ^ 2 * y := by positivity
  unfold levelX
  rw [Real.rpow_neg (div_nonneg hDpos'.le hq.le), Real.div_rpow hDpos'.le hq.le, inv_div,
    Real.mul_rpow (by positivity) hy.le, ← Real.rpow_natCast_mul hξ.le 2 ν, Nat.cast_ofNat]
  have h1 : (Real.exp (ξ * ℓ) * (1 - Real.exp (-ξ))) ^ ν ≤ (Real.exp (ξ * ℓ) - 1) ^ ν :=
    Real.rpow_le_rpow hDpos.le hD hν
  have hEν : Real.exp (ξ * ℓ) ^ ν = Real.exp (ξ * ν * ℓ) := by rw [← Real.exp_mul]; ring_nf
  rw [Real.mul_rpow hE.le hc.le, hEν] at h1
  have hpos : 0 < Real.exp (ξ * ν * ℓ) * (1 - Real.exp (-ξ)) ^ ν :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hc _)
  have hnum : 0 ≤ ξ ^ (2 * ν) * y ^ ν := mul_nonneg (Real.rpow_nonneg hξ.le _) (Real.rpow_nonneg hy.le _)
  calc ξ ^ (2 * ν) * y ^ ν / (Real.exp (ξ * ℓ) - 1) ^ ν
      ≤ ξ ^ (2 * ν) * y ^ ν / (Real.exp (ξ * ν * ℓ) * (1 - Real.exp (-ξ)) ^ ν) :=
        div_le_div_of_nonneg_left hnum hpos h1
    _ = ξ ^ (2 * ν) * (1 - Real.exp (-ξ)) ^ (-ν) * (Real.exp (-(ξ * ν * ℓ)) * y ^ ν) := by
        rw [Real.rpow_neg hc.le, Real.exp_neg (ξ * ν * ℓ), div_eq_mul_inv, mul_inv]
        ring

/-- **Proposition B3.3 (iii)**: for `0 < p' < p` and `ℓ ≥ 1`,
`E[e^{−p τ(ℓ)} (1 + Y_ℓ^{ν'})] ≤ K₁ e^{−λ' ℓ} y^{ν'}`. -/
theorem lintegral_decay_le {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) {p p' : ℝ} (hp' : 0 < p')
    (hpp : p' < p) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * (1 + fwdY ξ y V ℓ ^ (lamA a p' / ξ)))
        ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (decayK1 a ξ p p' * Real.exp (-(lamA a p' * ℓ)) * y ^ (lamA a p' / ξ)) := by
  set lam := lamA a p' with hlam
  set ν := lam / ξ with hνdef
  have hν : 0 ≤ ν := div_nonneg (lamA_pos ha.le hp').le hξ.le
  have hK0 := decayK0_nonneg ha.le hξ hp' hpp
  have hm1 : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_fwdTau ξ y ℓ)))
  have hsplit : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * (1 + fwdY ξ y V ℓ ^ ν)) =
      ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ)) +
        ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * fwdY ξ y V ℓ ^ ν) := by
    intro V
    have hY : 0 ≤ fwdY ξ y V ℓ := by unfold fwdY; positivity
    rw [mul_add, mul_one, ENNReal.ofReal_add (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hY _))]
  simp_rw [hsplit]
  rw [lintegral_add_left hm1]
  have h1 := lintegral_exp_neg_fwdTau_le ha hξ hy hp' hpp (by linarith : 0 < ℓ) (p := p)
  have h2 := lintegral_exp_neg_fwdTau_mul_fwdY_rpow_le ha hξ hy hp' hpp.le ℓ (p := p)
  refine (add_le_add h1 h2).trans ?_
  have h3 := levelX_rpow_neg_le hξ hy hℓ hν (ν := ν)
  have hξν : ξ * ν * ℓ = lam * ℓ := by simp only [hνdef]; field_simp
  rw [hξν] at h3
  rw [← ENNReal.ofReal_add (mul_nonneg hK0 (Real.rpow_nonneg (levelX_pos hξ hy (by linarith)).le _))
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left h3 hK0
  unfold decayK1
  rw [← hνdef, ← hlam] at *
  nlinarith [this]

end ConformalDimension.Radial
