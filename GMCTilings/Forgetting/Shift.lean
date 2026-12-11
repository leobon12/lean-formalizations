import GMCTilings.Forgetting.CameronMartin

/-!
# The Cameron–Martin shift by `H = c p * ∏(j + ½∂) f`, with its energy

* `tv_shift`: for a sequence of derivatives `G` with `G 1`, `G 2` of exponential decay and `G 0` bounded, the shift `Y ↦ Y + G 0` costs at most
  `(exp ∫_0^∞ (G 1)² - 1)^{1/2}` in total variation. This is `abs_real_shift_sub_le` with `f = -G 2`, after two integrations by parts.
* `young_convP`: `‖p * g‖₂ ≤ ⅓ ‖g‖₂`.
* `energy_invH_le`: the energy of the shift `H = invH d F 0` in terms of an envelope of `F 1, …, F (d+1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real

namespace GMCTilings.Forgetting

variable {d : ℕ} {F G : ℕ → ℝ → ℝ}

lemma ExpDecay.tendsto {f : ℝ → ℝ} (hd : ExpDecay f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hd
  have h0 : Tendsto (fun s : ℝ => K * exp (-2 * s)) atTop (𝓝 0) := by
    have : Tendsto (fun s : ℝ => exp (-2 * s)) atTop (𝓝 0) := by
      exact tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
    simpa using this.const_mul K
  exact squeeze_zero_norm (fun s => by rw [Real.norm_eq_abs]; exact hK s) h0

/-- `H(t) = ∫ (-H'') min(t, s) ds`, two integrations by parts. -/
theorem formula_G (hG : DSeq G) (h1 : ExpDecay (G 1)) (h2 : ExpDecay (G 2)) (t : ℝ) :
    G 0 t = ∫ s in Ioi 0, (-G 2 s) * kBM t s := by
  have hc1 := hG.continuous 1
  have hc2 := hG.continuous 2
  have hi2 : IntegrableOn (fun s => -G 2 s) (Ioi 0) := (integrable_expDecay hc2 h2).neg
  rcases le_or_gt t 0 with ht | ht
  · have : ∀ s, kBM t s = 0 := fun s => by
      simp [kBM, max_eq_right ht]
    simp [this, hG.zero 0 t ht]
  have hk1 : IntegrableOn (fun s => (-G 2 s) * kBM t s) (Ioi 0) := by
    have := integrableOn_expDecay_mul hc2 h2 (continuous_kBM t) (polyGrowth_kBM t)
    simpa using this.neg
  rw [← Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hk1.mono_set Ioc_subset_Ioi_self) (hk1.mono_set (Ioi_subset_Ioi ht.le))]
  -- `(0, t]`
  have e1 : ∫ s in Ioc 0 t, (-G 2 s) * kBM t s = -G 1 t * t + G 0 t := by
    have hk : ∀ s ∈ Ioc 0 t, kBM t s = s := fun s hs => by
      simp [kBM, max_eq_left ht.le, max_eq_left hs.1.le, hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => by rw [hk s hs]),
      ← intervalIntegral.integral_of_le ht.le]
    have hder : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => -G 1 s * s + G 0 s) (-G 2 s * s) s := fun s _ => by
      have := (((hG.hasDeriv 1 s).neg).mul (hasDerivAt_id s)).add (hG.hasDeriv 0 s)
      refine this.congr_deriv ?_
      simp only [id, Nat.reduceAdd, Nat.zero_add, mul_one, Pi.neg_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hc2.neg.mul continuous_id).intervalIntegrable _ _)]
    simp [hG.zero 0 0 le_rfl]
  -- `(t, ∞)`
  have e2 : ∫ s in Ioi t, (-G 2 s) * kBM t s = t * G 1 t := by
    have hk : ∀ s ∈ Ioi t, kBM t s = t := fun s hs => by
      have hs' : t < s := hs
      simp [kBM, max_eq_left ht.le, max_eq_left (ht.trans hs').le, hs'.le]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => by rw [hk s hs]), integral_mul_const]
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s => -G 1 s) (f' := fun s => -G 2 s) (a := t) (m := 0)
      (fun s _ => (hG.hasDeriv 1 s).neg) (hi2.mono_set (Ioi_subset_Ioi ht.le)) (by simpa using h1.tendsto.neg)
    rw [this]
    ring
  rw [e1, e2]
  ring

/-- `∫ (-H'') H = ∫ (H')²`. -/
theorem energy_G (hG : DSeq G) (h1 : ExpDecay (G 1)) (h2 : ExpDecay (G 2)) {C : ℝ} (hC : ∀ x, |G 0 x| ≤ C) :
    ∫ s in Ioi 0, (-G 2 s) * G 0 s = ∫ s in Ioi 0, G 1 s ^ 2 := by
  have hc0 := hG.continuous 0
  have hc1 := hG.continuous 1
  have hc2 := hG.continuous 2
  have hb0 : PolyGrowth (G 0) := ⟨C, 0, fun t => by simpa using hC t⟩
  have hi1 : IntegrableOn (fun s => G 2 s * G 0 s) (Ioi 0) := integrableOn_expDecay_mul hc2 h2 hc0 hb0
  have hb1 : PolyGrowth (G 1) := by
    obtain ⟨K, hK⟩ := h1
    have h3 : Bornology.IsBounded ((G 1) '' Iic 0) := by
      have : (G 1) '' Iic 0 ⊆ {0} := by
        rintro _ ⟨x, hx, rfl⟩
        simp [hG.zero 1 x hx]
      exact (Bornology.isBounded_singleton).subset this
    refine ⟨|K|, 0, fun t => ?_⟩
    simp only [pow_zero, mul_one]
    rcases le_or_gt t 0 with ht | ht
    · rw [hG.zero 1 t ht, abs_zero]; positivity
    · refine (hK t).trans ?_
      have : exp (-2 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hK0 : K ≤ |K| := le_abs_self K
      calc K * exp (-2 * t) ≤ |K| * exp (-2 * t) := mul_le_mul_of_nonneg_right hK0 (exp_pos _).le
        _ ≤ |K| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |K| := mul_one _
  have hi2 : IntegrableOn (fun s => G 1 s * G 1 s) (Ioi 0) := integrableOn_expDecay_mul hc1 h1 hc1 hb1
  have hU : Tendsto (fun s => G 1 s * G 0 s) atTop (𝓝 0) := by
    have h3 : Tendsto (fun s => |G 1 s| * C) atTop (𝓝 0) := by simpa using h1.tendsto.abs.mul_const C
    exact squeeze_zero_norm (fun s => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg _)) h3
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s => G 1 s * G 0 s) (f' := fun s => G 2 s * G 0 s + G 1 s * G 1 s)
    (a := 0) (m := 0) (fun s _ => (hG.hasDeriv 1 s).mul (hG.hasDeriv 0 s)) (hi1.add hi2) hU
  rw [integral_add hi1 hi2, hG.zero 0 0 le_rfl, mul_zero, sub_self] at this
  simp only [neg_mul, integral_neg, pow_two]
  linarith

/-- **The shift.** -/
theorem tv_shift {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → C(ℝ, ℝ)} {P : Measure Ω} (hY : IsFutBM Y P) (hG : DSeq G)
    (h1 : ExpDecay (G 1)) (h2 : ExpDecay (G 2)) {C : ℝ} (hC : ∀ x, |G 0 x| ≤ C) {A : Set C(ℝ, ℝ)} (hA : MeasurableSet A) :
    |P.real {ω | Y ω + ⟨G 0, hG.continuous 0⟩ ∈ A} - P.real {ω | Y ω ∈ A}| ≤
      Real.sqrt (exp (∫ s in Ioi 0, G 1 s ^ 2) - 1) := by
  have hd2 : ExpDecay fun s => -G 2 s := by
    obtain ⟨K, hK⟩ := h2
    exact ⟨K, fun s => by rw [abs_neg]; exact hK s⟩
  have := abs_real_shift_sub_le (f := fun s => -G 2 s) hY (hG.continuous 2).neg hd2 ⟨G 0, hG.continuous 0⟩
    (fun t => formula_G hG h1 h2 t) hA
  have e : (∫ s in Ioi 0, (fun s => -G 2 s) s * (⟨G 0, hG.continuous 0⟩ : C(ℝ, ℝ)) s) = ∫ s in Ioi 0, G 1 s ^ 2 :=
    energy_G hG h1 h2 hC
  rw [e] at this
  exact this

/-! ### Young's inequality for `p` -/

lemma integral_pTil_le (hd : 3 ≤ d) : ∫ x, pTil d x ≤ 1 / 3 := by
  have h1 : ∫ x, (Ioi (0 : ℝ)).indicator (fun x => exp (-3 * x)) x = 1 / 3 := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0)]
    simp
  rw [← h1]
  exact integral_mono (integrable_pTil hd) integrable_exp_neg_three (pTil_le hd)

lemma integral_pTil_nonneg : 0 ≤ ∫ x, pTil d x := integral_nonneg pTil_nonneg

/-- Cauchy–Schwarz for the weight `p`. -/
lemma sq_integral_pTil_mul_le (hd : 3 ≤ d) {g : ℝ → ℝ} (h1 : Integrable fun x => pTil d x * g x)
    (h2 : Integrable fun x => pTil d x * g x ^ 2) :
    (∫ x, pTil d x * g x) ^ 2 ≤ (∫ x, pTil d x) * ∫ x, pTil d x * g x ^ 2 := by
  have h0 := integrable_pTil hd
  have key : ∀ t : ℝ, 0 ≤ (∫ x, pTil d x) * (t * t) + (-2 * ∫ x, pTil d x * g x) * t + ∫ x, pTil d x * g x ^ 2 := fun t => by
    have hpos : 0 ≤ ∫ x, pTil d x * (g x - t) ^ 2 :=
      integral_nonneg fun x => mul_nonneg (pTil_nonneg x) (sq_nonneg _)
    have e : (fun x => pTil d x * (g x - t) ^ 2) =
        fun x => pTil d x * g x ^ 2 + (-2 * t) * (pTil d x * g x) + (t * t) * pTil d x := by
      funext x; ring
    have i1 : Integrable fun x => pTil d x * g x ^ 2 + (-2 * t) * (pTil d x * g x) := h2.add (h1.const_mul _)
    rw [e, integral_add i1 (h0.const_mul _), integral_add h2 (h1.const_mul _),
      integral_const_mul, integral_const_mul] at hpos
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-- **Young:** `‖p * g‖₂ ≤ ⅓ ‖g‖₂`. -/
theorem young_convP (hd : 3 ≤ d) {g : ℝ → ℝ} (hgc : Continuous g) {C : ℝ} (hgb : ∀ x, |g x| ≤ C)
    (hg2 : Integrable fun x => g x ^ 2) : ∫ w, convP d g w ^ 2 ≤ 1 / 9 * ∫ x, g x ^ 2 := by
  set M := ∫ x, pTil d x with hM
  have hM0 : 0 ≤ M := integral_pTil_nonneg
  have hM3 : M ≤ 1 / 3 := integral_pTil_le hd
  have hI0 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hprod : Integrable (fun p : ℝ × ℝ => pTil d p.2 * g (p.1 - p.2) ^ 2) (volume.prod volume) := by
    have := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (ν := volume) (integrable_pTil hd) hg2
    simpa using this
  have hint : Integrable fun w => ∫ x, pTil d x * g (w - x) ^ 2 := hprod.integral_prod_left
  have hsw : ∫ w, ∫ x, pTil d x * g (w - x) ^ 2 = M * ∫ x, g x ^ 2 := by
    rw [integral_integral_swap (f := fun w x => pTil d x * g (w - x) ^ 2) hprod, hM, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ w, pTil d x * g (w - x) ^ 2 = _
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => g y ^ 2) x]
  have hC2 : Integrable fun x => pTil d x * g x := by
    refine (integrable_pTil hd).mul_bdd (c := C) hgc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hgb x
  have hpt : ∀ w, convP d g w ^ 2 ≤ M * ∫ x, pTil d x * g (w - x) ^ 2 := fun w => by
    have h1 : Integrable fun x => pTil d x * g (w - x) := integrable_convP hd hgc hgb w
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgb 0)
    have h2 : Integrable fun x => pTil d x * g (w - x) ^ 2 :=
      integrable_convP hd (f := fun y => g y ^ 2) (C := C ^ 2) (hgc.pow 2) (fun y => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb y) 2) w
    exact sq_integral_pTil_mul_le hd h1 h2
  have h3 : ∫ w, convP d g w ^ 2 ≤ ∫ w, M * ∫ x, pTil d x * g (w - x) ^ 2 :=
    integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (hint.const_mul _) (ae_of_all _ hpt)
  rw [integral_const_mul, hsw] at h3
  refine h3.trans ?_
  have : M * M ≤ 1 / 9 := by nlinarith
  calc M * (M * ∫ x, g x ^ 2) = (M * M) * ∫ x, g x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this hI0

/-! ### Envelopes -/

/-- The constant of `(n + ½∂) ⋯ (1 + ½∂)`. -/
noncomputable def cG : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + 3 / 2) * cG n

lemma cG_pos (n : ℕ) : 0 < cG n := by
  induction n with
  | zero => simp [cG]
  | succ n ih => simp only [cG]; positivity

/-- The pointwise envelope of `opG n F a`. -/
lemma abs_opG_le {F : ℕ → ℝ → ℝ} {x A : ℝ} (n a : ℕ) (hA : ∀ i, a ≤ i → i ≤ a + n → |F i x| ≤ A) :
    |opG n F a x| ≤ cG n * A := by
  induction n generalizing a with
  | zero => simpa [opG, cG] using hA a le_rfl (by simp)
  | succ n ih =>
    have h1 := ih a (fun i h1 h2 => hA i h1 (by omega))
    have h2 := ih (a + 1) (fun i h1 h2 => hA i (by omega) (by omega))
    simp only [opG, opT, cG]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith

lemma ExpDecay.opT {F : ℕ → ℝ → ℝ} {i : ℕ} (h1 : ExpDecay (F i)) (h2 : ExpDecay (F (i + 1))) (j : ℝ) :
    ExpDecay (Forgetting.opT j F i) := by
  obtain ⟨K, hK⟩ := h1
  obtain ⟨K', hK'⟩ := h2
  refine ⟨|j| * K + 1 / 2 * K', fun s => ?_⟩
  simp only [Forgetting.opT]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 := mul_le_mul_of_nonneg_left (hK s) (abs_nonneg j)
  have h4 := mul_le_mul_of_nonneg_left (hK' s) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

lemma ExpDecay.opG {F : ℕ → ℝ → ℝ} (h : ∀ i, 1 ≤ i → ExpDecay (F i)) (n i : ℕ) (hi : 1 ≤ i) : ExpDecay (opG n F i) := by
  induction n generalizing i with
  | zero => exact h i hi
  | succ n ih => exact ExpDecay.opT (ih i hi) (ih (i + 1) (by omega)) _

lemma ExpDecay.convP (hd : 3 ≤ d) {f : ℝ → ℝ} (h : ExpDecay f) :
    ExpDecay (Forgetting.convP d f) := by
  obtain ⟨K, hK⟩ := h
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  refine ⟨K, fun w => ?_⟩
  rw [Forgetting.convP, ← Real.norm_eq_abs]
  have hb : Integrable fun x => (Ioi (0 : ℝ)).indicator (fun x => exp (-1 * x)) x * (K * exp (-2 * w)) := by
    refine Integrable.mul_const ?_ _
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0
  refine (norm_integral_le_of_norm_le hb (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (pTil_nonneg x), Real.norm_eq_abs]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have hx0 : (0 : ℝ) < x := hx
      rw [indicator_of_mem hx]
      have h1 := pTil_le hd x
      rw [indicator_of_mem hx] at h1
      have h2 := hK (w - x)
      calc pTil d x * |f (w - x)| ≤ exp (-3 * x) * (K * exp (-2 * (w - x))) :=
            mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le
        _ = exp (-1 * x) * (K * exp (-2 * w)) := by
            have : exp (-3 * x) * exp (-2 * (w - x)) = exp (-1 * x) * exp (-2 * w) := by
              rw [← exp_add, ← exp_add]; congr 1; ring
            linear_combination K * this
    · rw [pTil, indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  · rw [integral_mul_const, integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
    simp

lemma expDecay_invH (hd : 3 ≤ d) (hdec : ∀ i, 1 ≤ i → ExpDecay (F i)) (i : ℕ) (hi : 1 ≤ i) : ExpDecay (invH d F i) := by
  obtain ⟨K, hK⟩ := ExpDecay.convP hd (ExpDecay.opG hdec d i hi)
  refine ⟨|cInv d| * K, fun s => ?_⟩
  simp only [invH]
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK s) (abs_nonneg _)

lemma abs_convP_le (hd : 3 ≤ d) {f : ℝ → ℝ} (hc : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (w : ℝ) :
    |convP d f w| ≤ C * (1 / 3) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [convP, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_pTil hd).mul_const C) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (pTil_nonneg x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (pTil_nonneg x)
  · rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (integral_pTil_le hd) hC0

/-- The shift by `H = invH d F 0`. -/
theorem tv_shift_invH (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → C(ℝ, ℝ)} {P : Measure Ω} (hY : IsFutBM Y P)
    (hF : DSeq F) (hb : BddSeq F) (hdec : ∀ i, 1 ≤ i → ExpDecay (F i)) {A : Set C(ℝ, ℝ)} (hA : MeasurableSet A) :
    |P.real {ω | Y ω + ⟨invH d F 0, (hF.invH hd hb).continuous 0⟩ ∈ A} - P.real {ω | Y ω ∈ A}| ≤
      Real.sqrt (exp (∫ s in Ioi 0, invH d F 1 s ^ 2) - 1) := by
  obtain ⟨C, hC⟩ := hb.opG d 0
  refine tv_shift hY (hF.invH hd hb) (expDecay_invH hd hdec 1 le_rfl) (expDecay_invH hd hdec 2 (by norm_num))
    (C := |cInv d| * (C * (1 / 3))) (fun x => ?_) hA
  simp only [invH]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_convP_le hd ((hF.opG d).continuous 0) hC x) (abs_nonneg _)

/-- The energy of the shift, from an envelope of `F 1, …, F (d+1)`. -/
theorem energy_invH_le (hd : 3 ≤ d) (hF : DSeq F) (hb : BddSeq F) {A : ℝ → ℝ} (hA : ∀ x i, 1 ≤ i → i ≤ d + 1 → |F i x| ≤ A x)
    (hA2 : Integrable fun x => A x ^ 2) :
    ∫ s in Ioi 0, invH d F 1 s ^ 2 ≤ cInv d ^ 2 * (1 / 9) * cG d ^ 2 * ∫ x, A x ^ 2 := by
  set g := opG d F 1 with hg
  have hgc : Continuous g := (hF.opG d).continuous 1
  obtain ⟨C, hC⟩ := hb.opG d 1
  have hgA : ∀ x, g x ^ 2 ≤ cG d ^ 2 * A x ^ 2 := fun x => by
    have h1 : |g x| ≤ cG d * A x := abs_opG_le d 1 fun i h1 h2 => hA x i h1 (by omega)
    rw [← mul_pow, ← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hg2 : Integrable fun x => g x ^ 2 :=
    (hA2.const_mul (cG d ^ 2)).mono' (hgc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgA x)
  have hzero : ∀ x, x ∉ Ioi (0 : ℝ) → invH d F 1 x ^ 2 = 0 := fun x hx => by
    rw [invH_zero hF 1 x (not_lt.1 hx)]; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have e : (fun s => invH d F 1 s ^ 2) = fun s => cInv d ^ 2 * convP d g s ^ 2 := by
    funext s; simp only [invH, hg]; ring
  rw [e, integral_const_mul]
  have h1 := young_convP hd hgc hC hg2
  have h2 : ∫ x, g x ^ 2 ≤ cG d ^ 2 * ∫ x, A x ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hg2 (hA2.const_mul _) hgA
  have h3 : 0 ≤ cInv d ^ 2 := sq_nonneg _
  calc cInv d ^ 2 * ∫ s, convP d g s ^ 2 ≤ cInv d ^ 2 * (1 / 9 * ∫ x, g x ^ 2) := mul_le_mul_of_nonneg_left h1 h3
    _ ≤ cInv d ^ 2 * (1 / 9 * (cG d ^ 2 * ∫ x, A x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
    _ = _ := by ring

end GMCTilings.Forgetting
