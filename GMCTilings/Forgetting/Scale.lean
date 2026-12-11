import GMCTilings.Field.SphereODE
import HigherDimLQGMetric.LGF.Density

/-!
# A scale decomposition of the logarithmic kernel

With `κ` the (normalized) autocorrelation of the tent function, a positive definite, radial, Lipschitz function supported in `B̄(0,2)`, put `W_{L,Λ}(a) = ∫_L^Λ κ(a/s) ds/s`. Then
for `a ≠ 0`,

`-log|a| = W_{L,Λ}(a) + ℓ(|a|/L) - m(|a|/Λ) - log Λ`,

where `ℓ(r) = ∫_r^3 κ₀(t) dt/t` vanishes for `r ≥ 2`, and `m(r) = ℓ(r) + log r` is Lipschitz on `(0,∞)`. The forms of `W_{L,Λ}` and of `ℓ(|·|/L)` are positive semidefinite.

This is the tool for `Forgetting/Decor.lean`, Lemma 2.O: it replaces the isonormal process, the Fourier transform and the basis of Lemma 5.A.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped Pointwise

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- The tent function. -/
noncomputable def tent (w : Rd d) : ℝ := max 0 (1 - ‖w‖)

lemma continuous_tent : Continuous (tent : Rd d → ℝ) := by unfold tent; fun_prop

lemma tent_nonneg (w : Rd d) : 0 ≤ tent w := le_max_left _ _

lemma tent_le_one (w : Rd d) : tent w ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg w])

lemma tent_of_one_le {w : Rd d} (h : 1 ≤ ‖w‖) : tent w = 0 := max_eq_left (by linarith)

lemma tent_zero : tent (0 : Rd d) = 1 := by simp [tent]

lemma abs_tent_sub_le (w w' : Rd d) : |tent w - tent w'| ≤ ‖w - w'‖ := by
  have h1 : |(1 - ‖w‖) - (1 - ‖w'‖)| ≤ ‖w - w'‖ := by
    rw [show (1 - ‖w‖) - (1 - ‖w'‖) = ‖w'‖ - ‖w‖ by ring]
    have := abs_norm_sub_norm_le w' w
    rwa [norm_sub_rev] at this
  unfold tent
  rw [max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ 0).trans h1

lemma hasCompactSupport_tent : HasCompactSupport (tent : Rd d → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) 1) fun w hw => tent_of_one_le (by
    simp only [mem_closedBall, dist_zero_right, not_le] at hw
    exact hw.le)

lemma integrable_tent : Integrable (tent : Rd d → ℝ) := continuous_tent.integrable_of_hasCompactSupport hasCompactSupport_tent

/-- The product of the tent with a bounded function is integrable. -/
lemma integrable_tent_mul {g : Rd d → ℝ} (hg : Continuous g) (hb : ∀ w, |g w| ≤ 1) : Integrable fun w => g w * tent w := by
  refine integrable_tent.bdd_mul (c := 1) hg.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact hb w

lemma integral_tent_sq_pos (hd : 1 ≤ d) : 0 < ∫ w : Rd d, tent w ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc : Continuous fun w : Rd d => tent w ^ 2 := continuous_tent.pow 2
  have hs : HasCompactSupport fun w : Rd d => tent w ^ 2 := hasCompactSupport_tent.comp_left (g := fun x => x ^ 2) (by simp)
  have hnn : (0 : Rd d → ℝ) ≤ fun w => tent w ^ 2 := fun w => sq_nonneg _
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs hnn (x := 0) (by simp [tent_zero]))

/-- The normalization. -/
noncomputable def cT (d : ℕ) : ℝ := (∫ w : Rd d, tent w ^ 2)⁻¹

lemma cT_nonneg (d : ℕ) : 0 ≤ cT d := by
  unfold cT
  exact inv_nonneg.2 (integral_nonneg fun w => sq_nonneg _)

/-- `κ`, the normalized autocorrelation of the tent. -/
noncomputable def kapa (a : Rd d) : ℝ := cT d * ∫ w, tent (a + w) * tent w

lemma kapa_zero (hd : 1 ≤ d) : kapa (0 : Rd d) = 1 := by
  have h := integral_tent_sq_pos (d := d) hd
  have e : ∫ w : Rd d, tent (0 + w) * tent w = ∫ w : Rd d, tent w ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [zero_add, pow_two]
  rw [kapa, e, cT, inv_mul_cancel₀ h.ne']

lemma kapa_nonneg (a : Rd d) : 0 ≤ kapa a :=
  mul_nonneg (cT_nonneg d) (integral_nonneg fun w => mul_nonneg (tent_nonneg _) (tent_nonneg _))

lemma kapa_of_two_le {a : Rd d} (h : 2 ≤ ‖a‖) : kapa a = 0 := by
  have : ∀ w : Rd d, tent (a + w) * tent w = 0 := fun w => by
    by_cases hw : 1 ≤ ‖w‖
    · rw [tent_of_one_le hw, mul_zero]
    · have h1 : ‖a‖ ≤ ‖a + w‖ + ‖w‖ := by
        have := norm_sub_le (a + w) w
        simpa using this
      rw [tent_of_one_le (by linarith [not_le.1 hw]), zero_mul]
  simp [kapa, this]

/-- The Lipschitz constant of `κ`. -/
noncomputable def cL (d : ℕ) : ℝ := cT d * ∫ w : Rd d, tent w

lemma cL_nonneg (d : ℕ) : 0 ≤ cL d := mul_nonneg (cT_nonneg d) (integral_nonneg tent_nonneg)

lemma integrable_tent_shift (a : Rd d) : Integrable fun w => tent (a + w) * tent w :=
  integrable_tent_mul (continuous_tent.comp (by fun_prop)) fun w => by
    rw [abs_of_nonneg (tent_nonneg _)]
    exact tent_le_one _

lemma abs_kapa_sub_le (a b : Rd d) : |kapa a - kapa b| ≤ cL d * ‖a - b‖ := by
  unfold kapa cL
  rw [← mul_sub, ← integral_sub (integrable_tent_shift a) (integrable_tent_shift b), abs_mul, abs_of_nonneg (cT_nonneg d), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (cT_nonneg d)
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_tent.mul_const _) (ae_of_all _ fun w => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (tent_nonneg w), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (tent_nonneg w)
  have := abs_tent_sub_le (a + w) (b + w)
  rwa [add_sub_add_right_eq_sub] at this

lemma continuous_kapa : Continuous (kapa : Rd d → ℝ) := by
  have : LipschitzWith (Real.toNNReal (cL d)) (kapa : Rd d → ℝ) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (cL_nonneg d)]
    exact abs_kapa_sub_le a b
  exact this.continuous

lemma kapa_le (a : Rd d) : kapa a ≤ cL d := by
  unfold kapa cL
  refine mul_le_mul_of_nonneg_left ?_ (cT_nonneg d)
  refine integral_mono (integrable_tent_shift a) integrable_tent fun w => ?_
  exact mul_le_of_le_one_left (tent_nonneg w) (tent_le_one _)

lemma abs_one_sub_kapa_le (hd : 1 ≤ d) (a : Rd d) : |1 - kapa a| ≤ cL d * ‖a‖ := by
  have := abs_kapa_sub_le (0 : Rd d) a
  rwa [kapa_zero hd, zero_sub, norm_neg] at this

lemma kapa_isometry (L : Rd d ≃ₗᵢ[ℝ] Rd d) (a : Rd d) : kapa (L a) = kapa a := by
  unfold kapa
  congr 1
  have : ∫ w : Rd d, tent (L a + w) * tent w = ∫ w : Rd d, tent (L a + L w) * tent (L w) :=
    (L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding _).symm
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [tent, ← map_add, L.norm_map]

lemma kapa_eq_of_norm_eq {a b : Rd d} (h : ‖a‖ = ‖b‖) : kapa a = kapa b := by
  have hr := Submodule.reflection_sub h
  rw [← hr]
  exact (kapa_isometry _ a).symm

/-! ### The profile, `ℓ` and `m` -/

/-- The radial profile `κ₀`. -/
noncomputable def kp (i : Fin d) (t : ℝ) : ℝ := kapa (t • coordE i)

lemma continuous_kp (i : Fin d) : Continuous (kp i) := continuous_kapa.comp (by fun_prop)

lemma kapa_eq_kp (i : Fin d) (a : Rd d) : kapa a = kp i ‖a‖ :=
  kapa_eq_of_norm_eq (by rw [norm_smul_coordE (norm_nonneg a)])

lemma kp_of_two_le (i : Fin d) {t : ℝ} (ht : 2 ≤ t) : kp i t = 0 :=
  kapa_of_two_le (by rwa [norm_smul_coordE (by linarith)])

lemma kp_nonneg (i : Fin d) (t : ℝ) : 0 ≤ kp i t := kapa_nonneg _

lemma abs_one_sub_kp_le (hd : 1 ≤ d) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) : |1 - kp i t| ≤ cL d * t := by
  have := abs_one_sub_kapa_le hd (t • coordE i)
  rwa [norm_smul_coordE ht] at this

/-- `ℓ(r) = ∫_r^3 κ₀(t) dt/t`. -/
noncomputable def ell (i : Fin d) (r : ℝ) : ℝ := ∫ t in r..3, kp i t / t

lemma measurable_kp_div (i : Fin d) : Measurable fun t => kp i t / t := (continuous_kp i).measurable.div measurable_id

lemma continuousOn_kp_div (i : Fin d) : ContinuousOn (fun t => kp i t / t) (Ioi 0) :=
  (continuous_kp i).continuousOn.div continuousOn_id fun _ ht => (ne_of_gt ht)

lemma intervalIntegrable_kp_div (i : Fin d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun t => kp i t / t) volume a b :=
  ((continuousOn_kp_div i).mono fun t ht => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht
      exact ha.trans_le ht.1
    · rw [uIcc_of_ge h] at ht
      exact hb.trans_le ht.1).intervalIntegrable

lemma hasDerivAt_ell (i : Fin d) {r : ℝ} (hr : 0 < r) : HasDerivAt (ell i) (-(kp i r / r)) r := by
  refine intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_kp_div i hr (by norm_num))
    (measurable_kp_div i).stronglyMeasurable.stronglyMeasurableAtFilter ?_
  exact (continuousOn_kp_div i).continuousAt (Ioi_mem_nhds hr)

lemma ell_of_two_le (i : Fin d) {r : ℝ} (hr : 2 ≤ r) : ell i r = 0 := by
  unfold ell
  have : ∀ t ∈ uIcc r 3, kp i t / t = 0 := fun t ht => by
    have : 2 ≤ t := by
      rcases le_total r 3 with h | h
      · rw [uIcc_of_le h] at ht
        exact hr.trans ht.1
      · rw [uIcc_of_ge h] at ht
        linarith [ht.1]
    rw [kp_of_two_le i this, zero_div]
  rw [intervalIntegral.integral_congr this]
  simp

lemma ell_nonneg (i : Fin d) {r : ℝ} (hr : 0 < r) : 0 ≤ ell i r := by
  rcases le_total r 3 with h | h
  · refine intervalIntegral.integral_nonneg h fun t ht => div_nonneg (kp_nonneg i t) (hr.le.trans ht.1)
  · rw [ell_of_two_le i (by linarith)]

lemma measurable_ell (i : Fin d) : Measurable (ell i) := by
  have hF : ∀ S : ℝ → Set ℝ, (∀ r, MeasurableSet (S r)) → MeasurableSet {q : ℝ × ℝ | q.2 ∈ S q.1} →
      Measurable fun r => ∫ t in S r, kp i t / t := fun S hSr hS => by
    have hm : Measurable fun q : ℝ × ℝ => {q : ℝ × ℝ | q.2 ∈ S q.1}.indicator (fun q => kp i q.2 / q.2) q :=
      ((measurable_kp_div i).comp measurable_snd).indicator hS
    have h1 := (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    have e : (fun r => ∫ t in S r, kp i t / t) =
        fun r => ∫ t, {q : ℝ × ℝ | q.2 ∈ S q.1}.indicator (fun q => kp i q.2 / q.2) (r, t) := by
      funext r
      rw [← integral_indicator (hSr r)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      beta_reduce
      by_cases ht : t ∈ S r
      · rw [indicator_of_mem ht, indicator_of_mem (show (r, t) ∈ {q : ℝ × ℝ | q.2 ∈ S q.1} from ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show (r, t) ∉ {q : ℝ × ℝ | q.2 ∈ S q.1} from ht)]
    rw [e]
    exact h1
  have h1 : Measurable fun r => ∫ t in Ioc r 3, kp i t / t := hF (fun r => Ioc r 3) (fun _ => measurableSet_Ioc)
    ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  have h2 : Measurable fun r => ∫ t in Ioc 3 r, kp i t / t := hF (fun r => Ioc 3 r) (fun _ => measurableSet_Ioc)
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
  exact h1.sub h2

/-- `m(r) = ℓ(r) + log r`. -/
noncomputable def mm (i : Fin d) (r : ℝ) : ℝ := ell i r + Real.log r

lemma abs_mm_sub_le (hd : 1 ≤ d) (i : Fin d) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : |mm i r - mm i r'| ≤ cL d * |r - r'| := by
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (mm i) ((1 - kp i x) / x) (Ioi 0) x := fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    have := (hasDerivAt_ell i hx0).add (Real.hasDerivAt_log hx0.ne')
    refine (this.congr_deriv ?_).hasDerivWithinAt
    field_simp
    ring
  have hbd : ∀ x ∈ Ioi (0 : ℝ), ‖(1 - kp i x) / x‖ ≤ cL d := fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hx0.le, div_le_iff₀ hx0]
    exact abs_one_sub_kp_le hd i hx0.le
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Ioi 0) hr' hr
  simpa [Real.norm_eq_abs] using this

/-- `W_{L,Λ}(a) = ∫_L^Λ κ(a/s) ds/s`. -/
noncomputable def wK (L Λ : ℝ) (a : Rd d) : ℝ := ∫ s in L..Λ, kapa (s⁻¹ • a) / s

theorem wK_eq (i : Fin d) {L Λ : ℝ} (hL : 0 < L) (hΛ : L ≤ Λ) {a : Rd d} (ha : a ≠ 0) :
    wK L Λ a = ell i (‖a‖ / Λ) - ell i (‖a‖ / L) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hder : ∀ s ∈ uIcc L Λ, HasDerivAt (fun s => ell i (‖a‖ / s)) (kapa (s⁻¹ • a) / s) s := fun s hs => by
    rw [uIcc_of_le hΛ] at hs
    have hs0 : 0 < s := hL.trans_le hs.1
    have h1 : HasDerivAt (fun s => ‖a‖ / s) (-(‖a‖ / s ^ 2)) s := by
      have := (hasDerivAt_inv hs0.ne').const_mul ‖a‖
      simpa [div_eq_mul_inv] using this
    have h2 := (hasDerivAt_ell i (div_pos hna hs0)).comp s h1
    have e1 : kapa (s⁻¹ • a) = kp i (‖a‖ / s) := by
      rw [kapa_eq_kp i, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
      congr 1
      field_simp
    refine h2.congr_deriv ?_
    rw [e1]
    field_simp
  have hint : IntervalIntegrable (fun s => kapa (s⁻¹ • a) / s) volume L Λ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hΛ]
    intro s hs
    have hs0 : s ≠ 0 := (hL.trans_le hs.1).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuous_kapa.continuousAt.comp (ContinuousAt.smul (continuousAt_inv₀ hs0) continuousAt_const)).div continuousAt_id hs0
  rw [wK, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]


lemma measurable_mm (i : Fin d) : Measurable (mm i) := (measurable_ell i).add Real.measurable_log

/-! ### The forms -/

variable {f g : Rd d → ℝ}

/-- The form of a kernel. -/
noncomputable def formK (K : Rd d → ℝ) (f g : Rd d → ℝ) : ℝ := ∫ p : Rd d × Rd d, f p.1 * g p.2 * K (p.1 - p.2)

lemma integrable_prod_mul {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun p : Rd d × Rd d => f p.1 * g p.2 := hf.mul_prod hg

lemma integrable_formK {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) {K : Rd d → ℝ} (hK : Measurable K) {C : ℝ}
    (hb : ∀ a, |K a| ≤ C) : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * K (p.1 - p.2) :=
  (integrable_prod_mul hf hg).mul_bdd (c := C) (hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb _)

lemma abs_kp_div_le (s : ℝ) {L : ℝ} (hL : 0 < L) (hs : L ≤ s) (a : Rd d) : |kapa (s⁻¹ • a) / s| ≤ cL d / L := by
  have hs0 : 0 < s := hL.trans_le hs
  rw [abs_div, abs_of_pos hs0, abs_of_nonneg (kapa_nonneg _)]
  exact div_le_div₀ (cL_nonneg d) (kapa_le _) hL hs

lemma measurable_kapa_div : Measurable fun q : Rd d × ℝ => kapa (q.2⁻¹ • q.1) / q.2 :=
  (continuous_kapa.measurable.comp ((measurable_snd.inv).smul measurable_fst)).div measurable_snd

lemma measurable_wK {L Λ : ℝ} (h : L ≤ Λ) : Measurable (wK L Λ : Rd d → ℝ) := by
  have e : (wK L Λ : Rd d → ℝ) = fun a => ∫ s in Ioc L Λ, kapa (s⁻¹ • a) / s := by
    funext a
    rw [wK, intervalIntegral.integral_of_le h]
  rw [e]
  exact (measurable_kapa_div.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc L Λ))).measurable

lemma abs_wK_le {L Λ : ℝ} (hL : 0 < L) (h : L ≤ Λ) (a : Rd d) : |wK L Λ a| ≤ cL d / L * (Λ - L) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := Λ) (C := cL d / L)
    (f := fun s => kapa (s⁻¹ • a) / s) fun s hs => by
      rw [uIoc_of_le h] at hs
      rw [Real.norm_eq_abs]
      exact abs_kp_div_le s hL hs.1.le a
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)] at this

lemma integrable_formK_wK {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) {L Λ : ℝ} (hL : 0 < L) (h : L ≤ Λ) :
    Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * wK L Λ (p.1 - p.2) :=
  integrable_formK hf hg (measurable_wK h) (abs_wK_le hL h)

/-- The bilinearity of the form of a bounded kernel. -/
lemma formK_add_left {f₁ f₂ g : Rd d → ℝ} (h1 : Integrable f₁) (h2 : Integrable f₂) (hg : Integrable g) {K : Rd d → ℝ} (hK : Measurable K)
    {C : ℝ} (hb : ∀ a, |K a| ≤ C) : formK K (fun x => f₁ x + f₂ x) g = formK K f₁ g + formK K f₂ g := by
  unfold formK
  rw [← integral_add (integrable_formK h1 hg hK hb) (integrable_formK h2 hg hK hb)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

lemma formK_smul_left (c : ℝ) (f g : Rd d → ℝ) (K : Rd d → ℝ) : formK K (fun x => c * f x) g = c * formK K f g := by
  unfold formK
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

lemma formK_comm (f g : Rd d → ℝ) {K : Rd d → ℝ} (hK : ∀ a, K (-a) = K a) : formK K f g = formK K g f := by
  unfold formK
  have h := integral_prod_swap (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d)))
    (fun p : Rd d × Rd d => f p.1 * g p.2 * K (p.1 - p.2))
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← hK, neg_sub]
  ring

lemma wK_neg (L Λ : ℝ) (a : Rd d) : wK L Λ (-a) = wK L Λ a := by
  unfold wK
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [smul_neg]
  rw [kapa_eq_of_norm_eq (a := -(s⁻¹ • a)) (b := s⁻¹ • a) (norm_neg _)]

/-! ### Positivity -/

/-- The form of `κ(·/s)`. -/
noncomputable def qForm (f g : Rd d → ℝ) (s : ℝ) : ℝ := ∫ p : Rd d × Rd d, f p.1 * g p.2 * kapa (s⁻¹ • (p.1 - p.2))

/-- `κ` as an integral over the base point. -/
lemma kapa_smul_eq (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (x y : Rd d) :
    kapa (s⁻¹ • (x - y)) = cT d * (s ^ d)⁻¹ * ∫ z, tent (s⁻¹ • (x - z)) * tent (s⁻¹ • (y - z)) := by
  have hfin : Module.finrank ℝ (Rd d) = d := by simp
  have h1 : ∫ z : Rd d, tent (s⁻¹ • (x - z)) * tent (s⁻¹ • (y - z)) = (s ^ d) * ∫ w : Rd d, tent (s⁻¹ • (x - y) + w) * tent w := by
    have e1 : ∫ z : Rd d, tent (s⁻¹ • (x - z)) * tent (s⁻¹ • (y - z)) = ∫ u : Rd d, tent (s⁻¹ • (x - y) + s⁻¹ • u) * tent (s⁻¹ • u) := by
      rw [← integral_sub_left_eq_self (fun u : Rd d => tent (s⁻¹ • (x - y) + s⁻¹ • u) * tent (s⁻¹ • u)) (volume : Measure (Rd d)) y]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      congr 2
      rw [← smul_add]
      congr 1
      abel
    rw [e1]
    have e2 := Measure.integral_comp_smul (volume : Measure (Rd d)) (fun w : Rd d => tent (s⁻¹ • (x - y) + w) * tent w) s⁻¹
    rw [e2, hfin, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [h1, kapa]
  have : s ^ d ≠ 0 := by positivity
  field_simp

/-- **Positive definiteness of `κ(·/s)`.** -/
theorem qForm_self_nonneg (hd : 1 ≤ d) {f : Rd d → ℝ} (hc : Continuous f) (hK : HasCompactSupport f) {s : ℝ} (hs : 0 < s) : 0 ≤ qForm f f s := by
  let F : Rd d × Rd d → Rd d → ℝ := fun p z => f p.1 * f p.2 * (tent (s⁻¹ • (p.1 - z)) * tent (s⁻¹ • (p.2 - z)))
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : (Rd d × Rd d) × Rd d => tent (s⁻¹ • (q.1.1 - q.2)) := continuous_tent.comp (by fun_prop)
    have h2 : Continuous fun q : (Rd d × Rd d) × Rd d => tent (s⁻¹ • (q.1.2 - q.2)) := continuous_tent.comp (by fun_prop)
    exact ((hc.comp (by fun_prop)).mul (hc.comp (by fun_prop))).mul (h1.mul h2)
  -- the compact support
  have hsupp : HasCompactSupport (Function.uncurry F) := by
    have hK1 : IsCompact (tsupport f ×ˢ tsupport f ×ˢ (tsupport f + closedBall (0 : Rd d) s)) :=
      hK.isCompact.prod (hK.isCompact.prod (hK.isCompact.add (isCompact_closedBall _ _)))
    let e : Rd d × Rd d × Rd d → (Rd d × Rd d) × Rd d := fun q => ((q.1, q.2.1), q.2.2)
    have hKe : IsCompact (e '' (tsupport f ×ˢ tsupport f ×ˢ (tsupport f + closedBall (0 : Rd d) s))) :=
      hK1.image (by fun_prop)
    refine HasCompactSupport.intro hKe fun q hq => ?_
    obtain ⟨⟨x, y⟩, z⟩ := q
    by_contra hne
    have hne' : f x * f y * (tent (s⁻¹ • (x - z)) * tent (s⁻¹ • (y - z))) ≠ 0 := hne
    have hfx : f x ≠ 0 := fun h => hne' (by simp [h])
    have hfy : f y ≠ 0 := fun h => hne' (by simp [h])
    have ht : tent (s⁻¹ • (x - z)) ≠ 0 := fun h => hne' (by simp [h])
    have hxs : x ∈ tsupport f := subset_tsupport _ hfx
    have hys : y ∈ tsupport f := subset_tsupport _ hfy
    have hzs : z ∈ tsupport f + closedBall (0 : Rd d) s := by
      refine ⟨x, hxs, z - x, ?_, by simp⟩
      rw [mem_closedBall, dist_zero_right]
      by_contra hcon
      apply ht
      refine tent_of_one_le ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), norm_sub_rev, inv_mul_eq_div, one_le_div hs]
      exact (not_le.1 hcon).le
    exact hq ⟨(x, y, z), ⟨hxs, hys, hzs⟩, rfl⟩
  have hint : Integrable (Function.uncurry F) ((volume : Measure (Rd d × Rd d)).prod volume) := hFc.integrable_of_hasCompactSupport hsupp
  have e1 : qForm f f s = cT d * (s ^ d)⁻¹ * ∫ p, ∫ z, F p z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e3 : ∫ z, F p z = f p.1 * f p.2 * ∫ z, tent (s⁻¹ • (p.1 - z)) * tent (s⁻¹ • (p.2 - z)) := integral_const_mul _ _
    show f p.1 * f p.2 * kapa (s⁻¹ • (p.1 - p.2)) = cT d * (s ^ d)⁻¹ * ∫ z, F p z
    rw [e3, kapa_smul_eq hd hs]
    ring
  rw [e1, integral_integral_swap hint]
  refine mul_nonneg (mul_nonneg (cT_nonneg d) (by positivity)) (integral_nonneg fun z => ?_)
  have e2 : ∫ p, F p z = ∫ p : Rd d × Rd d, (f p.1 * tent (s⁻¹ • (p.1 - z))) * (f p.2 * tent (s⁻¹ • (p.2 - z))) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F]
    ring
  show 0 ≤ ∫ p, F p z
  have e4 := integral_prod_mul (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d)))
    (fun x => f x * tent (s⁻¹ • (x - z))) (fun x => f x * tent (s⁻¹ • (x - z)))
  rw [e2]
  refine le_of_le_of_eq (mul_self_nonneg _) e4.symm

/-- The form of `W_{L,Λ}` is an average of the forms of `κ(·/s)`. -/
theorem formK_wK_eq {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) {L Λ : ℝ} (hL : 0 < L) (h : L ≤ Λ) :
    formK (wK L Λ) f g = ∫ s in Ioc L Λ, qForm f g s / s := by
  have hint : Integrable (Function.uncurry fun (p : Rd d × Rd d) (s : ℝ) => f p.1 * g p.2 * (kapa (s⁻¹ • (p.1 - p.2)) / s))
      ((volume : Measure (Rd d × Rd d)).prod (volume.restrict (Ioc L Λ))) := by
    have hbase : Integrable (fun q : (Rd d × Rd d) × ℝ => (f q.1.1 * g q.1.2) * (1 : ℝ))
        ((volume : Measure (Rd d × Rd d)).prod (volume.restrict (Ioc L Λ))) :=
      (integrable_prod_mul hf hg).mul_prod (integrable_const _)
    simp only [mul_one] at hbase
    have hprod : (volume : Measure (Rd d × Rd d)).prod (volume.restrict (Ioc L Λ)) =
        ((volume : Measure (Rd d × Rd d)).prod volume).restrict (univ ×ˢ Ioc L Λ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine hbase.mul_bdd (c := cL d / L) ?_ ?_
    · exact (measurable_kapa_div.comp ((measurable_fst.fst.sub measurable_fst.snd).prodMk measurable_snd)).aestronglyMeasurable
    · rw [hprod]
      refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun q hq => ?_
      rw [Real.norm_eq_abs]
      exact abs_kp_div_le q.2 hL hq.2.1.le _
  have e1 : formK (wK L Λ) f g = ∫ p : Rd d × Rd d, ∫ s in Ioc L Λ, f p.1 * g p.2 * (kapa (s⁻¹ • (p.1 - p.2)) / s) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [wK, intervalIntegral.integral_of_le h, integral_const_mul]
  rw [e1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  simp only [qForm]
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

lemma formK_wK_self_nonneg (hd : 1 ≤ d) {f : Rd d → ℝ} (hc : Continuous f) (hK : HasCompactSupport f) {L Λ : ℝ} (hL : 0 < L) (h : L ≤ Λ) :
    0 ≤ formK (wK L Λ) f f := by
  rw [formK_wK_eq (hc.integrable_of_hasCompactSupport hK) (hc.integrable_of_hasCompactSupport hK) hL h]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs =>
    div_nonneg (qForm_self_nonneg hd hc hK (hL.trans hs.1)) (hL.trans hs.1).le

/-- The expansion of the quadratic form of a bounded kernel. -/
lemma formK_quad {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) {K : Rd d → ℝ} (hK : Measurable K) {C : ℝ} (hb : ∀ a, |K a| ≤ C) (t : ℝ) :
    formK K (fun x => f x + t * g x) (fun x => f x + t * g x) =
      formK K f f + t * (formK K f g + formK K g f) + t ^ 2 * formK K g g := by
  have h1 := integrable_formK hf hf hK hb
  have h2 := integrable_formK hf hg hK hb
  have h3 := integrable_formK hg hf hK hb
  have h4 := integrable_formK hg hg hK hb
  have h5 : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * K (p.1 - p.2) + g p.1 * f p.2 * K (p.1 - p.2) := h2.add h3
  have h6 : Integrable fun p : Rd d × Rd d => f p.1 * f p.2 * K (p.1 - p.2) +
      t * (f p.1 * g p.2 * K (p.1 - p.2) + g p.1 * f p.2 * K (p.1 - p.2)) := h1.add (h5.const_mul t)
  unfold formK
  have e : ∫ p : Rd d × Rd d, (f p.1 + t * g p.1) * (f p.2 + t * g p.2) * K (p.1 - p.2) =
      ∫ p : Rd d × Rd d, (f p.1 * f p.2 * K (p.1 - p.2) + t * (f p.1 * g p.2 * K (p.1 - p.2) + g p.1 * f p.2 * K (p.1 - p.2))) +
        t ^ 2 * (g p.1 * g p.2 * K (p.1 - p.2)) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    ring
  rw [e, integral_add h6 (h4.const_mul _), integral_add h1 (h5.const_mul t), integral_const_mul, integral_add h2 h3, integral_const_mul]

/-- **Cauchy–Schwarz for the form of `W_{L,Λ}`.** -/
theorem sq_formK_wK_le (hd : 1 ≤ d) {f g : Rd d → ℝ} (hf : Continuous f) (hfK : HasCompactSupport f) (hg : Continuous g) (hgK : HasCompactSupport g)
    {L Λ : ℝ} (hL : 0 < L) (h : L ≤ Λ) : formK (wK L Λ) f g ^ 2 ≤ formK (wK L Λ) f f * formK (wK L Λ) g g := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgK
  have hcomm : formK (wK L Λ) g f = formK (wK L Λ) f g := formK_comm g f (wK_neg L Λ)
  have key : ∀ t : ℝ, 0 ≤ formK (wK L Λ) g g * (t * t) + (2 * formK (wK L Λ) f g) * t + formK (wK L Λ) f f := fun t => by
    have hc : Continuous fun x => f x + t * g x := hf.add (continuous_const.mul hg)
    have hK : HasCompactSupport fun x => f x + t * g x := by
      refine HasCompactSupport.add hfK (hgK.comp_left (g := fun x => t * x) (by simp))
    have h0 := formK_wK_self_nonneg hd hc hK hL h
    rw [formK_quad hfi hgi (measurable_wK h) (abs_wK_le hL h), hcomm] at h0
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

end GMCTilings.Forgetting
