import ThickPoints.QdMore

/-!
# Step M17, part 3: the probability estimates

`Ω = Ω₀^n` with independent copies of one isonormal process `ξ`.

* `ae_lin`: `ξ` is almost surely linear, for finitely many vectors.
* `exists_gain`: M5 for `½|ξ(a_l)| - 2δ max_k |ξ(b_{l,k})|/δ`, over any subset of the steps.
* `errors`: the errors, integrated in the order of the ranks.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qo

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ξ : 𝓗 → Ω₀ → ℝ}

theorem ae_sum_eq_zero (hξ : Qd.Isonormal P₀ ξ) {ι : Type} [Fintype ι] (f : ι → 𝓗) (c : ι → ℝ) (h : ∑ i, c i • f i = 0) : ∀ᵐ w ∂P₀, ∑ i, c i * ξ (f i) w = 0 := by
  have hl := hξ.hasLaw f c
  rw [h, norm_zero, zero_pow two_ne_zero, Real.toNNReal_zero, gaussianReal_zero_var] at hl
  have hz : ∀ᵐ y ∂(P₀.map fun w => ∑ i, c i * ξ (f i) w), y = 0 := by rw [hl.map_eq]; simp [ae_dirac_eq]
  exact ae_of_ae_map hl.aemeasurable hz

theorem ae_lin (hξ : Qd.Isonormal P₀ ξ) {a p g ρ : 𝓗} {q : ℝ} (h : a = p + q • g + ρ) : ∀ᵐ w ∂P₀, ξ a w = ξ p w + q * ξ g w + ξ ρ w := by
  have h1 := ae_sum_eq_zero hξ ![a, p, g, ρ] ![1, -1, -q, -1] (by
    simp only [Fin.sum_univ_four, Matrix.cons_val]; rw [h]; module)
  filter_upwards [h1] with w hw
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hw
  linarith

theorem ae_sub (hξ : Qd.Isonormal P₀ ξ) (f g : 𝓗) : ∀ᵐ w ∂P₀, ξ (f - g) w = ξ f w - ξ g w := by
  have h1 := ae_sum_eq_zero hξ ![f - g, f, g] ![1, -1, 1] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val]; module)
  filter_upwards [h1] with w hw
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hw
  linarith

theorem ae_pi {n : ℕ} [IsProbabilityMeasure P₀] {p : Fin n → Ω₀ → Prop} (h : ∀ l, ∀ᵐ w ∂P₀, p l w) : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => P₀), ∀ l, p l (ω l) :=
  ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : Fin n => P₀) l).quasiMeasurePreserving.ae (h l)

/-- The maximum of the normalized increments. -/
def incr {I : Type} (ξ : 𝓗 → Ω₀ → ℝ) (b : I → 𝓗) (δ : ℝ) (w : Ω₀) : ℝ := ⨆ k, |ξ (b k) w| / δ

theorem measurable_iSup_abs (hξ : Qd.Isonormal P₀ ξ) {I : Type} [Finite I] (b : I → 𝓗) (δ : ℝ) : Measurable fun w => ⨆ k, |ξ (b k) w| / δ :=
  Measurable.iSup fun k => (hξ.measurable (b k)).abs.div_const δ

theorem exists_gain (B Γ : ℝ) (hB : 0 < B) : ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ξ : 𝓗 → Ω₀ → ℝ},
    Qd.Isonormal P₀ ξ → ∀ {I : Type} [Fintype I] (n : ℕ) (J : Fin n → Prop) [DecidablePred J] (a : Fin n → 𝓗) (b : Fin n → I → 𝓗) (s δ : ℝ), 0 < δ → 2 * δ ≤ δ₀ → (∀ l, a l ≠ 0) → (∀ l, 2 / ‖a l‖ ≤ B) →
      (∀ l k, ‖b l k‖ ≤ s * δ) → 1 + 2 * Fintype.card I * Real.exp (s ^ 2 / 2) ≤ B →
        (Measure.pi fun _ : Fin n => P₀).real {ω | ∑ l : {l // J l}, (1 / 2 * |ξ (a l) (ω l)| - 2 * δ * incr ξ (b l) δ (ω l)) ≤ c * Fintype.card {l // J l}} ≤ Real.exp (-Γ * Fintype.card {l // J l}) := by
  obtain ⟨c, δ₀, hc, h0, h⟩ := Qd.sum_small_balls B Γ hB
  refine ⟨c, δ₀, hc, h0, fun {Ω₀} _ {P₀} {𝓗} _ _ {ξ} hξ {I} _ n J _ a b s δ hδ hδ0 ha ha' hb hB' => ?_⟩
  have hP := hξ.isProbabilityMeasure
  have mX : ∀ l, Measurable fun w => 1 / 2 * |ξ (a l) w| := fun l => (hξ.measurable _).abs.const_mul _
  have mN : ∀ l, Measurable (incr ξ (b l) δ) := fun l => measurable_iSup_abs hξ (b l) δ
  have hev : ∀ l : Fin n, MeasurePreserving (fun ω : Fin n → Ω₀ => ω l) (Measure.pi fun _ => P₀) P₀ := fun l => measurePreserving_eval (fun _ : Fin n => P₀) l
  refine h (Measure.pi fun _ : Fin n => P₀) (ι := {l // J l}) (fun l ω => 1 / 2 * |ξ (a l) (ω l)|) (fun l ω => incr ξ (b l) δ (ω l))
    (fun l => (mX l).comp (measurable_pi_apply l.1)) (fun l => (mN l).comp (measurable_pi_apply l.1)) (fun l ω => by positivity)
    (fun l ω => Real.iSup_nonneg fun k => by positivity) ?_ (fun l x hx => ?_) (fun l => ?_) (2 * δ) hδ0
  · have h1 : iIndepFun (fun (l : Fin n) (ω : Fin n → Ω₀) => (1 / 2 * |ξ (a l) (ω l)|, incr ξ (b l) δ (ω l))) (Measure.pi fun _ : Fin n => P₀) :=
      iIndepFun_pi (X := fun l w => (1 / 2 * |ξ (a l) w|, incr ξ (b l) δ w)) fun l => ((mX l).prodMk (mN l)).aemeasurable
    exact h1.precomp Subtype.val_injective
  · have h1 : (Measure.pi fun _ : Fin n => P₀) {ω | 1 / 2 * |ξ (a l) (ω l)| ≤ x} = P₀ {w | |ξ (a l) w| ≤ 2 * x} := by
      rw [← (hev l).measure_preimage (measurableSet_le (hξ.measurable _).abs measurable_const).nullMeasurableSet]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, mem_preimage]; constructor <;> intro h <;> linarith
    rw [Measure.real, h1]
    refine (ENNReal.toReal_le_of_le_ofReal ?_ (hξ.measure_abs_le (ha l) (2 * x))).trans ?_
    · positivity
    · calc 2 * x / ‖a l‖ = 2 / ‖a l‖ * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ha' l) hx.le
  · have h1 := (hev l).lintegral_comp (f := fun w => ENNReal.ofReal (Real.exp (incr ξ (b l) δ w))) (by have := mN l; fun_prop)
    refine h1.trans_le ((hξ.lintegral_exp_max (b l) hδ (hb l)).trans (ENNReal.ofReal_le_ofReal hB'))

/-- **The errors.** `E exp(β Σ err_l) ≤ 2^n`, then Markov. -/
theorem errors (hξ : Qd.Isonormal P₀ ξ) {n : ℕ} {r : Fin n → ℕ} (hr : Function.Injective r) {Q : Type} [Finite Q] [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    {st : Fin n → (Fin n → Ω₀) → Q} (hm : ∀ l, Measurable (st l)) (had : ∀ l ω ω', (∀ i, r i < r l → ω i = ω' i) → st l ω = st l ω') {I : Type} [Finite I]
    (ρ : Fin n → Q → I → 𝓗) {θ β : ℝ} (hβ : 0 ≤ β) (h : ∀ l q, ∫⁻ w, ENNReal.ofReal (Real.exp (β * ⨆ i, |ξ (ρ l q i) w| / θ)) ∂P₀ ≤ 2) (t : ℝ) :
    (Measure.pi fun _ : Fin n => P₀) {ω | t ≤ ∑ l, ⨆ i, |ξ (ρ l (st l ω) i) (ω l)| / θ} ≤ ENNReal.ofReal (2 ^ n * Real.exp (-(β * t))) := by
  have hP := hξ.isProbabilityMeasure
  let e : Fin n → (Fin n → Ω₀) → ℝ := fun l ω => ⨆ i, |ξ (ρ l (st l ω) i) (ω l)| / θ
  have me : ∀ l, Measurable (e l) := fun l =>
    Qd.measurable_choice (f := fun ω q => ⨆ i, |ξ (ρ l q i) (ω l)| / θ) (fun q => (measurable_iSup_abs hξ (ρ l q) θ).comp (measurable_pi_apply l)) (hm l)
  let G : Fin n → (Fin n → Ω₀) → ℝ≥0∞ := fun l ω => ENNReal.ofReal (Real.exp (β * e l ω))
  have mG : ∀ l, Measurable (G l) := fun l => by have := me l; fun_prop
  have hprod := Qd.lintegral_prod_adapted_le (fun _ : Fin n => P₀) r hr G (fun _ => 2) mG (fun l ω ω' hω => by
      have h1 := had l ω ω' fun i hi => hω i hi.le
      simp only [G, e, h1, hω l le_rfl]) (fun l ω => by
      have h1 : ∀ y, st l (Function.update ω l y) = st l ω := fun y => had l _ _ fun i hi => Function.update_of_ne (fun h => by rw [h] at hi; exact lt_irrefl _ hi) _ _
      simp only [G, e, h1, Function.update_self]
      exact h l (st l ω)) Finset.univ
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hG : ∀ ω, ∏ l, G l ω = ENNReal.ofReal (Real.exp (β * ∑ l, e l ω)) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp only [hG] at hprod
  have ms : Measurable fun ω => ∑ l, e l ω := Finset.measurable_sum _ fun l _ => me l
  have hmk := mul_meas_ge_le_lintegral (μ := Measure.pi fun _ : Fin n => P₀) (f := fun ω => ENNReal.ofReal (Real.exp (β * ∑ l, e l ω))) (by fun_prop) (ENNReal.ofReal (Real.exp (β * t)))
  have hsub : {ω | t ≤ ∑ l, e l ω} ⊆ {ω | ENNReal.ofReal (Real.exp (β * t)) ≤ ENNReal.ofReal (Real.exp (β * ∑ l, e l ω))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hβ))
  have h2 : ENNReal.ofReal (Real.exp (β * t)) * (Measure.pi fun _ : Fin n => P₀) {ω | t ≤ ∑ l, e l ω} ≤ 2 ^ n := (mul_le_mul_right (measure_mono hsub) _).trans (hmk.trans hprod)
  have h3 : ENNReal.ofReal (Real.exp (-(β * t))) * ENNReal.ofReal (Real.exp (β * t)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal (Real.exp (-(β * t))) * (ENNReal.ofReal (Real.exp (β * t)) * (Measure.pi fun _ : Fin n => P₀) {ω | t ≤ ∑ l, e l ω}) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(β * t))) * 2 ^ n := by gcongr
    _ = _ := by rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num

/-- **The gain of one step**: `q` is close to `θY`, `Y = ±1` is the sign of `D` unless one of the neighbours has another sign. -/
theorem gain_step {θ δ N D q Y : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hN : 0 ≤ N) (hq : |q - θ * Y| ≤ θ / 8) (hY : |Y| ≤ 1)
    (h : (0 ≤ D ∧ Y = 1) ∨ (D ≤ 0 ∧ Y = -1) ∨ |D| ≤ δ * N) : θ * (1 / 2 * |D| - 2 * δ * N) ≤ q * D := by
  have hq' := abs_le.1 hq
  have hY' := abs_le.1 hY
  have hN' : 0 ≤ θ * (δ * N) := by positivity
  rcases h with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | h0
  · rw [abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_right hq'.1 h0, mul_nonneg hθ.le h0]
  · rw [abs_of_nonpos h0]
    nlinarith [mul_le_mul_of_nonneg_right hq'.2 (neg_nonneg.2 h0), mul_nonneg hθ.le (neg_nonneg.2 h0)]
  · have h1 : |q| ≤ 9 / 8 * θ := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : -(9 / 8 * θ * |D|) ≤ q * D := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h0 hθ.le]

end ThickPoints.Qo
