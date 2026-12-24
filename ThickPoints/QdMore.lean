import ThickPoints.QdSum
import ThickPoints.QdLaw
import ThickPoints.QdSmall

/-!
# Forms of M4 and M6 for the use in step M17

* `gaussianFamily_adapted`: the field `x ↦ Σ_l ξ_l(v l σ_l x)`, the vectors with inner products which do not depend on the state, is a centered Gaussian family with the sum of these inner products as covariance.
* `lintegral_exp_small`: M6 for the values of an isonormal process at vectors of size `aθ`, divided by `θ`.
* `lintegral_exp_max`: the exponential moment of the maximum of few Gaussian variables (for `N_l`).
* `measure_abs_le`: small balls of one Gaussian variable (for `D_l`).
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ThickPoints.Qd

section Field

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ξ : ∀ l, 𝓗 → Ω l → ℝ}
  {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The conclusion is `IsGaussianFamily (Measure.pi P) H (fun x y => ∑ l, C l x y)` of `SkelRT8.lean`, written out. -/
theorem gaussianFamily_adapted (hξ : ∀ l, Isonormal (P l) (ξ l)) {r : ι → ℕ} (hr : Function.Injective r) {σ : ι → (∀ l, Ω l) → S} (hσ : ∀ l, Measurable (σ l))
    (had : ∀ l ω ω', (∀ i, r i < r l → ω i = ω' i) → σ l ω = σ l ω') {κ : Type} (v : ι → S → κ → 𝓗) (C : ι → κ → κ → ℝ) (hC : ∀ l s x y, ⟪v l s x, v l s y⟫ = C l x y) :
    (∀ x, Measurable fun ω : ∀ l, Ω l => ∑ l, ξ l (v l (σ l ω) x) (ω l)) ∧
    ∀ (F : Finset κ) (c : κ → ℝ), HasLaw (fun ω : ∀ l, Ω l => ∑ x ∈ F, c x * ∑ l, ξ l (v l (σ l ω) x) (ω l))
      (gaussianReal 0 (∑ x ∈ F, ∑ y ∈ F, c x * c y * ∑ l, C l x y).toNNReal) (Measure.pi P) := by
  refine ⟨fun x => Finset.measurable_sum _ fun l _ => measurable_term hξ hσ l fun s => v l s x, fun F c => ?_⟩
  have h := hasLaw_sum_adapted hξ hr hσ had (A := F) (fun x => c x) (fun l s x => v l s x) (fun l => ∑ x ∈ F, ∑ y ∈ F, c x * c y * C l x y) fun l s => by
    rw [Finset.sum_coe_sort F fun x => c x • v l s x, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hC, mul_assoc]
  have e1 : ∑ x ∈ F, ∑ y ∈ F, c x * c y * ∑ l, C l x y = ∑ l, ∑ x ∈ F, ∑ y ∈ F, c x * c y * C l x y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have e2 : (fun ω : ∀ l, Ω l => ∑ x ∈ F, c x * ∑ l, ξ l (v l (σ l ω) x) (ω l)) = fun ω => ∑ x : F, c x * ∑ l, ξ l (v l (σ l ω) x) (ω l) :=
    funext fun ω => (Finset.sum_coe_sort F fun x => c x * ∑ l, ξ l (v l (σ l ω) x) (ω l)).symm
  rw [e1, e2]; exact h

end Field

section One

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ξ : 𝓗 → Ω → ℝ} (hξ : Isonormal P ξ)
include hξ

theorem Isonormal.isProbabilityMeasure : IsProbabilityMeasure P := by
  have h := hξ.hasLaw (ι := Empty) (fun _ => 0) fun _ => 0
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).1 (h.map_eq ▸ inferInstance)

theorem Isonormal.single (f : 𝓗) : HasLaw (ξ f) (gaussianReal 0 (‖f‖ ^ 2).toNNReal) P := by
  simpa using hξ.hasLaw (ι := Unit) (fun _ => f) fun _ => 1

theorem Isonormal.pair (f g : 𝓗) : HasLaw (fun ω => ξ f ω - ξ g ω) (gaussianReal 0 (‖f - g‖ ^ 2).toNNReal) P := by
  have h := hξ.hasLaw (ι := Fin 2) ![f, g] ![1, -1]
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

omit hξ [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] in
theorem moments {Y : Ω → ℝ} {w : ℝ} (hw : 0 ≤ w) (h : HasLaw Y (gaussianReal 0 w.toNNReal) P) : ∫ ω, Y ω ∂P = 0 ∧ ∫ ω, Y ω ^ 2 ∂P = w := by
  have h0 : ∫ ω, Y ω ∂P = 0 := by
    have e : ∫ ω, Y ω ∂P = ∫ y, y ∂(P.map Y) := (integral_map h.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [e, h.map_eq, integral_id_gaussianReal]
  refine ⟨h0, ?_⟩
  rw [← variance_of_integral_eq_zero h.aemeasurable h0, h.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hw]

/-- Finitely many values of an isonormal process are jointly Gaussian. -/
theorem Isonormal.hasGaussianLaw {A : Type} [Fintype A] (f : A → 𝓗) : HasGaussianLaw (fun ω a => ξ (f a) ω) P := by
  classical
  have hP := hξ.isProbabilityMeasure
  have hm : Measurable fun ω a => ξ (f a) ω := measurable_pi_iff.2 fun a => hξ.measurable _
  refine ⟨hm.aemeasurable, ⟨fun L => ?_⟩⟩
  have hL : ∀ y : A → ℝ, L y = ∑ a, L (Pi.single a 1) * y a := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show Pi.single a (y a) = y a • (Pi.single a (1 : ℝ) : A → ℝ) by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  have h := hξ.hasLaw f fun a => L (Pi.single a 1)
  have e : (P.map fun ω a => ξ (f a) ω).map L = gaussianReal 0 (‖∑ a, L (Pi.single a 1) • f a‖ ^ 2).toNNReal := by
    rw [Measure.map_map L.continuous.measurable hm, ← h.map_eq]
    congr 1; funext ω; exact hL _
  have h' : HasLaw L (gaussianReal 0 (‖∑ a, L (Pi.single a 1) • f a‖ ^ 2).toNNReal) (P.map fun ω a => ξ (f a) ω) := ⟨L.continuous.measurable.aemeasurable, e⟩
  have m := (moments (sq_nonneg _) h').1
  rw [e, m, h'.variance_eq, variance_id_gaussianReal, Real.toNNReal_coe]

omit hξ in
/-- **M6 for an isonormal process**: vectors `ρ_i` with `‖ρ_i‖ ≤ aθ`, `‖ρ_i - ρ_j‖² ≤ a²θ²|x_i - x_j|`, `a ≤ a₀(D,β)`. Neither `θ` nor the number of the vectors enters. -/
theorem lintegral_exp_small (D : ℕ) (β : ℝ) (hβ : 0 ≤ β) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 ≤ a → a ≤ a₀ →
    ∀ {Ω 𝓗 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ξ : 𝓗 → Ω → ℝ}, Isonormal P ξ →
    ∀ {I : Type} [Finite I] (ρ : I → 𝓗) (x : I → EuclideanSpace ℝ (Fin D)) (θ : ℝ), 0 < θ → (∀ i k, |x i k| ≤ 1) → (∀ i, ‖ρ i‖ ≤ a * θ) →
      (∀ i j, ‖ρ i - ρ j‖ ^ 2 ≤ a ^ 2 * θ ^ 2 * ‖x i - x j‖) → ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |ξ (ρ i) ω| / θ)) ∂P ≤ 2 := by
  obtain ⟨a₀, h0, h⟩ := small_family D β hβ
  refine ⟨a₀, h0, fun a ha haa Ω 𝓗 _ P _ _ ξ hξ I _ ρ x θ hθ hx hv hi => ?_⟩
  cases nonempty_fintype I
  have hsq : ∀ (z : ℝ), (θ⁻¹ * z) ^ 2 = (θ ^ 2)⁻¹ * z ^ 2 := fun z => by rw [mul_pow, inv_pow]
  have hG : HasGaussianLaw (fun ω i => θ⁻¹ * ξ (ρ i) ω) P := by
    let L : (I → ℝ) →L[ℝ] (I → ℝ) := θ⁻¹ • ContinuousLinearMap.id ℝ _
    have h := HasGaussianLaw.map (hξ.hasGaussianLaw ρ) L
    exact h
  have key := h a ha haa P (fun i ω => θ⁻¹ * ξ (ρ i) ω) x hG (fun i => ?_) hx (fun i => ?_) fun i j => ?_
  · refine le_of_eq_of_le ?_ key
    simp only [abs_mul, abs_of_pos (inv_pos.2 hθ), div_eq_inv_mul]
  · rw [integral_const_mul, (moments (sq_nonneg _) (hξ.single (ρ i))).1, mul_zero]
  · simp only [hsq]
    rw [integral_const_mul, (moments (sq_nonneg _) (hξ.single (ρ i))).2, inv_mul_le_iff₀ (by positivity)]
    calc ‖ρ i‖ ^ 2 ≤ (a * θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      _ = _ := by ring
  · simp only [← mul_sub, hsq]
    rw [integral_const_mul, (moments (sq_nonneg _) (hξ.pair (ρ i) (ρ j))).2, inv_mul_le_iff₀ (by positivity)]
    linarith [hi i j]

/-- The maximum of finitely many variables `|ξ(ρ_i)|/δ`, `‖ρ_i‖ ≤ sδ`: `E exp(max) ≤ 1 + 2 #I e^{s²/2}`, independent of `δ`. -/
theorem Isonormal.lintegral_exp_max {I : Type*} [Fintype I] (ρ : I → 𝓗) {s δ : ℝ} (hδ : 0 < δ) (hρ : ∀ i, ‖ρ i‖ ≤ s * δ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (⨆ i, |ξ (ρ i) ω| / δ)) ∂P ≤ ENNReal.ofReal (1 + 2 * Fintype.card I * Real.exp (s ^ 2 / 2)) := by
  have hP := hξ.isProbabilityMeasure
  have hmgf : ∀ i (t : ℝ), t ^ 2 = (δ⁻¹) ^ 2 → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ξ (ρ i) ω)) ∂P ≤ ENNReal.ofReal (Real.exp (s ^ 2 / 2)) := by
    intro i t ht
    have hl := hξ.single (ρ i)
    have hm : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (t * y)) := by fun_prop
    have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ξ (ρ i) ω)) ∂P = ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂(gaussianReal 0 (‖ρ i‖ ^ 2).toNNReal) := by
      rw [← hl.map_eq, lintegral_map' hm.aemeasurable hl.aemeasurable]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖ρ i‖ ^ 2).toNNReal)) t
    rw [mgf] at h2
    simp only [id] at h2
    rw [h2, Real.coe_toNNReal _ (sq_nonneg _), zero_mul, zero_add, ht]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by norm_num))
    calc ‖ρ i‖ ^ 2 * δ⁻¹ ^ 2 ≤ (s * δ) ^ 2 * δ⁻¹ ^ 2 := by gcongr; exact hρ i
      _ = s ^ 2 := by field_simp
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (⨆ i, |ξ (ρ i) ω| / δ)) ≤ 1 + ∑ i, (ENNReal.ofReal (Real.exp (δ⁻¹ * ξ (ρ i) ω)) + ENNReal.ofReal (Real.exp (-δ⁻¹ * ξ (ρ i) ω))) := by
    intro ω
    obtain hI | hI := isEmpty_or_nonempty I
    · simp
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |ξ (ρ i) ω| / δ)
    rw [← hi]
    refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)))
    rcases abs_choice (ξ (ρ i) ω) with h | h <;> rw [h]
    · exact le_add_right (le_of_eq (by rw [div_eq_inv_mul]))
    · exact le_add_left (le_of_eq (by rw [div_eq_inv_mul]; ring_nf))
  have hm : ∀ i (t : ℝ), Measurable fun ω => ENNReal.ofReal (Real.exp (t * ξ (ρ i) ω)) := fun i t => by have := hξ.measurable (ρ i); fun_prop
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, 
    lintegral_finsetSum _ (f := fun i ω => ENNReal.ofReal (Real.exp (δ⁻¹ * ξ (ρ i) ω)) + ENNReal.ofReal (Real.exp (-δ⁻¹ * ξ (ρ i) ω))) fun i _ => (hm i _).add (hm i _)]
  calc _ ≤ 1 + ∑ _i : I, ENNReal.ofReal (2 * Real.exp (s ^ 2 / 2)) := by
        gcongr with i _
        rw [lintegral_add_left (hm i _), two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        exact add_le_add (hmgf i _ rfl) (hmgf i _ (by ring))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 1; ring

/-- `P(|ξ(g)| ≤ x) ≤ x/‖g‖`. -/
theorem Isonormal.measure_abs_le {g : 𝓗} (hg : g ≠ 0) (x : ℝ) : P {ω | |ξ g ω| ≤ x} ≤ ENNReal.ofReal (x / ‖g‖) := by
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hl := hξ.single g
  have hv : (‖g‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hs : MeasurableSet {y : ℝ | |y| ≤ x} := measurableSet_le measurable_id.abs measurable_const
  obtain hx | hx := lt_or_ge x 0
  · have : {ω | |ξ g ω| ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun ω h => absurd ((abs_nonneg _).trans h) (not_le.2 hx)
    rw [this, measure_empty]; exact zero_le
  have hb : ∀ y, gaussianPDF 0 (‖g‖ ^ 2).toNNReal y ≤ ENNReal.ofReal (1 / (2 * ‖g‖)) := by
    intro y
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg _)]
    have he : Real.exp (-(y - 0) ^ 2 / (2 * ‖g‖ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]; exact neg_nonpos.2 (by positivity)
    have hr : 2 * ‖g‖ ≤ √(2 * Real.pi * ‖g‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.pi_gt_three, sq_nonneg ‖g‖]
    calc _ ≤ (√(2 * Real.pi * ‖g‖ ^ 2))⁻¹ * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ 1 / (2 * ‖g‖) := by rw [mul_one, one_div]; exact inv_anti₀ (by positivity) hr
  calc P {ω | |ξ g ω| ≤ x} = gaussianReal 0 (‖g‖ ^ 2).toNNReal {y | |y| ≤ x} := by
        rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable hs]; rfl
    _ ≤ ∫⁻ _y in {y : ℝ | |y| ≤ x}, ENNReal.ofReal (1 / (2 * ‖g‖)) := by
        rw [gaussianReal_apply 0 hv]; exact lintegral_mono fun y => hb y
    _ = ENNReal.ofReal (x / ‖g‖) := by
        have : {y : ℝ | |y| ≤ x} = Set.Icc (-x) x := by ext y; simp only [Set.mem_setOf_eq, Set.mem_Icc]; exact abs_le
        rw [lintegral_const, Measure.restrict_apply_univ, this, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring

end One

end ThickPoints.Qd
