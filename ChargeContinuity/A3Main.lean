import ChargeContinuity.A3Shift

/-!
# Cameron–Martin shifts, the main theorem

* `main`: (a), (b), (c) in the words of `Skel.StA3`
* `counting`: (c) summed over a finite family of events and shifts, the form of (7.11), (7.13)
* `keepsPin_h`: the field `S.h` of a noise setup, shifts which vanish on the unit sphere; `keepsPin_at`: the field `h - m_{z,r}`, shifts which vanish on the pin of `(z,r)`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A3

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distr d}

/-! ### Finite families -/

/-- `Σ a_i^ζ ≤ |S|^{1-ζ} (Σ a_i)^ζ` -/
theorem sum_rpow_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) : ∑ i ∈ S, a i ^ ζ ≤ (S.card : ℝ) ^ (1 - ζ) * (∑ i ∈ S, a i) ^ ζ := by
  have hpq : (1 - ζ)⁻¹.HolderConjugate ζ⁻¹ := Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ (by linarith)).2 (by linarith), by rw [inv_inv, inv_inv]; ring⟩
  have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq (f := fun _ => (1 : ℝ)) (g := fun i => a i ^ ζ) (fun _ _ => zero_le_one) fun i _ => Real.rpow_nonneg (ha i) ζ
  have h3 : ∀ i, (a i ^ ζ) ^ ζ⁻¹ = a i := fun i => Real.rpow_rpow_inv (ha i) h0.ne'
  simpa [h3] using h2

open Classical in
/-- **(c) for a finite family**: if almost surely at most `B` of the indices have `h - f_i ∈ A_i`, then `Σ P(h ∈ A_i) ≤ exp(ζM²/(2(1-ζ))) |S|^{1-ζ} B^ζ`. The pins may depend on `i`. -/
theorem counting (hd : 2 ≤ d) {ι : Type*} (S : Finset ι) (A : ι → Set (Distr d)) (hA : ∀ i ∈ S, NullMeasurableSet (A i) (P.map h)) (f : ι → C(Space d, ℝ)) {M : ℝ}
    (hk : ∀ i ∈ S, KeepsPin h P (f i)) (hf : ∀ i ∈ S, IsCMBounded (d := d) (f i) M) {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) {B : ℝ} (_hB : 0 ≤ B)
    (hc : ∀ᵐ ω ∂P, ((S.filter fun i => addF (h ω) (-(f i) : C(Space d, ℝ)) ∈ A i).card : ℝ) ≤ B) :
    ∑ i ∈ S, P.real {ω | h ω ∈ A i} ≤ Real.exp (ζ * M ^ 2 / (2 * (1 - ζ))) * (S.card : ℝ) ^ (1 - ζ) * B ^ ζ := by
  let E : ι → Set Ω := fun i => {ω | addF (h ω) (-(f i) : C(Space d, ℝ)) ∈ A i}
  have hE : ∀ i ∈ S, NullMeasurableSet (E i) P := fun i hi => nullMeasurableSet_shift hd (hk i hi).neg (isCMBounded_neg' (hf i hi)) (hA i hi)
  have h2 : ∀ i ∈ S, P.real {ω | h ω ∈ A i} ≤ Real.exp (ζ * M ^ 2 / (2 * (1 - ζ))) * P.real (E i) ^ ζ := fun i hi => by
    have h3 := event_bound hd (hk i hi) (hf i hi) h0 h1 (hA i hi)
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg h0.le (measure_ne_top _ _))) h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_rpow] at h4
  have h5 : ∑ i ∈ S, P.real (E i) ≤ B := by
    have h6 : ∀ i ∈ S, Integrable ((E i).indicator fun _ => (1 : ℝ)) P := fun i hi => (integrable_const 1).indicator₀ (hE i hi)
    have h7 : ∑ i ∈ S, P.real (E i) = ∫ ω, ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      rw [integral_finsetSum _ h6]
      exact Finset.sum_congr rfl fun i hi => by rw [integral_indicator₀ (hE i hi), setIntegral_const, smul_eq_mul, mul_one]
    rw [h7]
    refine (integral_mono_ae (integrable_finsetSum _ h6) (integrable_const B) ?_).trans (by simp)
    filter_upwards [hc] with ω hω
    refine le_of_eq_of_le ?_ hω
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply, E]
  calc ∑ i ∈ S, P.real {ω | h ω ∈ A i} ≤ ∑ i ∈ S, Real.exp (ζ * M ^ 2 / (2 * (1 - ζ))) * P.real (E i) ^ ζ := Finset.sum_le_sum h2
    _ = Real.exp (ζ * M ^ 2 / (2 * (1 - ζ))) * ∑ i ∈ S, P.real (E i) ^ ζ := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (ζ * M ^ 2 / (2 * (1 - ζ))) * ((S.card : ℝ) ^ (1 - ζ) * B ^ ζ) := by
      refine mul_le_mul_of_nonneg_left ((sum_rpow_le S _ (fun _ => measureReal_nonneg) h0 h1).trans ?_) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => measureReal_nonneg) h5 h0.le) (by positivity)
    _ = _ := by ring

/-! ### The main theorem -/

omit [IsProbabilityMeasure P] in
/-- `(P e^{D(h)}) ∘ h⁻¹ = (P ∘ h⁻¹) e^D` -/
theorem map_withDensity_comp {D : Distr d → ℝ≥0∞} (hD : Measurable D) (hh : Measurable h) : (P.withDensity fun ω => D (h ω)).map h = (P.map h).withDensity D := by
  ext A hA
  rw [Measure.map_apply hh hA, withDensity_apply _ (hh hA), withDensity_apply _ hA, setLIntegral_map hA hD hh]

/-- **(a)** with a variable `Y ~ N(0,M²)` on the probability space, `M = ‖f‖_CM`, `E[Y (h,φ)] = ∫ f φ` -/
theorem exists_direction (hd : 2 ≤ d) {f : C(Space d, ℝ)} {M : ℝ} (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ P.map Y = gaussianReal 0 (cmNorm f ^ 2).toNNReal ∧ (∀ φ : HigherDimLQGMetric.TestRd0 d, ∫ ω, Y ω * h ω φ.1 ∂P = ∫ x, f x * φ.1 x) ∧
      P.map (fun ω => addF (h ω) f) = (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - cmNorm f ^ 2 / 2))).map h := by
  obtain ⟨G, hG, h1, h2, h3⟩ := exists_density hd hk hf
  refine ⟨fun ω => G (h ω), hG.comp hk.measurable, h1, h2, ?_⟩
  rw [h3]
  exact (map_withDensity_comp (D := fun g => ENNReal.ofReal (Real.exp (G g - cmNorm f ^ 2 / 2))) (by fun_prop) hk.measurable).symm

/-- **`StA3`** (`Skel.StA3`). -/
theorem main (hd : 2 ≤ d) :
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (f : C(Space d, ℝ)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → KeepsPin h P f →
    ∃ (M : ℝ≥0) (Y : Ω → ℝ), Measurable Y ∧ P.map Y = gaussianReal 0 (M ^ 2) ∧ (∀ M' : ℝ, 0 ≤ M' → (IsCMBounded (d := d) f M' ↔ (M : ℝ) ≤ M')) ∧
      P.map (fun ω => addF (h ω) f) = (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - (M : ℝ) ^ 2 / 2))).map h) ∧
  (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Metric.closedBall 0 R → ∀ N : ℝ, (∀ m : ℕ, m ≤ d + 2 → ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ N) →
    ∀ (z : Space d) (r : ℝ), 0 < r → IsCMBounded (d := d) (fun x => f (r⁻¹ • (x - z))) (C * N)) ∧
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (f : C(Space d, ℝ)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → KeepsPin h P f →
    ∀ M : ℝ, 0 ≤ M → IsCMBounded (d := d) f M → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ A : Set (Distr d), NullMeasurableSet A (P.map h) →
      P {ω | h ω ∈ A} ≤ ENNReal.ofReal (Real.exp (ζ * M ^ 2 / (2 * (1 - ζ)))) * P {ω | addF (h ω) (-f) ∈ A} ^ ζ := by
  refine ⟨fun P _ h f hf hc hk => ?_, fun R _ => exists_cm_deriv (by omega) R, fun P _ h f _ _ hk M _ hM ζ h0 h1 A hA => event_bound hd hk hM h0 h1 hA⟩
  have h1 := exists_cm (by omega) hf hc
  obtain ⟨Y, hY, h2, -, h3⟩ := exists_direction hd hk h1
  refine ⟨⟨cmNorm f, cmNorm_nonneg f⟩, Y, hY, ?_, fun M' hM' => isCMBounded_iff h1 hM', h3⟩
  rw [h2]; congr 1; ext
  rw [Real.coe_toNNReal _ (sq_nonneg _)]; rfl

/-! ### The fields of the proof -/

/-- the pin `η` moved to `(z,r)`: `r^{-d} η((· - z)/r)` -/
def pinAt (η : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) : PinDensity (Space d) := ⟨A2.tst η r z, A2.tst_nonneg η hr z, A2.integral_tst η hr z⟩

omit [IsProbabilityMeasure P] in
/-- **The pin of `(z,r)`**: `h - m_{z,r}` in the original coordinates, `f = 0` on the pin. -/
theorem keepsPin_at (hd : 1 ≤ d) (η : PinDensity (Space d)) (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) {f : Space d → ℝ}
    (hf : ∀ x, r⁻¹ • (x - z) ∈ tsupport η.toFun → f x = 0) : KeepsPin (fun ω => addF (h ω) fun _ => -A2.mean η hr z (h ω)) P f := by
  refine Or.inr ⟨pinAt η hr z, ?_, ?_⟩
  · simp only [A2.mean_eq hd η hr]
    exact Pin.isPinnedField_repin (pinAt η hr z) hh
  · rw [← integral_zero (Space d) ℝ]; congr 1; funext x
    change f x * A2.tst η r z x = 0
    by_cases hx : r⁻¹ • (x - z) ∈ tsupport η.toFun
    · rw [hf x hx, zero_mul]
    · rw [A2.tst_apply η hr, image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

section Noise
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem keepsPin_h (hd : 2 ≤ d) (S : Setup K P) {f : Space d → ℝ} (hf : ∀ x, ‖x‖ = 1 → f x = 0) : KeepsPin S.h P f := Or.inl ⟨A2.isSpherePinnedField_h hd S, hf⟩

end Noise

end ChargeContinuity.A3
