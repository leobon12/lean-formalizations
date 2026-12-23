import NonposCharge.Proofs.S13ResRad
import NonposCharge.Proofs.S13ResHom

/-!
# The derivatives of the regularized symbol `Ψ̂(√(ε² + |ζ|²))` (for Lemma 13.1(a))
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set FourierTransform
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (e₁)
open scoped ContDiff Nat SchwartzMap

namespace NonposCharge.Proofs.S13Res

section Weighted
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Leibniz' rule for bounds of `r^a |D^a f|`. -/
theorem weighted_smul {f : E → ℝ} {g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : E} {r A B : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) {j : ℕ}
    (h1 : ∀ a ≤ j, r ^ a * ‖iteratedFDeriv ℝ a f x‖ ≤ A) (h2 : ∀ a ≤ j, r ^ a * ‖iteratedFDeriv ℝ a g x‖ ≤ B) :
    r ^ j * ‖iteratedFDeriv ℝ j (fun y => f y • g y) x‖ ≤ 2 ^ j * (A * B) := by
  have h := norm_iteratedFDeriv_smul_le hf hg x (n := j) (by exact_mod_cast le_top)
  calc r ^ j * ‖iteratedFDeriv ℝ j (fun y => f y • g y) x‖
      ≤ r ^ j * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖ := by gcongr
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((r ^ i * ‖iteratedFDeriv ℝ i f x‖) * (r ^ (j - i) * ‖iteratedFDeriv ℝ (j - i) g x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
        rw [this]; ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (h1 i (by have := Finset.mem_range.1 hi; omega)) (h2 _ (by omega)) (by positivity) hA
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul]; congr 1
        exact_mod_cast Nat.sum_range_choose j

end Weighted

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- `K̂(v)²`. -/
def phiK (v : ℝ) : ℝ := cosHat K.1 (v • e₁ d) ^ 2

theorem exists_schwartz : ∃ g : 𝓢(ℝ, ℝ), ∀ v, g v = phiK K v := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  let L : ℝ →L[ℝ] Space d := (ContinuousLinearMap.id ℝ ℝ).smulRight ((2 * Real.pi)⁻¹ • e₁ d)
  have hL : ∀ v, L v = (2 * Real.pi)⁻¹ • (v • e₁ d) := fun v => smul_comm v (2 * Real.pi)⁻¹ (e₁ d)
  have hLa : AntilipschitzWith (Real.toNNReal (2 * Real.pi)) L := ContinuousLinearMap.antilipschitz_of_bound _ fun v => by
    rw [hL, norm_smul, norm_smul, norm_e₁, mul_one, Real.coe_toNNReal _ (by positivity), Real.norm_of_nonneg (r := (2 * Real.pi)⁻¹) (by positivity), mul_inv_cancel_left₀ hp]
  let g₁ : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.reCLM (SchwartzMap.compCLMOfAntilipschitz ℝ L.hasTemperateGrowth hLa (𝓕 (kS K)))
  have hg₁ : ∀ v, g₁ v = cosHat K.1 (v • e₁ d) := fun v => by
    change (𝓕 (kS K) (L v)).re = _
    rw [fourier_kS, hL, smul_inv_smul₀ hp, Complex.ofReal_re]
  refine ⟨SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g₁ g₁, fun v => ?_⟩
  change g₁ v * g₁ v = _
  rw [hg₁, phiK, sq]

theorem contDiff_phiK : ContDiff ℝ ∞ (phiK K) := by
  obtain ⟨g, hg⟩ := exists_schwartz K
  rw [show phiK K = g from (funext hg).symm]; exact g.smooth ⊤

theorem phiK_decay (M n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c ≤ n, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ M * ‖iteratedFDeriv ℝ c (phiK K) r‖ ≤ C := by
  obtain ⟨g, hg⟩ := exists_schwartz K
  rw [show phiK K = g from (funext hg).symm]
  refine ⟨2 ^ M * (Finset.Iic (M, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g, by positivity, fun c hc r hr => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, n)) (k := M) (n := c) le_rfl hc g r
  rwa [Real.norm_of_nonneg hr] at h

theorem hasDerivAt_residHat (r : ℝ) : HasDerivAt (residHat K) (-(kapK K)⁻¹ * rad K r) r := by
  rw [show residHat K = fun r => 1 - (kapK K)⁻¹ * ∫ v in (0 : ℝ)..r, rad K v from funext (residHat_eq_sub K)]
  have h := intervalIntegral.integral_hasDerivAt_right ((integrable_rad K).intervalIntegrable (a := 0) (b := r))
    ((continuous_rad K).stronglyMeasurableAtFilter _ _) (continuous_rad K).continuousAt
  exact ((h.const_mul (kapK K)⁻¹).const_sub 1).congr_deriv (by ring)

theorem contDiff_residHat : ContDiff ℝ ∞ (residHat K) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (hasDerivAt_residHat K r).differentiableAt, ?_⟩
  rw [show deriv (residHat K) = fun r => -(kapK K)⁻¹ * (r ^ (d - 1) * phiK K r) from funext fun r => (hasDerivAt_residHat K r).deriv]
  exact contDiff_const.mul ((contDiff_id.pow _).mul (contDiff_phiK K))

theorem residHat_decay (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ M * residHat K r ≤ C := by
  obtain ⟨C, hC0, hC⟩ := phiK_decay K (M + d + 2) 0
  have hi : Integrable fun v : ℝ => (1 + ‖v‖) ^ (-(2 : ℝ)) := integrable_one_add_norm (by simp)
  have hk := kapK_pos K
  refine ⟨(kapK K)⁻¹ * (C * ∫ v : ℝ, (1 + ‖v‖) ^ (-(2 : ℝ))), by positivity, fun r hr => ?_⟩
  rw [residHat_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hk.le)
  rw [← integral_const_mul, ← integral_const_mul]
  refine (setIntegral_mono_on ((integrable_rad K).integrableOn.const_mul _) (hi.const_mul C).integrableOn measurableSet_Ioi fun v hv => ?_).trans
    (setIntegral_le_integral (hi.const_mul C) (Eventually.of_forall fun v => by positivity))
  have hv0 : 0 < v := lt_of_le_of_lt hr hv
  have h1 := hC 0 le_rfl v hv0.le
  have h2 : 0 ≤ phiK K v := sq_nonneg _
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg h2] at h1
  rw [Real.norm_of_nonneg hv0.le, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 : v ^ (d - 1) ≤ (1 + v) ^ d := (pow_le_pow_left₀ hv0.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
  have h4 : (1 + r) ^ M ≤ (1 + v) ^ M := pow_le_pow_left₀ (by linarith) (by linarith [mem_Ioi.1 hv]) _
  calc (1 + r) ^ M * rad K v * (1 + v) ^ 2 = (1 + r) ^ M * v ^ (d - 1) * phiK K v * (1 + v) ^ 2 := by rw [rad, phiK]; ring
    _ ≤ (1 + v) ^ M * (1 + v) ^ d * phiK K v * (1 + v) ^ 2 := by gcongr
    _ = (1 + v) ^ (M + d + 2) * phiK K v := by ring
    _ ≤ C := h1

/-- The regularized symbol. -/
def me (ε : ℝ) (ζ : Space d) : ℝ := residHat K (ne ε ζ)

theorem contDiff_me {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (me K ε) := (contDiff_residHat K).comp (contDiff_ne hε)

theorem fderiv_me {ε : ℝ} (hε : 0 < ε) : fderiv ℝ (me K ε) =
    fun ζ => (-(kapK K)⁻¹) • ((phiK K ∘ ne ε) ζ • (ne ε ζ ^ (d - 1) • fderiv ℝ (ne ε) ζ)) := by
  funext ζ
  have h1 : DifferentiableAt ℝ (ne ε) ζ := (contDiff_ne hε).differentiable (by simp) ζ
  have h2 := ((hasDerivAt_residHat K (ne ε ζ)).comp_hasFDerivAt ζ h1.hasFDerivAt).fderiv
  refine h2.trans ?_
  rw [Function.comp_apply, smul_smul, smul_smul, rad, phiK]
  congr 1; ring

/-- `|D^i Ψ̂(√(ε²+|ζ|²))| ≤ C (1 + r^{-1}) (1+r)^{-M}`, `r = √(ε²+|ζ|²)`, for `i ≤ d+1`, uniformly in `ε`. -/
theorem exists_me_bound (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ ζ : Space d, ∀ i ≤ d + 1,
    (1 + ne ε ζ) ^ M * ne ε ζ * ‖iteratedFDeriv ℝ i (me K ε) ζ‖ ≤ C * (1 + ne ε ζ) := by
  obtain ⟨C₀, hC₀, h0⟩ := residHat_decay K M
  obtain ⟨Φ, hΦ, h1⟩ := phiK_decay K (M + 2 * d) d
  choose C₁ hC₁ h2 using fun i => exists_ne_bound (E := Space d) 1 i
  choose C₂ hC₂ h3 using fun i => exists_ne_bound (E := Space d) (d - 1) i
  set D : ℝ := 1 + ∑ i ∈ Finset.range (d + 2), C₁ i with hD
  set B : ℝ := ∑ i ∈ Finset.range (d + 2), C₂ i with hB
  have hD1 : 1 ≤ D := by have : 0 ≤ ∑ i ∈ Finset.range (d + 2), C₁ i := Finset.sum_nonneg fun i _ => hC₁ i; linarith
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hC₂ i
  have hDi : ∀ i ≤ d + 1, C₁ i ≤ D := fun i hi => by
    have := Finset.single_le_sum (f := C₁) (fun i _ => hC₁ i) (Finset.mem_range.2 (by omega : i < d + 2)); linarith
  have hBi : ∀ i ≤ d + 1, C₂ i ≤ B := fun i hi => Finset.single_le_sum (f := C₂) (fun i _ => hC₂ i) (Finset.mem_range.2 (by omega : i < d + 2))
  have hk := kapK_pos K
  set X : ℝ := (kapK K)⁻¹ * (2 ^ d * ((d ! : ℝ) * Φ * D ^ d * (2 ^ d * (B * D)))) with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨C₀ + X, by positivity, fun ε hε ζ i hi => ?_⟩
  have hr := ne_pos hε ζ
  set r := ne ε ζ
  have hr1 : 1 ≤ 1 + r := by linarith
  have hD0 : 0 < D := by linarith
  have hne : ∀ i ≤ d + 1, r ^ i * ‖iteratedFDeriv ℝ i (ne ε) ζ‖ ≤ D * r := fun i hi => by
    have := h2 i ε hε ζ
    simp only [pow_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hDi i hi) hr.le)
  rcases i with - | j
  · rw [norm_iteratedFDeriv_zero, me, Real.norm_of_nonneg (residHat_nonneg K hr.le)]
    calc (1 + r) ^ M * r * residHat K r = r * ((1 + r) ^ M * residHat K r) := by ring
      _ ≤ (1 + r) * (C₀ + X) := mul_le_mul (by linarith) ((h0 r hr.le).trans (by linarith)) (mul_nonneg (by positivity) (residHat_nonneg K hr.le)) (by linarith)
      _ = _ := by ring
  have hj : j ≤ d := by omega
  have hA : ∀ a ≤ j, r ^ a * ‖iteratedFDeriv ℝ a (phiK K ∘ ne ε) ζ‖ ≤ (d ! : ℝ) * (Φ / (1 + r) ^ (M + 2 * d)) * D ^ d * (1 + r) ^ d := by
    intro a ha
    have h := norm_iteratedFDeriv_comp_le (contDiff_phiK K) (contDiff_ne hε) (n := a) (by exact_mod_cast le_top) ζ (C := Φ / (1 + r) ^ (M + 2 * d)) (D := D * (1 + r) / r)
      (fun c hc => by rw [le_div_iff₀ (by positivity), mul_comm]; exact h1 c (by omega) r hr.le)
      (fun c hc hca => by
        have h4 := hne c (by omega)
        rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
        refine h4.trans ?_
        have h5 : D * (1 + r) ≤ (D * (1 + r)) ^ c := le_self_pow₀ (by nlinarith) (by omega)
        nlinarith)
    calc r ^ a * ‖iteratedFDeriv ℝ a (phiK K ∘ ne ε) ζ‖ ≤ r ^ a * ((a ! : ℝ) * (Φ / (1 + r) ^ (M + 2 * d)) * (D * (1 + r) / r) ^ a) := by gcongr
      _ = (a ! : ℝ) * (Φ / (1 + r) ^ (M + 2 * d)) * D ^ a * (1 + r) ^ a := by rw [div_pow, mul_pow]; field_simp
      _ ≤ _ := by gcongr <;> first | exact hD1 | exact hr1 | omega
  have hBD : ∀ a ≤ j, r ^ a * ‖iteratedFDeriv ℝ a (fun ζ => ne ε ζ ^ (d - 1) • fderiv ℝ (ne ε) ζ) ζ‖ ≤ 2 ^ d * (B * r ^ (d - 1) * D) := by
    intro a ha
    refine (weighted_smul (A := B * r ^ (d - 1)) (B := D) ((contDiff_ne hε).pow _) ((contDiff_ne hε).fderiv_right (by simp)) hr.le (by positivity) (fun b hb => ?_) (fun b hb => ?_)).trans ?_
    · exact (h3 b ε hε ζ).trans (mul_le_mul_of_nonneg_right (hBi b (by omega)) (by positivity))
    · rw [norm_iteratedFDeriv_fderiv]
      have h4 := hne (b + 1) (by omega)
      rw [pow_succ, mul_right_comm] at h4
      exact le_of_mul_le_mul_right h4 hr
    · gcongr; · norm_num
      omega
  have hs1 : ContDiff ℝ ∞ (fun ζ => ne ε ζ ^ (d - 1) • fderiv ℝ (ne ε : Space d → ℝ) ζ) := ((contDiff_ne hε).pow _).smul ((contDiff_ne hε).fderiv_right (by simp))
  have hs2 : ContDiff ℝ ∞ (phiK K ∘ (ne ε : Space d → ℝ)) := (contDiff_phiK K).comp (contDiff_ne hε)
  have hs3 : ContDiff ℝ ∞ (fun y : Space d => (phiK K ∘ ne ε) y • (ne ε y ^ (d - 1) • fderiv ℝ (ne ε) y)) := hs2.smul hs1
  have h5 := weighted_smul hs2 hs1 hr.le (by positivity) hA hBD
  rw [← norm_iteratedFDeriv_fderiv, fderiv_me K hε, iteratedFDeriv_const_smul_apply' (hs3.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.2 hk.le)]
  set y := ‖iteratedFDeriv ℝ j (fun y => (phiK K ∘ ne ε) y • (ne ε y ^ (d - 1) • fderiv ℝ (ne ε) y)) ζ‖
  have hy : 0 ≤ y := norm_nonneg _
  have h6 : r ^ j * ((1 + r) ^ M * r * ((kapK K)⁻¹ * y)) ≤ r ^ j * X := by
    have h7 : r ^ (d - 1) * r = r ^ j * r ^ (d - j) := by
      rw [← pow_succ, ← pow_add]; congr 1; have := NeZero.one_le (n := d); omega
    have h8 : r ^ (d - j) ≤ (1 + r) ^ d := (pow_le_pow_left₀ hr.le (by linarith) _).trans (pow_le_pow_right₀ hr1 (Nat.sub_le _ _))
    calc r ^ j * ((1 + r) ^ M * r * ((kapK K)⁻¹ * y)) = (1 + r) ^ M * r * (kapK K)⁻¹ * (r ^ j * y) := by ring
      _ ≤ (1 + r) ^ M * r * (kapK K)⁻¹ * (2 ^ j * ((d ! : ℝ) * (Φ / (1 + r) ^ (M + 2 * d)) * D ^ d * (1 + r) ^ d * (2 ^ d * (B * r ^ (d - 1) * D)))) := by gcongr
      _ ≤ (1 + r) ^ M * r * (kapK K)⁻¹ * (2 ^ d * ((d ! : ℝ) * (Φ / (1 + r) ^ (M + 2 * d)) * D ^ d * (1 + r) ^ d * (2 ^ d * (B * r ^ (d - 1) * D)))) := by
          gcongr; norm_num
      _ = X * ((1 + r) ^ M * (1 + r) ^ d / (1 + r) ^ (M + 2 * d)) * (r ^ (d - 1) * r) := by rw [hX]; ring
      _ = X * ((1 + r) ^ M * (1 + r) ^ d / (1 + r) ^ (M + 2 * d)) * (r ^ j * r ^ (d - j)) := by rw [h7]
      _ ≤ X * ((1 + r) ^ M * (1 + r) ^ d / (1 + r) ^ (M + 2 * d)) * (r ^ j * (1 + r) ^ d) := by gcongr
      _ = r ^ j * X := by rw [pow_add, two_mul, pow_add]; field_simp
  exact (le_of_mul_le_mul_left h6 (by positivity)).trans (by nlinarith)

end NonposCharge.Proofs.S13Res
