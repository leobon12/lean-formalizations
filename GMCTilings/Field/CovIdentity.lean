import GMCTilings.Field.KernelODE
import GMCTilings.Field.SphereODE
import HigherDimLQGMetric.Sphere.Cont

/-!
# The covariance identity (I1), analytic form

`Φ(τ) = τ + 2 c_d - 2 ∫ F₁(e^{-τ} u) dσ(u)`, the variance of the sphere-average process at `τ`, equals `φ(τ)`, the variance of the
moving average, for every integer `d ≥ 3` (even and odd) and `τ ≥ 0`. This is the analytic content of [1, Thm A], [2, Thm A].

The proof: `Φ' = Ψ_F`, `φ' = Ψ`; both `Ψ`s solve `sinh t · y' = (d-2) (cosh t · y - sinh t)` on `t > 0` and are bounded for large `t`; the
homogeneous solution `sinh^{d-2}` is unbounded, so `Ψ_F = Ψ`; and `Φ(0) = φ(0) = 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `Φ(τ) = τ + 2 c_d - 2 ∫ F₁(e^{-τ} u) dσ(u)`. -/
noncomputable def PhiF (d : ℕ) (τ : ℝ) : ℝ :=
  τ + 2 * sphEnergy d - 2 * ∫ u, sphPot d (Real.exp (-τ) • u) ∂(unitSphereProb d)

lemma PhiF_eq (i : Fin d) (τ : ℝ) :
    PhiF d τ = τ + 2 * sphEnergy d + ∫ u : Rd d, Real.log (Dr (Real.exp (-τ)) (u i)) ∂(unitSphereProb d) := by
  have hd : 1 ≤ d := i.pos
  unfold PhiF
  rw [integral_sphPot_smul hd (Real.exp_pos _).le i, sphPot_smul_coord]
  ring

lemma PhiF_zero : PhiF d 0 = 0 := by
  simp [PhiF, sphEnergy]

lemma continuous_PhiF (hd : 2 ≤ d) : Continuous (PhiF d) := by
  have : Continuous fun τ : ℝ => ∫ u, sphPot d (Real.exp (-τ) • u) ∂(unitSphereProb d) :=
    continuous_integral_unitSphereProb (g := fun τ u => sphPot d (Real.exp (-τ) • u))
      ((continuous_sphPot hd).comp (by fun_prop))
  unfold PhiF
  fun_prop

/-- `Φ' = Ψ_F` on `τ > 0`. -/
lemma hasDerivAt_PhiF (i : Fin d) {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (PhiF d) (psiF d i τ) τ := by
  have hd : 1 ≤ d := i.pos
  have := isProbabilityMeasure_unitSphereProb hd
  have h1 := hasDerivAt_integral_log (d := d) i hτ
  have h2 : HasDerivAt (fun τ => τ + 2 * sphEnergy d +
      ∫ u : Rd d, Real.log (Dr (Real.exp (-τ)) (u i)) ∂(unitSphereProb d))
      (1 + ∫ u : Rd d, (-2 * Real.exp (-τ) ^ 2 + 2 * Real.exp (-τ) * u i) * (Dr (Real.exp (-τ)) (u i))⁻¹
        ∂(unitSphereProb d)) τ :=
    ((hasDerivAt_id τ).add_const _).add h1
  have h3 : HasDerivAt (PhiF d) _ τ :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun t => PhiF_eq i t)
  refine h3.congr_deriv ?_
  -- the pointwise identity under the integral
  unfold psiF
  set r := Real.exp (-τ)
  have hr := exp_neg_lt_one hτ
  have hr0 : 0 < r := Real.exp_pos _
  have hb : ∀ x ∈ Icc (-1 : ℝ) 1, |(Dr r x)⁻¹| ≤ ((1 - r) ^ 2)⁻¹ := fun x hx => by
    rw [abs_of_pos (inv_pos.2 (Dr_pos hr0.le hr hx))]; exact inv_Dr_le hr0.le hr hx
  have hb2 : ∀ x ∈ Icc (-1 : ℝ) 1,
      |(-2 * r ^ 2 + 2 * r * x) * (Dr r x)⁻¹| ≤ 4 * ((1 - r) ^ 2)⁻¹ := fun x hx => by
    rw [abs_mul]
    have hbd : |(-2 * r ^ 2 + 2 * r * x)| ≤ 4 := by
      have hx1 := hx.1
      have hx2 := hx.2
      rw [abs_le]; constructor <;> nlinarith
    exact mul_le_mul hbd (hb x hx) (abs_nonneg _) (by norm_num)
  have i2 := integrable_coord hd i
    (F := fun x => (-2 * r ^ 2 + 2 * r * x) * (Dr r x)⁻¹)
    ((by fun_prop : Measurable fun x : ℝ => -2 * r ^ 2 + 2 * r * x).mul (measurable_Dr r).inv) hb2
  have e : (1 + ∫ u : Rd d, (-2 * r ^ 2 + 2 * r * u i) * (Dr r (u i))⁻¹ ∂(unitSphereProb d)) =
      ∫ u : Rd d, (1 + (-2 * r ^ 2 + 2 * r * u i) * (Dr r (u i))⁻¹) ∂(unitSphereProb d) := by
    rw [integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul]
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [ae_coord_mem_Icc i] with u hu
  have hne := (Dr_pos hr0.le hr hu).ne'
  field_simp
  unfold Dr
  ring

/-! ### Uniqueness of bounded solutions of the ODE -/

/-- Two bounded solutions of `sinh t · y' = n (cosh t · y - sinh t)` on `(0, ∞)` agree (`n ≥ 1`). -/
lemma eq_of_ode_of_bdd {n : ℕ} (hn : 1 ≤ n) {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hg : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (ef : ∀ t, 0 < t → Real.sinh t * f' t = n * (Real.cosh t * f t - Real.sinh t))
    (eg : ∀ t, 0 < t → Real.sinh t * g' t = n * (Real.cosh t * g t - Real.sinh t))
    {C : ℝ} (bf : ∀ t, 1 < t → |f t| ≤ C) (bg : ∀ t, 1 < t → |g t| ≤ C) {t : ℝ} (ht : 0 < t) :
    f t = g t := by
  -- `W = (f - g) / sinh^n` is constant
  let W : ℝ → ℝ := fun t => (f t - g t) / Real.sinh t ^ n
  have hsh : ∀ t, 0 < t → 0 < Real.sinh t := fun t ht => Real.sinh_pos_iff.2 ht
  have hW : ∀ t, 0 < t → HasDerivAt W 0 t := fun t ht => by
    have h1 := (hf t ht).fun_sub (hg t ht)
    have h2 := (Real.hasDerivAt_sinh t).fun_pow n
    have h3 := h1.fun_div h2 (pow_pos (hsh t ht) n).ne'
    refine h3.congr_deriv ?_
    have hs := hsh t ht
    have e1 := ef t ht
    have e2 := eg t ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h4 : (f' t - g' t) * Real.sinh t ^ (m + 1) -
        (f t - g t) * (((m + 1 : ℕ) : ℝ) * Real.sinh t ^ (m + 1 - 1) * Real.cosh t) = 0 := by
      have : (f' t - g' t) * Real.sinh t =
          ((m + 1 : ℕ) : ℝ) * (Real.cosh t * (f t - g t)) := by
        linear_combination e1 - e2
      simp only [Nat.add_sub_cancel, pow_succ]
      linear_combination (Real.sinh t ^ m) * this
    rw [h4, zero_div]
  have hconst : ∀ s, 0 < s → W s = W 1 := fun s hs => by
    have hconv : Convex ℝ (Ioi (0 : ℝ)) := convex_Ioi 0
    have hdiff : DifferentiableOn ℝ W (Ioi 0) := fun x hx =>
      (hW x hx).differentiableAt.differentiableWithinAt
    have hder : ∀ x ∈ interior (Ioi (0 : ℝ)), ‖deriv W x‖ ≤ 0 := fun x hx => by
      rw [interior_Ioi] at hx
      rw [(hW x hx).deriv, norm_zero]
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := W) (C := 0)
      (fun x hx => (hW x hx).differentiableAt) (fun x hx => by
        rw [(hW x hx).deriv, norm_zero]) (Set.mem_Ioi.2 (one_pos : (0 : ℝ) < 1)) hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  -- `W 1 = 0`, as `sinh^n` is unbounded
  have hC : 0 ≤ C := (abs_nonneg _).trans (bf 2 (by norm_num))
  have hW1 : W 1 = 0 := by
    by_contra hne
    have hpos : 0 < |W 1| := abs_pos.2 hne
    -- choose `s > 1` with `sinh s ≥ max 1 ((2C + 1)/|W 1|)`
    obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 1 < s ∧ (2 * C + 1) / |W 1| + 1 ≤ Real.sinh s := by
      refine ⟨max 2 ((2 * C + 1) / |W 1| + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
      have h1 : (0 : ℝ) ≤ max 2 ((2 * C + 1) / |W 1| + 1) := le_trans (by norm_num) (le_max_left _ _)
      exact (le_max_right _ _).trans (Real.self_le_sinh_iff.2 h1)
    have hs0 : 0 < s := by linarith
    have hq : 0 < (2 * C + 1) / |W 1| := by positivity
    have hs3 : 1 ≤ Real.sinh s := by linarith
    have hs4 : Real.sinh s ≤ Real.sinh s ^ n := by
      calc Real.sinh s = Real.sinh s ^ 1 := (pow_one _).symm
        _ ≤ Real.sinh s ^ n := pow_le_pow_right₀ hs3 hn
    have e : f s - g s = W 1 * Real.sinh s ^ n := by
      rw [← hconst s hs0]
      show f s - g s = (f s - g s) / Real.sinh s ^ n * Real.sinh s ^ n
      field_simp [(pow_pos (hsh s hs0) n).ne']
    have h1 : |f s - g s| ≤ 2 * C := by
      have := abs_sub (f s) (g s)
      linarith [bf s hs1, bg s hs1]
    rw [e, abs_mul, abs_of_pos (pow_pos (hsh s hs0) n)] at h1
    have h2 : (2 * C + 1) / |W 1| < Real.sinh s ^ n := by linarith
    rw [div_lt_iff₀ hpos] at h2
    nlinarith
  have := hconst t ht
  rw [hW1] at this
  have hne := (pow_pos (hsh t ht) n).ne'
  have h5 : f t - g t = 0 := by
    have h6 : (f t - g t) / Real.sinh t ^ n = 0 := this
    rwa [div_eq_zero_iff, or_iff_left hne] at h6
  linarith

/-- `Ψ_F = Ψ` on `t > 0`. -/
lemma psiF_eq_maPsi (hd : 3 ≤ d) (i : Fin d) {t : ℝ} (ht : 0 < t) : psiF d i t = maPsi d t := by
  obtain ⟨n, hn, hnd⟩ : ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = (d : ℝ) - 2 :=
    ⟨d - 2, by omega, by rw [Nat.cast_sub (by omega)]; simp⟩
  refine eq_of_ode_of_bdd hn
    (f' := fun t => ((d : ℝ) - 2) * ((1 + Real.exp (-t) ^ 2) * sphP d i (Real.exp (-t)) - 1))
    (g' := fun t => 2 * maJ d t)
    (C := max ((1 - Real.exp (-1)) ^ 2)⁻¹ 1)
    (fun t ht => by
      have := hasDerivAt_psiF (d := d) i ht
      rwa [psiF_deriv_eq i ht] at this)
    (fun t ht => hasDerivAt_maPsi hd ht)
    (fun t ht => by rw [hnd]; exact psiF_ode i ht)
    (fun t ht => by rw [hnd]; exact maPsi_ode hd ht)
    (fun t ht => (abs_psiF_le i ht).trans (le_max_left _ _))
    (fun t ht => (abs_maPsi_le hd (by linarith)).trans (le_max_right _ _)) ht

/-- **(I1), analytic form**: `Φ = φ` on `[0, ∞)`, for every `d ≥ 3`. -/
theorem PhiF_eq_phiMA (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) : PhiF d τ = phiMA d τ := by
  let i : Fin d := ⟨0, by omega⟩
  have hder : ∀ t, 0 < t → HasDerivAt (fun t => PhiF d t - phiMA d t) 0 t := fun t ht => by
    have := (hasDerivAt_PhiF (d := d) i ht).sub (hasDerivAt_phiMA hd ht)
    rw [psiF_eq_maPsi hd i ht, sub_self] at this
    exact this
  have hcont : Continuous fun t => PhiF d t - phiMA d t :=
    (continuous_PhiF (by omega)).sub (continuous_phiMA hd)
  -- constant on `(0, ∞)`
  have hconst : ∀ t, 0 < t → PhiF d t - phiMA d t = PhiF d 1 - phiMA d 1 := fun t ht => by
    have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => PhiF d t - phiMA d t) (C := 0)
      (fun x hx => (hder x hx).differentiableAt) (fun x hx => by
        rw [(hder x hx).deriv, norm_zero]) (Set.mem_Ioi.2 (one_pos : (0 : ℝ) < 1)) ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  -- and the limit at `0` vanishes
  have hlim : PhiF d 1 - phiMA d 1 = 0 := by
    have h1 : Tendsto (fun t => PhiF d t - phiMA d t) (𝓝[>] 0) (𝓝 (PhiF d 0 - phiMA d 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => PhiF d t - phiMA d t) (𝓝[>] 0) (𝓝 (PhiF d 1 - phiMA d 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hconst t ht).symm
    have := tendsto_nhds_unique h2 h1
    rw [this, PhiF_zero, phiMA_zero, sub_zero]
  rcases hτ.eq_or_lt with rfl | hτ'
  · rw [PhiF_zero, phiMA_zero]
  · have := hconst τ hτ'
    rw [hlim] at this
    linarith

end GMCTilings
