import LFPPSmallDisorder.Defs.Action
import LFPPSmallDisorder.S1.Split
import LFPPSmallDisorder.Profile.PSD
import HigherDimLFPP.Var.PSD
import HigherDimLFPP.Var.EnergyBall
import HigherDimLFPP.Var.Ag
import HigherDimLFPP.Var.Subadditive
import LQGDimension.Gaussian.SudakovFernique
import LQGDimension.Gaussian.MaxInequality
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Data.EReal.Inv

/-!
# S1c — Route S1: Sudakov–Fernique from the rough field to the smooth action

Packet P-LS-S1c of `planning/PACKETS-LS.md`; nodes `L2:S1-SF`, `L2:S1-SF#rescale`
(LS-L2 §6 Steps 2, 5; blueprint `blueprint/LS-L2.md` §6).

Notation: `θ' = θ/√(2π)`, `c = 1 − θ'`, `λ = c^{-1/2}`, `a = c^{1/2} = λ⁻¹`, `T = R⁻¹`,
`X_f(t) = R⁻¹ f(R t)` (`S1c_rescale`), `C_ε = heatLineCov m ε`.

* Abstract Gaussian part (finite families, `LQGDimension.gaussianExpectedMax`):
  - `S1c_gEM_scale`: `E max (X + b) = s E max (X/s + b/s)` (`s > 0`).
  - `S1c_vecEM_add_le`: `E max (U + V) ≤ E max U + E max V` (pointwise; no independence needed).
  - `S1c_gEM_le_add_noise`: Sudakov–Fernique (`LQGDimension.sudakovFernique`) against `Y ⊕ σZ`
    with an independent i.i.d. block `σZ`, `2σ² = κ`, plus the Gaussian maximal inequality
    (`LQGDimension.GaussianMax.integral_iSup_inner_le_sqrt`): if
    `Var(X_i − X_j) ≤ Var(Y_i − Y_j) + κ` for `i ≠ j`, then `E max (X + b) ≤ E max (Y + b) + √(κ log |N|)`.
* Rescaling (`L2:S1-SF#rescale`): `S1c_rescale_mem` (`X_f ∈ DyPath m R⁻¹` for `f ∈ V_n`),
  `S1c_kinetic_rescale` (`kin_a(X_f) = a R⁻¹ E(f)`), `S1c_l1_rescale`
  (`∫₀^T |X_f − X_g| = R⁻² ∫₀¹ |f − g|`).
* `S1c_pair_le`: the increment comparison `c · R⁻² · 2π∫₀¹|f − g| ≤ Var(Y_f − Y_g) + 2√(2π) ε T`
  from S1a's absorption step (`S1a_absorb`, `S1a_D1_le`) integrated over `[0, T]`.
* `S1c_rough_le_action_real` (`L2:S1-SF`, real form with an explicit family `F ⊂ DyPath m T`) and the
  headline `P_S1c_rough_le_action` (EReal form, through `actionSup`).

The noise constant obtained is `λ √(2√(2π) ε R log|N|)`, which is at most the headline's
`λ √(4√(2π) ε R log|N|)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg energy gCov)
open LQGDimension (gaussianExpectedMax PSDOn vecExpectedMax)

/-! ## Abstract finite Gaussian families -/

/-- Positive homogeneity of the expected maximum. -/
theorem S1c_gEM_scale {ι : Type} (N : Finset ι) (C : ι → ι → ℝ) (hC : PSDOn N C) (b : ι → ℝ)
    {s : ℝ} (hs : 0 < s) :
    gaussianExpectedMax N C b =
      s * gaussianExpectedMax N (fun i j => C i j / s ^ 2) (fun i => b i / s) := by
  obtain ⟨v, hv⟩ := LQGDimension.exists_gram_of_psdOn N C hC
  have h1 : gaussianExpectedMax N C b = vecExpectedMax N v b := by
    rw [LQGDimension.gaussianExpectedMax_congr N b (fun i hi j hj => (hv i hi j hj).symm),
      LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
  have h2 : gaussianExpectedMax N (fun i j => C i j / s ^ 2) (fun i => b i / s) =
      vecExpectedMax N (fun i => s⁻¹ • v i) (fun i => b i / s) := by
    rw [LQGDimension.gaussianExpectedMax_congr N (C' := fun i j => ⟪s⁻¹ • v i, s⁻¹ • v j⟫) _
      (fun i hi j hj => by
        rw [real_inner_smul_left, real_inner_smul_right, hv i hi j hj]; field_simp),
      LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
  rw [h1, h2]
  unfold vecExpectedMax
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [Real.mul_iSup_of_nonneg hs.le]
  congr 1
  funext i
  rw [real_inner_smul_left]
  field_simp

/-- `E max (U + V) ≤ E max U + E max V` (pointwise `max (a + b) ≤ max a + max b`; no independence). -/
theorem S1c_vecEM_add_le {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (F : Finset ι) (u u' : ι → H)
    (b : ι → ℝ) :
    vecExpectedMax F (fun i => u i + u' i) b ≤ vecExpectedMax F u b + vecExpectedMax F u' 0 := by
  unfold vecExpectedMax
  rw [← integral_add (LQGDimension.integrable_iSup_inner_add F u b)
    (LQGDimension.integrable_iSup_inner_add F u' 0)]
  refine integral_mono (LQGDimension.integrable_iSup_inner_add F (fun i => u i + u' i) b)
    ((LQGDimension.integrable_iSup_inner_add F u b).add
      (LQGDimension.integrable_iSup_inner_add F u' 0)) fun x => ?_
  rcases isEmpty_or_nonempty F with hF | hF
  · simp
  · refine ciSup_le fun i => ?_
    have h1 := le_ciSup (Set.finite_range fun i : F => ⟪u i, x⟫ + b i).bddAbove i
    have h2 := le_ciSup (Set.finite_range fun i : F => ⟪u' i, x⟫ + (0 : ι → ℝ) i).bddAbove i
    simp only [Pi.zero_apply, add_zero] at h2 ⊢
    rw [inner_add_left]
    linarith

/-- **Sudakov–Fernique with an independent noise block.** If the increment variances of `C` are
dominated by those of `C'` up to an additive `κ > 0`, then
`E max (X + b) ≤ E max (Y + b) + √(κ log |N|)`. -/
theorem S1c_gEM_le_add_noise {ι : Type} (N : Finset ι) (C C' : ι → ι → ℝ) (hC : PSDOn N C)
    (hC' : PSDOn N C') (b : ι → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      C i i + C j j - 2 * C i j ≤ C' i i + C' j j - 2 * C' i j + κ) :
    gaussianExpectedMax N C b ≤ gaussianExpectedMax N C' b + √(κ * Real.log N.card) := by
  classical
  obtain ⟨v, hv⟩ := LQGDimension.exists_gram_of_psdOn N C hC
  obtain ⟨y, hy⟩ := LQGDimension.exists_gram_of_psdOn N C' hC'
  have h1 : gaussianExpectedMax N C b = vecExpectedMax N v b := by
    rw [LQGDimension.gaussianExpectedMax_congr N b (fun i hi j hj => (hv i hi j hj).symm),
      LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
  have h2 : gaussianExpectedMax N C' b = vecExpectedMax N y b := by
    rw [LQGDimension.gaussianExpectedMax_congr N b (fun i hi j hj => (hy i hi j hj).symm),
      LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
  rw [h1, h2]
  have hsq : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → E) (K : ι → ι → ℝ),
      (∀ i ∈ N, ∀ j ∈ N, ⟪w i, w j⟫ = K i j) →
      ∀ i ∈ N, ∀ j ∈ N, ‖w i - w j‖ ^ 2 = K i i + K j j - 2 * K i j := by
    intro E _ _ w K hw i hi j hj
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hw i hi i hi, hw j hj j hj, hw i hi j hj]
    ring
  by_cases hcard : N.card ≤ 1
  · have heq := Finset.card_le_one.1 hcard
    have hsf := LQGDimension.sudakovFernique ι _ _ N v y b (fun i hi j hj => by
      rw [heq i hi j hj]; simp)
    exact le_add_of_le_of_nonneg hsf (Real.sqrt_nonneg _)
  push Not at hcard
  set s : ℝ := √(κ / 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = κ / 2 := Real.sq_sqrt (by positivity)
  let e : ι → EuclideanSpace ℝ N := fun i => if hi : i ∈ N then EuclideanSpace.single ⟨i, hi⟩ 1 else 0
  have he_norm : ∀ i ∈ N, ‖e i‖ = 1 := by
    intro i hi
    simp [e, hi]
  have he_inner : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → ⟪e i, e j⟫ = 0 := by
    intro i hi j hj hij
    have : (⟨i, hi⟩ : N) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
    simp [e, hi, hj, EuclideanSpace.inner_single_left, this.symm]
  let u : ι → WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ N) := fun i => WithLp.toLp 2 (y i, 0)
  let u' : ι → WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ N) :=
    fun i => WithLp.toLp 2 (0, s • e i)
  have hz : ∀ i, u i + u' i = WithLp.toLp 2 (y i, s • e i) := by
    intro i
    simp only [u, u', ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  have hsf : vecExpectedMax N v b ≤ vecExpectedMax N (fun i => u i + u' i) b := by
    refine LQGDimension.sudakovFernique ι _ _ N v _ b fun i hi j hj => ?_
    have hsub : WithLp.toLp 2 (y i, s • e i) - WithLp.toLp 2 (y j, s • e j) =
        WithLp.toLp 2 (y i - y j, s • e i - s • e j) := by
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk]
    rw [hz, hz, hsub]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hsq v C hv i hi j hj, hsq y C' hy i hi j hj, ← smul_sub, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hs2]
    by_cases hij : i = j
    · subst hij; simp; linarith
    · have he2 : ‖e i - e j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, he_norm i hi, he_norm j hj, he_inner i hi j hj hij]; norm_num
      rw [he2]
      have := h i hi j hj hij
      linarith
  have hsplit := S1c_vecEM_add_le N u u' b
  have hu : vecExpectedMax N u b = vecExpectedMax N y b := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax N u b,
      ← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax N y b]
    congr 1
    funext i j
    simp [u, WithLp.prod_inner_apply]
  have hu' : vecExpectedMax N u' 0 ≤ s * √(2 * Real.log N.card) := by
    unfold vecExpectedMax
    simp only [Pi.zero_apply, add_zero]
    refine LQGDimension.GaussianMax.integral_iSup_inner_le_sqrt N hcard u' hs (fun i hi => ?_)
      (by simpa using LQGDimension.integrable_iSup_inner_add N u' 0)
    simp only [u', WithLp.norm_toLp_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      he_norm i hi, mul_one, le_refl]
  have hfin : s * √(2 * Real.log N.card) = √(κ * Real.log N.card) := by
    rw [hs_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  linarith


/-! ## Rescaled paths -/

/-- The rescaled path `X_f(t) = R⁻¹ f(R t)` (LS-L2 §6 Step 2). -/
def S1c_rescale (m : ℕ) (R : ℝ) (f : ℝ → Rd m) : ℝ → Rd m := fun t => R⁻¹ • f (R * t)

theorem S1c_rescale_mem {m n : ℕ} {R : ℝ} (hR : 0 < R) {f : ℝ → Rd m} (hf : f ∈ Vg (Rd m) n) :
    S1c_rescale m R f ∈ DyPath m R⁻¹ := by
  obtain ⟨h0, h1, hout, hpiece⟩ := hf
  refine ⟨by simp [S1c_rescale, h0], by simp [S1c_rescale, mul_inv_cancel₀ hR.ne', h1],
    fun t ht => ?_, ⟨n, fun k hk => ?_⟩⟩
  · have : R * t ∉ Icc (0 : ℝ) 1 := by
      intro h
      apply ht
      constructor
      · by_contra hneg
        push Not at hneg
        have : R * t < 0 := mul_neg_of_pos_of_neg hR hneg
        linarith [h.1]
      · by_contra hneg
        push Not at hneg
        have : 1 < R * t := by
          rw [inv_lt_iff_one_lt_mul₀ hR] at hneg
          linarith
        linarith [h.2]
    simp [S1c_rescale, hout _ this]
  · obtain ⟨α, β, h⟩ := hpiece k hk
    refine ⟨α, R⁻¹ • β, fun t ht => ?_⟩
    have hmem : R * t ∈ Icc ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n) := by
      have e1 : R * ((k : ℝ) * R⁻¹ / 2 ^ n) = (k : ℝ) / 2 ^ n := by field_simp
      have e2 : R * (((k : ℝ) + 1) * R⁻¹ / 2 ^ n) = ((k : ℝ) + 1) / 2 ^ n := by field_simp
      constructor
      · rw [← e1]; exact mul_le_mul_of_nonneg_left ht.1 hR.le
      · rw [← e2]; exact mul_le_mul_of_nonneg_left ht.2 hR.le
    simp only [S1c_rescale, h _ hmem, smul_add, smul_smul]
    congr 1
    rw [mul_comm R t, mul_comm, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

theorem S1c_rescale_continuous (m : ℕ) (R : ℝ) {f : ℝ → Rd m} (hf : Continuous f) :
    Continuous (S1c_rescale m R f) := by
  unfold S1c_rescale
  fun_prop

theorem S1c_deriv_rescale (m : ℕ) {R : ℝ} (hR : 0 < R) (f : ℝ → Rd m) (t : ℝ) :
    deriv (S1c_rescale m R f) t = deriv f (R * t) := by
  have : S1c_rescale m R f = R⁻¹ • (fun t => f (R * t)) := rfl
  rw [this, deriv_const_smul_field, deriv_comp_mul_left, smul_smul, inv_mul_cancel₀ hR.ne',
    one_smul]

/-- Kinetic scaling: `kin_a(X_f) = a R⁻¹ E(f)` on `[0, R⁻¹]`. -/
theorem S1c_kinetic_rescale (m : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ) (f : ℝ → Rd m) :
    kinetic m a R⁻¹ (S1c_rescale m R f) = a * R⁻¹ * energy f := by
  unfold kinetic energy
  simp_rw [S1c_deriv_rescale m hR f]
  rw [intervalIntegral.integral_comp_mul_left (fun s => ‖deriv f s‖ ^ 2) hR.ne', mul_zero,
    mul_inv_cancel₀ hR.ne', smul_eq_mul]
  ring

/-- `∫₀^{R⁻¹} |X_f − X_g| = R⁻² ∫₀¹ |f − g|`. -/
theorem S1c_l1_rescale (m : ℕ) {R : ℝ} (hR : 0 < R) (f g : ℝ → Rd m) :
    ∫ t in (0 : ℝ)..R⁻¹, ‖S1c_rescale m R f t - S1c_rescale m R g t‖ =
      R⁻¹ * R⁻¹ * ∫ x in (0 : ℝ)..1, ‖f x - g x‖ := by
  have : ∀ t, ‖S1c_rescale m R f t - S1c_rescale m R g t‖ = R⁻¹ * ‖f (R * t) - g (R * t)‖ := by
    intro t
    rw [S1c_rescale, S1c_rescale, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hR)]
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun s => ‖f s - g s‖) hR.ne', mul_zero,
    mul_inv_cancel₀ hR.ne', smul_eq_mul]
  ring

theorem S1c_pathCov_self (m : ℕ) (C : Rd m → ℝ) (T : ℝ) (f : ℝ → Rd m) :
    pathCov m C T f f = T * C 0 := by
  simp [pathCov]

/-- **Pairwise comparison** (LS-L2 §6 Steps 1, 5): if `|X_f − X_g| ≤ θ` on `[0, R⁻¹]`, then
`(1 − θ/√(2π)) R⁻² 2π∫₀¹|f − g| ≤ Var(Y_f − Y_g) + 2√(2π) ε R⁻¹`, where `Y` is the path field of
`C_ε` on `[0, R⁻¹]`. -/
theorem S1c_pair_le (m : ℕ) {ε θ R : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) {f g : ℝ → Rd m}
    (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ t ∈ Icc (0 : ℝ) R⁻¹, ‖S1c_rescale m R f t - S1c_rescale m R g t‖ ≤ θ) :
    (1 - θ / Real.sqrt (2 * Real.pi)) *
        (R⁻¹ * R⁻¹ * (2 * Real.pi * ∫ x in (0 : ℝ)..1, ‖f x - g x‖)) ≤
      pathCov m (heatLineCov m ε) R⁻¹ (S1c_rescale m R f) (S1c_rescale m R f)
        + pathCov m (heatLineCov m ε) R⁻¹ (S1c_rescale m R g) (S1c_rescale m R g)
        - 2 * pathCov m (heatLineCov m ε) R⁻¹ (S1c_rescale m R f) (S1c_rescale m R g)
        + 2 * Real.sqrt (2 * Real.pi) * ε * R⁻¹ := by
  have hT : (0 : ℝ) ≤ R⁻¹ := inv_nonneg.2 hR.le
  set z : ℝ → Rd m := fun t => S1c_rescale m R f t - S1c_rescale m R g t with hz_def
  have hzc : Continuous z :=
    (S1c_rescale_continuous m R hf).sub (S1c_rescale_continuous m R hg)
  have hBc : Continuous (Beps ε) := (P_U2_Beps_mixture hε).1.continuous
  have hCc : Continuous fun t => heatLineCov m ε (z t) := by
    unfold heatLineCov
    exact hBc.comp ((hzc.norm).pow 2)
  set c0 := heatLineCov m ε 0 with hc0
  have hrhs : pathCov m (heatLineCov m ε) R⁻¹ (S1c_rescale m R f) (S1c_rescale m R f)
        + pathCov m (heatLineCov m ε) R⁻¹ (S1c_rescale m R g) (S1c_rescale m R g)
        - 2 * pathCov m (heatLineCov m ε) R⁻¹ (S1c_rescale m R f) (S1c_rescale m R g)
        + 2 * Real.sqrt (2 * Real.pi) * ε * R⁻¹ =
      ∫ t in (0 : ℝ)..R⁻¹, (2 * (c0 - heatLineCov m ε (z t)) + 2 * Real.sqrt (2 * Real.pi) * ε) := by
    have hI1 : IntervalIntegrable (fun t => 2 * (c0 - heatLineCov m ε (z t))) volume 0 R⁻¹ :=
      (continuous_const.mul (continuous_const.sub hCc)).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t => heatLineCov m ε (z t)) volume 0 R⁻¹ :=
      hCc.intervalIntegrable _ _
    rw [S1c_pathCov_self, S1c_pathCov_self, intervalIntegral.integral_add hI1
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const hI2, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp only [pathCov, smul_eq_mul, sub_zero]
    ring
  have hlhs : (1 - θ / Real.sqrt (2 * Real.pi)) *
        (R⁻¹ * R⁻¹ * (2 * Real.pi * ∫ x in (0 : ℝ)..1, ‖f x - g x‖)) =
      ∫ t in (0 : ℝ)..R⁻¹, (1 - θ / Real.sqrt (2 * Real.pi)) * (2 * Real.pi * ‖z t‖) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hz_def,
      S1c_l1_rescale m hR f g]
    ring
  rw [hrhs, hlhs]
  refine intervalIntegral.integral_mono_on hT
    ((continuous_const.mul (continuous_const.mul hzc.norm)).intervalIntegrable _ _)
    (((continuous_const.mul (continuous_const.sub hCc)).add continuous_const).intervalIntegrable _ _)
    fun t ht => ?_
  obtain ⟨-, h2⟩ := S1a_absorb m hε.1 hε.2.le (z t) (hz t ht)
  have h3 := S1a_D1_le ‖z t‖ hε.1.le
  linarith


/-! ## The comparison -/

theorem S1c_psdOn_div {ι : Type} (N : Finset ι) (C : ι → ι → ℝ) (hC : PSDOn N C) (s : ℝ) :
    PSDOn N (fun i j => C i j / s ^ 2) := by
  unfold PSDOn at hC ⊢
  have : (Matrix.of fun i j : N => C i j / s ^ 2) = (s ^ 2)⁻¹ • Matrix.of fun i j : N => C i j := by
    ext i j
    simp [div_eq_inv_mul]
  rw [this]
  exact hC.smul (inv_nonneg.2 (sq_nonneg s))

/-- On the energy ball `E ≤ B n`, `|X_f − X_g| ≤ 2√(2Bn)/R ≤ θ` (LS-L2 §6 Step 3, last line). -/
theorem S1c_norm_rescale_sub_le {m n : ℕ} {B θ R : ℝ} (hθ : 0 < θ) (hR0 : 0 < R)
    (hR : 2 * Real.sqrt (2 * B * n) / θ ≤ R) {f g : ℝ → Rd m} (hf : f ∈ Vg (Rd m) n)
    (hg : g ∈ Vg (Rd m) n) (hfB : energy f ≤ B * n) (hgB : energy g ≤ B * n) (t : ℝ) :
    ‖S1c_rescale m R f t - S1c_rescale m R g t‖ ≤ θ := by
  have hBn : 0 ≤ B * n := (HigherDimLFPP.Var.energy_nonneg f).trans hfB
  have hb : ∀ {h : ℝ → Rd m}, h ∈ Vg (Rd m) n → energy h ≤ B * n →
      ∀ x, ‖h x‖ ≤ Real.sqrt (2 * B * n) := fun hh hhB x =>
    (HigherDimLFPP.Var.norm_le_sqrt_energy hh x).trans (Real.sqrt_le_sqrt (by linarith))
  have h2 : 2 * Real.sqrt (2 * B * n) ≤ θ * R := by
    rw [div_le_iff₀ hθ] at hR
    linarith
  rw [S1c_rescale, S1c_rescale, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hR0)]
  calc R⁻¹ * ‖f (R * t) - g (R * t)‖ ≤ R⁻¹ * (θ * R) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
        calc ‖f (R * t) - g (R * t)‖ ≤ ‖f (R * t)‖ + ‖g (R * t)‖ := norm_sub_le _ _
          _ ≤ Real.sqrt (2 * B * n) + Real.sqrt (2 * B * n) :=
            add_le_add (hb hf hfB _) (hb hg hgB _)
          _ ≤ θ * R := by linarith
    _ = θ := by field_simp

/-- **`L2:S1-SF`, real form.** There is a finite family `F` of pinned dyadic paths on `[0, R⁻¹]`
(the rescaled net) with
`E max_N (G − E) ≤ λ R · E max_F (Y^{C_ε} − kin_{λ⁻¹}) + λ √(4√(2π) ε R log |N|)`. -/
theorem S1c_rough_le_action_real (m n : ℕ) (N : Finset (Vg (Rd m) n)) {B θ R ε : ℝ}
    (hN : ∀ f ∈ N, energy (f : ℝ → Rd m) ≤ B * n) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hR : 2 * Real.sqrt (2 * B * n) / θ ≤ R) (hR0 : 0 < R) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ F : Finset (DyPath m R⁻¹),
      gaussianExpectedMax N (fun f g => gCov (f : ℝ → Rd m) g) (fun f => -energy (f : ℝ → Rd m))
        ≤ (1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * R *
            gaussianExpectedMax F (fun f g => pathCov m (heatLineCov m ε) R⁻¹ (f : ℝ → Rd m) g)
              (fun f => -kinetic m ((1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 2 : ℝ)) R⁻¹
                (f : ℝ → Rd m))
          + (1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ))
            * Real.sqrt (4 * Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) := by
  classical
  have hsq1 : 1 < Real.sqrt (2 * Real.pi) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  have hsq0 : 0 < Real.sqrt (2 * Real.pi) := by linarith
  set c : ℝ := 1 - θ / Real.sqrt (2 * Real.pi) with hc_def
  have hc : 0 < c := by
    rw [hc_def, sub_pos, div_lt_one hsq0]
    linarith [hθ.2]
  set lam : ℝ := c ^ (-(1 / 2 : ℝ)) with hlam_def
  set a : ℝ := c ^ (1 / 2 : ℝ) with ha_def
  have hlam : 0 < lam := Real.rpow_pos_of_pos hc _
  have ha : a = lam⁻¹ := by rw [ha_def, hlam_def, Real.rpow_neg hc.le, inv_inv]
  have hlam2 : lam ^ 2 = c⁻¹ := by
    rw [hlam_def, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
    exact Real.rpow_neg_one c
  set s : ℝ := lam * R with hs_def
  have hs : 0 < s := mul_pos hlam hR0
  have hT : (0 : ℝ) ≤ R⁻¹ := inv_nonneg.2 hR0.le
  let X' : Vg (Rd m) n → DyPath m R⁻¹ := fun f => ⟨S1c_rescale m R f, S1c_rescale_mem hR0 f.2⟩
  refine ⟨N.image X', ?_⟩
  have hG : PSDOn N (fun f g => gCov (f : ℝ → Rd m) g) := HigherDimLFPP.Var.gCov_psdOn_Vg n N
  have hBmix := (P_U2_Beps_mixture hε).1
  have hcontX : ∀ f : Vg (Rd m) n, Continuous (S1c_rescale m R f) := fun f =>
    S1c_rescale_continuous m R (HigherDimLFPP.Var.Vg_continuous f.2)
  have hP : PSDOn N (fun f g => pathCov m (heatLineCov m ε) R⁻¹ ((X' f : DyPath m R⁻¹) : ℝ → Rd m)
      ((X' g : DyPath m R⁻¹) : ℝ → Rd m)) :=
    pathCov_psdOn_of_continuousOn m hBmix hT N (fun f => S1c_rescale m R f)
      (fun f _ => (hcontX f).continuousOn)
  have hPimg : PSDOn (N.image X')
      (fun p q => pathCov m (heatLineCov m ε) R⁻¹ (p : ℝ → Rd m) (q : ℝ → Rd m)) :=
    pathCov_psdOn_of_continuousOn m hBmix hT (N.image X') (fun p => (p : ℝ → Rd m))
      (fun p hp => by
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
        exact (hcontX f).continuousOn)
  rw [S1c_gEM_scale N _ hG _ hs, HigherDimLFPP.Var.gEM_image N X' _ _ hPimg]
  have hkin : (fun f : Vg (Rd m) n => -kinetic m a R⁻¹ ((X' f : DyPath m R⁻¹) : ℝ → Rd m)) =
      fun f : Vg (Rd m) n => -energy (f : ℝ → Rd m) / s := by
    funext f
    change -kinetic m a R⁻¹ (S1c_rescale m R f) = _
    rw [S1c_kinetic_rescale m hR0, ha, hs_def]
    field_simp
  rw [hkin]
  set κ : ℝ := 2 * Real.sqrt (2 * Real.pi) * ε * R⁻¹ with hκ_def
  have hκ : 0 < κ := by
    have := hε.1
    positivity
  have hnoise := S1c_gEM_le_add_noise N (fun f g : Vg (Rd m) n => gCov (f : ℝ → Rd m) g / s ^ 2)
    (fun f g : Vg (Rd m) n => pathCov m (heatLineCov m ε) R⁻¹ ((X' f : DyPath m R⁻¹) : ℝ → Rd m)
      ((X' g : DyPath m R⁻¹) : ℝ → Rd m))
    (S1c_psdOn_div N _ hG s) hP (fun f : Vg (Rd m) n => -energy (f : ℝ → Rd m) / s) hκ
    (fun f hf g hg _ => by
      have hpair := S1c_pair_le m hε hR0 (HigherDimLFPP.Var.Vg_continuous f.2)
        (HigherDimLFPP.Var.Vg_continuous g.2) (fun t _ =>
          S1c_norm_rescale_sub_le hθ.1 hR0 hR f.2 g.2 (hN f hf) (hN g hg) t)
      have hdist := HigherDimLFPP.Var.gCov_dist_formula (HigherDimLFPP.Var.Vg_continuous f.2)
        (HigherDimLFPP.Var.Vg_continuous g.2)
      have hs2 : (s ^ 2)⁻¹ = c * (R⁻¹ * R⁻¹) := by
        rw [hs_def, mul_pow, hlam2]
        field_simp
      have : gCov (f : ℝ → Rd m) f / s ^ 2 + gCov (g : ℝ → Rd m) g / s ^ 2
          - 2 * (gCov (f : ℝ → Rd m) g / s ^ 2) =
          c * (R⁻¹ * R⁻¹ * (2 * Real.pi * ∫ x in (0 : ℝ)..1, ‖(f : ℝ → Rd m) x - (g : ℝ → Rd m) x‖)) := by
        rw [← hdist, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hs2]
        ring
      rw [this]
      exact hpair)
  have hL : 0 ≤ Real.log N.card := Real.log_natCast_nonneg _
  have hfin : s * Real.sqrt (κ * Real.log N.card) ≤
      lam * Real.sqrt (4 * Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) := by
    rw [hs_def, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    rw [← Real.sqrt_sq hR0.le, ← Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0.le]
    refine Real.sqrt_le_sqrt ?_
    have e : R ^ 2 * (κ * Real.log N.card) =
        2 * (Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) := by
      rw [hκ_def]
      field_simp
    rw [e]
    have : 0 ≤ Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card := by
      have := hε.1
      positivity
    linarith
  calc s * gaussianExpectedMax N (fun f g : Vg (Rd m) n => gCov (f : ℝ → Rd m) g / s ^ 2)
        (fun f : Vg (Rd m) n => -energy (f : ℝ → Rd m) / s)
      ≤ s * (gaussianExpectedMax N
          (fun f g : Vg (Rd m) n => pathCov m (heatLineCov m ε) R⁻¹ ((X' f : DyPath m R⁻¹) : ℝ → Rd m)
            ((X' g : DyPath m R⁻¹) : ℝ → Rd m)) (fun f : Vg (Rd m) n => -energy (f : ℝ → Rd m) / s)
          + Real.sqrt (κ * Real.log N.card)) := mul_le_mul_of_nonneg_left hnoise hs.le
    _ ≤ _ := by
      rw [mul_add]
      linarith [hfin]

/-- **S1c headline** (`L2:S1-SF`; probe `P_S1c_rough_le_action`, verbatim). -/
theorem P_S1c_rough_le_action (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (N : Finset (Vg (Rd (d - 1)) n)) {B θ R ε : ℝ}
    (hN : ∀ f ∈ N, energy (f : ℝ → Rd (d - 1)) ≤ B * n) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hR : 2 * Real.sqrt (2 * B * n) / θ ≤ R) (hR1 : 1 ≤ R) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ((gaussianExpectedMax N (fun f g => gCov (f : ℝ → Rd (d - 1)) g)
        (fun f => -energy (f : ℝ → Rd (d - 1))) : ℝ) : EReal)
      ≤ (((1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * R : ℝ) : EReal)
          * actionSup (d - 1) (heatLineCov (d - 1) ε) ((1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 2 : ℝ)) R⁻¹
        + (((1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ))
            * Real.sqrt (4 * Real.sqrt (2 * Real.pi) * ε * R * Real.log N.card) : ℝ) : EReal) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨F, hF⟩ := S1c_rough_le_action_real (d - 1) n N hN hθ hR hR0 hε
  have hle : ((gaussianExpectedMax F
      (fun f g => pathCov (d - 1) (heatLineCov (d - 1) ε) R⁻¹ (f : ℝ → Rd (d - 1)) g)
      (fun f => -kinetic (d - 1) ((1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 2 : ℝ)) R⁻¹
        (f : ℝ → Rd (d - 1))) : ℝ) : EReal) ≤
      actionSup (d - 1) (heatLineCov (d - 1) ε) ((1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 2 : ℝ))
        R⁻¹ :=
    le_iSup (fun F : Finset (DyPath (d - 1) R⁻¹) =>
      ((gaussianExpectedMax F
        (fun f g => pathCov (d - 1) (heatLineCov (d - 1) ε) R⁻¹ (f : ℝ → Rd (d - 1)) g)
        (fun f => -kinetic (d - 1) ((1 - θ / Real.sqrt (2 * Real.pi)) ^ (1 / 2 : ℝ)) R⁻¹
          (f : ℝ → Rd (d - 1))) : ℝ) : EReal)) F
  have hpos : (0 : EReal) ≤ (((1 - θ / Real.sqrt (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * R : ℝ) : EReal) := by
    have : 0 < 1 - θ / Real.sqrt (2 * Real.pi) := by
      have hsq1 : 1 < Real.sqrt (2 * Real.pi) := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
      rw [sub_pos, div_lt_one (by linarith)]
      linarith [hθ.2]
    exact EReal.coe_nonneg.2 (mul_nonneg (Real.rpow_nonneg this.le _) hR0.le)
  refine (EReal.coe_le_coe_iff.2 hF).trans ?_
  rw [EReal.coe_add, EReal.coe_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hle hpos) _

end LFPPSmallDisorder
