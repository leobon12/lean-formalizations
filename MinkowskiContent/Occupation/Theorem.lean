import MinkowskiContent.Occupation.Centering

/-!
# Theorem 11.2, subcritical form (blueprint C.11.2 (B), (C), (D); scale-dependent weights)

Source: [MC] §11, Theorem 11.2 and the remark after its proof; blueprint `blueprint/C.md` **C.11.2**, S7.

* **(B)** `theorem11_2_B`: for `T ≥ 0`,
  `E|J_T − c_φ H^a_∞(w)|^p ≤ C_B [A₁^p e^{−c₀pT} + A_p (1 + T)^p e^{−(p−1)γT}]`, with explicit `C_B = thmConstB …` and
  `c₀ = c0Rate γ δ ℓ η > 0` depending only on `d, γ, δ, a, t₀, ℓ, η, p, R` and the norms `‖w‖₁, ‖w‖_p^p, C_w` — **not** on the
  marks, their law, the characteristic or `A₁, A_p` (the form consumed by Theorem 12.1, packet MC-6);
* `ae_tendsto_zero_of_tsum_lintegral_ne_top` — Markov + Borel–Cantelli in summed form;
* **(C)** `theorem11_2_C`: for every real `b`, a.s. `J_{√j + b} → c_φ H^a_∞(w)` (`j → ∞`, `j ∈ ℕ`);
* `tendsto_of_monotone_of_tendsto_sqrt` — the deterministic monotone interpolation; **(D)** `theorem11_2_D`: a.s., if
  `T ↦ e^{γT} J_T` is nonnegative and nondecreasing, `J_T → c_φ H^a_∞(w)` through all real `T → ∞`;
* scale-dependent weights `w_n → w` uniformly (common compact support): `theorem11_2_weights` and its monotone form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (harmonicH)
open MinkowskiContent.Filtration
open MinkowskiContent.Chaos (IsParam harmLim)

namespace MinkowskiContent.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵]

/-! ## (B) -/

/-- The constant of (B): `2^{p−1}(C_cent + martConst^{p/2})`. -/
def thmConstB (d : ℕ) (γ δ a t₀ ℓ η p R Cw wL1 wp : ℝ) : ℝ :=
  2 ^ (p - 1) * (centConst d γ δ a ℓ η p R wp + martConst d γ δ a t₀ ℓ η Cw wL1 ^ (p / 2))

theorem measurable_occJbar (Q a : ℝ) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (γ T : ℝ) {m : ℝ → ℝ}
    (hm : Measurable m) {w : Rd d → ℝ} (hwm : Measurable w) : Measurable (occJbar P W γ Q a t₀ ℓ T m w) :=
  Measurable.tsum fun n => measurable_occ Q a (by positivity) (measurable_qFun γ T hm) hwm

theorem martConst_nonneg {d : ℕ} {γ δ a t₀ ℓ η Cw wL1 : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hCw : 0 ≤ Cw) (hwL1 : 0 ≤ wL1) : 0 ≤ martConst d γ δ a t₀ ℓ η Cw wL1 := by
  have := greenConst_nonneg hδ hℓ
  have := c6Const_nonneg (δ := δ) (ℓ := ℓ) (η := η) hγ
  have : 0 ≤ volume.real (Metric.ball (0 : Rd d) 1) := measureReal_nonneg
  unfold martConst; positivity

theorem centConst_nonneg {d : ℕ} {γ δ a ℓ η p R wp : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) (hp : 0 < p)
    (hwp : 0 ≤ wp) : 0 ≤ centConst d γ δ a ℓ η p R wp := by
  have := sumConst_nonneg hδ hℓ hη hp
  have : 0 ≤ spatialConst d p R := by unfold spatialConst vbeConst; positivity
  unfold centConst; positivity

/-- **Theorem 11.2 (B)** (blueprint C.11.2 (B); [MC] (11.3) with `1 < p ≤ 2` and `(1+T)^p`): for `T ≥ 0`,
`E|J_T − c_φ H^a_∞(w)|^p ≤ C_B [A₁^p e^{−c₀pT} + A_p (1 + T)^p e^{−(p−1)γT}]`. -/
theorem theorem11_2_B (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ ω, ‖occJ P W γ Q a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (thmConstB d γ δ a t₀ ℓ η p R Cw (∫ x, |w x|) (∫ x, |w x| ^ p) *
        (A₁ ^ p * Real.exp (-(c0Rate γ δ ℓ η * p * T)) + Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)))) := by
  have := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hν : IsProbabilityMeasure ν := (hZ.law 0 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (measurable_of_wnsSigma (hZ.loc 0 0)).aemeasurable).2 inferInstance
  have hmm := measurable_meanChar ν hφ.meas
  have hmA := abs_meanChar_le hA₁ hφ
  have hwi := integrable_of_compact hwm hwc hCw
  set m := meanChar ν φ with hmdef
  set J := occJ P W γ Q a t₀ ℓ T φ Z w with hJ
  set Jb := occJbar P W γ Q a t₀ ℓ T m w with hJb
  set H := harmLim P W γ δ Q a w with hH
  set c := charConst γ ℓ ν φ with hc
  have hJm : Measurable J := measurable_occJW Q a ht₀ hℓ γ T hφ.meas hZ.meas fun _ => hwm
  have hJbm : Measurable Jb := measurable_occJbar Q a ht₀ hℓ γ T hmm hwm
  have hHm : Measurable H := MinkowskiContent.Chaos.measurable_harmLim γ δ Q a hwm
  -- the two pieces
  set x := ENNReal.ofReal (centConst d γ δ a ℓ η p R (∫ x, |w x| ^ p) * Ap * (1 + T) ^ p *
    Real.exp (-((p - 1) * γ * T))) with hx
  set y := ENNReal.ofReal (martConst d γ δ a t₀ ℓ η Cw (∫ x, |w x|) * A₁ ^ 2 *
    Real.exp (-(2 * c0Rate γ δ ℓ η * T))) with hy
  have h1 : eLpNorm (fun ω => J ω - Jb ω) (ENNReal.ofReal p) P ≤ x ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (lintegral_enorm_occJ_sub_rpow_le hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc
      hCw hT) (by positivity)
  have h2 : eLpNorm (fun ω => Jb ω - c * H ω) (ENNReal.ofReal p) P ≤ y ^ (1 / (2 : ℝ)) := by
    have hle : ENNReal.ofReal p ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2
    refine (eLpNorm_le_eLpNorm_of_exponent_le hle
      (hJbm.sub (measurable_const.mul hHm)).aestronglyMeasurable).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow (le_of_eq_of_le (lintegral_congr fun ω => ?_)
      (lintegral_sq_occJbar_sub_le hW hp ha hℓ hη hmm hmA ht₀ hT hwm hwi hCw)) (by norm_num)
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs, charConst_eq_mConst]
  have h3 : eLpNorm (fun ω => J ω - c * H ω) (ENNReal.ofReal p) P ≤ x ^ (1 / p) + y ^ (1 / (2 : ℝ)) := by
    have e : (fun ω => J ω - c * H ω) = (fun ω => J ω - Jb ω) + fun ω => Jb ω - c * H ω := by
      funext ω; simp only [Pi.add_apply]; ring
    rw [e]
    exact (eLpNorm_add_le (hJm.sub hJbm).aestronglyMeasurable (hJbm.sub (measurable_const.mul hHm)).aestronglyMeasurable
      (by simpa using hp1.le)).trans (add_le_add h1 h2)
  have hEq : ∫⁻ ω, ‖J ω - c * H ω‖ₑ ^ p ∂P = eLpNorm (fun ω => J ω - c * H ω) (ENNReal.ofReal p) P ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hCc := centConst_nonneg (d := d) (γ := γ) (a := a) (R := R) (wp := ∫ x, |w x| ^ p) hp.δ_pos hℓ hη hp0
    (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (w x)) p)
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hMc := martConst_nonneg (d := d) (a := a) (t₀ := t₀) (η := η) (wL1 := ∫ x, |w x|) hp.γ_pos hp.δ_pos hℓ hCw0
    (integral_nonneg fun x => abs_nonneg (w x))
  set Cc := centConst d γ δ a ℓ η p R (∫ x, |w x| ^ p) with hCcdef
  set Mc := martConst d γ δ a t₀ ℓ η Cw (∫ x, |w x|) with hMcdef
  set c₀ := c0Rate γ δ ℓ η with hc₀
  rw [hEq]
  calc eLpNorm (fun ω => J ω - c * H ω) (ENNReal.ofReal p) P ^ p
      ≤ (x ^ (1 / p) + y ^ (1 / (2 : ℝ))) ^ p := ENNReal.rpow_le_rpow h3 hp0.le
    _ ≤ 2 ^ (p - 1) * ((x ^ (1 / p)) ^ p + (y ^ (1 / (2 : ℝ))) ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1.le
    _ = 2 ^ (p - 1) * (x + y ^ (p / 2)) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
        congr 3; ring
    _ = ENNReal.ofReal (2 ^ (p - 1) * (Cc * Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)) +
          Mc ^ (p / 2) * A₁ ^ p * Real.exp (-(c₀ * p * T)))) := by
        rw [hx, hy, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
          ENNReal.ofReal_rpow_of_nonneg zero_le_two (by linarith), ← ENNReal.ofReal_mul (by positivity)]
        congr 3
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hMc (sq_nonneg _),
          ← Real.rpow_natCast, ← Real.rpow_mul hA₁, ← Real.exp_mul]
        rw [show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, show -(2 * c₀ * T) * (p / 2) = -(c₀ * p * T) by ring]
    _ ≤ ENNReal.ofReal (thmConstB d γ δ a t₀ ℓ η p R Cw (∫ x, |w x|) (∫ x, |w x| ^ p) *
          (A₁ ^ p * Real.exp (-(c₀ * p * T)) + Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [thmConstB, ← hCcdef, ← hMcdef]
        have h2 : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
        have hX1 : 0 ≤ A₁ ^ p * Real.exp (-(c₀ * p * T)) := by positivity
        have hX2 : 0 ≤ Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)) := by positivity
        have hM : 0 ≤ Mc ^ (p / 2) := by positivity
        calc 2 ^ (p - 1) * (Cc * Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)) +
              Mc ^ (p / 2) * A₁ ^ p * Real.exp (-(c₀ * p * T)))
            = 2 ^ (p - 1) * (Cc * (Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T))) +
              Mc ^ (p / 2) * (A₁ ^ p * Real.exp (-(c₀ * p * T)))) := by ring
          _ ≤ 2 ^ (p - 1) * ((Cc + Mc ^ (p / 2)) * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
              Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)))) := by
              gcongr
              nlinarith [mul_nonneg hCc hX1, mul_nonneg hM hX2]
          _ = _ := by ring

/-! ## Borel–Cantelli and summability along `T_j = √j + b` -/

/-- **Markov + Borel–Cantelli** (summed form): if `Σ_j E|X_j|^p < ∞` (`p > 0`), then `X_j → 0` a.s. -/
theorem ae_tendsto_zero_of_tsum_lintegral_ne_top {X : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hXm : ∀ j, AEMeasurable (X j) P) (h : ∑' j, ∫⁻ ω, ‖X j ω‖ₑ ^ p ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun j => X j ω) atTop (𝓝 0) := by
  have hm : ∀ j, AEMeasurable (fun ω => ‖X j ω‖ₑ ^ p) P := fun j => (hXm j).enorm.pow_const p
  have hint : ∫⁻ ω, ∑' j, ‖X j ω‖ₑ ^ p ∂P ≠ ∞ := by rwa [lintegral_tsum hm]
  have hae := ae_lt_top' (AEMeasurable.tsum hm) hint
  filter_upwards [hae] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun j => ‖X j ω‖ₑ) atTop (𝓝 0) := by
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp h1
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
    refine h3.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  have h4 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2)
  simp only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] at h4
  exact tendsto_zero_iff_norm_tendsto_zero.2 h4

/-- `Σ_{j ≥ 0} e^{−c√j} < ∞` (`c > 0`). -/
theorem summable_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) : Summable fun j : ℕ => Real.exp (-(c * √(j : ℝ))) := by
  have h := (MinkowskiContent.Killed.summable_exp_neg_mul_sqrt_abs hc).comp_injective Nat.cast_injective
  refine h.congr fun j => ?_
  simp

/-- `(1 + T)^p e^{−κT} ≤ (2 + 16/κ²) e^{−κT/2}` for `T ≥ 0`, `0 ≤ p ≤ 2`. -/
theorem one_add_rpow_mul_exp_le {κ T p : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hp2 : p ≤ 2) :
    (1 + T) ^ p * Real.exp (-(κ * T)) ≤ (2 + 16 / κ ^ 2) * Real.exp (-(κ * T / 2)) := by
  have h1 : (1 + T) ^ p ≤ (1 + T) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp2
  rw [Real.rpow_two] at h1
  have h2 : (1 + T) ^ 2 ≤ 2 + 2 * T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
  have h3 := sq_mul_exp_neg_le hκ hT
  have h4 : Real.exp (-(κ * T)) ≤ Real.exp (-(κ * T / 2)) := by rw [Real.exp_le_exp]; nlinarith
  calc (1 + T) ^ p * Real.exp (-(κ * T)) ≤ (2 + 2 * T ^ 2) * Real.exp (-(κ * T)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = 2 * Real.exp (-(κ * T)) + 2 * (T ^ 2 * Real.exp (-(κ * T))) := by ring
    _ ≤ 2 * Real.exp (-(κ * T / 2)) + 2 * (8 / κ ^ 2 * Real.exp (-(κ * T / 2))) := by gcongr
    _ = (2 + 16 / κ ^ 2) * Real.exp (-(κ * T / 2)) := by ring

/-- The (B) bound is summable along `T_j = √j + b`, `j ≥ j₀ = ⌈b²⌉`. -/
theorem summable_boundB {C c₀ γ p A₁ Ap b : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) :
    Summable fun k : ℕ => C * (A₁ ^ p * Real.exp (-(c₀ * p * (√((k + ⌈b ^ 2⌉₊ : ℕ) : ℝ) + b))) +
      Ap * (1 + (√((k + ⌈b ^ 2⌉₊ : ℕ) : ℝ) + b)) ^ p *
        Real.exp (-((p - 1) * γ * (√((k + ⌈b ^ 2⌉₊ : ℕ) : ℝ) + b)))) := by
  set j₀ := ⌈b ^ 2⌉₊ with hj₀
  have hTk : ∀ k : ℕ, 0 ≤ √((k + j₀ : ℕ) : ℝ) + b := by
    intro k
    have h1 : |b| ≤ √((k + j₀ : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left j₀ k))
    linarith [neg_abs_le b]
  have hsk : ∀ k : ℕ, √(k : ℝ) ≤ √((k + j₀ : ℕ) : ℝ) := fun k =>
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right k j₀)
  have hp0 : 0 < p := by linarith
  set κ := (p - 1) * γ with hκ
  have hκ0 : 0 < κ := by rw [hκ]; nlinarith
  refine Summable.mul_left C (Summable.add ?_ ?_)
  · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg hA₁ _) (Real.exp_pos _).le) (fun k => ?_)
      ((summable_exp_neg_mul_sqrt (mul_pos hc₀ hp0)).mul_left (A₁ ^ p * Real.exp (-(c₀ * p * b))))
    have h1 : Real.exp (-(c₀ * p * (√((k + j₀ : ℕ) : ℝ) + b))) ≤
        Real.exp (-(c₀ * p * b)) * Real.exp (-(c₀ * p * √(k : ℝ))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [hsk k, mul_pos hc₀ hp0]
    calc A₁ ^ p * Real.exp (-(c₀ * p * (√((k + j₀ : ℕ) : ℝ) + b)))
        ≤ A₁ ^ p * (Real.exp (-(c₀ * p * b)) * Real.exp (-(c₀ * p * √(k : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hA₁ _)
      _ = A₁ ^ p * Real.exp (-(c₀ * p * b)) * Real.exp (-(c₀ * p * √(k : ℝ))) := by ring
  · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg hAp (Real.rpow_nonneg (by linarith [hTk k]) _))
      (Real.exp_pos _).le) (fun k => ?_)
      ((summable_exp_neg_mul_sqrt (by positivity : 0 < κ / 2)).mul_left
        (Ap * (2 + 16 / κ ^ 2) * Real.exp (-(κ * b / 2))))
    have h1 := one_add_rpow_mul_exp_le hκ0 (hTk k) hp2
    rw [mul_assoc Ap]
    calc Ap * ((1 + (√((k + j₀ : ℕ) : ℝ) + b)) ^ p * Real.exp (-(κ * (√((k + j₀ : ℕ) : ℝ) + b))))
        ≤ Ap * ((2 + 16 / κ ^ 2) * Real.exp (-(κ * (√((k + j₀ : ℕ) : ℝ) + b) / 2))) :=
          mul_le_mul_of_nonneg_left h1 hAp
      _ ≤ Ap * ((2 + 16 / κ ^ 2) * (Real.exp (-(κ * b / 2)) * Real.exp (-(κ / 2 * √(k : ℝ))))) := by
          gcongr
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [hsk k]
      _ = Ap * (2 + 16 / κ ^ 2) * Real.exp (-(κ * b / 2)) * Real.exp (-(κ / 2 * √(k : ℝ))) := by ring

/-! ## (C) and (D) -/

/-- **Theorem 11.2 (C)** (blueprint C.11.2 (C); [MC] "convergence is almost sure at `T_j = √j + b`"): for every real
`b`, almost surely `J_{√j + b} → c_φ H^a_∞(w)` as `j → ∞`. -/
theorem theorem11_2_C (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) (b : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
      (𝓝 (charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω)) := by
  have hp0 : 0 < p := by linarith
  set j₀ := ⌈b ^ 2⌉₊ with hj₀
  set c := charConst γ ℓ ν φ with hc
  set X : ℕ → Ω → ℝ := fun k ω =>
    occJ P W γ Q a t₀ ℓ (√((k + j₀ : ℕ) : ℝ) + b) φ Z w ω - c * harmLim P W γ δ Q a w ω with hX
  have hTk : ∀ k : ℕ, 0 ≤ √((k + j₀ : ℕ) : ℝ) + b := by
    intro k
    have h1 : |b| ≤ √((k + j₀ : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left j₀ k))
    linarith [neg_abs_le b]
  have hXm : ∀ k, AEMeasurable (X k) P := fun k =>
    ((measurable_occJW Q a ht₀ hℓ γ _ hφ.meas hZ.meas fun _ => hwm).sub (measurable_const.mul
      (MinkowskiContent.Chaos.measurable_harmLim γ δ Q a hwm))).aemeasurable
  set CB := thmConstB d γ δ a t₀ ℓ η p R Cw (∫ x, |w x|) (∫ x, |w x| ^ p) with hCB
  have hsumm := summable_boundB (C := CB) (b := b) (c0Rate_pos hp.γ_pos hp.δ_pos hℓ hη) hp.γ_pos hp1 hp2 hA₁ hAp
  have hnn : ∀ k : ℕ, 0 ≤ CB * (A₁ ^ p * Real.exp (-(c0Rate γ δ ℓ η * p * (√((k + j₀ : ℕ) : ℝ) + b))) +
      Ap * (1 + (√((k + j₀ : ℕ) : ℝ) + b)) ^ p *
        Real.exp (-((p - 1) * γ * (√((k + j₀ : ℕ) : ℝ) + b)))) := by
    intro k
    have hCB0 : 0 ≤ CB := by
      rw [hCB, thmConstB]
      have := centConst_nonneg (d := d) (γ := γ) (a := a) (R := R) (wp := ∫ x, |w x| ^ p) hp.δ_pos hℓ hη hp0
        (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (w x)) p)
      have := martConst_nonneg (d := d) (a := a) (t₀ := t₀) (η := η) (wL1 := ∫ x, |w x|) hp.γ_pos hp.δ_pos hℓ
        ((abs_nonneg _).trans (hCw 0)) (integral_nonneg fun x => abs_nonneg (w x))
      positivity
    have := hTk k
    positivity
  have hfin : ∑' k, ∫⁻ ω, ‖X k ω‖ₑ ^ p ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => theorem11_2_B hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁
      hAp hφ hwm hwc hCw (hTk k))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_tendsto_zero_of_tsum_lintegral_ne_top hp0 hXm hfin] with ω hω
  rw [← tendsto_add_atTop_iff_nat j₀]
  have h := hω.add_const (c * harmLim P W γ δ Q a w ω)
  simp only [hX, sub_add_cancel, zero_add] at h
  exact h

/-- **The monotone interpolation** (blueprint C.11.2 (D); [MC] "If `U_T = e^{γT} J_T` is nonnegative and
nondecreasing…"): if `T ↦ e^{γT} f(T)` is nonnegative and nondecreasing and `f(√j + b) → L` (`j ∈ ℕ`), then `f(T) → L`
as `T → ∞` through `ℝ`. -/
theorem tendsto_of_monotone_of_tendsto_sqrt {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ} {L : ℝ} (b : ℝ)
    (hU0 : ∀ T, 0 ≤ Real.exp (γ * T) * f T) (hUm : Monotone fun T => Real.exp (γ * T) * f T)
    (hlim : Tendsto (fun j : ℕ => f (√(j : ℝ) + b)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  have hfU : ∀ T, f T = Real.exp (-(γ * T)) * (Real.exp (γ * T) * f T) := fun T => by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  set jT : ℝ → ℕ := fun T => ⌊(T - b) ^ 2⌋₊ with hjT
  -- the bracketing
  have hbr : ∀ T, b ≤ T → √(jT T : ℝ) + b ≤ T ∧ T ≤ √((jT T + 1 : ℕ) : ℝ) + b := by
    intro T hT
    have h0 : 0 ≤ T - b := by linarith
    constructor
    · have : √(jT T : ℝ) ≤ √((T - b) ^ 2) := Real.sqrt_le_sqrt (Nat.floor_le (sq_nonneg _))
      rw [Real.sqrt_sq h0] at this; linarith
    · have : √((T - b) ^ 2) ≤ √((jT T + 1 : ℕ) : ℝ) := by
        refine Real.sqrt_le_sqrt ?_
        push_cast
        exact (Nat.lt_floor_add_one _).le
      rw [Real.sqrt_sq h0] at this; linarith
  -- the gaps `√(j+1) − √j → 0`
  have hgap : Tendsto (fun j : ℕ => √((j + 1 : ℕ) : ℝ) - √(j : ℝ)) atTop (𝓝 0) := by
    have hle : ∀ j : ℕ, √((j + 1 : ℕ) : ℝ) - √(j : ℝ) ≤ 1 / √((j + 1 : ℕ) : ℝ) := by
      intro j
      have hpos : 0 < √((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      rw [le_div_iff₀ hpos]
      have h1 : √((j + 1 : ℕ) : ℝ) * √((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
      have h2 : 0 ≤ √(j : ℝ) := Real.sqrt_nonneg _
      have h3 : √(j : ℝ) * √(j : ℝ) = j := Real.mul_self_sqrt (by positivity)
      have h4 : √(j : ℝ) ≤ √((j + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
      nlinarith [mul_le_mul_of_nonneg_left h4 h2]
    have h0 : ∀ j : ℕ, 0 ≤ √((j + 1 : ℕ) : ℝ) - √(j : ℝ) := fun j =>
      sub_nonneg.2 (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j))
    have hinv : Tendsto (fun j : ℕ => 1 / √((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
      refine this.congr fun j => ?_
      simp [Function.comp_def]
    exact squeeze_zero h0 hle hinv
  have hjT : Tendsto jT atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    have : Tendsto (fun T : ℝ => T - b) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    exact (tendsto_pow_atTop two_ne_zero).comp this
  -- the two bounds
  have hlow : ∀ T, b ≤ T → Real.exp (-(γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ)))) * f (√(jT T : ℝ) + b) ≤ f T := by
    intro T hT
    obtain ⟨h1, h2⟩ := hbr T hT
    calc Real.exp (-(γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ)))) * f (√(jT T : ℝ) + b)
        = Real.exp (-(γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ))) + -(γ * (√(jT T : ℝ) + b))) *
            (Real.exp (γ * (√(jT T : ℝ) + b)) * f (√(jT T : ℝ) + b)) := by
          rw [Real.exp_add, mul_assoc, ← hfU]
      _ ≤ Real.exp (-(γ * T)) * (Real.exp (γ * T) * f T) := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) (hUm h1) (hU0 _) (Real.exp_pos _).le
          nlinarith
      _ = f T := (hfU T).symm
  have hupp : ∀ T, b ≤ T → f T ≤ Real.exp (γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ))) *
      f (√((jT T + 1 : ℕ) : ℝ) + b) := by
    intro T hT
    obtain ⟨h1, h2⟩ := hbr T hT
    calc f T = Real.exp (-(γ * T)) * (Real.exp (γ * T) * f T) := hfU T
      _ ≤ Real.exp (γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ)) + -(γ * (√((jT T + 1 : ℕ) : ℝ) + b))) *
            (Real.exp (γ * (√((jT T + 1 : ℕ) : ℝ) + b)) * f (√((jT T + 1 : ℕ) : ℝ) + b)) := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) (hUm h2) (hU0 _) (Real.exp_pos _).le
          nlinarith
      _ = Real.exp (γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ))) * f (√((jT T + 1 : ℕ) : ℝ) + b) := by
          rw [Real.exp_add, mul_assoc, ← hfU]
  have hL1 : Tendsto (fun T => Real.exp (-(γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ)))) *
      f (√(jT T : ℝ) + b)) atTop (𝓝 L) := by
    have hg : Tendsto (fun T => -(γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((hgap.comp hjT).const_mul γ).neg
    have he := (Real.continuous_exp.tendsto 0).comp hg
    rw [Real.exp_zero] at he
    simpa using he.mul (hlim.comp hjT)
  have hL2 : Tendsto (fun T => Real.exp (γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ))) *
      f (√((jT T + 1 : ℕ) : ℝ) + b)) atTop (𝓝 L) := by
    have hg : Tendsto (fun T => γ * (√((jT T + 1 : ℕ) : ℝ) - √(jT T : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hgap.comp hjT).const_mul γ
    have he := (Real.continuous_exp.tendsto 0).comp hg
    rw [Real.exp_zero] at he
    have hl2 : Tendsto (fun T => f (√((jT T + 1 : ℕ) : ℝ) + b)) atTop (𝓝 L) :=
      (hlim.comp (tendsto_add_atTop_nat 1)).comp hjT
    simpa using he.mul hl2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL1 hL2
    (eventually_ge_atTop b |>.mono hlow) (eventually_ge_atTop b |>.mono hupp)

/-- **Theorem 11.2 (D)**: almost surely, if `T ↦ e^{γT} J_T` is nonnegative and nondecreasing, then
`J_T → c_φ H^a_∞(w)` as `T → ∞` through all real `T`. -/
theorem theorem11_2_D (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∀ᵐ ω ∂P, (∀ T, 0 ≤ Real.exp (γ * T) * occJ P W γ Q a t₀ ℓ T φ Z w ω) →
      Monotone (fun T => Real.exp (γ * T) * occJ P W γ Q a t₀ ℓ T φ Z w ω) →
        Tendsto (fun T => occJ P W γ Q a t₀ ℓ T φ Z w ω) atTop
          (𝓝 (charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω)) := by
  filter_upwards [theorem11_2_C hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc hCw 0] with ω hω h0 hmono
  refine tendsto_of_monotone_of_tendsto_sqrt hp.γ_pos 0 h0 hmono ?_
  simpa using hω

/-! ## Scale-dependent weights -/

/-- `|φ|` satisfies the same envelope as `φ`. -/
theorem IsEnvelope.abs {ν : Measure 𝒵} {φ : ℝ → 𝒵 → ℝ} {γ η p A₁ Ap : ℝ} (hφ : IsEnvelope ν φ γ η p A₁ Ap) :
    IsEnvelope ν (fun u z => |φ u z|) γ η p A₁ Ap where
  meas := hφ.meas.abs
  one u := by simpa only [Real.enorm_eq_ofReal_abs, abs_abs] using hφ.one u
  pow u := by simpa only [Real.enorm_eq_ofReal_abs, abs_abs] using hφ.pow u

omit [MeasurableSpace 𝒵] in
theorem markVar_abs (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (Z : Rd d → Ω → 𝒵)
    (x : Rd d) (ω : Ω) :
    markVar P W Q a t T (fun u z => |φ u z|) Z x ω = |markVar P W Q a t T φ Z x ω| := by
  by_cases h : ω ∈ alive P W Q a t x
  · simp only [markVar, indicator_of_mem h, abs_mul, abs_of_pos (Real.exp_pos _)]
  · simp [markVar, h]

/-- `κ_t(T) ≤ e^{−ηT} e^{η(a+δt) + η²t/2}` (the decay in `T` for a fixed generation). -/
theorem occKappa_le_exp_neg {δ a η : ℝ} (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) :
    occKappa δ a η t T ≤ ENNReal.ofReal (Real.exp (-(η * T) + (η * (a + δ * t) + η ^ 2 * t / 2))) := by
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (-(η * |z - T|))) ≤
      ENNReal.ofReal (Real.exp (-(η * T))) * ENNReal.ofReal (Real.exp (η * z)) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : T - z ≤ |z - T| := by rw [abs_sub_comm]; exact le_abs_self _
    nlinarith
  refine (driftExp_mono δ a t hpt).trans (le_of_eq ?_)
  rw [driftExp_const_mul δ a t _ (g := fun z => ENNReal.ofReal (Real.exp (η * z)))
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal, driftExp_exp δ a ht,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- One generation becomes negligible along `T_j = √j + b`: a.s.
`e^{−γT_j} ∫ |v(x)| e^{dt_n} 1 |φ(Y_{t_n}(x) − T_j, Z_n(x))| dx → 0` (`v` integrable). -/
theorem ae_tendsto_gen_zero (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {v : Rd d → ℝ} (hvm : Measurable v) (hv : Integrable v) (b : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => Real.exp (-(γ * (√(j : ℝ) + b))) *
      ∫ x, |v x| * |markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have htn : 0 ≤ t₀ + n * ℓ := by positivity
  set t := t₀ + n * ℓ with ht
  set Cn := Real.exp (-(γ * a)) * A₁ * Real.exp (η * (a + δ * t) + η ^ 2 * t / 2) with hCn
  have hm : ∀ j : ℕ, AEMeasurable (fun ω => Real.exp (-(γ * (√(j : ℝ) + b))) *
      ∫ x, |v x| * |markVar P W Q a t (√(j : ℝ) + b) φ (Z n) x ω|) P := fun j =>
    (measurable_const.mul ((hvm.comp measurable_fst).abs.mul (measurable_markVar_uncurry Q a htn _ hφ.meas
      (hZ.meas n)).abs).stronglyMeasurable.integral_prod_left.measurable).aemeasurable
  have hbound : ∀ j : ℕ, ∫⁻ ω, ‖Real.exp (-(γ * (√(j : ℝ) + b))) *
      ∫ x, |v x| * |markVar P W Q a t (√(j : ℝ) + b) φ (Z n) x ω|‖ₑ ^ (1 : ℝ) ∂P ≤
        (∫⁻ x, ‖v x‖ₑ) * ENNReal.ofReal (Cn * Real.exp (-(η * b)) * Real.exp (-(η * √(j : ℝ)))) := by
    intro j
    set T := √(j : ℝ) + b with hT
    simp only [ENNReal.rpow_one]
    calc ∫⁻ ω, ‖Real.exp (-(γ * T)) * ∫ x, |v x| * |markVar P W Q a t T φ (Z n) x ω|‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(γ * T))) * (∫⁻ x, ‖v x‖ₑ * ‖markVar P W Q a t T φ (Z n) x ω‖ₑ) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
          refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_))
          simp only [enorm_mul, Real.enorm_eq_ofReal_abs, abs_abs]
      _ = ENNReal.ofReal (Real.exp (-(γ * T))) * ∫⁻ x, ‖v x‖ₑ * ∫⁻ ω, ‖markVar P W Q a t T φ (Z n) x ω‖ₑ ∂P := by
          rw [lintegral_const_mul _ (measurable_lintegral_markVar Q a htn T hφ.meas (hZ.meas n) hvm)]
          congr 1
          have hm2 : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) =>
              ‖v x‖ₑ * ‖markVar P W Q a t T φ (Z n) x ω‖ₑ) (P.prod volume) :=
            ((measurable_enorm_mul_markVar Q a htn T hφ.meas (hZ.meas n) hvm).comp measurable_swap).aemeasurable
          rw [lintegral_lintegral_swap hm2]
          refine lintegral_congr fun x => ?_
          exact lintegral_const_mul _ (measurable_markVar Q a htn T hφ.meas (hZ.meas n) x).enorm
      _ ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * ∫⁻ x, ‖v x‖ₑ *
            (ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) *
              ENNReal.ofReal (Real.exp (-(η * T) + (η * (a + δ * t) + η ^ 2 * t / 2)))) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun x => mul_le_mul' le_rfl ?_)
          refine (lintegral_markVar_le hW hp ha htn x T (hZ.loc n x) (hZ.law n x) hφ).trans ?_
          exact mul_le_mul' le_rfl (occKappa_le_exp_neg hη.le htn T)
      _ = (∫⁻ x, ‖v x‖ₑ) * ENNReal.ofReal (Cn * Real.exp (-(η * b)) * Real.exp (-(η * √(j : ℝ)))) := by
          rw [lintegral_mul_const _ hvm.enorm, ← mul_assoc, mul_comm (ENNReal.ofReal _) (∫⁻ x, ‖v x‖ₑ), mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hCn, hT]
          calc Real.exp (-(γ * (√(j : ℝ) + b))) * (Real.exp (-(γ * a)) * (A₁ * Real.exp (γ * (√(j : ℝ) + b))) *
                Real.exp (-(η * (√(j : ℝ) + b)) + (η * (a + δ * t) + η ^ 2 * t / 2)))
              = A₁ * (Real.exp (-(γ * (√(j : ℝ) + b))) * Real.exp (-(γ * a)) * Real.exp (γ * (√(j : ℝ) + b)) *
                Real.exp (-(η * (√(j : ℝ) + b)) + (η * (a + δ * t) + η ^ 2 * t / 2))) := by ring
            _ = A₁ * Real.exp (-(γ * (√(j : ℝ) + b)) + -(γ * a) + γ * (√(j : ℝ) + b) +
                (-(η * (√(j : ℝ) + b)) + (η * (a + δ * t) + η ^ 2 * t / 2))) := by
                simp only [Real.exp_add]
            _ = A₁ * Real.exp (-(γ * a) + (η * (a + δ * t) + η ^ 2 * t / 2) + -(η * b) + -(η * √(j : ℝ))) := by
                congr 2; ring
            _ = Real.exp (-(γ * a)) * A₁ * Real.exp (η * (a + δ * t) + η ^ 2 * t / 2) * Real.exp (-(η * b)) *
                Real.exp (-(η * √(j : ℝ))) := by simp only [Real.exp_add]; ring
  have hsumm : Summable fun j : ℕ => Cn * Real.exp (-(η * b)) * Real.exp (-(η * √(j : ℝ))) :=
    (summable_exp_neg_mul_sqrt hη).mul_left _
  have hfin : ∑' j : ℕ, ∫⁻ ω, ‖Real.exp (-(γ * (√(j : ℝ) + b))) *
      ∫ x, |v x| * |markVar P W Q a t (√(j : ℝ) + b) φ (Z n) x ω|‖ₑ ^ (1 : ℝ) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
    exact ENNReal.mul_ne_top hv.2.ne ENNReal.ofReal_ne_top
  exact ae_tendsto_zero_of_tsum_lintegral_ne_top one_pos hm hfin

/-- The deterministic core of the scale-dependent-weight argument (blueprint C.12.1 Step 6): if `|w_n − w| ≤ C v`
for all `n` and `≤ ε v` for `n ≥ N`, then
`|Σ_n ∫ w_n m_n − Σ_n ∫ w m_n| ≤ Σ_{n<N} C ∫ v|m_n| + ε Σ_n ∫ v|m_n|`. -/
theorem abs_tsum_weights_sub_le {mV : ℕ → Rd d → ℝ} {wn : ℕ → Rd d → ℝ} {w v : Rd d → ℝ} {N : ℕ} {ε C C' : ℝ}
    (hint : ∀ n, Integrable fun x => wn n x * mV n x) (hint' : ∀ n, Integrable fun x => w x * mV n x)
    (hintv : ∀ n, Integrable fun x => v x * |mV n x|) (hsv : Summable fun n => ∫ x, v x * |mV n x|)
    (hv0 : ∀ x, 0 ≤ v x) (hwnv : ∀ n x, |wn n x| ≤ C' * v x) (hwv : ∀ x, |w x| ≤ C' * v x)
    (hC : ∀ n x, |wn n x - w x| ≤ C * v x) (hε0 : 0 ≤ ε) (hε : ∀ n, N ≤ n → ∀ x, |wn n x - w x| ≤ ε * v x) :
    |(∑' n, ∫ x, wn n x * mV n x) - ∑' n, ∫ x, w x * mV n x| ≤
      (∑ n ∈ Finset.range N, C * ∫ x, v x * |mV n x|) + ε * ∑' n, ∫ x, v x * |mV n x| := by
  have hI0 : ∀ n, 0 ≤ ∫ x, v x * |mV n x| := fun n => integral_nonneg fun x => mul_nonneg (hv0 x) (abs_nonneg _)
  -- domination of a generic weight
  have hdom : ∀ (u : Rd d → ℝ) (c : ℝ) (n : ℕ), (∀ x, |u x| ≤ c * v x) → Integrable (fun x => u x * mV n x) →
      |∫ x, u x * mV n x| ≤ c * ∫ x, v x * |mV n x| := by
    intro u c n hu hi
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Eventually.of_forall fun x =>
      abs_nonneg _) ((hintv n).const_mul c) (Eventually.of_forall fun x => ?_))
    simp only
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu x) (abs_nonneg _)
  have hC'0 : ∀ n, |∫ x, wn n x * mV n x| ≤ C' * ∫ x, v x * |mV n x| := fun n => hdom _ _ n (hwnv n) (hint n)
  have hs1 : Summable fun n => ∫ x, wn n x * mV n x :=
    Summable.of_norm_bounded (hsv.mul_left C') fun n => by rw [Real.norm_eq_abs]; exact hC'0 n
  have hs2 : Summable fun n => ∫ x, w x * mV n x :=
    Summable.of_norm_bounded (hsv.mul_left C') fun n => by rw [Real.norm_eq_abs]; exact hdom _ _ n hwv (hint' n)
  have hd : ∀ n, (∫ x, wn n x * mV n x) - ∫ x, w x * mV n x = ∫ x, (wn n x - w x) * mV n x := fun n => by
    rw [← integral_sub (hint n) (hint' n)]; congr 1; funext x; ring
  have hdi : ∀ n, Integrable fun x => (wn n x - w x) * mV n x := fun n =>
    ((hint n).sub (hint' n)).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have hdb : ∀ n, |∫ x, (wn n x - w x) * mV n x| ≤ C * ∫ x, v x * |mV n x| := fun n =>
    hdom _ _ n (hC n) (hdi n)
  have hdbε : ∀ n, N ≤ n → |∫ x, (wn n x - w x) * mV n x| ≤ ε * ∫ x, v x * |mV n x| := fun n hn =>
    hdom _ _ n (hε n hn) (hdi n)
  have hsd : Summable fun n => |∫ x, (wn n x - w x) * mV n x| :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hdb (hsv.mul_left C)
  rw [← hs1.tsum_sub hs2]
  simp_rw [hd]
  refine (norm_tsum_le_tsum_norm (f := fun n => ∫ x, (wn n x - w x) * mV n x) (by simpa using hsd)).trans ?_
  simp only [Real.norm_eq_abs]
  rw [← hsd.sum_add_tsum_nat_add N]
  refine add_le_add (Finset.sum_le_sum fun n _ => hdb n) ?_
  have hε0' : ∀ k : ℕ, |∫ x, (wn (k + N) x - w x) * mV (k + N) x| ≤ ε * ∫ x, v x * |mV (k + N) x| := fun k =>
    hdbε (k + N) (Nat.le_add_left N k)
  have hst : Summable fun k : ℕ => ∫ x, v x * |mV (k + N) x| := (summable_nat_add_iff N).2 hsv
  calc ∑' k : ℕ, |∫ x, (wn (k + N) x - w x) * mV (k + N) x|
      ≤ ∑' k : ℕ, ε * ∫ x, v x * |mV (k + N) x| :=
        ((summable_nat_add_iff N).2 hsd).tsum_le_tsum hε0' (hst.mul_left ε)
    _ = ε * ∑' k : ℕ, ∫ x, v x * |mV (k + N) x| := tsum_mul_left
    _ ≤ ε * ∑' n, ∫ x, v x * |mV n x| := by
        refine mul_le_mul_of_nonneg_left ?_ hε0
        rw [← hsv.sum_add_tsum_nat_add N]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => hI0 n)

/-- **Theorem 11.2 with scale-dependent weights** ([MC] Theorem 12.1, "the conclusion also holds with uniformly
bounded deterministic weights `w_n` of common compact support and `‖w_n − w‖_∞ → 0`"; blueprint C.12.1 Step 6, here for the
characteristic without profile): for every real `b`, almost surely
`e^{−γT_j} Σ_n e^{dt_n} ∫ w_n(x) 1{t_n < τ_a(x)} φ(Y^a_{t_n}(x) − T_j, Z_n(x)) dx → c_φ H^a_∞(w)`, `T_j = √j + b`. -/
theorem theorem11_2_weights (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {K : Set (Rd d)} (hK : IsCompact K)
    {w : Rd d → ℝ} (hwm : Measurable w) {wn : ℕ → Rd d → ℝ} (hwnm : ∀ n, Measurable (wn n)) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (hCwn : ∀ n x, |wn n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0)
    (hwnK : ∀ n x, x ∉ K → wn n x = 0) (hunif : TendstoUniformly wn w atTop) (b : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJW P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z wn ω) atTop
      (𝓝 (charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω)) := by
  have := hW.isProbabilityMeasure
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set v : Rd d → ℝ := K.indicator fun _ => 1 with hv
  have hvm : Measurable v := measurable_const.indicator hKm
  have hv0 : ∀ x, 0 ≤ v x := fun x => by by_cases hx : x ∈ K <;> simp [hv, hx]
  have hv1 : ∀ x, |v x| ≤ 1 := fun x => by by_cases hx : x ∈ K <;> simp [hv, hx]
  have hvc : HasCompactSupport v := HasCompactSupport.intro hK fun x hx => by simp [hv, hx]
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK hwK
  have hvi : Integrable v := integrable_of_compact hvm hvc hv1
  have hwi : Integrable w := integrable_of_compact hwm hwc hCw
  have hbound : ∀ (u : Rd d → ℝ) (c : ℝ), (∀ x, x ∉ K → u x = 0) → (∀ x, |u x| ≤ c) → ∀ x, |u x| ≤ c * v x := by
    intro u c huK huc x
    by_cases hx : x ∈ K
    · simp only [hv, indicator_of_mem hx, mul_one]; exact huc x
    · simp [hv, hx, huK x hx]
  have hwv := hbound w Cw hwK hCw
  have hwnv : ∀ n, ∀ x, |wn n x| ≤ Cw * v x := fun n => hbound (wn n) Cw (hwnK n) (hCwn n)
  have hdiff : ∀ n x, |wn n x - w x| ≤ (2 * Cw) * v x := fun n => hbound (fun x => wn n x - w x) (2 * Cw)
    (fun x hx => by simp [hwnK n x hx, hwK x hx]) fun x => (abs_sub _ _).trans (by linarith [hCwn n x, hCw x])
  have hBn : ∀ n, ∫⁻ x, ‖wn n x‖ₑ ≤ ENNReal.ofReal Cw * ∫⁻ x, ‖v x‖ₑ := fun n => by
    rw [← lintegral_const_mul _ hvm.enorm]
    refine lintegral_mono fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hCw0, abs_of_nonneg (hv0 x)]
    exact ENNReal.ofReal_le_ofReal (hwnv n x)
  have hBtop : ENNReal.ofReal Cw * ∫⁻ x, ‖v x‖ₑ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvi.2.ne
  -- the almost sure events
  have E1 := theorem11_2_C hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc hCw b
  have E2 := theorem11_2_C hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ.abs hvm hvc hv1 b
  have E3 : ∀ᵐ ω ∂P, ∀ n : ℕ, Tendsto (fun j : ℕ => Real.exp (-(γ * (√(j : ℝ) + b))) *
      ∫ x, |v x| * |markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|) atTop (𝓝 0) :=
    ae_all_iff.2 fun n => ae_tendsto_gen_zero hW hp ha ht₀ hℓ hZ hη hA₁ hφ hvm hvi b n
  have E4 : ∀ᵐ ω ∂P, ∀ j : ℕ,
      ((∀ n : ℕ, Integrable fun x => wn n x * markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω) ∧
        Summable fun n : ℕ => ∫ x, |wn n x * markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|) ∧
      ((∀ n : ℕ, Integrable fun x => w x * markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω) ∧
        Summable fun n : ℕ => ∫ x, |w x * markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|) ∧
      ((∀ n : ℕ, Integrable fun x => v x * markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω) ∧
        Summable fun n : ℕ => ∫ x, |v x * markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|) := by
    refine ae_all_iff.2 fun j => ?_
    have a1 := ae_summable_markOcc hW hp ha ht₀ hℓ hZ hη hA₁ hφ hwnm hBn hBtop (√(j : ℝ) + b)
    have a2 := ae_summable_markOcc hW hp ha ht₀ hℓ hZ hη hA₁ hφ (w := fun _ => w) (fun _ => hwm)
      (B := ∫⁻ x, ‖w x‖ₑ) (fun _ => le_rfl) hwi.2.ne (√(j : ℝ) + b)
    have a3 := ae_summable_markOcc hW hp ha ht₀ hℓ hZ hη hA₁ hφ (w := fun _ => v) (fun _ => hvm)
      (B := ∫⁻ x, ‖v x‖ₑ) (fun _ => le_rfl) hvi.2.ne (√(j : ℝ) + b)
    filter_upwards [a1, a2, a3] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [E1, E2, E3, E4] with ω h1 h2 h3 h4
  -- the pointwise bound on the difference
  have hD : ∀ (j N : ℕ) (ε : ℝ), 0 ≤ ε → (∀ n, N ≤ n → ∀ x, |wn n x - w x| ≤ ε * v x) →
      |occJW P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z wn ω - occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z w ω| ≤
        (∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b))) *
          ∫ x, |v x| * |markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|)) +
        ε * occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) (fun u z => |φ u z|) Z v ω := by
    intro j N ε hε0 hε
    obtain ⟨⟨hi1, -⟩, ⟨hi2, -⟩, ⟨hi3, hs3⟩⟩ := h4 j
    set T := √(j : ℝ) + b with hT
    set mV : ℕ → Rd d → ℝ := fun n x => markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω with hmV
    have hvabs : ∀ n x, |v x * mV n x| = v x * |mV n x| := fun n x => by rw [abs_mul, abs_of_nonneg (hv0 x)]
    have hintv : ∀ n, Integrable fun x => v x * |mV n x| := fun n =>
      (hi3 n).abs.congr (Eventually.of_forall fun x => hvabs n x)
    have hsv : Summable fun n => ∫ x, v x * |mV n x| := hs3.congr fun n => integral_congr_ae
      (Eventually.of_forall fun x => hvabs n x)
    have hcore := abs_tsum_weights_sub_le (mV := mV) hi1 hi2 hintv hsv hv0 hwnv hwv hdiff hε0 hε
    have e1 : occJW P W γ Q a t₀ ℓ T φ Z wn ω - occJ P W γ Q a t₀ ℓ T φ Z w ω =
        Real.exp (-(γ * T)) * ((∑' n, ∫ x, wn n x * mV n x) - ∑' n, ∫ x, w x * mV n x) := by
      simp only [occJ, occJW, markOcc, hmV]; ring
    have e2 : occJ P W γ Q a t₀ ℓ T (fun u z => |φ u z|) Z v ω =
        Real.exp (-(γ * T)) * ∑' n, ∫ x, v x * |mV n x| := by
      simp only [occJ, occJW, markOcc, hmV, markVar_abs]
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _), e2]
    calc Real.exp (-(γ * T)) * |(∑' n, ∫ x, wn n x * mV n x) - ∑' n, ∫ x, w x * mV n x|
        ≤ Real.exp (-(γ * T)) * ((∑ n ∈ Finset.range N, 2 * Cw * ∫ x, v x * |mV n x|) +
            ε * ∑' n, ∫ x, v x * |mV n x|) := mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le
      _ = (∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * T)) * ∫ x, |v x| * |mV n x|)) +
            ε * (Real.exp (-(γ * T)) * ∑' n, ∫ x, v x * |mV n x|) := by
          simp_rw [abs_of_nonneg (hv0 _)]
          rw [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun n _ => by ring
          · ring
  -- the limit
  have hDlim : Tendsto (fun j : ℕ => occJW P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z wn ω -
      occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    set L := charConst γ ℓ (ν) (fun u z => |φ u z|) * harmLim P W γ δ Q a v ω with hL
    set M := |L| + 1 with hM
    have hM0 : 0 < M := by positivity
    set ε := ε' / (2 * M) with hεdef
    have hε0 : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hunif) ε hε0)
    have hεN : ∀ n, N ≤ n → ∀ x, |wn n x - w x| ≤ ε * v x := by
      intro n hn x
      refine hbound (fun x => wn n x - w x) ε (fun x hx => by simp [hwnK n x hx, hwK x hx]) (fun x => ?_) x
      have := hN n hn x
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
    have hJ : ∀ᶠ j : ℕ in atTop, occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) (fun u z => |φ u z|) Z v ω < M :=
      h2.eventually (gt_mem_nhds (by rw [hM]; linarith [le_abs_self L]))
    have hG : Tendsto (fun j : ℕ => ∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b))) *
        ∫ x, |v x| * |markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range N) fun n _ => (h3 n).const_mul (2 * Cw)
      simpa using this
    have hG' : ∀ᶠ j : ℕ in atTop, ∑ n ∈ Finset.range N, 2 * Cw * (Real.exp (-(γ * (√(j : ℝ) + b))) *
        ∫ x, |v x| * |markVar P W Q a (t₀ + n * ℓ) (√(j : ℝ) + b) φ (Z n) x ω|) < ε' / 2 :=
      hG.eventually (gt_mem_nhds (by positivity))
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hJ.and hG')
    refine ⟨j₁, fun j hj => ?_⟩
    obtain ⟨hJj, hGj⟩ := hj₁ j hj
    rw [Real.dist_eq, sub_zero]
    refine (hD j N ε hε0.le hεN).trans_lt ?_
    have hJ0 : ε * occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) (fun u z => |φ u z|) Z v ω ≤ ε * M :=
      mul_le_mul_of_nonneg_left hJj.le hε0.le
    have hεM : ε * M = ε' / 2 := by rw [hεdef]; field_simp
    linarith
  have := h1.add hDlim
  rw [add_zero] at this
  refine this.congr fun j => ?_
  ring

/-- **Scale-dependent weights, monotone form**: almost surely, if `T ↦ e^{γT} J_T(w_•)` is nonnegative and
nondecreasing, then `J_T(w_•) → c_φ H^a_∞(w)` as `T → ∞` through all real `T`. -/
theorem theorem11_2_weights_mono (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {K : Set (Rd d)} (hK : IsCompact K)
    {w : Rd d → ℝ} (hwm : Measurable w) {wn : ℕ → Rd d → ℝ} (hwnm : ∀ n, Measurable (wn n)) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (hCwn : ∀ n x, |wn n x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0)
    (hwnK : ∀ n x, x ∉ K → wn n x = 0) (hunif : TendstoUniformly wn w atTop) :
    ∀ᵐ ω ∂P, (∀ T, 0 ≤ Real.exp (γ * T) * occJW P W γ Q a t₀ ℓ T φ Z wn ω) →
      Monotone (fun T => Real.exp (γ * T) * occJW P W γ Q a t₀ ℓ T φ Z wn ω) →
        Tendsto (fun T => occJW P W γ Q a t₀ ℓ T φ Z wn ω) atTop
          (𝓝 (charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω)) := by
  filter_upwards [theorem11_2_weights hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hK hwm hwnm hCw hCwn hwK hwnK
    hunif 0] with ω hω h0 hmono
  refine tendsto_of_monotone_of_tendsto_sqrt hp.γ_pos 0 h0 hmono ?_
  simpa using hω

/-! ## The bundled statement -/

/-- **(B) with constants chosen before the marks** (the form consumed by Theorem 12.1, packet MC-6): there are
`C ≥ 0` and `c₀ > 0` such that for every mark family, law, characteristic and envelope constants on the type `𝒵`,
`E|J_T − c_φ H^a_∞(w)|^p ≤ C [A₁^p e^{−c₀pT} + A_p (1 + T)^p e^{−(p−1)γT}]` for all `T ≥ 0`. -/
theorem exists_theorem11_2_B (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ),
      IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap → ∀ T : ℝ, 0 ≤ T →
        ∫⁻ ω, ‖occJ P W γ Q a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)))) := by
  have hp0 : 0 < p := by linarith
  refine ⟨thmConstB d γ δ a t₀ ℓ η p R Cw (∫ x, |w x|) (∫ x, |w x| ^ p), c0Rate γ δ ℓ η, ?_,
    c0Rate_pos hp.γ_pos hp.δ_pos hℓ hη, fun Z ν φ A₁ Ap hZ hφ hA₁ hAp T hT =>
      theorem11_2_B hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc hCw hT⟩
  rw [thmConstB]
  have := centConst_nonneg (d := d) (γ := γ) (a := a) (R := R) (wp := ∫ x, |w x| ^ p) hp.δ_pos hℓ hη hp0
    (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (w x)) p)
  have := martConst_nonneg (d := d) (a := a) (t₀ := t₀) (η := η) (wL1 := ∫ x, |w x|) hp.γ_pos hp.δ_pos hℓ
    ((abs_nonneg _).trans (hCw 0)) (integral_nonneg fun x => abs_nonneg (w x))
  positivity

/-- **Theorem 11.2, subcritical form** (blueprint C.11.2; [MC] Theorem 11.2 with `1 < p ≤ 2`): under the mark hypotheses
(Z1)–(Z3) and the envelope (11.2),
* **(A)** `E Σ_n ∫ |w(x)| e^{dt_n} 1{t_n<τ_a(x)} |φ(Y^a_{t_n}(x) − T, Z_n(x))| dx ≤ ‖w‖₁ e^{−γa}(1 + 2C_G/η) A₁ e^{γT}`
  for every `T` (the series defining `J_T` converges absolutely a.s. and in `L¹`, `ae_summable_markOcc`,
  `integrable_occJW`);
* **(B)** for `T ≥ 0`, `E|J_T − c_φ H^a_∞(w)|^p ≤ C_B [A₁^p e^{−c₀pT} + A_p (1 + T)^p e^{−(p−1)γT}]` with
  `C_B = thmConstB …`, `c₀ = c0Rate γ δ ℓ η > 0` independent of the marks, `φ`, `A₁`, `A_p`;
* **(C)** for every real `b`, a.s. `J_{√j + b} → c_φ H^a_∞(w)`;
* **(D)** a.s., if `T ↦ e^{γT} J_T` is nonnegative and nondecreasing, `J_T → c_φ H^a_∞(w)` through all real `T`. -/
theorem theorem11_2 (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    (∀ T : ℝ, ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w x‖ₑ * ‖markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
        (∫⁻ x, ‖w x‖ₑ) * ENNReal.ofReal (absConst γ δ a ℓ η * A₁ * Real.exp (γ * T))) ∧
    (∀ T : ℝ, 0 ≤ T →
      ∫⁻ ω, ‖occJ P W γ Q a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (thmConstB d γ δ a t₀ ℓ η p R Cw (∫ x, |w x|) (∫ x, |w x| ^ p) *
          (A₁ ^ p * Real.exp (-(c0Rate γ δ ℓ η * p * T)) + Ap * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T))))) ∧
    (∀ b : ℝ, ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ Q a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
      (𝓝 (charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω))) ∧
    (∀ᵐ ω ∂P, (∀ T, 0 ≤ Real.exp (γ * T) * occJ P W γ Q a t₀ ℓ T φ Z w ω) →
      Monotone (fun T => Real.exp (γ * T) * occJ P W γ Q a t₀ ℓ T φ Z w ω) →
        Tendsto (fun T => occJ P W γ Q a t₀ ℓ T φ Z w ω) atTop
          (𝓝 (charConst γ ℓ ν φ * harmLim P W γ δ Q a w ω))) :=
  ⟨fun T => lintegral_tsum_markVar_le hW hp ha ht₀ hℓ hZ hη hA₁ hφ (w := fun _ => w) (fun _ => hwm)
      (fun _ => le_rfl) T,
    fun _ hT => theorem11_2_B hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc hCw hT,
    fun b => theorem11_2_C hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc hCw b,
    theorem11_2_D hW hp ha ht₀ hℓ hZ hp1 hp2 hη hA₁ hAp hφ hwm hwc hCw⟩

end MinkowskiContent.Occupation
