import MinkowskiContent.Field.Kernel
import MinkowskiContent.Field.Defs
import ConformalDimension.Chaos.Deficit
import ConformalDimension.Chaos.BandKernel
import LBMHigherDim.GMC.L1Phase.Tilt
import LQGMetric.Papers.DDDF.FieldExpTail

/-!
# Lemma 3.1: coarse Gaussian estimates and the Gaussian tilt (blueprint A §A3.7–A3.9; packet MA-2)

Source: [MC] §3, Lemma 3.1, (3.6)–(3.8); blueprint `blueprint/A.md` §A3.7, §A3.8, §A3.9; blueprint `blueprint/B.md` §1.1,
I-A2.

The coarse field is ConformalDimension's band field `X_t = bandField P W t` (`H_r` with `r = e^{-t}`, MA-1's `coarseC`);
`V₀` is any bounded set (a "fixed box"), `r = e^{-t}`.

* **(3.6)** `covariance_incr_eq`, `covariance_incr_mem`: `Cov(X_t(z + ru) − X_t(z), X_t(z)) = G_t(ru) − t ∈ [−C‖u‖, 0]`.
* **(3.7)** `exists_lintegral_exp_sq_incr_le`: there are `c > 0`, `C` with
  `E sup_{v ∈ V₀} exp(c ((X_t(z + θ r v) − X_t(z))/θ)²) ≤ C` for **all** `t ∈ ℝ`, `z`, `θ > 0` (chaining and Borell–TIS
  through LQGMetric's `SupTail`, as ConformalDimension's `cell_tail`; then a layer-cake bound);
  `exists_lintegral_exp_incr_le`: the exponential moments `E sup_{v∈V₀} exp(λ|X_t(z + θrv) − X_t(z)|/θ) ≤ C_λ`;
  `exists_lintegral_exp_osc_le`: `E sup_{v,v'∈V₀} exp(λ|X_t(z + rv) − X_t(z + rv')|) ≤ C_λ` (part B's I-A2, oscillation).
* **The Gaussian tilt lemma (A3.9)**: LBMHigherDim's Cameron–Martin formula `lintegral_mul_wick_one`
  (`E[Φ(Z) e^{aZ_i − a²Var Z_i/2}] = E[Φ(Z + a Cov(Z_·, Z_i))]`, any centred Gaussian process, any measurable `Φ ≥ 0`);
  its consequence `lintegral_iSup_exp_le_tilt`: if `Cov(Z_i, Z_{i₀}) ≤ Var Z_{i₀}` on a countable `S`, then
  `E sup_S e^{bZ} ≤ e^{b² Var Z_{i₀}/2} E sup_S e^{b(Z − Z_{i₀})}` for every real `b`.
* **(3.8) (exact)** `exists_lintegral_iSup_exp_le`: `E sup_{v∈V₀} e^{b s X_t(z + rv)} ≤ C_b e^{b²t/2} = C_b r^{−b²/2}` for
  `t ≥ 0`, every real `b` and `s = ±1` (so also for `−X_t`, i.e. for `e^{−b inf X_t}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField bandT bandG bandL bandL_nonneg isBandField_bandField IsBandField)

namespace MinkowskiContent.Coarse

variable {d : ℕ}

/-! ## The Gaussian tilt lemma (A3.9) -/

section Tilt

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : I → Ω → ℝ}

/-- **Tilted suprema** (A3.9 with `Ψ = sup exp`): for a centred Gaussian process `Z`, a point `i₀` and a countable set
`S` on which `Cov(Z_i, Z_{i₀}) ≤ Var Z_{i₀}`, for every real `b`:
`E sup_{i∈S} e^{b Z_i} ≤ e^{b² Var Z_{i₀}/2} E sup_{i∈S} e^{b(Z_i − Z_{i₀})}`. -/
theorem lintegral_iSup_exp_le_tilt (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i))
    (hZc : ∀ i, P[Z i] = 0) (i₀ : I) {S : Set I} (hS : S.Countable)
    (hcov : ∀ i ∈ S, cov[Z i, Z i₀; P] ≤ cov[Z i₀, Z i₀; P]) (b : ℝ) :
    ∫⁻ ω, ⨆ i ∈ S, ENNReal.ofReal (Real.exp (b * Z i ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (b ^ 2 * cov[Z i₀, Z i₀; P] / 2)) *
        ∫⁻ ω, ⨆ i ∈ S, ENNReal.ofReal (Real.exp (b * (Z i ω - Z i₀ ω))) ∂P := by
  set s := cov[Z i₀, Z i₀; P] with hs
  set Φ : (I → ℝ) → ℝ≥0∞ := fun f => ⨆ i ∈ S, ENNReal.ofReal (Real.exp (b * (f i - f i₀))) with hΦdef
  have hΦ : Measurable Φ := Measurable.biSup S hS fun i _ => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply i).sub (measurable_pi_apply i₀))))
  have hpt : ∀ ω, ⨆ i ∈ S, ENNReal.ofReal (Real.exp (b * Z i ω)) = ENNReal.ofReal (Real.exp (b ^ 2 * s / 2)) *
      (Φ (fun k => Z k ω) * ENNReal.ofReal (Real.exp (b * Z i₀ ω - b ^ 2 * s / 2))) := by
    intro ω
    rw [mul_comm (Φ _), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show b ^ 2 * s / 2 + (b * Z i₀ ω - b ^ 2 * s / 2) = b * Z i₀ ω by ring]
    simp only [hΦdef, ENNReal.mul_iSup]
    refine iSup_congr fun i => iSup_congr fun _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, LBMHigherDim.lintegral_mul_wick_one hZ hZm hZc i₀ b hΦ]
  refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
  refine iSup₂_le fun i hi => le_iSup₂_of_le i hi (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h1 := hcov i hi
  have h2 : 0 ≤ b ^ 2 := sq_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

end Tilt

section Band

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The tilt lemma for the band field -/

/-- **The Gaussian tilt lemma for the band field** (A3.9, Cameron–Martin, all space–time points at once): for `t ≥ 0`, `x`,
`b` and every Borel `Φ ≥ 0` of the space–time band field,
`E[Φ(X) e^{b X_t(x) − b² t/2}] = E[Φ((X_{t'}(y) + b G_{min(t',t)}(y − x))_{(t', y)})]`. -/
theorem lintegral_mul_tilt_bandField (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (b : ℝ)
    {Φ : (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun p => bandField P W p.1 p.2 ω) *
        ENNReal.ofReal (Real.exp (b * bandField P W t x ω - b ^ 2 * t / 2)) ∂P =
      ∫⁻ ω, Φ (fun p => bandField P W p.1 p.2 ω + b * bandG (min p.1 t) (p.2 - x)) ∂P := by
  have hH := isBandField_bandField hW
  have h := LBMHigherDim.lintegral_mul_wick_one (Z := fun p : ℝ × Rd d => bandField P W p.1 p.2)
    (hH.isGaussianProcess hW) (fun p => hH.measurable p.1 p.2) (fun p => hH.integral_eq_zero hW p.1 p.2)
    (t, x) b hΦ
  simp only [hH.covariance_eq hW, min_self, sub_self, ConformalDimension.Chaos.bandG_self ht] at h
  exact h

/-! ## (3.6): the covariance of a coarse increment with the coarse value -/

theorem memLp_bandField (hW : IsWhiteNoise P W) (t : ℝ) (x : Rd d) : MemLp (bandField P W t x) 2 P :=
  (isBandField_bandField hW).memLp hW t x 2 (by simp)

/-- **(3.6), identity**: `Cov(X_t(z + r u) − X_t(z), X_t(z)) = G_t(r u) − t` (`r = e^{-t}`, `t ≥ 0`). -/
theorem covariance_incr_eq (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z u : Rd d) :
    cov[fun ω => bandField P W t (z + Real.exp (-t) • u) ω - bandField P W t z ω, bandField P W t z; P] =
      bandG t (Real.exp (-t) • u) - t := by
  have := hW.isProbabilityMeasure
  have hH := isBandField_bandField hW
  rw [covariance_fun_sub_left (memLp_bandField hW t _) (memLp_bandField hW t z) (memLp_bandField hW t z),
    hH.covariance_eq hW, hH.covariance_eq hW, min_self, add_sub_cancel_left, sub_self,
    ConformalDimension.Chaos.bandG_self ht]

/-- `G_t(e^{-t} u) − t ∈ [−C‖u‖, 0]` with the constant `C` of the quadratic kernel bound (3.1). -/
theorem bandG_sub_self_mem {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : Rd d, 0 ≤ 1 - ConformalDimension.Field.kk d x ∧
      1 - ConformalDimension.Field.kk d x ≤ C * min (‖x‖ ^ 2) 1) {t : ℝ} (ht : 0 ≤ t) (u : Rd d) :
    -(C * ‖u‖) ≤ bandG t (Real.exp (-t) • u) - t ∧ bandG t (Real.exp (-t) • u) - t ≤ 0 := by
  refine ⟨?_, sub_nonpos.2 (ConformalDimension.Chaos.bandG_le_self ht _)⟩
  rw [ConformalDimension.Chaos.bandG_eq_integral_exp ht]
  have hcont : Continuous fun v : ℝ => ConformalDimension.Field.kk d (Real.exp v • Real.exp (-t) • u) :=
    ConformalDimension.Field.continuous_kk.comp (Real.continuous_exp.smul continuous_const)
  have hlow : ∀ v ∈ Icc (0 : ℝ) t, -(C * ‖u‖ * Real.exp (v - t)) + 1 ≤
      ConformalDimension.Field.kk d (Real.exp v • Real.exp (-t) • u) := by
    intro v _
    have h1 := (hC (Real.exp v • Real.exp (-t) • u)).2
    have hn : ‖Real.exp v • Real.exp (-t) • u‖ = Real.exp (v - t) * ‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    have h2 : min (‖Real.exp v • Real.exp (-t) • u‖ ^ 2) 1 ≤ ‖Real.exp v • Real.exp (-t) • u‖ := by
      set a := ‖Real.exp v • Real.exp (-t) • u‖
      have ha : 0 ≤ a := norm_nonneg _
      rcases le_total a 1 with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans h
    rw [hn] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
  have hint := intervalIntegral.integral_mono_on ht
    ((by fun_prop : Continuous fun v : ℝ => -(C * ‖u‖ * Real.exp (v - t)) + 1).intervalIntegrable
      (μ := volume) 0 t) (hcont.intervalIntegrable (μ := volume) 0 t) hlow
  have heval : ∫ v in (0 : ℝ)..t, (-(C * ‖u‖ * Real.exp (v - t)) + 1) = -(C * ‖u‖ * (1 - Real.exp (-t))) + t := by
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun v : ℝ =>
      -(C * ‖u‖ * Real.exp (v - t))).intervalIntegrable (μ := volume) 0 t) intervalIntegrable_const, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun v => Real.exp v), integral_exp, intervalIntegral.integral_const]
    simp only [zero_sub, sub_self, Real.exp_zero, smul_eq_mul, mul_one, sub_zero]
  rw [heval] at hint
  have h3 : 0 ≤ C * ‖u‖ * Real.exp (-t) := by positivity
  nlinarith

/-- **(3.6)**: there is `C` with `Cov(X_t(z + r u) − X_t(z), X_t(z)) ∈ [−C‖u‖, 0]` for all `t ≥ 0`, `z`, `u`. -/
theorem covariance_incr_mem (hW : IsWhiteNoise P W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z u : Rd d,
    -(C * ‖u‖) ≤ cov[fun ω => bandField P W t (z + Real.exp (-t) • u) ω - bandField P W t z ω,
      bandField P W t z; P] ∧
    cov[fun ω => bandField P W t (z + Real.exp (-t) • u) ω - bandField P W t z ω, bandField P W t z; P] ≤ 0 := by
  obtain ⟨C, hC0, hC⟩ := MinkowskiContent.Field.exists_one_sub_kk_le (d := d)
  refine ⟨C, hC0, fun t ht z u => ?_⟩
  rw [covariance_incr_eq hW ht]
  exact bandG_sub_self_mem hC0 hC ht u


/-! ## (3.7): Gaussian moments of the rescaled coarse oscillation -/

/-- The rescaled coarse increment `(X_t(z + θ r v) − X_t(z))/θ`, `r = e^{-t}`. -/
def coarseIncr (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (θ : ℝ) (v : Rd d) (ω : Ω) : ℝ :=
  θ⁻¹ * (bandField P W t (z + (θ * Real.exp (-t)) • v) ω - bandField P W t z ω)

theorem measurable_coarseIncr (t : ℝ) (z : Rd d) (θ : ℝ) (v : Rd d) :
    Measurable (coarseIncr P W t z θ v) :=
  measurable_const.mul ((MinkowskiContent.Field.measurable_bandField t _).sub
    (MinkowskiContent.Field.measurable_bandField t z))

theorem continuous_coarseIncr (t : ℝ) (z : Rd d) (θ : ℝ) (ω : Ω) :
    Continuous fun v => coarseIncr P W t z θ v ω := by
  have hc := MinkowskiContent.Field.continuous_bandField (P := P) (W := W) ω
  unfold coarseIncr
  refine continuous_const.mul ((hc.comp (continuous_const.prodMk ?_)).sub continuous_const)
  fun_prop

theorem isGaussianProcess_coarseIncr (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) (θ : ℝ) {T : Type*}
    (p : T → Rd d) : IsGaussianProcess (fun i => coarseIncr P W t z θ (p i)) P := by
  have h := ((isBandField_bandField hW).isGaussianProcess_sub hW
    (fun i => (t, z + (θ * Real.exp (-t)) • p i)) t z).smul (fun _ => θ⁻¹)
  have e : (fun i => coarseIncr P W t z θ (p i)) = fun i ω => θ⁻¹ •
      (bandField P W (t, z + (θ * Real.exp (-t)) • p i).1 (t, z + (θ * Real.exp (-t)) • p i).2 ω -
        bandField P W t z ω) := by
    funext i ω
    simp only [coarseIncr, smul_eq_mul]
  rw [e]
  exact h

theorem integral_coarseIncr (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) (θ : ℝ) (v : Rd d) :
    ∫ ω, coarseIncr P W t z θ v ω ∂P = 0 := by
  have hH := isBandField_bandField hW
  unfold coarseIncr
  rw [integral_const_mul, integral_sub (hH.integrable hW _ _) (hH.integrable hW _ _), hH.integral_eq_zero hW,
    hH.integral_eq_zero hW, sub_zero, mul_zero]

theorem norm_affine_sub (t θ : ℝ) (hθ : 0 < θ) (z v v' : Rd d) :
    ‖(z + (θ * Real.exp (-t)) • v) - (z + (θ * Real.exp (-t)) • v')‖ = θ * Real.exp (-t) * ‖v - v'‖ := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem bandT_scaled_le (t θ : ℝ) (hθ : 0 < θ) (z v v' : Rd d) :
    θ⁻¹ ^ 2 * ‖bandT t (z + (θ * Real.exp (-t)) • v) - bandT t (z + (θ * Real.exp (-t)) • v')‖ ^ 2 ≤
      bandL d * ‖v - v'‖ ^ 2 := by
  have h := ConformalDimension.Chaos.norm_bandT_sub_bandT_le_space (d := d) t
    (z + (θ * Real.exp (-t)) • v) (z + (θ * Real.exp (-t)) • v')
  rw [norm_affine_sub t θ hθ] at h
  have e : θ⁻¹ ^ 2 * (bandL d * Real.exp (2 * t) * (θ * Real.exp (-t) * ‖v - v'‖) ^ 2) =
      bandL d * ‖v - v'‖ ^ 2 := by
    have h1 : Real.exp (2 * t) * Real.exp (-t) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    calc θ⁻¹ ^ 2 * (bandL d * Real.exp (2 * t) * (θ * Real.exp (-t) * ‖v - v'‖) ^ 2)
        = bandL d * ‖v - v'‖ ^ 2 * ((θ⁻¹ * θ) ^ 2 * (Real.exp (2 * t) * Real.exp (-t) ^ 2)) := by ring
      _ = bandL d * ‖v - v'‖ ^ 2 := by rw [inv_mul_cancel₀ hθ.ne', h1]; ring
  calc θ⁻¹ ^ 2 * ‖bandT t (z + (θ * Real.exp (-t)) • v) - bandT t (z + (θ * Real.exp (-t)) • v')‖ ^ 2
      ≤ θ⁻¹ ^ 2 * (bandL d * Real.exp (2 * t) * (θ * Real.exp (-t) * ‖v - v'‖) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = bandL d * ‖v - v'‖ ^ 2 := e

theorem integral_coarseIncr_sub_sq_le (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) {θ : ℝ} (hθ : 0 < θ)
    (v v' : Rd d) :
    ∫ ω, (coarseIncr P W t z θ v ω - coarseIncr P W t z θ v' ω) ^ 2 ∂P ≤ bandL d * ‖v - v'‖ ^ 2 := by
  have hH := isBandField_bandField hW
  have e : ∀ ω, (coarseIncr P W t z θ v ω - coarseIncr P W t z θ v' ω) ^ 2 = θ⁻¹ ^ 2 *
      (bandField P W t (z + (θ * Real.exp (-t)) • v) ω - bandField P W t (z + (θ * Real.exp (-t)) • v') ω) ^ 2 := by
    intro ω; unfold coarseIncr; ring
  simp_rw [e]
  rw [integral_const_mul, hH.integral_sub_sq hW]
  exact bandT_scaled_le t θ hθ z v v'

theorem variance_coarseIncr_le (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) {θ : ℝ} (hθ : 0 < θ) (v : Rd d) :
    Var[coarseIncr P W t z θ v; P] ≤ bandL d * ‖v‖ ^ 2 := by
  have hH := isBandField_bandField hW
  have h := bandT_scaled_le t θ hθ z v 0
  rw [smul_zero, add_zero, sub_zero] at h
  unfold coarseIncr
  rw [variance_const_mul, hH.variance_sub hW]
  exact h

/-- **(3.7)**: Gaussian moments of the rescaled coarse oscillation, uniform in `t ∈ ℝ`, `z ∈ ℝ^d` and `θ > 0`. -/
theorem exists_lintegral_exp_sq_incr_le (hW : IsWhiteNoise P W) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (t : ℝ) (z : Rd d) (θ : ℝ), 0 < θ →
      ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (c * coarseIncr P W t z θ v ω ^ 2)) ∂P ≤ ENNReal.ofReal C := by
  have hP := hW.isProbabilityMeasure
  set K : Set (Rd d) := closure V₀ with hKdef
  have hK : IsCompact K := hV₀.isCompact_closure
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hRK : ∀ v ∈ K, ‖v‖ ≤ R' := fun v hv => (hR v hv).trans (le_max_left _ _)
  set a : ℝ := 2 * R' with ha
  have hdiam : ∀ v ∈ K, ∀ v' ∈ K, ‖v - v'‖ ≤ a := fun v hv v' hv' =>
    (norm_sub_le v v').trans (by rw [ha]; linarith [hRK v hv, hRK v' hv'])
  have hL := bandL_nonneg (d := d)
  set Lc : ℝ := Real.sqrt (bandL d * d * a) with hLc
  set M : ℝ := 20 * √5 * Lc * √(((d : ℝ) + 1) * a) with hM
  set σ2 : ℝ := bandL d * R' ^ 2 + 1 with hσ2
  have hσ2pos : 0 < σ2 := by positivity
  set c : ℝ := 1 / (8 * σ2) with hc
  have hcpos : 0 < c := by positivity
  set C : ℝ := 1 + 2 * Real.exp (M ^ 2 / (2 * σ2)) with hCdef
  refine ⟨c, C, hcpos, by positivity, fun t z θ hθ => ?_⟩
  rcases V₀.eq_empty_or_nonempty with hV | hVne
  · have e : (fun ω => ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (c * coarseIncr P W t z θ v ω ^ 2))) =
        fun _ => 0 := by
      funext ω; simp [hV]
    rw [e, lintegral_zero]
    exact bot_le
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨⟨_, subset_closure hVne.some_mem⟩⟩
  set X : K → Ω → ℝ := fun v ω => coarseIncr P W t z θ v ω with hXdef
  have hX : IsGaussianProcess X P := isGaussianProcess_coarseIncr hW t z θ (fun v : K => (v : Rd d))
  have h0 : ∀ v, ∫ ω, X v ω ∂P = 0 := fun v => integral_coarseIncr hW t z θ v
  have hcX : ∀ ω, Continuous fun v => X v ω := fun ω =>
    (continuous_coarseIncr t z θ ω).comp continuous_subtype_val
  -- the chaining bound for finite families (`X` and `-X`)
  have hcoord : ∀ v v' : K, bandL d * ‖(v : Rd d) - v'‖ ^ 2 ≤
      Lc ^ 2 * ‖WithLp.ofLp (v : Rd d) - WithLp.ofLp (v' : Rd d)‖ := by
    intro v v'
    rw [hLc, Real.sq_sqrt (by positivity)]
    set q := WithLp.ofLp (v : Rd d) - WithLp.ofLp (v' : Rd d)
    have h1 : ‖(v : Rd d) - v'‖ ^ 2 ≤ d * ‖q‖ ^ 2 := by
      have := HigherDimLFPP.norm_toLp_sq_le_dim_mul (d := d) q
      simpa [q] using this
    have h2 : ‖q‖ ≤ a := (HigherDimLFPP.Osc.norm_ofLp_sub_le _ _).trans (hdiam _ v.2 _ v'.2)
    have h3 : ‖q‖ ^ 2 ≤ a * ‖q‖ := by nlinarith [norm_nonneg q]
    calc bandL d * ‖(v : Rd d) - v'‖ ^ 2 ≤ bandL d * (d * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ bandL d * (d * (a * ‖q‖)) := by gcongr
      _ = bandL d * d * a * ‖q‖ := by ring
  have hchain : ∀ Y : K → Ω → ℝ, IsGaussianProcess Y P → (∀ v, ∫ ω, Y v ω ∂P = 0) →
      (∀ v v' : K, ∫ ω, (Y v ω - Y v' ω) ^ 2 ∂P ≤ bandL d * ‖(v : Rd d) - v'‖ ^ 2) →
      ∀ (n : ℕ) (s : Fin (n + 1) → K), ∫ ω, ⨆ i, Y (s i) ω ∂P ≤ M := by
    intro Y hY hY0 hYinc n s
    have h := LQGMetric.SupTail.integral_iSup_family_le hY hY0 (n := n + 1) (d := d) (Nat.succ_pos n) s
      (fun v => WithLp.ofLp (v : Rd d)) (L := Lc) (a := a) (Real.sqrt_nonneg _)
      (fun i j => (HigherDimLFPP.Osc.norm_ofLp_sub_le _ _).trans (hdiam _ (s i).2 _ (s j).2))
      (fun i j => (hYinc _ _).trans (hcoord _ _))
    simpa only [hM] using h
  have hXinc : ∀ v v' : K, ∫ ω, (X v ω - X v' ω) ^ 2 ∂P ≤ bandL d * ‖(v : Rd d) - v'‖ ^ 2 :=
    fun v v' => integral_coarseIncr_sub_sq_le hW t z hθ v v'
  have hnX : IsGaussianProcess (fun v ω => -X v ω) P := LQGMetric.SupTail.isGaussianProcess_neg hX
  have hnX0 : ∀ v, ∫ ω, -X v ω ∂P = 0 := fun v => by rw [integral_neg, h0, neg_zero]
  have hnXinc : ∀ v v' : K, ∫ ω, (-X v ω - -X v' ω) ^ 2 ∂P ≤ bandL d * ‖(v : Rd d) - v'‖ ^ 2 := by
    intro v v'
    have e : ∀ ω, (-X v ω - -X v' ω) ^ 2 = (X v ω - X v' ω) ^ 2 := fun ω => by ring
    simp_rw [e]
    exact hXinc v v'
  obtain ⟨hint, hMX⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hX hcX (hchain X hX h0 hXinc)
  obtain ⟨hint', hMX'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hnX (fun ω => (hcX ω).neg)
    (hchain _ hnX hnX0 hnXinc)
  have hvar : ∀ v : K, Var[X v; P] ≤ (√σ2) ^ 2 := fun v => by
    rw [Real.sq_sqrt hσ2pos.le]
    refine (variance_coarseIncr_le hW t z hθ v).trans ?_
    have := hRK v v.2
    have : ‖(v : Rd d)‖ ^ 2 ≤ R' ^ 2 := by gcongr
    nlinarith
  -- the supremum of `|X|`
  set S : Ω → ℝ := fun ω => ⨆ v, |X v ω| with hSdef
  have hbdd : ∀ ω, BddAbove (range fun v => |X v ω|) := fun ω =>
    (isCompact_range (continuous_abs.comp (hcX ω))).bddAbove
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω =>
    (abs_nonneg _).trans (le_ciSup (hbdd ω) (Classical.arbitrary K))
  have hSm : Measurable S := by
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
    have e : S = fun ω => ⨆ k, |X (u k) ω| := funext fun ω =>
      LQGMetric.SupTail.iSup_eq_iSup_seq (X := fun v ω => |X v ω|) (fun ω => continuous_abs.comp (hcX ω)) hu ω
    rw [e]
    exact Measurable.iSup fun k => (measurable_coarseIncr t z θ _).abs
  have htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | x ≤ S ω} ≤
      2 * Real.exp (M ^ 2 / (2 * σ2)) * Real.exp (-x ^ 2 / (2 * (2 * σ2))) := by
    intro x hx
    have h := LQGMetric.SupTail.tail_iSup_abs_le_gaussian hX h0 hcX hint hint' hMX hMX' hvar hx
    rwa [Real.sq_sqrt hσ2pos.le] at h
  -- layer cake for `S²`
  have hY := LQGMetric.DDDF.lintegral_exp_le_of_tail (P := P) (X := fun ω => S ω ^ 2)
    (fun ω => sq_nonneg _) (hSm.pow_const 2).aemeasurable (l := c) (x₀ := 0)
    (B := 2 * c * Real.exp (M ^ 2 / (2 * σ2))) (κ := c) hcpos le_rfl hcpos (by positivity) (fun x hx => ?_)
  · refine le_trans (lintegral_mono fun ω => iSup₂_le fun v hv => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hcpos.le))) (hY.trans (le_of_eq ?_))
    · have h1 : |X ⟨v, subset_closure hv⟩ ω| ≤ S ω := le_ciSup (hbdd ω) ⟨v, subset_closure hv⟩
      have h2 : coarseIncr P W t z θ v ω ^ 2 = |X ⟨v, subset_closure hv⟩ ω| ^ 2 := (sq_abs _).symm
      rw [h2]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · congr 1
      rw [hCdef, mul_zero, Real.exp_zero, neg_mul, mul_zero, neg_zero, Real.exp_zero, mul_one]
      field_simp
  · have hx0 : 0 ≤ x := hx.le
    have hset : {ω | x ≤ S ω ^ 2} = {ω | √x ≤ S ω} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor
      · intro h; exact Real.sqrt_le_sqrt h |>.trans_eq (Real.sqrt_sq (hS0 ω))
      · intro h; have := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2; rwa [Real.sq_sqrt hx0] at this
    rw [hset]
    have h := htail (√x) (Real.sqrt_nonneg x)
    rw [Real.sq_sqrt hx0] at h
    have e : c * Real.exp (c * x) * (2 * Real.exp (M ^ 2 / (2 * σ2)) * Real.exp (-x / (2 * (2 * σ2)))) =
        2 * c * Real.exp (M ^ 2 / (2 * σ2)) * Real.exp (-c * x) := by
      have h3 : Real.exp (c * x) * Real.exp (-x / (2 * (2 * σ2))) = Real.exp (-c * x) := by
        rw [← Real.exp_add]; congr 1; rw [hc]; field_simp; ring
      calc c * Real.exp (c * x) * (2 * Real.exp (M ^ 2 / (2 * σ2)) * Real.exp (-x / (2 * (2 * σ2))))
          = 2 * c * Real.exp (M ^ 2 / (2 * σ2)) * (Real.exp (c * x) * Real.exp (-x / (2 * (2 * σ2)))) := by ring
        _ = 2 * c * Real.exp (M ^ 2 / (2 * σ2)) * Real.exp (-c * x) := by rw [h3]
    rw [← e]
    exact mul_le_mul_of_nonneg_left h (by positivity)


/-- **(3.7), exponential moments**: for every `λ`, `E sup_{v∈V₀} exp(λ|X_t(z + θrv) − X_t(z)|/θ) ≤ C_λ`, uniformly in `t`,
`z`, `θ > 0`. -/
theorem exists_lintegral_exp_incr_le (hW : IsWhiteNoise P W) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
    (l : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (z : Rd d) (θ : ℝ), 0 < θ →
      ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (l * |coarseIncr P W t z θ v ω|)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_lintegral_exp_sq_incr_le hW hV₀
  refine ⟨Real.exp (l ^ 2 / (4 * c)) * C, by positivity, fun t z θ hθ => ?_⟩
  have hpt : ∀ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (l * |coarseIncr P W t z θ v ω|)) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 / (4 * c))) *
        ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (c * coarseIncr P W t z θ v ω ^ 2)) := by
    intro ω
    rw [ENNReal.mul_iSup]
    refine iSup_mono fun v => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_mono fun _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    set x := coarseIncr P W t z θ v ω
    have h1 : 0 ≤ c * (|x| - l / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have h2 : c * (|x| - l / (2 * c)) ^ 2 = c * |x| ^ 2 - l * |x| + l ^ 2 / (4 * c) := by
      field_simp; ring
    rw [sq_abs] at h2
    linarith
  calc ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (l * |coarseIncr P W t z θ v ω|)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l ^ 2 / (4 * c))) *
          ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (c * coarseIncr P W t z θ v ω ^ 2)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (l ^ 2 / (4 * c))) *
          ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (c * coarseIncr P W t z θ v ω ^ 2)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (l ^ 2 / (4 * c))) * ENNReal.ofReal C := mul_le_mul_right (h t z θ hθ) _
    _ = ENNReal.ofReal (Real.exp (l ^ 2 / (4 * c)) * C) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- **Oscillation (part B's I-A2)**: `E sup_{v, v' ∈ V₀} exp(λ|X_t(z + rv) − X_t(z + rv')|) ≤ C_λ` (`λ ≥ 0`), uniformly in
`t`, `z`. -/
theorem exists_lintegral_exp_osc_le (hW : IsWhiteNoise P W) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
    {l : ℝ} (hl : 0 ≤ l) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (z : Rd d),
      ∫⁻ ω, ⨆ v ∈ V₀, ⨆ v' ∈ V₀, ENNReal.ofReal (Real.exp (l *
        |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t (z + Real.exp (-t) • v') ω|)) ∂P ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_exp_incr_le hW hV₀ (2 * l)
  refine ⟨C, hC, fun t z => (lintegral_mono fun ω => ?_).trans (h t z 1 one_pos)⟩
  have hincr : ∀ v, coarseIncr P W t z 1 v ω =
      bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω := fun v => by
    simp only [coarseIncr, inv_one, one_mul]
  refine iSup₂_le fun v hv => iSup₂_le fun v' hv' => ?_
  have htri : |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t (z + Real.exp (-t) • v') ω| ≤
      |coarseIncr P W t z 1 v ω| + |coarseIncr P W t z 1 v' ω| := by
    rw [hincr, hincr]
    have := abs_sub_le (bandField P W t (z + Real.exp (-t) • v) ω) (bandField P W t z ω)
      (bandField P W t (z + Real.exp (-t) • v') ω)
    rwa [abs_sub_comm (bandField P W t z ω)] at this
  rcases le_total |coarseIncr P W t z 1 v' ω| |coarseIncr P W t z 1 v ω| with hle | hle
  · refine le_iSup₂_of_le v hv (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith
  · refine le_iSup₂_of_le v' hv' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith

/-! ## (3.8): the exact exponential moment of the coarse supremum -/

/-- **(3.8), exact**: for `t ≥ 0`, every real `b` and every sign `s = ±1`,
`E sup_{v ∈ V₀} e^{b s X_t(z + r v)} ≤ C_b e^{b² t/2}` (`= C_b r^{-b²/2}`, `r = e^{-t}`), uniformly in `z`. -/
theorem exists_lintegral_iSup_exp_le (hW : IsWhiteNoise P W) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
    (b s : ℝ) (hs : |s| = 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Rd d,
      ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (b * (s * bandField P W t (z + Real.exp (-t) • v) ω))) ∂P ≤
        ENNReal.ofReal (C * Real.exp (b ^ 2 * t / 2)) := by
  have hP := hW.isProbabilityMeasure
  have hH := isBandField_bandField hW
  obtain ⟨C, hC, hinc⟩ := exists_lintegral_exp_incr_le hW hV₀ |b|
  refine ⟨C, hC, fun t ht z => ?_⟩
  have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  -- the process `Z_y = s X_t(y)`
  set Z : Rd d → Ω → ℝ := fun y ω => s * bandField P W t y ω with hZdef
  have hZ : IsGaussianProcess Z P := by
    have h := ((hW.isGaussianProcess_comp fun y => bandT t y).congr fun y => (hH.ae_eq t y).symm).smul
      (fun _ => s)
    have e : Z = fun y ω => s • bandField P W t y ω := by funext y ω; simp only [hZdef, smul_eq_mul]
    rw [e]
    exact h
  have hZm : ∀ y, Measurable (Z y) := fun y => measurable_const.mul (hH.measurable t y)
  have hZc : ∀ y, P[Z y] = 0 := fun y => by
    simp only [hZdef]
    rw [integral_const_mul, hH.integral_eq_zero hW, mul_zero]
  have hcovZ : ∀ y y' : Rd d, cov[Z y, Z y'; P] = bandG t (y - y') := fun y y' => by
    simp only [hZdef]
    rw [covariance_const_mul_left, covariance_const_mul_right, hH.covariance_eq hW, min_self, ← mul_assoc,
      ← sq, hs2, one_mul]
  -- a countable dense set of the window `z + r V₀`
  obtain ⟨T₀, hT₀V, hT₀c, hV₀T₀⟩ := (TopologicalSpace.IsSeparable.of_separableSpace V₀).exists_countable_dense_subset
  set S : Set (Rd d) := (fun v => z + Real.exp (-t) • v) '' T₀ with hSdef
  have hS : S.Countable := hT₀c.image _
  have hcov : ∀ y ∈ S, cov[Z y, Z z; P] ≤ cov[Z z, Z z; P] := fun y _ => by
    rw [hcovZ, hcovZ, sub_self, ConformalDimension.Chaos.bandG_self ht]
    exact ConformalDimension.Chaos.bandG_le_self ht _
  have htilt := lintegral_iSup_exp_le_tilt hZ hZm hZc z hS hcov b
  rw [hcovZ, sub_self, ConformalDimension.Chaos.bandG_self ht] at htilt
  -- the window supremum is the supremum over `S`
  have hle1 : ∀ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (b * (s * bandField P W t (z + Real.exp (-t) • v) ω))) ≤
      ⨆ y ∈ S, ENNReal.ofReal (Real.exp (b * Z y ω)) := by
    intro ω
    set M := ⨆ y ∈ S, ENNReal.ofReal (Real.exp (b * Z y ω))
    have hF : Continuous fun v : Rd d =>
        ENNReal.ofReal (Real.exp (b * (s * bandField P W t (z + Real.exp (-t) • v) ω))) := by
      have hc := MinkowskiContent.Field.continuous_bandField (P := P) (W := W) ω
      refine ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.mul (hc.comp (continuous_const.prodMk ?_)))))
      fun_prop
    have hclosed : IsClosed {v : Rd d | ENNReal.ofReal (Real.exp (b * (s * bandField P W t
        (z + Real.exp (-t) • v) ω))) ≤ M} := isClosed_le hF continuous_const
    have hsub : T₀ ⊆ {v : Rd d | ENNReal.ofReal (Real.exp (b * (s * bandField P W t
        (z + Real.exp (-t) • v) ω))) ≤ M} := fun v hv =>
      le_iSup₂_of_le (f := fun y (_ : y ∈ S) => ENNReal.ofReal (Real.exp (b * Z y ω)))
        (z + Real.exp (-t) • v) ⟨v, hv, rfl⟩ le_rfl
    exact iSup₂_le fun v hv => closure_minimal hsub hclosed (hV₀T₀ hv)
  -- the centred supremum is bounded by the increments
  have hle2 : ∀ ω, ⨆ y ∈ S, ENNReal.ofReal (Real.exp (b * (Z y ω - Z z ω))) ≤
      ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (|b| * |coarseIncr P W t z 1 v ω|)) := by
    intro ω
    refine iSup₂_le fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := hy
    refine le_iSup₂_of_le v (hT₀V hv) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have e : Z (z + Real.exp (-t) • v) ω - Z z ω = s * coarseIncr P W t z 1 v ω := by
      simp only [hZdef, coarseIncr, inv_one, one_mul]; ring
    rw [e]
    calc b * (s * coarseIncr P W t z 1 v ω) ≤ |b * (s * coarseIncr P W t z 1 v ω)| := le_abs_self _
      _ = |b| * |coarseIncr P W t z 1 v ω| := by rw [abs_mul, abs_mul, hs, one_mul]
  calc ∫⁻ ω, ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (b * (s * bandField P W t (z + Real.exp (-t) • v) ω))) ∂P
      ≤ ∫⁻ ω, ⨆ y ∈ S, ENNReal.ofReal (Real.exp (b * Z y ω)) ∂P := lintegral_mono hle1
    _ ≤ ENNReal.ofReal (Real.exp (b ^ 2 * t / 2)) *
          ∫⁻ ω, ⨆ y ∈ S, ENNReal.ofReal (Real.exp (b * (Z y ω - Z z ω))) ∂P := htilt
    _ ≤ ENNReal.ofReal (Real.exp (b ^ 2 * t / 2)) * ENNReal.ofReal C :=
        mul_le_mul_right ((lintegral_mono hle2).trans (hinc t z 1 one_pos)) _
    _ = ENNReal.ofReal (C * Real.exp (b ^ 2 * t / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end Band

end MinkowskiContent.Coarse
