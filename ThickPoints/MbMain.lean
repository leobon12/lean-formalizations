import ThickPoints.MbFreeze
import ThickPoints.MbIndep
import ThickPoints.MbGauss
import ThickPoints.HaGauss
import Mathlib

/-!
# Step H8 (two starting points), part 3: one step and the induction

* `one_step_fixed`: two fixed points; the `m`-th moment of `|y-y'| + 2θℓ_i|g_i(y) - g_i(y')|/√m` is at most `|y-y'|^m e^{Λm}`, `Λ = 4θ²M² + 1/2`.
* `dist_succ_le`: `|X_{n+1} - X'_{n+1}| ≤ |X_n - X'_n| + 2θℓ_n|g_n(X_n) - g_n(X'_n)|/√m`.
* `moment_walk`: the bound for one system; `main_H8_of`: H8 from H3; `main_H8`: H8.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mb

open ThickPoints.RT7

variable {d m : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem ell_pos {J : ℕ} {ℓ₀ : ℝ} (h : 0 < ℓ₀) (i : ℕ) : 0 < ell J ℓ₀ i := by unfold ell; positivity

theorem one_step_fixed (h3 : RT7.StH3) (hm : 1 ≤ m) {P : Measure Ω} {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M θ : ℝ} {Z : ℕ → Space d → Ω → ℝ}
    {g : ℕ → Space d → Ω → Space m} (hl : 0 < ℓ₀) (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hB : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (y y' : Space d) :
    ∫⁻ ω, ENNReal.ofReal ((‖y - y'‖ + 2 * θ * ell J ℓ₀ i * ‖g i y ω - g i y' ω‖ / √m) ^ m) ∂P ≤ ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * M ^ 2 + 1 / 2) * m) * ‖y - y'‖ ^ m) := by
  have hm0 : m ≠ 0 := by omega
  rcases eq_or_ne y y' with rfl | hy
  · simp [hm0]
  have hr : 0 < ‖y - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hli := ell_pos (J := J) hl i
  set r := ‖y - y'‖ with hrdef
  set l := ell J ℓ₀ i with hldef
  obtain ⟨hG, h0⟩ := gauss_diff hB i y y'
  have hU : HasGaussianLaw (fun ω => (l / r) • (g i y ω - g i y' ω)) P := hG.fun_smul (l / r)
  have hUm : Measurable fun ω => (l / r) • (g i y ω - g i y' ω) := by
    have h1 : Measurable fun ω => g i y ω - g i y' ω := (hB.measG i y).sub (hB.measG i y')
    exact h1.const_smul (l / r)
  have hU0 : ∀ t : Space m, ∫ ω, ⟪t, (l / r) • (g i y ω - g i y' ω)⟫ ∂P = 0 := fun t => by
    rw [integral_inner hU.integrable, integral_smul, h0, smul_zero, inner_zero_right]
  have hV : ∀ t : Space m, Var[fun ω => ⟪t, (l / r) • (g i y ω - g i y' ω)⟫; P] ≤ M ^ 2 * ‖t‖ ^ 2 := fun t => by
    simp only [inner_smul_right]
    rw [variance_const_mul]
    calc _ ≤ (l / r) ^ 2 * (M * ‖t‖ * r / l) ^ 2 := mul_le_mul_of_nonneg_left (hB.incr i y y' t) (sq_nonneg _)
      _ = _ := by field_simp
  have := hG.isProbabilityMeasure
  have hle := (h3 m Ω P _ M hUm hM hU hU0 hV).2.2 θ hθ
  have he : ∀ ω, (r + 2 * θ * l * ‖g i y ω - g i y' ω‖ / √m) ^ m = r ^ m * (1 + 2 * θ * ‖(l / r) • (g i y ω - g i y' ω)‖ / √m) ^ m := fun ω => by
    rw [← mul_pow, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 1
    field_simp
  have hrm : (0 : ℝ) ≤ r ^ m := by positivity
  simp only [he, ENNReal.ofReal_mul hrm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (Real.exp _), ENNReal.ofReal_mul hrm]
  exact mul_le_mul_right hle _

omit mΩ in
theorem dist_succ_le (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) {ℓ₀ θ : ℝ} (hl : 0 < ℓ₀) (hθ : 0 ≤ θ) (g : ℕ → Space d → Ω → Space m) (x x' : Space d) (ω : Ω) (n : ℕ) :
    ‖walk j J ℓ₀ θ g x ω (n + 1) - walk j J ℓ₀ θ g x' ω (n + 1)‖ ≤ ‖walk j J ℓ₀ θ g x ω n - walk j J ℓ₀ θ g x' ω n‖ +
      2 * θ * ell J ℓ₀ n * ‖g n (walk j J ℓ₀ θ g x ω n) ω - g n (walk j J ℓ₀ θ g x' ω n) ω‖ / √m := by
  have hli := ell_pos (J := J) hl n
  simp only [walk]
  set y := walk j J ℓ₀ θ g x ω n
  set y' := walk j J ℓ₀ θ g x' ω n
  have e : ∀ u u' : Space m, (y + (θ * ell J ℓ₀ n) • j u) - (y' + (θ * ell J ℓ₀ n) • j u') = (y - y') + (θ * ell J ℓ₀ n) • j (u - u') := fun u u' => by
    rw [map_sub]; module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, j.norm_map, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_phi_sub_le _ _) (by positivity)).trans (le_of_eq ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- The bound of one step is jointly measurable in the two points and the environment. -/
theorem measurable_env {a : Space d → Ω → Space m} (hc : ∀ ω, Continuous fun y => a y ω) (ha : ∀ y, Measurable (a y)) (c : ℝ) :
    Measurable fun p : (Space d × Space d) × Ω => ENNReal.ofReal ((‖p.1.1 - p.1.2‖ + c * ‖a p.1.1 p.2 - a p.1.2 p.2‖ / √m) ^ m) := by
  have h : Measurable (Function.uncurry a) := measurable_uncurry_of_continuous_of_measurable hc ha
  have h1 : Measurable fun p : (Space d × Space d) × Ω => a p.1.1 p.2 := h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : (Space d × Space d) × Ω => a p.1.2 p.2 := h.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  fun_prop

/-- One step of the induction. -/
theorem one_step (h3 : RT7.StH3) (hm : 1 ≤ m) {P : Measure Ω} [IsProbabilityMeasure P] {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M θ : ℝ} {Z : ℕ → Space d → Ω → ℝ}
    {g : ℕ → Space d → Ω → Space m} (hl : 0 < ℓ₀) (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hB : BandSystem P j J ℓ₀ σ M Z g) (x x' : Space d) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖walk j J ℓ₀ θ g x ω (n + 1) - walk j J ℓ₀ θ g x' ω (n + 1)‖ ^ m) ∂P ≤
      ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * M ^ 2 + 1 / 2) * m)) * ∫⁻ ω, ENNReal.ofReal (‖walk j J ℓ₀ θ g x ω n - walk j J ℓ₀ θ g x' ω n‖ ^ m) ∂P := by
  have hli := ell_pos (J := J) hl n
  let V : Ω → Space d × Space d := fun ω => (walk j J ℓ₀ θ g x ω n, walk j J ℓ₀ θ g x' ω n)
  let F : (Space d × Space d) × Ω → ℝ≥0∞ := fun p => ENNReal.ofReal ((‖p.1.1 - p.1.2‖ + 2 * θ * ell J ℓ₀ n * ‖g n p.1.1 p.2 - g n p.1.2 p.2‖ / √m) ^ m)
  have hVs : Measurable[sig g (Iio n)] V :=
    Measurable.prodMk (measurable_walk j J ℓ₀ θ g hB.contG x n n le_rfl) (measurable_walk j J ℓ₀ θ g hB.contG x' n n le_rfl)
  have hV : Measurable V := hVs.mono (sig_le hB _) le_rfl
  have hi : Indep (MeasurableSpace.comap V inferInstance) (sig g {n}) P :=
    indep_of_indep_of_le_left (indep_sig hB (by simp)) hVs.comap_le
  have hF : @Measurable _ _ (@Prod.instMeasurableSpace (Space d × Space d) Ω _ (sig g {n})) _ F :=
    @measurable_env d m Ω (sig g {n}) (g n) (hB.contG n) (measurable_sig g (mem_singleton n)) (2 * θ * ell J ℓ₀ n)
  calc _ ≤ ∫⁻ ω, F (V ω, ω) ∂P := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (dist_succ_le j J hl hθ g x x' ω n) m)
    _ = ∫⁻ ω, ∫⁻ ω', F (V ω, ω') ∂P ∂P := lintegral_freeze hV (sig_le hB _) hi hF
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * M ^ 2 + 1 / 2) * m)) * ENNReal.ofReal (‖walk j J ℓ₀ θ g x ω n - walk j J ℓ₀ θ g x' ω n‖ ^ m) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact one_step_fixed h3 hm hl hM hθ hB n _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **H8 from H3**; only `ℓ₀ > 0`, `M ≥ 0`, `θ ≥ 0` are used. -/
theorem moment_walk (h3 : RT7.StH3) (hm : 1 ≤ m) {P : Measure Ω} [IsProbabilityMeasure P] {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M θ : ℝ} {Z : ℕ → Space d → Ω → ℝ}
    {g : ℕ → Space d → Ω → Space m} (hl : 0 < ℓ₀) (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hB : BandSystem P j J ℓ₀ σ M Z g) (x x' : Space d) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖walk j J ℓ₀ θ g x ω n - walk j J ℓ₀ θ g x' ω n‖ ^ m) ∂P ≤ ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * M ^ 2 + 1 / 2) * m * n) * ‖x - x'‖ ^ m) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    refine (one_step h3 hm hl hM hθ hB x x' n).trans ((mul_le_mul_right ih _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf

theorem main_H8_of (h3 : RT7.StH3) : RT7.StH8 := by
  intro d m hm Ω _ P _ j J ℓ₀ σ M θ Z g hl _ hM hθ hB x x' n
  exact moment_walk h3 hm hl hM.le hθ.le hB x x' n

/-- **H8.** Two starting points: the `m`-th moment of the distance grows at most by an absolute factor to the power `m` in each step. -/
theorem main_H8 : RT7.StH8 := main_H8_of Ha.main_H3

end ThickPoints.Mb
