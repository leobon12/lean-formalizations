import LBMHigherDim.TimeChange.Spectral.Riesz
import LBMHigherDim.PCAF.Kato
import LBMHigherDim.PCAF.Potential
import LBMHigherDim.Brownian.Green

/-!
# Iterated Green kernels are eventually bounded (blueprint L2A, Lemma L2A.6)

For `µ ∈ 𝒦_pb` (a local power ball bound with exponent `a > d − 2`), `R > 0`, `ν = µ|_{B(0,R)}` and `G = G_R` (`greenBall`):

* `exists_greenBall_le_rz`: `G(x,y) ≤ C₀ |x−y|^{−β}` for `x ≠ y`, with `β = (a + d − 2)/2 ∈ (d−2, a)` (both `d = 2`, `d ≥ 3`);
* `gIter ν G j`: the `(j+1)`-fold kernel `G^{(j+1)}(x,y) = ∫ G(x,z) G^{(j)}(z,y) ν(dz)`;
* `exists_gIter_le`: some iterate is bounded on `ℝ^d × ℝ^d` (Lemma L2A.6(d)): the exponent drops by `a' − β` at each step,
  with `a' ∈ (β, a]` chosen so that it never hits `a'` exactly (Riesz dichotomy, `Riesz.lean`);
* `exists_lintegral_greenBall_le`: `g_R[ν] = ∫ G(·,y) ν(dy)` is bounded (the constant `M_R`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The iterated kernels: `gIter ν G 0 = G`, `gIter ν G (j+1) x y = ∫ G(x,z) gIter j (z,y) ν(dz)`. -/
noncomputable def gIter (ν : Measure (Euc d)) (G : Euc d → Euc d → ℝ≥0∞) : ℕ → Euc d → Euc d → ℝ≥0∞
  | 0 => G
  | j + 1 => fun x y => ∫⁻ z, G x z * gIter ν G j z y ∂ν

theorem measurable_gIter (ν : Measure (Euc d)) [SFinite ν] {G : Euc d → Euc d → ℝ≥0∞}
    (hG : Measurable fun q : Euc d × Euc d => G q.1 q.2) (j : ℕ) :
    Measurable fun q : Euc d × Euc d => gIter ν G j q.1 q.2 := by
  induction j with
  | zero => exact hG
  | succ j ih =>
    have h : Measurable fun p : (Euc d × Euc d) × Euc d => G p.1.1 p.2 * gIter ν G j p.2 p.1.2 :=
      (hG.comp (measurable_fst.fst.prodMk measurable_snd)).mul (ih.comp (measurable_snd.prodMk measurable_fst.snd))
    exact h.lintegral_prod_right'

/-- Lowering the exponent of a global power bound of a finite measure. -/
theorem GlobalDecay.mono_exp {σ : Measure (Euc d)} [IsFiniteMeasure σ] {A s s' : ℝ} (h : GlobalDecay σ A s)
    (hA : 0 ≤ A) (hs' : 0 ≤ s') (hss : s' ≤ s) : GlobalDecay σ (max A (σ univ).toReal) s' := by
  intro z r hr
  rcases le_or_gt r 1 with h1 | h1
  · refine (h z r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hr h1 hss) (by positivity)
      (le_max_of_le_left hA)
  · calc σ (ball z r) ≤ σ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (σ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (max A (σ univ).toReal * r ^ s') := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 1 ≤ r ^ s' := Real.one_le_rpow h1.le hs'
          nlinarith [le_max_right A (σ univ).toReal, ENNReal.toReal_nonneg (a := σ univ)]

theorem measurable_rz_left (e : ℝ) (y : Euc d) : Measurable fun z : Euc d => rz e z y := by
  have h1 : Measurable fun z : Euc d => ‖z - y‖ := (continuous_id.sub continuous_const).norm.measurable
  have h2 : Measurable fun z : Euc d => ‖z - y‖ ^ (-e) := h1.pow_const _
  exact h2.ennreal_ofReal

/-- **Lemma L2A.6(a)**: `G_R(x,y) ≤ C₀ |x−y|^{−β}` for `x ≠ y`, any `β > d − 2` (`d = 2` included). -/
theorem exists_greenBall_le_rz (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ : (d : ℝ) - 2 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Euc d, x ≠ y → greenBall d R x y ≤ ENNReal.ofReal C * rz β x y := by
  obtain ⟨C, hC0, hC⟩ := exists_greenBall_le hd hR
  have hη : 0 < β - ((d : ℝ) - 2) := by linarith
  have hβ0 : 0 < β := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                         linarith
  refine ⟨C * ((1 + 1 / (β - ((d : ℝ) - 2))) + (2 * R) ^ β), by positivity, fun x y hxy => ?_⟩
  by_cases hin : x ∈ ball (0 : Euc d) R ∧ y ∈ ball (0 : Euc d) R
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hr2 : ‖x - y‖ ≤ 2 * R := by
      have h1 := hin.1; have h2 := hin.2
      rw [mem_ball, dist_zero_right] at h1 h2
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have hprof := PCAF.greenProfile_le hd hη hr.le
    rw [show (d : ℝ) - 2 + (β - ((d : ℝ) - 2)) = β by ring] at hprof
    have h1 : (1 : ℝ) ≤ (2 * R) ^ β * ‖x - y‖ ^ (-β) := by
      rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hr.le hr2 hβ0.le
    refine (hC x y hxy).trans ?_
    rw [rz, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : 0 ≤ ‖x - y‖ ^ (-β) := by positivity
    calc C * greenProfile d ‖x - y‖ ≤ C * ((1 + 1 / (β - ((d : ℝ) - 2))) * ‖x - y‖ ^ (-β) + 1) :=
          mul_le_mul_of_nonneg_left hprof hC0
      _ ≤ C * ((1 + 1 / (β - ((d : ℝ) - 2))) * ‖x - y‖ ^ (-β) + (2 * R) ^ β * ‖x - y‖ ^ (-β)) := by gcongr
      _ = C * ((1 + 1 / (β - ((d : ℝ) - 2))) + (2 * R) ^ β) * ‖x - y‖ ^ (-β) := by ring
  · rw [greenBall_of_not_mem hin]; exact bot_le

/-- The local power bound of `µ ∈ 𝒦_pb` gives a global power bound of `µ|_{B(0,R)}`. -/
theorem exists_globalDecay (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) {R : ℝ} (hR : 0 < R) :
    ∃ a A : ℝ, (d : ℝ) - 2 < a ∧ 0 ≤ A ∧ GlobalDecay (μ.restrict (ball 0 R)) A a := by
  obtain ⟨hlf, a, hda, ha⟩ := hμ
  have ha0 : 0 ≤ a := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨A, hA, hdec⟩ := PCAF.hasDecayBound_restrict ha0 ha hR
  refine ⟨a, A, hda, hA, fun z r hr => ?_⟩
  have := hdec z r hr
  rw [show (d : ℝ) - ((d : ℝ) - a) = a by ring] at this
  exact (Measure.restrict_mono ball_subset_closedBall le_rfl _).trans this

section Iter

variable {ν : Measure (Euc d)} {G : Euc d → Euc d → ℝ≥0∞} {A s β : ℝ}

/-- One convolution step in the supercritical regime. -/
theorem gIter_succ_le_of_gt (h : GlobalDecay ν A s) (hA : 0 ≤ A) (hs : 0 < s) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hG : ∀ x y, x ≠ y → G x y ≤ ENNReal.ofReal C₀ * rz β x y) (hβ0 : 0 ≤ β) (hβ : β < s) {j : ℕ} {C e : ℝ}
    (hC : 0 ≤ C) (hj : ∀ x y, x ≠ y → gIter ν G j x y ≤ ENNReal.ofReal C * rz e x y) (he0 : 0 ≤ e) (he : e < s)
    (hβe : s < β + e) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x y, x ≠ y → gIter ν G (j + 1) x y ≤ ENNReal.ofReal C' * rz (β + e - s) x y := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lintegral_rz_mul_rz_le_of_gt h hA hs hβ0 hβ he0 he hβe
  refine ⟨C₀ * C * C₁, by positivity, fun x y hxy => ?_⟩
  have hm : Measurable fun z => rz β x z * rz e z y := (measurable_rz_right β x).mul (measurable_rz_left e y)
  calc gIter ν G (j + 1) x y = ∫⁻ z, G x z * gIter ν G j z y ∂ν := rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal C₀ * ENNReal.ofReal C * (rz β x z * rz e z y) ∂ν := by
        refine lintegral_mono_ae ((ae_ne_ne h hs x y).mono fun z hz => ?_)
        calc G x z * gIter ν G j z y ≤ (ENNReal.ofReal C₀ * rz β x z) * (ENNReal.ofReal C * rz e z y) :=
              mul_le_mul' (hG x z (Ne.symm hz.1)) (hj z y hz.2)
          _ = _ := by ring
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal C * ∫⁻ z, rz β x z * rz e z y ∂ν := lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal C * (ENNReal.ofReal C₁ * rz (β + e - s) x y) := by
        gcongr; exact hC₁ x y hxy
    _ = ENNReal.ofReal (C₀ * C * C₁) * rz (β + e - s) x y := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₀]
        ring

/-- The last convolution step in the subcritical regime gives a bounded kernel. -/
theorem gIter_succ_le_of_lt (h : GlobalDecay ν A s) (hA : 0 ≤ A) (hs : 0 < s) [IsFiniteMeasure ν] {C₀ : ℝ}
    (hG : ∀ x y, x ≠ y → G x y ≤ ENNReal.ofReal C₀ * rz β x y) (hβ0 : 0 ≤ β) {j : ℕ} {C e : ℝ}
    (hj : ∀ x y, x ≠ y → gIter ν G j x y ≤ ENNReal.ofReal C * rz e x y) (he0 : 0 ≤ e) (hβe : β + e < s) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x y, gIter ν G (j + 1) x y ≤ K := by
  obtain ⟨K₁, hK₁, hK₁b⟩ := exists_lintegral_rz_mul_rz_le_of_lt h hA hs hβ0 he0 hβe
  refine ⟨ENNReal.ofReal C₀ * ENNReal.ofReal C * K₁,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hK₁, fun x y => ?_⟩
  have hm : Measurable fun z => rz β x z * rz e z y := (measurable_rz_right β x).mul (measurable_rz_left e y)
  calc gIter ν G (j + 1) x y = ∫⁻ z, G x z * gIter ν G j z y ∂ν := rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal C₀ * ENNReal.ofReal C * (rz β x z * rz e z y) ∂ν := by
        refine lintegral_mono_ae ((ae_ne_ne h hs x y).mono fun z hz => ?_)
        calc G x z * gIter ν G j z y ≤ (ENNReal.ofReal C₀ * rz β x z) * (ENNReal.ofReal C * rz e z y) :=
              mul_le_mul' (hG x z (Ne.symm hz.1)) (hj z y hz.2)
          _ = _ := by ring
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal C * ∫⁻ z, rz β x z * rz e z y ∂ν := lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal C * K₁ := by gcongr; exact hK₁b x y

end Iter

theorem isFiniteMeasure_restrict_ball {μ : Measure (Euc d)} [IsLocallyFiniteMeasure μ] (R : ℝ) :
    IsFiniteMeasure (μ.restrict (ball (0 : Euc d) R)) :=
  isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := μ)).ne

/-- **Lemma L2A.6(d)**: some iterated Green kernel `G_R^{(k+1)}` is bounded on `ℝ^d × ℝ^d`. -/
theorem exists_gIter_le (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) {R : ℝ} (hR : 0 < R) :
    ∃ k : ℕ, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x y, gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y ≤ K := by
  obtain ⟨a, A, hda, hA, hdec⟩ := exists_globalDecay hd hμ hR
  haveI := hμ.1
  haveI := isFiniteMeasure_restrict_ball (μ := μ) R
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set β : ℝ := (a + ((d : ℝ) - 2)) / 2 with hβdef
  have hβd : (d : ℝ) - 2 < β := by rw [hβdef]; linarith
  have hβa : β < a := by rw [hβdef]; linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (β / (a - β))
  have hN' : β ≤ N * (a - β) := by rwa [div_le_iff₀ (by linarith)] at hN
  set δ : ℝ := 2 * β / (2 * N + 1) with hδdef
  have h2N : (0 : ℝ) < 2 * N + 1 := by positivity
  have hδ : δ * (2 * N + 1) = 2 * β := by rw [hδdef]; field_simp
  have hδ0 : 0 < δ := by positivity
  set s : ℝ := β + δ with hsdef
  have hsa : s ≤ a := by
    have : δ * (2 * N + 1) ≤ (a - β) * (2 * N + 1) := by nlinarith
    have := le_of_mul_le_mul_right this h2N
    linarith
  have hs0 : 0 < s := by linarith
  have hdec' := GlobalDecay.mono_exp hdec hA hs0.le hsa
  have hA' : 0 ≤ max A ((μ.restrict (ball 0 R)) univ).toReal := le_max_of_le_left hA
  obtain ⟨C₀, hC₀, hG⟩ := exists_greenBall_le_rz hd hR hβd
  have key : ∀ j : ℕ, j ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, x ≠ y →
      gIter (μ.restrict (ball 0 R)) (greenBall d R) j x y ≤ ENNReal.ofReal C * rz (β - j * δ) x y := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨C₀, hC₀, fun x y hxy => ?_⟩
      simp only [CharP.cast_eq_zero, zero_mul, sub_zero]
      exact hG x y hxy
    | succ j ih =>
      intro hj
      have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      obtain ⟨C, hC, hCj⟩ := ih (by omega)
      have he0 : 0 ≤ β - j * δ := by nlinarith
      obtain ⟨C', hC', h'⟩ := gIter_succ_le_of_gt hdec' hA' hs0 hC₀ hG hβ0.le (by linarith) hC hCj he0
        (by nlinarith) (by nlinarith)
      refine ⟨C', hC', fun x y hxy => (h' x y hxy).trans (le_of_eq ?_)⟩
      congr 2
      push_cast
      ring
  obtain ⟨C, hC, hCN⟩ := key N le_rfl
  have hNle : (N : ℝ) * δ ≤ β := by nlinarith
  obtain ⟨K, hK, hKb⟩ := gIter_succ_le_of_lt hdec' hA' hs0 hG hβ0.le hCN (by nlinarith) (by nlinarith)
  exact ⟨N + 1, K, hK, hKb⟩

/-- **The constant `M_R`**: `g_R[µ|_{B(0,R)}](x) = ∫ G_R(x,y) µ(dy) ≤ M_R` for every `x` (Lemmas L2.5, L2.7(i)). -/
theorem exists_lintegral_greenBall_le (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x, ∫⁻ y, greenBall d R x y ∂(μ.restrict (ball 0 R)) ≤ M := by
  obtain ⟨a, A, hda, hA, hdec⟩ := exists_globalDecay hd hμ hR
  haveI := hμ.1
  haveI := isFiniteMeasure_restrict_ball (μ := μ) R
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set β : ℝ := (a + ((d : ℝ) - 2)) / 2 with hβdef
  have hβd : (d : ℝ) - 2 < β := by rw [hβdef]; linarith
  have hβa : β < a := by rw [hβdef]; linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨C₀, hC₀, hG⟩ := exists_greenBall_le_rz hd hR hβd
  obtain ⟨K, hK, hKb⟩ := exists_lintegral_rz_le hdec hA (by linarith) hβ0.le hβa
  refine ⟨ENNReal.ofReal C₀ * K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK, fun x => ?_⟩
  calc ∫⁻ y, greenBall d R x y ∂(μ.restrict (ball 0 R)) ≤ ∫⁻ y, ENNReal.ofReal C₀ * rz β x y ∂(μ.restrict (ball 0 R)) :=
        lintegral_mono_ae ((ae_ne_ne hdec (by linarith) x x).mono fun y hy => hG x y (Ne.symm hy.1))
    _ = ENNReal.ofReal C₀ * ∫⁻ y, rz β x y ∂(μ.restrict (ball 0 R)) := lintegral_const_mul _ (measurable_rz_right β x)
    _ ≤ ENNReal.ofReal C₀ * K := by gcongr; exact hKb x

/-! ### The Green kernel and its powers -/

/-- The killed Green kernel `G^R(x, dy) = G_R(x,y) µ|_{B(0,R)}(dy)` (Lemma L2A.4, right side). -/
noncomputable def greenKernel (μ : Measure (Euc d)) [SFinite μ] (R : ℝ) : Kernel (Euc d) (Euc d) :=
  Kernel.withDensity (Kernel.const (Euc d) (μ.restrict (ball 0 R))) fun x y => greenBall d R x y

theorem lintegral_greenKernel (μ : Measure (Euc d)) [SFinite μ] (R : ℝ) {h : Euc d → ℝ≥0∞} (hh : Measurable h)
    (x : Euc d) : ∫⁻ y, h y ∂greenKernel μ R x = ∫⁻ y, greenBall d R x y * h y ∂(μ.restrict (ball 0 R)) := by
  rw [greenKernel, Kernel.withDensity_apply _ (PCAF.measurable_greenBall R), Kernel.const_apply,
    lintegral_withDensity_eq_lintegral_mul _ (PCAF.measurable_greenBall_right R x) hh]
  rfl

/-- `G^{k+1}(x, dy) = G_R^{(k+1)}(x,y) µ(dy)` (Lemma L2A.6(e2)). -/
theorem lintegral_greenKernel_pow (μ : Measure (Euc d)) [SFinite μ] (R : ℝ) (j : ℕ) {h : Euc d → ℝ≥0∞}
    (hh : Measurable h) (x : Euc d) :
    ∫⁻ y, h y ∂((greenKernel μ R) ^ (j + 1)) x =
      ∫⁻ y, gIter (μ.restrict (ball 0 R)) (greenBall d R) j x y * h y ∂(μ.restrict (ball 0 R)) := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, pow_one, lintegral_greenKernel μ R hh]
    rfl
  | succ j ih =>
    have hν : SFinite (μ.restrict (ball (0 : Euc d) R)) := inferInstance
    have hgm := measurable_gIter (μ.restrict (ball (0 : Euc d) R)) (PCAF.measurable_greenBall (d := d) R) j
    have hin : Measurable fun z => ∫⁻ y, gIter (μ.restrict (ball 0 R)) (greenBall d R) j z y * h y
        ∂(μ.restrict (ball 0 R)) :=
      (hgm.mul (hh.comp measurable_snd)).lintegral_prod_right'
    rw [pow_succ]
    show ∫⁻ y, h y ∂((greenKernel μ R ^ (j + 1)) ∘ₖ greenKernel μ R) x = _
    rw [Kernel.lintegral_comp _ _ _ hh]
    simp_rw [ih]
    rw [lintegral_greenKernel μ R hin]
    have hm : Measurable (Function.uncurry fun (z y : Euc d) =>
        greenBall d R x z * (gIter (μ.restrict (ball 0 R)) (greenBall d R) j z y * h y)) := by
      have h1 : Measurable fun q : Euc d × Euc d => greenBall d R x q.1 :=
        ((PCAF.measurable_greenBall R).comp (measurable_const.prodMk measurable_id)).comp measurable_fst
      exact h1.mul (hgm.mul (hh.comp measurable_snd))
    have e1 : ∀ z, greenBall d R x z * ∫⁻ y, gIter (μ.restrict (ball 0 R)) (greenBall d R) j z y * h y
        ∂(μ.restrict (ball 0 R)) = ∫⁻ y, greenBall d R x z * (gIter (μ.restrict (ball 0 R)) (greenBall d R) j z y * h y)
        ∂(μ.restrict (ball 0 R)) := fun z =>
      (lintegral_const_mul _ ((hgm.comp (measurable_const.prodMk measurable_id)).mul hh)).symm
    simp_rw [e1]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y => ?_
    show _ = (∫⁻ z, greenBall d R x z * gIter (μ.restrict (ball 0 R)) (greenBall d R) j z y ∂(μ.restrict (ball 0 R))) * h y
    have hm2 : Measurable fun z => greenBall d R x z * gIter (μ.restrict (ball 0 R)) (greenBall d R) j z y :=
      (PCAF.measurable_greenBall_right R x).mul (hgm.comp (measurable_id.prodMk measurable_const))
    rw [← lintegral_mul_const _ hm2]
    refine lintegral_congr fun z => ?_
    ring

end LBMHigherDim.Spectral
