import MinkowskiContent.Moments.Hull
import MinkowskiContent.Moments.Chain
import MinkowskiContent.Field.MetricScaling
import ConformalDimension.BallMass.Tails
import GMCTilings.GMC.BallNeg
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Metric.WeylAxioms

/-!
# Point-distance moments at unit scale: (4.6) (blueprint A §A4.6; packet MA-3)

Source: [MC] §4.3, (4.6): for a bounded connected open `U`, `u, v ∈ U` and `0 < s < 2Q/ξ`, `E[D_h(u, v; U)^s] < ∞`.
Blueprint `blueprint/A.md` §A4.6 (route **[CHANGED]**: ConformalDimension's `MetricTails` replace the paper's §4.2
percolation construction).

* `lintegral_ofReal_sNorm_rpow_le`: `E 𝔰_ρ(z)^λ ≤ e^{(λξ)² K_z/2} ρ^{λξQ − (λξ)²/2}` for a normalized LGF, every real `λ`,
  `ρ ∈ (0, 1]` (`𝔰_ρ(z) = ρ^{ξQ} e^{ξ h_ρ(z)}`, GMCTilings' Gaussian bound for sphere averages).
* `exists_ptCost_dominator` (one point, normalized LGF): `ptCost (D h) z ρ₀` has a measurable dominator with finite
  `s`-th moment for every `0 < s < 2Q/ξ` (measurable hulls of the shell tails, Hölder at each scale with
  `‖𝔰_{ρₙ}‖_{sp} ≲ ρₙ^{χ(sp)/p}`, geometric weights across scales).
* `lintegral_internal_rpow_lt_top_of_ptCost` (generic): point-cost dominators at every point give
  `E[D(u, v; U)^s] < ∞` for every connected open `U` (deterministic chaining of `Moments/Chain.lean`).
* **(4.6)** `lintegral_internal_rpow_lt_top` (normalized LGF `h`, any probability space) and
  `lintegral_internal_fieldX_rpow_lt_top` (the fine field `X` of a white noise): for every connected open `U`
  (boundedness is not needed), `u, v ∈ U`, `0 < s < 2Q/ξ`: `E[D(u, v; U)^s] < ∞`.
  For `X = h̄ − F`: Weyl comparison `ptCost(D_X) ≤ e^{ξ M} ptCost(D_{h̄})` on `B(z, 2ρ₀)` (`M ≥ sup |F|`, all
  exponential moments, MA-1) and Young's inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric IsNormalizedLGF IsWholeSpaceLGF sNorm sphereAvg
  addFun)

namespace MinkowskiContent.Moments

variable {d : ℕ}

/-! ## Gaussian moments of the normalizer -/

theorem measurable_sNorm {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} (hm : Measurable h) (ξ Q r : ℝ)
    (z : Rd d) : Measurable fun ω => sNorm ξ Q (h ω) r z :=
  measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (HigherDimLQGMetric.Measurable.sphereAvg hm r z)))

/-- The constant `K_z = 2 c_d + 2 log(‖z‖ + 2)` of the sphere-average variance bound. -/
def sphK (d : ℕ) (z : Rd d) : ℝ := 2 * HigherDimLQGMetric.sphEnergy d + 2 * Real.log (‖z‖ + 2)

/-- **Moments of the normalizer**: for a normalized LGF, `ρ ∈ (0, 1]` and every real `λ`,
`E 𝔰_ρ(z)^λ ≤ e^{(λξ)² K_z/2} ρ^{λξQ − (λξ)²/2}`. -/
theorem lintegral_ofReal_sNorm_rpow_le (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (ξ Q : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (z : Rd d)
    (l : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (sNorm ξ Q (h ω) ρ z) ^ l ∂P ≤
      ENNReal.ofReal (Real.exp ((l * ξ) ^ 2 / 2 * sphK d z) * ρ ^ (l * ξ * Q - (l * ξ) ^ 2 / 2)) := by
  have hpt : ∀ ω, ENNReal.ofReal (sNorm ξ Q (h ω) ρ z) ^ l =
      ENNReal.ofReal (ρ ^ (ξ * Q * l)) * ENNReal.ofReal (Real.exp ((l * ξ) * sphereAvg (h ω) ρ z)) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_pos (HigherDimLQGMetric.sNorm_pos ξ Q (h ω) hρ z), sNorm,
      Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.exp_pos _).le, ← Real.rpow_mul hρ.le, ← Real.exp_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
    congr 3
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG := GMCTilings.IsNormalizedLGF.lintegral_exp_sphereAvg_le hd hh (l * ξ) (le_refl ‖z‖) hρ hρ1
  calc ENNReal.ofReal (ρ ^ (ξ * Q * l)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ξ * sphereAvg (h ω) ρ z)) ∂P
      ≤ ENNReal.ofReal (ρ ^ (ξ * Q * l)) * ENNReal.ofReal (Real.exp ((l * ξ) ^ 2 / 2 *
          (Real.log (1 / ρ) + (2 * HigherDimLQGMetric.sphEnergy d + 2 * Real.log (‖z‖ + 2))))) := by gcongr
    _ = ENNReal.ofReal (Real.exp ((l * ξ) ^ 2 / 2 * sphK d z) * ρ ^ (l * ξ * Q - (l * ξ) ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
        congr 1
        rw [Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hρ, one_div, Real.log_inv, ← Real.exp_add,
          ← Real.exp_add]
        congr 1
        unfold sphK
        ring

/-! ## One point, all scales: a measurable dominator of the point cost -/

/-- **One point (normalized LGF).** For `MetricTails` metrics, a normalized LGF `h`, a point `z`, `ρ₀ ∈ (0, 1]` and
`0 < s < 2Q/ξ`, the point cost `ptCost (D h) z ρ₀` has a measurable dominator `T` with `E T^s < ∞`. -/
theorem exists_ptCost_dominator (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hT : ConformalDimension.MetricTails d ξ Q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) (z : Rd d) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1) {s : ℝ} (hs : 0 < s) (hs' : s < 2 * Q / ξ) :
    ∃ T : Ω → ℝ≥0∞, Measurable T ∧ (∀ ω, ptCost (D (h ω)) z ρ₀ ≤ T ω) ∧ ∫⁻ ω, T ω ^ s ∂P < ⊤ := by
  -- exponents: `s < s₁ < 2Q/ξ`, `p = s₁/s`, `q = p/(p-1)`, `m = s q`
  set s₁ : ℝ := (s + 2 * Q / ξ) / 2 with hs₁def
  have hss₁ : s < s₁ := by rw [hs₁def]; linarith
  have hs₁Q : s₁ < 2 * Q / ξ := by rw [hs₁def]; linarith
  have hs₁ : 0 < s₁ := hs.trans hss₁
  set p : ℝ := s₁ / s with hpdef
  have hp1 : 1 < p := (one_lt_div hs).2 hss₁
  have hp0 : 0 < p := one_pos.trans hp1
  set q : ℝ := p / (p - 1) with hqdef
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq0 : 0 < q := div_pos hp0 (sub_pos.2 hp1)
  have hsp : s * p = s₁ := by rw [hpdef]; field_simp
  set m : ℝ := s * q with hmdef
  have hm : 0 < m := mul_pos hs hq0
  set χ₁ : ℝ := s₁ * ξ * Q - (s₁ * ξ) ^ 2 / 2 with hχ₁def
  have hχ₁ : 0 < χ₁ := by
    have h1 : s₁ * ξ < 2 * Q := by rwa [lt_div_iff₀ hξ] at hs₁Q
    have h2 : 0 < s₁ * ξ := mul_pos hs₁ hξ
    rw [hχ₁def]
    nlinarith
  -- the shell tails at exponent `m + 1`
  obtain ⟨Cc, hCc⟩ := ConformalDimension.BallMass.MetricTails.shell_cross_tail hT hd (show 0 < m + 1 by linarith)
  obtain ⟨Ca, hCa⟩ := ConformalDimension.BallMass.MetricTails.shell_around_tail hT (show 0 < m + 1 by linarith)
  set ρ : ℕ → ℝ := fun n => ρ₀ / 2 ^ n with hρdef
  have hρpos : ∀ n, 0 < ρ n := fun n => by positivity
  have hρle : ∀ n, ρ n ≤ (1 / 2) ^ n := fun n => by
    show ρ₀ / 2 ^ n ≤ (1 / 2) ^ n
    rw [one_div, inv_pow, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hρ₀1
  have hρle1 : ∀ n, ρ n ≤ 1 := fun n => (hρle n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  set S : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (sNorm ξ Q (h ω) (ρ n) z) with hSdef
  set Yc : ℕ → Ω → ℝ≥0∞ := fun n ω => crossAt (D (h ω)) z (ρ n) / S n ω with hYcdef
  set Ya : ℕ → Ω → ℝ≥0∞ := fun n ω => aroundAt (D (h ω)) z (ρ n) / S n ω with hYadef
  set H : ℕ → Ω → ℝ≥0∞ := fun n ω => tailHull P (Yc n) ω + tailHull P (Ya n) ω with hHdef
  have hSm : ∀ n, Measurable (S n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_sNorm hh.1.measurable ξ Q (ρ n) z)
  have hHm : ∀ n, Measurable (H n) := fun n => (measurable_tailHull P _).add (measurable_tailHull P _)
  have hS0 : ∀ n ω, S n ω ≠ 0 := fun n ω =>
    (ENNReal.ofReal_pos.2 (HigherDimLQGMetric.sNorm_pos ξ Q (h ω) (hρpos n) z)).ne'
  refine ⟨fun ω => ∑' n, S n ω * H n ω, Measurable.tsum fun n => (hSm n).mul (hHm n), fun ω => ?_, ?_⟩
  · -- domination
    unfold ptCost
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hc : crossAt (D (h ω)) z (ρ₀ / 2 ^ n) = S n ω * Yc n ω :=
      (ENNReal.mul_div_cancel (hS0 n ω) ENNReal.ofReal_ne_top).symm
    have ha : aroundAt (D (h ω)) z (ρ₀ / 2 ^ n) = S n ω * Ya n ω :=
      (ENNReal.mul_div_cancel (hS0 n ω) ENNReal.ofReal_ne_top).symm
    rw [hc, ha, ← mul_add]
    exact mul_le_mul_right (add_le_add (le_tailHull P _ ω) (le_tailHull P _ ω)) _
  -- moments of the hulls
  set b₀ : ℝ := 2 ^ m * ((1 + 2 ^ (m + 1) * max Cc 0) + (1 + 2 ^ (m + 1) * max Ca 0)) with hb₀
  have hb₀0 : 0 ≤ b₀ := by positivity
  have hhull : ∀ n, ∫⁻ ω, H n ω ^ m ∂P ≤ ENNReal.ofReal b₀ := by
    intro n
    have htc : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal t < Yc n ω} ≤
        ENNReal.ofReal (max Cc 0 * t ^ (-(m + 1))) := by
      intro t ht
      refine le_trans (measure_mono fun ω hω => ?_) ((hCc P h hh.1 (ρ n) (hρpos n) z t ht).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by linarith) _))))
      exact ConformalDimension.ofReal_mul_lt_of_lt_div (by linarith)
        (HigherDimLQGMetric.sNorm_pos ξ Q (h ω) (hρpos n) z) hω
    have hta : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal t < Ya n ω} ≤
        ENNReal.ofReal (max Ca 0 * t ^ (-(m + 1))) := by
      intro t ht
      refine le_trans (measure_mono fun ω hω => ?_) ((hCa P h hh.1 (ρ n) (hρpos n) z t ht).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by linarith) _))))
      exact ConformalDimension.ofReal_mul_lt_of_lt_div (by linarith)
        (HigherDimLQGMetric.sNorm_pos ξ Q (h ω) (hρpos n) z) hω
    have h1 := lintegral_tailHull_rpow_le P (Yc n) hm (le_max_right Cc 0) htc
    have h2 := lintegral_tailHull_rpow_le P (Ya n) hm (le_max_right Ca 0) hta
    have h2m : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hm.le, ENNReal.ofReal_ofNat]
    calc ∫⁻ ω, H n ω ^ m ∂P
        ≤ ∫⁻ ω, 2 ^ m * (tailHull P (Yc n) ω ^ m + tailHull P (Ya n) ω ^ m) ∂P :=
          lintegral_mono fun ω => add_rpow_le_two_rpow_mul _ _ hm.le
      _ = 2 ^ m * (∫⁻ ω, tailHull P (Yc n) ω ^ m ∂P + ∫⁻ ω, tailHull P (Ya n) ω ^ m ∂P) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hm.le ENNReal.ofNat_ne_top),
            lintegral_add_left ((measurable_tailHull P _).pow_const m)]
      _ ≤ 2 ^ m * (ENNReal.ofReal (1 + 2 ^ (m + 1) * max Cc 0) +
            ENNReal.ofReal (1 + 2 ^ (m + 1) * max Ca 0)) := by gcongr
      _ = ENNReal.ofReal b₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), h2m, ← ENNReal.ofReal_mul (by positivity)]
  have hHb : ∀ n, (∫⁻ ω, H n ω ^ (s * q) ∂P) ^ (1 / q) ≤ ENNReal.ofReal (b₀ ^ (1 / q)) := fun n => by
    rw [← ENNReal.ofReal_rpow_of_nonneg hb₀0 (by positivity)]
    exact ENNReal.rpow_le_rpow (hhull n) (by positivity)
  -- moments of the normalizers
  set A : ℝ := Real.exp ((s₁ * ξ) ^ 2 / 2 * sphK d z) ^ (1 / p) with hAdef
  set κ : ℝ := (1 / 2 : ℝ) ^ (χ₁ / p) with hκdef
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hκ1 : κ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos hχ₁ hp0)
  have hSb : ∀ n, (∫⁻ ω, S n ω ^ (s * p) ∂P) ^ (1 / p) ≤ ENNReal.ofReal (A * κ ^ n) := by
    intro n
    have hE : ∫⁻ ω, S n ω ^ (s * p) ∂P ≤
        ENNReal.ofReal (Real.exp ((s₁ * ξ) ^ 2 / 2 * sphK d z) * ρ n ^ χ₁) := by
      rw [hsp]; exact lintegral_ofReal_sNorm_rpow_le hd hh ξ Q (hρpos n) (hρle1 n) z s₁
    have hρκ : (ρ n ^ χ₁) ^ (1 / p) ≤ κ ^ n := by
      rw [← Real.rpow_mul (hρpos n).le, hκdef, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one_div]
      exact Real.rpow_le_rpow (hρpos n).le (hρle n) (div_pos hχ₁ hp0).le
    calc (∫⁻ ω, S n ω ^ (s * p) ∂P) ^ (1 / p)
        ≤ (ENNReal.ofReal (Real.exp ((s₁ * ξ) ^ 2 / 2 * sphK d z) * ρ n ^ χ₁)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hE (by positivity)
      _ = ENNReal.ofReal (A * (ρ n ^ χ₁) ^ (1 / p)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (hρpos n).le _)]
      _ ≤ ENNReal.ofReal (A * κ ^ n) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρκ (by positivity))
  exact lintegral_tsum_mul_rpow_lt_top P (fun n => (hSm n).aemeasurable) (fun n => (hHm n).aemeasurable) hs hpq
    (by positivity) (by positivity) hκ0 hκ1 hSb hHb

/-! ## From point costs to point distances -/

/-- **Generic (4.6).** If `G ω` is a.s. a length metric and at every point `z` and every `ρ₀ ∈ (0, 1]` the point cost
`ptCost (G ω) z ρ₀` is a.s. dominated by an a.e.-measurable `T` with `E T^s < ∞`, then
`E[(G ω)(u, v; U)^s] < ∞` for every connected open `U` and `u, v ∈ U`. -/
theorem lintegral_internal_rpow_lt_top_of_ptCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ContMetric d} (hL : ∀ᵐ ω ∂P, (G ω).IsLength) {s : ℝ} (hs : 0 < s)
    (hpt : ∀ (z : Rd d) (ρ₀ : ℝ), 0 < ρ₀ → ρ₀ ≤ 1 → ∃ T : Ω → ℝ≥0∞, AEMeasurable T P ∧
      (∀ᵐ ω ∂P, ptCost (G ω) z ρ₀ ≤ T ω) ∧ ∫⁻ ω, T ω ^ s ∂P < ⊤)
    {U : Set (Rd d)} (hU : IsOpen U) (hUc : IsConnected U) {u v : Rd d} (hu : u ∈ U) (hv : v ∈ U) :
    ∫⁻ ω, (G ω).internal U u v ^ s ∂P < ⊤ := by
  classical
  obtain ⟨ρ₀, hρ₀, hρ₀1, N, F, hNF⟩ := exists_chain_bound hU hUc hu hv
  choose T hTm hTd hTf using fun z => hpt z ρ₀ hρ₀ hρ₀1
  set c : ℝ≥0∞ := (3 * N : ℝ≥0∞) ^ s * (F.card : ℝ≥0∞) ^ s with hcdef
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs.le
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top N))) (ENNReal.rpow_ne_top_of_nonneg hs.le (by simp))
  have hall : ∀ᵐ ω ∂P, ∀ z ∈ F, ptCost (G ω) z ρ₀ ≤ T z ω :=
    (Filter.eventually_all_finset F).2 fun z _ => hTd z
  have hae : ∀ᵐ ω ∂P, (G ω).internal U u v ^ s ≤ c * ∑ z ∈ F, T z ω ^ s := by
    filter_upwards [hL, hall] with ω hLω hω
    calc (G ω).internal U u v ^ s ≤ ((N : ℝ≥0∞) * ∑ z ∈ F, 3 * ptCost (G ω) z ρ₀) ^ s :=
          ENNReal.rpow_le_rpow (hNF _ hLω) hs.le
      _ ≤ ((N : ℝ≥0∞) * ∑ z ∈ F, 3 * T z ω) ^ s := by
          gcongr with z hz
          exact hω z hz
      _ = (3 * N : ℝ≥0∞) ^ s * (∑ z ∈ F, T z ω) ^ s := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℝ≥0∞) 3, ENNReal.mul_rpow_of_nonneg _ _ hs.le]
      _ ≤ (3 * N : ℝ≥0∞) ^ s * ((F.card : ℝ≥0∞) ^ s * ∑ z ∈ F, T z ω ^ s) := by
          gcongr
          exact finset_sum_rpow_le F _ hs
      _ = c * ∑ z ∈ F, T z ω ^ s := by rw [hcdef, mul_assoc]
  calc ∫⁻ ω, (G ω).internal U u v ^ s ∂P ≤ ∫⁻ ω, c * ∑ z ∈ F, T z ω ^ s ∂P := lintegral_mono_ae hae
    _ = c * ∑ z ∈ F, ∫⁻ ω, T z ω ^ s ∂P := by
        rw [lintegral_const_mul' _ _ hc, lintegral_finsetSum' F fun z _ => (hTm z).pow_const s]
    _ < ⊤ := ENNReal.mul_lt_top hc.lt_top (ENNReal.sum_lt_top.2 fun z _ => hTf z)

/-- **(4.6) for a normalized LGF** (blueprint A4.6): for a strong metric `D` at `(ξ, Q)` (`d ≥ 2`, `ξ > 0`), a normalized
LGF `h` on any probability space, a connected open `U`, `u, v ∈ U` and `0 < s < 2Q/ξ`: `E[D_h(u, v; U)^s] < ∞`. -/
theorem lintegral_internal_rpow_lt_top (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) {U : Set (Rd d)} (hU : IsOpen U) (hUc : IsConnected U)
    {u v : Rd d} (hu : u ∈ U) (hv : v ∈ U) {s : ℝ} (hs : 0 < s) (hs' : s < 2 * Q / ξ) :
    ∫⁻ ω, (D (h ω)).internal U u v ^ s ∂P < ⊤ := by
  have hQ : 0 ≤ Q := by
    have h1 : 0 < 2 * Q / ξ := hs.trans hs'
    have h2 : 0 < 2 * Q := (div_pos_iff_of_pos_right hξ).1 h1
    linarith
  have hT := ConformalDimension.strong_metricTails_of_nonneg hd hξ hQ hD
  refine lintegral_internal_rpow_lt_top_of_ptCost (hD.length P h hh.1.isLGFPlusCont) hs (fun z ρ₀ hρ₀ hρ₀1 => ?_)
    hU hUc hu hv
  obtain ⟨T, hTm, hTd, hTf⟩ := exists_ptCost_dominator hd hξ hT P h hh z hρ₀ hρ₀1 hs hs'
  exact ⟨T, hTm.aemeasurable, ae_of_all _ hTd, hTf⟩

/-! ## The fine field `X` -/

section Fine

open MinkowskiContent.Field (fieldX couplingF)
open ConformalDimension.Chaos (hbar)

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **One point (fine field `X`).** For a strong metric, `z`, `ρ₀ ∈ (0, 1]` and `0 < s < 2Q/ξ`, the point cost
`ptCost (D X) z ρ₀` is a.s. dominated by a measurable `T` with `E T^s < ∞`: `T = e^{ξ M} T_{h̄}` with `M ≥ sup |F|` on
`B̄(0, ‖z‖ + 2ρ₀)` (`X = h̄ − F`) and `T_{h̄}` the dominator of `exists_ptCost_dominator` at an exponent `s₂ ∈ (s, 2Q/ξ)`;
Young's inequality. -/
theorem exists_ptCost_fieldX_dominator (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (z : Rd d) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ₀1 : ρ₀ ≤ 1) {s : ℝ} (hs : 0 < s) (hs' : s < 2 * Q / ξ) :
    ∃ T : Ω → ℝ≥0∞, Measurable T ∧ (∀ᵐ ω ∂P, ptCost (D (fieldX P W ω)) z ρ₀ ≤ T ω) ∧
      ∫⁻ ω, T ω ^ s ∂P < ⊤ := by
  have hP := hW.isProbabilityMeasure
  have hQ : 0 ≤ Q := by
    have h1 : 0 < 2 * Q / ξ := hs.trans hs'
    have h2 : 0 < 2 * Q := (div_pos_iff_of_pos_right hξ).1 h1
    linarith
  have hT := ConformalDimension.strong_metricTails_of_nonneg hd hξ hQ hD
  have hhb : IsNormalizedLGF (hbar P W) P := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  set s₂ : ℝ := (s + 2 * Q / ξ) / 2 with hs₂def
  have hss₂ : s < s₂ := by rw [hs₂def]; linarith
  have hs₂Q : s₂ < 2 * Q / ξ := by rw [hs₂def]; linarith
  set p : ℝ := s₂ / s with hpdef
  have hp1 : 1 < p := (one_lt_div hs).2 hss₂
  have hp0 : 0 < p := one_pos.trans hp1
  set q : ℝ := p / (p - 1) with hqdef
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq0 : 0 < q := div_pos hp0 (sub_pos.2 hp1)
  have hsp : s * p = s₂ := by rw [hpdef]; field_simp
  obtain ⟨Th, hThm, hThd, hThf⟩ :=
    exists_ptCost_dominator hd hξ hT P (hbar P W) hhb z hρ₀ hρ₀1 (hs.trans hss₂) hs₂Q
  obtain ⟨M, hMm, -, hMF, hMexp⟩ := MinkowskiContent.Field.exists_dominator_couplingF hd hW (‖z‖ + 2 * ρ₀)
  refine ⟨fun ω => ENNReal.ofReal (Real.exp (ξ * M ω)) * Th ω,
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hMm))).mul hThm, ?_, ?_⟩
  · -- domination: Weyl comparison on `B(z, 2ρ₀)`
    filter_upwards [hD.ae_internal_mem_Icc hhb.1.isLGFPlusCont] with ω hω
    have hX : fieldX P W ω = addFun (hbar P W ω) (-couplingF P W ω) :=
      MinkowskiContent.Field.fieldX_eq_addFun_hbar ω
    refine (ptCost_le_mul hρ₀ (c := ENNReal.ofReal (Real.exp (ξ * M ω)))
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top ?_).trans
      (mul_le_mul_right (hThd ω) _)
    intro V hV hVz x y
    have hFw : ∀ w ∈ V, |couplingF P W ω w| ≤ M ω := fun w hw => by
      refine hMF ω w ?_
      have h1 := hVz hw
      rw [mem_ball, dist_eq_norm] at h1
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + 2 * ρ₀ := by linarith
    rw [hX]
    refine (hω (-couplingF P W ω) V (-(ξ * M ω)) (ξ * M ω) hV (fun w hw => ?_) (fun w hw => ?_) x y).2
    · rw [ContinuousMap.neg_apply, mul_neg, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hFw w hw)) hξ.le
    · rw [ContinuousMap.neg_apply]
      exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hFw w hw)) hξ.le
  · -- moments: Young's inequality
    have hpt : ∀ ω, (ENNReal.ofReal (Real.exp (ξ * M ω)) * Th ω) ^ s ≤
        Th ω ^ s₂ / ENNReal.ofReal p + ENNReal.ofReal (Real.exp (s * q * ξ * M ω)) / ENNReal.ofReal q := by
      intro ω
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, mul_comm]
      refine (ENNReal.young_inequality _ _ hpq).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_mul, hsp, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 4
      ring
    have hfin1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * q * ξ * M ω)) ∂P < ⊤ :=
      (hMexp (s * q * ξ)).lintegral_lt_top
    calc ∫⁻ ω, (ENNReal.ofReal (Real.exp (ξ * M ω)) * Th ω) ^ s ∂P
        ≤ ∫⁻ ω, (Th ω ^ s₂ / ENNReal.ofReal p +
            ENNReal.ofReal (Real.exp (s * q * ξ * M ω)) / ENNReal.ofReal q) ∂P := lintegral_mono hpt
      _ = (ENNReal.ofReal p)⁻¹ * ∫⁻ ω, Th ω ^ s₂ ∂P +
            (ENNReal.ofReal q)⁻¹ * ∫⁻ ω, ENNReal.ofReal (Real.exp (s * q * ξ * M ω)) ∂P := by
          simp_rw [ENNReal.div_eq_inv_mul]
          rw [lintegral_add_left ((hThm.pow_const _).const_mul _),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp0).ne'),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hq0).ne')]
      _ < ⊤ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hp0)) hThf,
            ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hq0)) hfin1⟩

/-- **(4.6) for the fine field** (blueprint A4.6, last step): for a strong metric `D` at `(ξ, Q)` (`d ≥ 2`, `ξ > 0`),
the fine field `X` of a white noise, a connected open `U`, `u, v ∈ U` and `0 < s < 2Q/ξ`:
`E[D_X(u, v; U)^s] < ∞`. -/
theorem lintegral_internal_fieldX_rpow_lt_top (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {U : Set (Rd d)} (hU : IsOpen U)
    (hUc : IsConnected U) {u v : Rd d} (hu : u ∈ U) (hv : v ∈ U) {s : ℝ} (hs : 0 < s) (hs' : s < 2 * Q / ξ) :
    ∫⁻ ω, (D (fieldX P W ω)).internal U u v ^ s ∂P < ⊤ := by
  refine lintegral_internal_rpow_lt_top_of_ptCost (MinkowskiContent.Field.ae_isLength_fieldX hD hW) hs
    (fun z ρ₀ hρ₀ hρ₀1 => ?_) hU hUc hu hv
  obtain ⟨T, hTm, hTd, hTf⟩ := exists_ptCost_fieldX_dominator hd hξ hD hW z hρ₀ hρ₀1 hs hs'
  exact ⟨T, hTm.aemeasurable, hTd, hTf⟩

end Fine

end MinkowskiContent.Moments
