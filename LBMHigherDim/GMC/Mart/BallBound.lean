import LBMHigherDim.GMC.Mart.Conv
import LBMHigherDim.GMC.Moments.BallBoundGS
import LBMHigherDim.GMC.Moments.FieldFacts
import LBMHigherDim.GMC.L1Phase.IsGMCOf
import LBMHigherDim.Field.SphPath

/-!
# Lemma A.2 uniformly in `n` for every Gaussian martingale approximation (blueprint L1, Lemma A.2, Prop L1.10; GMC-6)

For every subcritical `α` and every Gaussian martingale approximation, a.s. for every `a < a_α = d + α²/2 − √(2d) α`
and `R > 0` there is `C` with `µ_{(n)}(B(x,r)) ≤ C r^a` for all `n`, `‖x‖ ≤ R`, `r ∈ (0,1]`
(`IsGaussMartApprox.ae_ballBound_martGMC`). Route of `ballBoundGS` (LBM-MOM2), with the closure identity of
`GMC/Mart/Closure.lean` in place of `GSClosureInput`: Doob's `L^q` inequality for the closed martingale
`µ_{(n)}(ψ_{l,ρ}) = E[µ(ψ_{l,ρ}) | ℱ_n]`, Prop L1.18 for `µ`, and the grid Borel–Cantelli argument
`ae_ballBound_of_majorant`. Prop L1.18 is transferred from the canonical field to any probability space
(`exists_lintegral_canonGMC_ball_rpow_le'`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Prop L1.18 (upper bound) for every normalized LGF on any probability space** (every subcritical `α`; transfer
from the canonical field `(DistRd d, normLGFLaw d)`). -/
theorem exists_lintegral_canonGMC_ball_rpow_le' (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {q : ℝ} (hq : 1 ≤ q) (hqα : α ^ 2 * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      ∫⁻ ω, canonGMC α (h ω) (ball z r) ^ q ∂P ≤ ENNReal.ofReal (K * r ^ xiExp d (α ^ 2) q) := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  obtain ⟨K, hK0, hK⟩ := exists_lintegral_canonGMC_ball_rpow_le_of_subcritical (Ω := DistRd d)
    (P := normLGFLaw d) (h := id) hd (fun _ => canonL1PhaseInput.{0} hd hα hα2) (normLGFLaw_spec d hd).2.1 hq hqα R
  refine ⟨K, hK0, fun z hz r hr hr1 => ?_⟩
  have hm : Measurable fun g : DistRd d => canonGMC α g (ball z r) ^ q :=
    ((Measure.measurable_coe measurableSet_ball).comp (measurable_canonGMC' α)).pow_const q
  calc ∫⁻ ω, canonGMC α (h ω) (ball z r) ^ q ∂P = ∫⁻ g, canonGMC α g (ball z r) ^ q ∂(P.map h) :=
        (lintegral_map hm hh.1.measurable).symm
    _ = ∫⁻ g, canonGMC α g (ball z r) ^ q ∂(normLGFLaw d) := by rw [hh.map_eq_normLGFLaw hd]
    _ ≤ _ := (hK z hz r hr hr1).2

/-- `µ(B(l,ρ)) ≤ ∫ ψ_{l,ρ} dµ` for a locally finite measure. -/
theorem measure_ball_le_ofReal_integral_tentFun (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (l : Rd d) {ρ : ℝ}
    (hρ : 0 < ρ) : μ (ball l ρ) ≤ ENNReal.ofReal (∫ x, tentFun l ρ x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_cc (continuous_tentFun l ρ) (hasCompactSupport_tentFun l hρ))
    (ae_of_all _ (tentFun_nonneg l ρ))]
  calc μ (ball l ρ) = ∫⁻ x, (ball l ρ).indicator 1 x ∂μ := (lintegral_indicator_one measurableSet_ball).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (tentFun l ρ x) ∂μ := lintegral_mono fun x => by
        by_cases hx : x ∈ ball l ρ
        · rw [indicator_of_mem hx, Pi.one_apply, tentFun_eq_one hρ hx, ENNReal.ofReal_one]
        · rw [indicator_of_notMem hx]; exact zero_le

section Approx

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}

omit [IsProbabilityMeasure P] in
/-- `ω ↦ µ_{(n)}(f)` is `ℱ_n`-measurable (`f ≥ 0` continuous). -/
theorem IsGaussMartApprox.measurable_integral_martGMC (hd : 2 ≤ d) (happ : IsGaussMartApprox P h ℱ hn) (α : ℝ)
    (n : ℕ) {f : Rd d → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    Measurable[ℱ n] fun ω => ∫ x, f x ∂(martGMC P α hn n ω) := by
  have e : (fun ω => ∫ x, f x ∂(martGMC P α hn n ω)) = fun ω => (∫⁻ x, ENNReal.ofReal (f x * gmcWeight d α x) *
      ENNReal.ofReal (Real.exp (α * hn n ω x - α ^ 2 / 2 * ∫ ω', hn n ω' x ^ 2 ∂P))).toReal :=
    funext fun ω => integral_martGMC_eq α n ω hf.measurable hf0 (happ.continuous_density hd α n ω).measurable
  rw [e]
  set v : Rd d → ℝ := fun x => ∫ ω', hn n ω' x ^ 2 ∂P with hvdef
  have hv : Measurable v := (happ.continuous_integral_sq n).measurable
  have hcn := happ.continuous n
  have han := happ.adapted n
  let _ : MeasurableSpace Ω := ℱ n
  have hH : Measurable fun p : Ω × Rd d => hn n p.1 p.2 :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun (y : Rd d) (ω : Ω) => hn n ω y)
      (fun ω => hcn ω) han).comp measurable_swap
  have hF : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2 * gmcWeight d α p.2) *
      ENNReal.ofReal (Real.exp (α * hn n p.1 p.2 - α ^ 2 / 2 * v p.2)) :=
    (((hf.mul (continuous_gmcWeight hd α)).measurable.comp measurable_snd).ennreal_ofReal).mul
      (((hH.const_mul α).sub ((hv.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  exact hF.lintegral_prod_right'.ennreal_toReal

/-- **Doob's `L^q` inequality for `sup_n µ_{(n)}(ψ_{l,ρ})`** (Proposition L1.10, last claim). -/
theorem IsGaussMartApprox.lintegral_iSup_integral_martGMC_tent_rpow_le (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {q : ℝ} (hq : 1 < q)
    (l : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) ^ q) ∂P ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ ω, canonGMC α (h ω) (ball l (2 * ρ)) ^ q ∂P := by
  let 𝔽 : Filtration ℕ mΩ := ⟨ℱ, happ.mono, happ.le⟩
  have hq0 : 0 < q := by linarith
  have hψ := continuous_tentFun l ρ
  have hψc := hasCompactSupport_tentFun l hρ
  have hXm : Measurable fun ω => ∫ x, tentFun l ρ x ∂(canonGMC α (h ω)) :=
    measurable_integral_canonGMC hd hh α hψ hψc
  have hX0 : ∀ ω, 0 ≤ ∫ x, tentFun l ρ x ∂(canonGMC α (h ω)) := fun ω => integral_nonneg (tentFun_nonneg l ρ)
  have hXi := integrable_integral_canonGMC hd hh hα hα2 hψ hψc (tentFun_nonneg l ρ)
  have hadapt : StronglyAdapted 𝔽 fun n ω => ∫ x, tentFun l ρ x ∂(martGMC P α hn n ω) := fun n =>
    (happ.measurable_integral_martGMC hd α n hψ (tentFun_nonneg l ρ)).stronglyMeasurable
  have hD := lintegral_iSup_rpow_le_of_condExp hXm hXi hX0 hadapt
    (fun n ω => integral_nonneg (tentFun_nonneg l ρ))
    (fun n => happ.integral_martGMC_ae_eq_condExp hd hh hα hα2 hψ hψc (tentFun_nonneg l ρ) n) hq
  refine hD.trans (mul_le_mul_of_nonneg_left (lintegral_mono fun ω => ?_) zero_le)
  have := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  rw [← ENNReal.ofReal_rpow_of_nonneg (hX0 ω) hq0.le]
  exact ENNReal.rpow_le_rpow (ofReal_integral_tentFun_le _ l hρ) hq0.le

/-- **Lemma A.2 uniformly in `n` for every Gaussian martingale approximation** (every subcritical `α`): a.s., for every
`a < a_α` and `R > 0` there is `C` with `µ_{(n)}(B(x,r)) ≤ C r^a` for all `n`, `‖x‖ ≤ R`, `r ∈ (0,1]`. -/
theorem IsGaussMartApprox.ae_ballBound_martGMC (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + α ^ 2 / 2 - Real.sqrt (2 * d) * α → ∀ R : ℝ, 0 < R →
      ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
        martGMC P α hn n ω (ball x r) ≤ ENNReal.ofReal (C * r ^ a) := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set β := α ^ 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβd : β < 2 * d := by
    calc β = α ^ 2 := rfl
      _ < Real.sqrt (2 * d) ^ 2 := by gcongr
      _ = 2 * d := Real.sq_sqrt (by positivity)
  set aβ := d + β / 2 - Real.sqrt (2 * d * β) with haβdef
  have haβ : 0 < aβ := by
    have : Real.sqrt (2 * d * β) < d + β / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [sq_pos_of_pos (show (0 : ℝ) < d - β / 2 by linarith)]
    simp only [aβ]; linarith
  set q := Real.sqrt (2 * d / β) with hqdef
  have hq1 : 1 < q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by rw [lt_div_iff₀ hβ]; linarith)
  have hq0 : 0 < q := by linarith
  have hqβ : β * q < 2 * d := by
    have h1 : β * q = Real.sqrt (2 * d * β) := by
      rw [show β = Real.sqrt (β ^ 2) by rw [Real.sqrt_sq hβ.le]]
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]
      congr 1; field_simp
    rw [h1, Real.sqrt_lt' (by positivity)]
    nlinarith
  have hxi := xiExp_qstar hβ hd0
  set ak : ℕ → ℝ := fun k => aβ * ((k + 1) / (k + 2))
  have hak0 : ∀ k, 0 ≤ ak k := fun k => by positivity
  have hakη : ∀ k, 0 < xiExp d β q - q * ak k - d := fun k => by
    have : xiExp d β q - q * ak k - d = q * (aβ - ak k) := by rw [sub_right_comm, hxi]; ring
    rw [this]
    refine mul_pos hq0 ?_
    simp only [ak]
    have : ((k : ℝ) + 1) / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  set F : Ω → Set (Rd d) → ℝ≥0∞ := fun ω s => ⨆ n, martGMC P α hn n ω s with hFdef
  have hFmono : ∀ ω, Monotone (F ω) := fun ω s t hst => iSup_mono fun n => measure_mono hst
  set c := ENNReal.ofReal ((q / (q - 1)) ^ q) with hcdef
  have hlf := fun n ω => happ.isLocallyFiniteMeasure_martGMC hd α n ω
  have hFle : ∀ ω (l : Rd d) {ρ : ℝ}, 0 < ρ → ∀ n,
      martGMC P α hn n ω (ball l ρ) ≤ ENNReal.ofReal (∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) := by
    intro ω l ρ hρ n
    have := hlf n ω
    exact measure_ball_le_ofReal_integral_tentFun _ l hρ
  have hmeasn : ∀ (l : Rd d) (ρ : ℝ) (n : ℕ), Measurable fun ω => ∫ x, tentFun l ρ x ∂(martGMC P α hn n ω) :=
    fun l ρ n => (happ.measurable_integral_martGMC hd α n (continuous_tentFun l ρ) (tentFun_nonneg l ρ)).mono
      (happ.le n) le_rfl
  have hall : ∀ᵐ ω ∂P, ∀ k R : ℕ, ∃ Cω : ℝ, ∀ x : Rd d, ‖x‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      F ω (ball x r) ≤ ENNReal.ofReal (Cω * r ^ ak k) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro R
    obtain ⟨K, hK0, hK⟩ := exists_lintegral_canonGMC_ball_rpow_le' hd hα hβd hh hq1.le hqβ ((R : ℝ) + 1)
    refine ae_ballBound_of_majorant hFmono hq0 (hak0 k) (K := (q / (q - 1)) ^ q * (K * 2 ^ xiExp d β q))
      (by positivity) (hakη k) R (fun l hl ρ hρ hρ1 => ?_) ?_
    · have h2ρ : 2 * ρ ≤ 1 := by linarith
      have hmom := hK l hl (2 * ρ) (by positivity) h2ρ
      refine ⟨fun ω => (⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) ^ q)) ^ (1 / q), ?_, ?_, ?_⟩
      · exact ((Measurable.iSup fun n => ((hmeasn l ρ n).pow_const q).ennreal_ofReal).pow_const _).aemeasurable
      · intro ω
        refine iSup_le fun n => (hFle ω l hρ n).trans ?_
        have hx0 : 0 ≤ ∫ x, tentFun l ρ x ∂(martGMC P α hn n ω) := integral_nonneg (tentFun_nonneg l ρ)
        calc ENNReal.ofReal (∫ x, tentFun l ρ x ∂(martGMC P α hn n ω))
            = (ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) ^ q)) ^ (1 / q) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg hx0 hq0.le, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
                ENNReal.rpow_one]
          _ ≤ _ := ENNReal.rpow_le_rpow (le_iSup (fun n => ENNReal.ofReal
              ((∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) ^ q)) n) (by positivity)
      · have e : ∀ ω, ((⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) ^ q)) ^ (1 / q)) ^ q =
            ⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(martGMC P α hn n ω)) ^ q) := fun ω => by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        simp_rw [e]
        refine (happ.lintegral_iSup_integral_martGMC_tent_rpow_le hd hh hα hβd hq1 l hρ).trans ?_
        refine (mul_le_mul_of_nonneg_left hmom zero_le).trans (le_of_eq ?_)
        rw [hcdef.symm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) hρ.le]
        ring
    · filter_upwards [happ.ae_isVagueLimitSeq_martGMC hd hh hα hβd] with ω hv
      have hρ0 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      obtain ⟨B, hB⟩ := ((hv.2 _ (continuous_tentFun 0 ((R : ℝ) + 1))
        (hasCompactSupport_tentFun 0 hρ0)).bddAbove_range)
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top (iSup_le fun n => ?_)
      exact (hFle ω 0 hρ0 n).trans (ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩))
  filter_upwards [hall] with ω hω a ha R hR
  have heq : Real.sqrt (2 * d * α ^ 2) = Real.sqrt (2 * d) * α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
  have ha' : a < aβ := by simp only [aβ, β]; rw [heq]; exact ha
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a ≤ ak k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (aβ / (aβ - a))
    refine ⟨k, ?_⟩
    simp only [ak]
    have hpos : 0 < aβ - a := by linarith
    have h1 : aβ / (k + 2) ≤ aβ - a := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk; nlinarith
    have : aβ * ((k + 1) / (k + 2)) = aβ - aβ / (k + 2) := by field_simp; ring
    rw [this]; linarith
  obtain ⟨Cω, hC⟩ := hω k ⌈R⌉₊
  refine ⟨max Cω 0, fun n x hx r hr => ?_⟩
  have hxR : ‖x‖ ≤ ⌈R⌉₊ := by
    have := mem_closedBall.1 hx; rw [dist_zero_right] at this; exact this.trans (Nat.le_ceil R)
  refine (le_iSup (fun n => martGMC P α hn n ω (ball x r)) n).trans ((hC x hxR r hr.1 hr.2).trans
    (ENNReal.ofReal_le_ofReal ?_))
  calc Cω * r ^ ak k ≤ max Cω 0 * r ^ ak k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [hr.1])
    _ ≤ max Cω 0 * r ^ a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hk) (le_max_right _ _)

end Approx

end LBMHigherDim
