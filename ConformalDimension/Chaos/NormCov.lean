import ConformalDimension.Chaos.BandKernel
import HigherDimLQGMetric.Sphere.Conv
import HigherDimLQGMetric.WNSplit.LawUnique

/-!
# The normalized field and its covariance with the band field (blueprint C §C.6.1.1 (d))

White noise `W` (any probability space), `h = lgfReal P W` (HigherDimLQGMetric's white-noise realization,
`⟨h, φ⟩ = W(gramVec(φ − (∫φ)θ))` a.s., PB5 `lgfReal_ae`), `h̄ = h − h₁(0)` (`hbar`, a normalized LGF).

* `inner_gramVec_subTheta_bandT`: `⟪gramVec(φ − (∫φ)θ), bandT t y⟫ = ∫ (φ − (∫φ)θ)(x) G_t(x − y) dx`
  (fibre identity PB5 `integral_wnsConv_mul_scaleKernel` + Fubini).
* **The unit-sphere average is a white-noise variable**: the vectors `sphVec n` of the mollified sphere averages
  `⟨h, sphMol 2^{-n} 0 1⟩` are Cauchy (`‖sphVec n − sphVec m‖² ≤ C|2^{-n} − 2^{-m}|`, HigherDimLQGMetric's
  `exists_integral_sq_sphMol_sub_le`), with limit `sphVecLim`; a.s. `h₁(0) = W(sphVecLim)` (`sphereAvg_lgfReal_ae`;
  Chebyshev + Borel–Cantelli and the a.s. convergence of the mollified averages), and
  `⟪sphVecLim, bandT t y⟫ = b_y(t) − ∫ θ(x) G_t(x − y) dx` (`inner_sphVecLim_bandT`; weak convergence
  `tendsto_sphereAvgSeq_ofCont`).
* **(d)** `IsBandField.covariance_hbar`: `Cov(⟨h̄, φ⟩, H_t(y)) = ∫ φ(x) c_{t,y}(x) dx` with
  `c_{t,y}(x) = G_t(x − y) − b_y(t)` continuous (`continuous_cTY`), `c_{t,x}(x) = t − b_x(t)` (`cTY_self`) and
  `0 ≤ b_x(t) ≤ log 2 + 2^d + 4` (`bX_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd kappa0 gramVec subTheta unitSphereProb sphereAvg sphMol)

namespace ConformalDimension.Chaos

open ConformalDimension.Field

variable {d : ℕ}

/-! ## `⟪gramVec ψ, bandT t y⟫` -/

/-- **Covariance of a pairing with the band field**: `⟪gramVec(φ − (∫φ)θ), bandT t y⟫ = ∫ (φ − (∫φ)θ)(x) G_t(x − y) dx`. -/
theorem inner_gramVec_subTheta_bandT [NeZero d] (φ : TestRd d) (t : ℝ) (y : Rd d) :
    ⟪gramVec (subTheta φ), bandT t y⟫ = ∫ x, subTheta φ x * bandG t (x - y) := by
  obtain ⟨M, D, hS⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta φ
  set ψ : Rd d → ℝ := subTheta φ with hψdef
  have hψi : Integrable ψ := hS.integrable
  set a : ℝ := Real.exp (-t) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hF : ∀ᵐ q ∂(volume : Measure (ℝ × Rd d)),
      (gramVec ψ : ℝ × Rd d → ℝ) q * (bandT t y : ℝ × Rd d → ℝ) q =
        HigherDimLQGMetric.wnsFn (Ioi 0) ψ q * HigherDimLFPP.bandKernel (kappa0 d) a 1 y q := by
    filter_upwards [HigherDimLQGMetric.wns_coeFn_gramVec_subTheta φ,
      HigherDimLFPP.coeFn_bandVec isLFPPKernel_kappa0 ha0 1 y] with q h1 h2
    rw [h1, bandT, h2]
  have hint : Integrable (fun q => HigherDimLQGMetric.wnsFn (Ioi 0) ψ q *
      HigherDimLFPP.bandKernel (kappa0 d) a 1 y q) (volume.prod volume) :=
    ((Lp.memLp (gramVec ψ)).integrable_mul (Lp.memLp (bandT t y))).congr hF
  rw [HigherDimLQGMetric.wns_inner_eq_integral, integral_congr_ae hF,
    show (volume : Measure (ℝ × Rd d)) = volume.prod volume from rfl, integral_prod _ hint]
  -- the fibre integrals
  have hfib : ∀ r : ℝ, ∫ z, HigherDimLQGMetric.wnsFn (Ioi 0) ψ (r, z) *
      HigherDimLFPP.bandKernel (kappa0 d) a 1 y (r, z) =
        ∫ x, (Ioo a 1).indicator (fun r => r⁻¹) r * (ψ x * kk d (r⁻¹ • (x - y))) := by
    intro r
    by_cases hr : r ∈ Ioo a 1
    · have hr0 : 0 < r := lt_trans ha0 hr.1
      have e : ∀ z, HigherDimLQGMetric.wnsFn (Ioi 0) ψ (r, z) * HigherDimLFPP.bandKernel (kappa0 d) a 1 y (r, z) =
          HigherDimLQGMetric.wnsConv r z ψ * HigherDimLFPP.scaleKernel (kappa0 d) r (y - z) := by
        intro z
        simp only [HigherDimLQGMetric.wnsFn, HigherDimLFPP.bandKernel,
          indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0), indicator_of_mem hr]
      simp_rw [e, indicator_of_mem hr]
      rw [integral_wnsConv_mul_scaleKernel hr0 hψi y, integral_const_mul]
    · simp only [HigherDimLFPP.bandKernel, indicator_of_notMem hr, mul_zero, zero_mul, integral_zero]
  rw [integral_congr_ae (Eventually.of_forall hfib)]
  -- Fubini in `(r, x)`
  have hg : Integrable ((Ioo a 1).indicator fun r : ℝ => r⁻¹) :=
    (HigherDimLFPP.integrableOn_inv_Ioo ha0 1).integrable_indicator measurableSet_Ioo
  have hg0 : ∀ r, 0 ≤ (Ioo a 1).indicator (fun r : ℝ => r⁻¹) r := fun r => by
    by_cases hr : r ∈ Ioo a 1
    · rw [indicator_of_mem hr]; exact inv_nonneg.2 (ha0.trans hr.1).le
    · rw [indicator_of_notMem hr]
  have hswap : Integrable (fun p : ℝ × Rd d => (Ioo a 1).indicator (fun r => r⁻¹) p.1 *
      (ψ p.2 * kk d (p.1⁻¹ • (p.2 - y)))) (volume.prod volume) := by
    refine (hg.mul_prod hψi.abs).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine (((measurable_inv.indicator measurableSet_Ioo).comp measurable_fst).mul
        ((hS.measurable.comp measurable_snd).mul (continuous_kk.measurable.comp
          ((measurable_inv.comp measurable_fst).smul (measurable_snd.sub_const y))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg0 p.1), abs_of_nonneg (kk_nonneg _)]
      have := kk_le_one (p.1⁻¹ • (p.2 - y))
      have := hg0 p.1
      have := abs_nonneg (ψ p.2)
      calc (Ioo a 1).indicator (fun r => r⁻¹) p.1 * (|ψ p.2| * kk d (p.1⁻¹ • (p.2 - y)))
          ≤ (Ioo a 1).indicator (fun r => r⁻¹) p.1 * (|ψ p.2| * 1) := by gcongr
        _ = (Ioo a 1).indicator (fun r => r⁻¹) p.1 * |ψ p.2| := by ring
  rw [integral_integral_swap hswap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ r : ℝ, (Ioo a 1).indicator (fun r => r⁻¹) r * (ψ x * kk d (r⁻¹ • (x - y))) =
      ψ x * (Ioo a 1).indicator (fun r => kk d (r⁻¹ • (x - y)) / r) r := by
    intro r
    by_cases hr : r ∈ Ioo a 1
    · rw [indicator_of_mem hr, indicator_of_mem hr, div_eq_mul_inv]; ring
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]; ring
  simp only
  simp_rw [e]
  rw [integral_const_mul, integral_indicator measurableSet_Ioo]
  rfl

/-! ## The unit-sphere average as a white-noise variable -/

section Wn

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The white-noise isometry for differences: `E(W f − W g)² = ‖f − g‖²`. -/
theorem wn_integral_sub_sq (hW : IsWhiteNoise P W) (f g : WN d) :
    ∫ ω, (W f ω - W g ω) ^ 2 ∂P = ‖f - g‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  have hlaw := hW.hasLaw_sub f g
  have h0 : ∫ ω, (W f ω - W g ω) ∂P = 0 := by
    rw [integral_sub ((hW.memLp f 1 ENNReal.one_ne_top).integrable le_rfl)
      ((hW.memLp g 1 ENNReal.one_ne_top).integrable le_rfl), hW.integral_eq_zero, hW.integral_eq_zero, sub_zero]
  rw [← variance_of_integral_eq_zero hlaw.aemeasurable h0, hlaw.variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]

end Wn

/-- The white-noise vector of the `n`-th mollified unit-sphere average `⟨h, sphMol 2^{-n} 0 1⟩`. -/
def sphVec (d : ℕ) (n : ℕ) : WN d := gramVec (subTheta (sphMol ((2 : ℝ) ^ n)⁻¹ (0 : Rd d) 1))

theorem exists_norm_sphVec_sub_sq_le [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, ‖sphVec d n - sphVec d m‖ ^ 2 ≤ C * |((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ m)⁻¹| := by
  obtain ⟨C, hC0, hC⟩ := HigherDimLQGMetric.exists_integral_sq_sphMol_sub_le (d := d) hd
  refine ⟨C, hC0, fun n m => ?_⟩
  have hW := isWhiteNoise_stdWN (d := d)
  have hh := isWholeSpaceLGF_lgfReal hW
  obtain ⟨-, -, hb⟩ := hC hh (ε := ((2 : ℝ) ^ n)⁻¹) (ε' := ((2 : ℝ) ^ m)⁻¹) (by positivity) (by positivity)
    one_pos one_pos (0 : Rd d) 0
  rw [sub_self, norm_zero, sub_self, abs_zero, zero_add, zero_add, min_self, div_one] at hb
  rw [← wn_integral_sub_sq hW]
  refine le_of_eq_of_le (integral_congr_ae ?_) hb
  filter_upwards [lgfReal_ae hW (sphMol ((2 : ℝ) ^ n)⁻¹ (0 : Rd d) 1),
    lgfReal_ae hW (sphMol ((2 : ℝ) ^ m)⁻¹ (0 : Rd d) 1)] with ω h1 h2
  rw [sphVec, sphVec, ← h1, ← h2]

theorem cauchySeq_sphVec [NeZero d] (hd : 2 ≤ d) : CauchySeq (sphVec d) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sphVec_sub_sq_le (d := d) hd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε ^ 2 / (C + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 := hC n N
  have h2 : |((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ N)⁻¹| ≤ (1 / 2) ^ N := by
    have hp : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
    rw [abs_of_nonpos (by linarith), one_div, inv_pow]
    have : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
    linarith
  have h3 : ‖sphVec d n - sphVec d N‖ ^ 2 < ε ^ 2 := by
    calc ‖sphVec d n - sphVec d N‖ ^ 2 ≤ C * (1 / 2) ^ N := h1.trans (by gcongr)
      _ ≤ (C + 1) * (1 / 2) ^ N := by gcongr; linarith
      _ < (C + 1) * (ε ^ 2 / (C + 1)) := by gcongr
      _ = ε ^ 2 := by field_simp
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

/-- The white-noise vector of the unit-sphere average `h₁(0)`: the limit of `sphVec`. -/
def sphVecLim (d : ℕ) : WN d := limUnder atTop (sphVec d)

theorem tendsto_sphVec [NeZero d] (hd : 2 ≤ d) : Tendsto (sphVec d) atTop (𝓝 (sphVecLim d)) :=
  (cauchySeq_sphVec hd).tendsto_limUnder

theorem exists_norm_sphVec_sub_lim_sq_le [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖sphVec d n - sphVecLim d‖ ^ 2 ≤ C * ((2 : ℝ) ^ n)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sphVec_sub_sq_le (d := d) hd
  refine ⟨C, hC0, fun n => ?_⟩
  have ht : Tendsto (fun m => ‖sphVec d n - sphVec d m‖ ^ 2) atTop (𝓝 (‖sphVec d n - sphVecLim d‖ ^ 2)) :=
    ((tendsto_const_nhds.sub (tendsto_sphVec hd)).norm).pow 2
  refine le_of_tendsto ht (eventually_atTop.2 ⟨n, fun m hm => (hC n m).trans ?_⟩)
  have hp : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have : 0 < ((2 : ℝ) ^ m)⁻¹ := by positivity
  rw [abs_of_nonneg (by linarith)]
  gcongr
  linarith

section Avg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `W(sphVec n) → W(sphVecLim)` almost surely (Chebyshev at levels `(3/4)^n`, Borel–Cantelli). -/
theorem ae_tendsto_wn_sphVec [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, Tendsto (fun n => W (sphVec d n) ω) atTop (𝓝 (W (sphVecLim d) ω)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := exists_norm_sphVec_sub_lim_sq_le (d := d) hd
  set δ : ℕ → ℝ := fun n => (3 / 4 : ℝ) ^ n with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  set U : ℕ → Ω → ℝ := fun n => W (sphVec d n - sphVecLim d) with hU
  have hbound : ∀ n, P {ω | δ n ≤ |U n ω|} ≤ ENNReal.ofReal (C * (8 / 9 : ℝ) ^ n) := by
    intro n
    have hm := hW.memLp (sphVec d n - sphVecLim d) 2 ENNReal.ofNat_ne_top
    have h := meas_ge_le_variance_div_sq hm (hδ0 n)
    rw [hW.integral_eq_zero] at h
    simp only [sub_zero] at h
    simp only [hU] at h ⊢
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hW.variance_eq]
    have e : C * ((2 : ℝ) ^ n)⁻¹ / δ n ^ 2 = C * (8 / 9 : ℝ) ^ n := by
      have e1 : δ n ^ 2 = (9 / 16 : ℝ) ^ n := by
        simp only [hδ]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e1, mul_div_assoc, ← inv_pow, ← div_pow]
      norm_num
    rw [← e]
    exact div_le_div_of_nonneg_right (hC n) (by positivity)
  have hsum : Summable fun n : ℕ => C * (8 / 9 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | δ n ≤ |U n ω|} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have hsub : ∀ᵐ ω ∂P, ∀ n, U n ω = W (sphVec d n) ω - W (sphVecLim d) ω :=
    ae_all_iff.2 fun n => hW.sub_ae _ _
  filter_upwards [hBC, hsub] with ω hω hω'
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hUt : Tendsto (fun n => U n ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hδt
    filter_upwards [hω] with n hn
    simp only [not_le] at hn
    rw [Real.norm_eq_abs]; exact hn.le
  have h := hUt.add (tendsto_const_nhds (x := W (sphVecLim d) ω))
  simp only [zero_add] at h
  refine h.congr fun n => ?_
  rw [hω' n]; ring

/-- **The unit-sphere average of the white-noise LGF is a white-noise variable**: `h₁(0) = W(sphVecLim)` a.s. -/
theorem sphereAvg_lgfReal_ae [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    (fun ω => sphereAvg (lgfReal P W ω) 1 0) =ᵐ[P] W (sphVecLim d) := by
  have hh := isWholeSpaceLGF_lgfReal hW
  have hconv := hh.ae_exists_tendsto_sphereAvgSeq hd one_pos 0
  have hpt : ∀ᵐ ω ∂P, ∀ n : ℕ, lgfReal P W ω (sphMol ((2 : ℝ) ^ n)⁻¹ (0 : Rd d) 1) = W (sphVec d n) ω :=
    ae_all_iff.2 fun n => lgfReal_ae hW _
  filter_upwards [hconv, hpt, ae_tendsto_wn_sphVec hd hW] with ω hω1 hω2 hω3
  obtain ⟨a, ha⟩ := hω1
  rw [HigherDimLQGMetric.sphereAvg_eq_of_tendsto ha]
  refine tendsto_nhds_unique ha (hω3.congr fun n => ?_)
  rw [HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphMol, hω2 n]

end Avg

/-- `⟪sphVecLim, bandT t y⟫ = b_y(t) − ∫ θ(x) G_t(x − y) dx`. -/
theorem inner_sphVecLim_bandT [NeZero d] (hd : 2 ≤ d) (t : ℝ) (y : Rd d) :
    ⟪sphVecLim d, bandT t y⟫ = bX t y - ∫ x, HigherDimLQGMetric.theta d x * bandG t (x - y) := by
  have hd1 : 1 ≤ d := by omega
  set g : C(Rd d, ℝ) := ⟨fun x => bandG t (x - y), (continuous_bandG_left t).comp
    (continuous_id.sub continuous_const)⟩ with hg
  have hθ : Integrable fun x => HigherDimLQGMetric.theta d x * bandG t (x - y) :=
    HigherDimLQGMetric.integrable_testOn_mul (HigherDimLQGMetric.theta d) g.continuous
  have hseq : ∀ n : ℕ, ⟪sphVec d n, bandT t y⟫ =
      HigherDimLQGMetric.sphereAvgSeq (HigherDimLQGMetric.ofCont g) 1 0 n -
        ∫ x, HigherDimLQGMetric.theta d x * bandG t (x - y) := by
    intro n
    have hε : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    rw [sphVec, inner_gramVec_subTheta_bandT, HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphMol,
      HigherDimLQGMetric.ofCont_apply]
    simp only [HigherDimLQGMetric.subTheta, HigherDimLQGMetric.integral_sphMol hd1 hε, one_mul, sub_mul]
    have hsm : Integrable fun x => (sphMol ((2 : ℝ) ^ n)⁻¹ (0 : Rd d) 1) x * bandG t (x - y) :=
      HigherDimLQGMetric.integrable_testOn_mul _ g.continuous
    rw [integral_sub hsm hθ]
    rfl
  have hlim : Tendsto (fun n => ⟪sphVec d n, bandT t y⟫) atTop (𝓝 (⟪sphVecLim d, bandT t y⟫)) :=
    (tendsto_sphVec hd).inner tendsto_const_nhds
  have hlim' : Tendsto (fun n => ⟪sphVec d n, bandT t y⟫) atTop
      (𝓝 (bX t y - ∫ x, HigherDimLQGMetric.theta d x * bandG t (x - y))) := by
    simp_rw [hseq]
    have h := HigherDimLQGMetric.tendsto_sphereAvgSeq_ofCont g 1 0
    simp only [zero_add, one_smul] at h
    exact h.sub_const _
  exact tendsto_nhds_unique hlim hlim'

/-! ## The normalized field `h̄ = h − h₁(0)` and its covariance with the band field -/

section Hbar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The normalized field** `h̄ = h − h₁(0)` of the white-noise realization `h = lgfReal P W`. -/
def hbar [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d :=
  HigherDimLQGMetric.addConst (lgfReal P W ω) (-sphereAvg (lgfReal P W ω) 1 0)

theorem isNormalizedLGF_hbar [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    HigherDimLQGMetric.IsNormalizedLGF (hbar P W) P :=
  ((isWholeSpaceLGF_lgfReal hW).wns_normalize hd).1

theorem hbar_apply [NeZero d] (ω : Ω) (φ : TestRd d) :
    hbar P W ω φ = lgfReal P W ω φ - sphereAvg (lgfReal P W ω) 1 0 * ∫ x, φ x := by
  rw [hbar, HigherDimLQGMetric.addConst_apply]; ring

/-- The normalized field does not depend on the pinning: a.s. `h^{(3.1)} − h^{(3.1)}₁(0) = h̄` (PB5's `field31`). -/
theorem ae_normalize_field31_eq_hbar [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, HigherDimLQGMetric.addConst (field31 P W ω) (-sphereAvg (field31 P W ω) 1 0) = hbar P W ω := by
  filter_upwards [(isWholeSpaceLGF_lgfReal hW).ae_exists_tendsto_sphereAvgSeq hd one_pos 0] with ω hω
  obtain ⟨a, ha⟩ := hω
  have hs : sphereAvg (lgfReal P W ω) 1 0 = a := HigherDimLQGMetric.sphereAvg_eq_of_tendsto ha
  have hs' : sphereAvg (field31 P W ω) 1 0 = a + pinConst W ω := by
    refine HigherDimLQGMetric.sphereAvg_eq_of_tendsto ?_
    have h := ha.add_const (pinConst W ω)
    refine h.congr fun n => ?_
    rw [field31, HigherDimLQGMetric.sphereAvgSeq_addConst (by omega)]
  rw [hbar, hs', hs, field31, HigherDimLQGMetric.addConst_addConst]
  congr 1; ring

/-- `⟨h̄, φ⟩ = W(gramVec(φ − (∫φ)θ) − (∫φ) sphVecLim)` almost surely. -/
theorem hbar_ae [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => hbar P W ω φ) =ᵐ[P] W (gramVec (subTheta φ) - (∫ x, φ x) • sphVecLim d) := by
  filter_upwards [lgfReal_ae hW φ, sphereAvg_lgfReal_ae hd hW,
    hW.sub_ae (gramVec (subTheta φ)) ((∫ x, φ x) • sphVecLim d), hW.smul_ae (∫ x, φ x) (sphVecLim d)]
    with ω h1 h2 h3 h4
  rw [hbar_apply, h1, h2, h3, h4]
  ring

/-- **(d)** `Cov(⟨h̄, φ⟩, W(bandT t y)) = ∫ φ(x) c_{t,y}(x) dx`. -/
theorem covariance_hbar_bandT [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (φ : TestRd d) (t : ℝ)
    (y : Rd d) :
    cov[fun ω => hbar P W ω φ, W (bandT t y); P] = ∫ x, φ x * cTY t y x := by
  rw [HigherDimLFPP.covariance_congr_ae (hbar_ae hd hW φ) (EventuallyEq.refl _ _), hW.cov_eq, inner_sub_left,
    real_inner_smul_left, inner_gramVec_subTheta_bandT, inner_sphVecLim_bandT hd]
  have hG : Continuous fun x => bandG t (x - y) := (continuous_bandG_left t).comp (continuous_id.sub continuous_const)
  have hθ : Integrable fun x => HigherDimLQGMetric.theta d x * bandG t (x - y) :=
    HigherDimLQGMetric.integrable_testOn_mul (HigherDimLQGMetric.theta d) hG
  have hφ : Integrable fun x => φ x * bandG t (x - y) := HigherDimLQGMetric.integrable_testOn_mul φ hG
  simp only [HigherDimLQGMetric.subTheta, sub_mul, cTY, mul_sub]
  rw [integral_sub hφ (by simpa only [mul_assoc] using hθ.const_mul (∫ x, φ x)),
    integral_sub hφ ((HigherDimLQGMetric.integrable_testOn φ).mul_const _), integral_mul_const,
    show (fun x => (∫ y, φ y) * HigherDimLQGMetric.theta d x * bandG t (x - y)) =
      fun x => (∫ y, φ y) * (HigherDimLQGMetric.theta d x * bandG t (x - y)) by funext x; ring,
    integral_const_mul]
  ring

/-- **(d) for the continuous band field** (blueprint C.6.1.1 (d)): for every test function `φ`,
`Cov(⟨h̄, φ⟩, H_t(y)) = ∫ φ(x) c_{t,y}(x) dx`, `c_{t,y}(x) = G_t(x − y) − b_y(t)`. -/
theorem IsBandField.covariance_hbar [NeZero d] {H : ℝ → Rd d → Ω → ℝ} (hH : IsBandField P W H) (hd : 2 ≤ d)
    (hW : IsWhiteNoise P W) (φ : TestRd d) (t : ℝ) (y : Rd d) :
    cov[fun ω => hbar P W ω φ, H t y; P] = ∫ x, φ x * cTY t y x := by
  rw [HigherDimLFPP.covariance_congr_ae (EventuallyEq.refl _ _) (hH.ae_eq t y)]
  exact covariance_hbar_bandT hd hW φ t y

/-- **Joint Gaussianity** of the pairings of `h̄` and the band field (the input of the rooting identity with additional
noise, blueprint C.7.3.1): `(⟨h̄, φ⟩)_φ ⊔ (H_t(y))_{(t,y)}` is a centred Gaussian process. -/
theorem IsBandField.isGaussianProcess_hbar [NeZero d] {H : ℝ → Rd d → Ω → ℝ} (hH : IsBandField P W H)
    (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    IsGaussianProcess (Sum.elim (fun (φ : TestRd d) ω => hbar P W ω φ) fun (p : ℝ × Rd d) ω => H p.1 p.2 ω) P := by
  refine (hW.isGaussianProcess_comp (Sum.elim (fun φ : TestRd d => gramVec (subTheta φ) - (∫ x, φ x) • sphVecLim d)
    fun p : ℝ × Rd d => bandT p.1 p.2)).congr fun i => ?_
  rcases i with φ | p
  · exact (hbar_ae hd hW φ).symm
  · exact (hH.ae_eq p.1 p.2).symm

end Hbar

end ConformalDimension.Chaos
