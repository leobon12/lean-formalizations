import CriticalCase.CD.Radial.CritLaw
import ConformalDimension.Radial.DecayProduct

/-!
# R4: the fresh-start toolkit at `a = 0` and the decay estimate (3.10) under `P_*`

Packet R4 of `planning/PACKETS-CD.md` (blueprint `blueprint/CD-R.md` §R4; source CD Proposition 3.3, l. 445–468).
Owned file `CriticalCase/CD/Radial/FreshStart.lean`. Early start (plan rule D-6, ruling CR16): the R2d headline
`map_uShift_critLaw` (Ψ_u-invariance of `P_* = critLaw`) has not landed, so the results below that use it are stated as
conditional theorems `*_of` whose only extra hypothesis `hR2d` is that headline, copied verbatim as a `Prop`-valued binder.

## Route (exact (3.10), stronger than the plan's (3.10′))

Write `Δ_i = t(c_i) − t(b_i)`, `λ = √(2p)`, `ν = λ/ξ`, `r_i = Y_{c_i}/Y_{b_i}`.

1. **Fresh start, B3.3 (ii) at `a = 0`, `p' = p`** (`lintegral_ratio_fwd_le`): under the Wiener law,
   `E[e^{−p τ(ℓ)} (Y_ℓ/y)^ν] ≤ e^{−λℓ}` (optional stopping for the exponential martingale `e^{λV − pt}`; the hitting
   facts come from the recurrence R1.3 instead of the drift).
2. **Transfer** (`lintegral_uShift_fresh`, the B2.3 (b) twin): Ψ_{u₀}-invariance of `P_*` (R2d) plus the independence
   of the forward path and the past under `critLaw` (by construction) give the Markov property at deterministic
   `u`-times.
3. **Chaining** (`lintegral_gProd_ratio_le`): `E_*[∏ e^{−pΔ_i} r_i^ν] ≤ ∏ e^{−λ|I_i|}` (no constant: the gaps cost
   nothing because the weight is a ratio).
4. **Time reversal** (`lintegral_gProd_neg_eq`): `E_*[∏ e^{−pΔ_i} r_i^{−ν}]` equals the same functional with exponent
   `+ν` for the reflected intervals (Ψ-invariance and R1's mirror identity `Y_{−u} = fwdY(Y₀, B⁻, u)`: forward and
   backward `u`-time functionals are the same function of `(Y₀, B^±)` and `(Y₀, B⁺) =_d (Y₀, B⁻)`).
5. **AM–GM** (`two_mul_le_gProd`; Cauchy–Schwarz with both factors already equal): pointwise
   `2 e^{−pΣΔ_i} ≤ e^{−pΣΔ_i} (R + R^{−1})`, `R = ∏ r_i^ν > 0`, so
   `E_* e^{−pΣΔ_i} ≤ (E_*[∏ e^{−pΔ_i} r_i^ν] + E_*[∏ e^{−pΔ_i} r_i^{−ν}])/2 ≤ e^{−λ Σ|I_i|}`: this is (3.10) exactly
   as in CD (no constant, every `p > 0`, intervals of any length).

The plan headline `decay_product_crit` (constant `C`, rate `√(2p')`, `p' < p`, lengths `≥ 1`) follows with `C = 1`.
No Lyapunov moments (B3.4), no Doob bound (B3.2), no moment of `Y₀` and no spectral theory are needed.

Reused verbatim: ConformalDimension `FreshStartMartingale` (`lintegral_expMart_stopped_le`), `FreshStartDoob`
(`lamA`, `expRate_lamA`), `FreshStartHitting` (`fwdTau`, `fwdY`, `fwdTauE`, `isStoppingTime_fwdTauE`), `DecayProduct`
(`pastExt`, `pastExt_pastMap_mem_goodSet`, `jInt_pastExt_pastMap`), and R1 (`CritLaw`: `critLaw`, `critGood`,
`ae_critGood_critLaw`, the glue identities and the mirror identities).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace FreshStart

/-! ### Part 1: the fresh start at `a = 0` (B3.3 (ii) twin) -/

/-- `driftBMLaw 0 0` is the Wiener law (same statement as R2a's `CriticalCase.Prob.driftBMLaw_zero_zero`, restated
here to avoid importing R2a's Itô stack for three lines). -/
theorem driftBMLaw_zero_zero_eq : LBMHigherDim.driftBMLaw 0 0 = BouRabeeGwynne.realWienerLaw := by
  have e : LBMHigherDim.driftPath 0 0 = id := by
    funext w; ext t; simp
  rw [LBMHigherDim.driftBMLaw, e, Measure.map_id]

/-- Twin of `ae_hitsLevel` at `a = 0`: almost surely every level is reached (recurrence R1.3). -/
theorem ae_hitsLevel_zero {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) :
    ∀ᵐ V ∂(LBMHigherDim.driftBMLaw 0 0), ∀ ℓ : ℝ, HitsLevel ξ y V ℓ := by
  rw [driftBMLaw_zero_zero_eq]
  filter_upwards [CriticalCase.Prob.ae_fwdA_tendsto_top hξ] with V hV ℓ
  exact hitsLevel_of_tendsto hξ.ne' hy hV ℓ

/-- **Proposition B3.3 (ii) at `a = 0`, `p' = p`** (twin of `lintegral_exp_neg_fwdTau_mul_fwdY_rpow_le`):
`E[e^{−p τ(ℓ)} Y_ℓ^ν] ≤ e^{−λℓ} y^ν` with `λ = λ₀(p) = √(2p)`, `ν = λ/ξ`. -/
theorem lintegral_exp_neg_fwdTau_mul_fwdY_rpow_le_zero {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) {p : ℝ} (hp : 0 < p)
    (ℓ : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * fwdY ξ y V ℓ ^ (lamA 0 p / ξ))
        ∂(LBMHigherDim.driftBMLaw 0 0) ≤
      ENNReal.ofReal (Real.exp (-(lamA 0 p * ℓ)) * y ^ (lamA 0 p / ξ)) := by
  set lam := lamA 0 p with hlam
  set ν := lam / ξ with hνdef
  have hrate : expRate 0 lam = p := expRate_lamA (by positivity)
  have hM := lintegral_expMart_stopped_le 0 lam (isStoppingTime_fwdTauE hξ hy ℓ)
    (by filter_upwards [ae_hitsLevel_zero hξ hy] with V hV using fwdTauE_ne_top (hV ℓ))
  have hc : 0 ≤ Real.exp (-(lam * ℓ)) * y ^ ν := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _)
  calc ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * fwdY ξ y V ℓ ^ ν) ∂(LBMHigherDim.driftBMLaw 0 0)
      ≤ ∫⁻ V, ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) *
          ENNReal.ofReal (expMart 0 lam (fwdTauE ξ y ℓ V).toNNReal V) ∂(LBMHigherDim.driftBMLaw 0 0) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_hitsLevel_zero hξ hy] with V hV
        rw [← ENNReal.ofReal_mul hc, fwdTauE_toNNReal (hV ℓ)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hτ : 0 ≤ fwdTau ξ y V ℓ := fwdTau_nonneg
        set τ := fwdTau ξ y V ℓ
        set v := V τ.toNNReal
        rw [expMart, hrate, Real.coe_toNNReal _ hτ, fwdY, Real.mul_rpow hy.le (Real.exp_pos _).le,
          ← Real.exp_mul]
        have e1 : ξ * (v - ℓ) * ν = lam * (v - ℓ) := by
          simp only [hνdef]; field_simp
        rw [e1]
        have h1 : Real.exp (-p * τ) * (y ^ ν * Real.exp (lam * (v - ℓ))) =
            y ^ ν * Real.exp (-p * τ + lam * (v - ℓ)) := by rw [Real.exp_add]; ring
        have h2 : Real.exp (-(lam * ℓ)) * y ^ ν * Real.exp (lam * v - p * τ) =
            y ^ ν * Real.exp (-(lam * ℓ) + (lam * v - p * τ)) := by rw [Real.exp_add]; ring
        rw [h1, h2]
        congr 2
        ring
    _ = ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) *
          ∫⁻ V, ENNReal.ofReal (expMart 0 lam (fwdTauE ξ y ℓ V).toNNReal V) ∂(LBMHigherDim.driftBMLaw 0 0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) * 1 := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(lam * ℓ)) * y ^ ν) := mul_one _

theorem fwdY_pos' {ξ y : ℝ} (hy : 0 < y) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) : 0 < fwdY ξ y V ℓ := by
  unfold fwdY; positivity

/-- **The ratio form of B3.3 (ii) at `a = 0`** (the interval step of the chaining): under the Wiener law,
`E[e^{−p τ(ℓ)} (Y_ℓ/y)^ν] ≤ e^{−λ₀(p) ℓ}`. -/
theorem lintegral_ratio_fwd_le {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) {p : ℝ} (hp : 0 < p) (ℓ : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * (fwdY ξ y V ℓ / y) ^ (lamA 0 p / ξ))
        ∂BouRabeeGwynne.realWienerLaw ≤ ENNReal.ofReal (Real.exp (-(lamA 0 p * ℓ))) := by
  set ν := lamA 0 p / ξ
  have h := lintegral_exp_neg_fwdTau_mul_fwdY_rpow_le_zero hξ hy hp ℓ
  rw [driftBMLaw_zero_zero_eq] at h
  have hyν : 0 < y ^ ν := Real.rpow_pos_of_pos hy _
  have e : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * (fwdY ξ y V ℓ / y) ^ ν) =
      ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * fwdY ξ y V ℓ ^ ν) * ENNReal.ofReal (y ^ ν)⁻¹ := by
    intro V
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (fwdY_pos' hy V ℓ).le _)),
      Real.div_rpow (fwdY_pos' hy V ℓ).le hy.le, div_eq_mul_inv, mul_assoc]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_right h (zero_le)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hyν.le), mul_assoc, mul_inv_cancel₀ hyν.ne', mul_one]

/-! ### Part 2: pathwise facts on `critGood` (twins at `a = 0` of Lemma B1.4 and of the clock cocycles) -/

section CritGood

variable {d : ℕ} {ξ : ℝ} {ω : envSpace d}

theorem jInt_eq_fwdA_c (hω : ω ∈ critGood d ξ) {t : ℝ} (ht : 0 ≤ t) :
    jInt ξ ω t = jInt ξ ω 0 + fwdA ξ (fwdPath ω.1) t := by
  rw [jInt_eq_add_crit hω 0 t, ← aInt_eq_fwdA ξ ω ht]
  rfl

theorem continuous_jInt_c (hω : ω ∈ critGood d ξ) : Continuous (jInt ξ ω) := by
  have e : jInt ξ ω = fun t => jInt ξ ω 0 + ∫ v in (0 : ℝ)..t, Real.exp (ξ * ω.1 v) :=
    funext (jInt_eq_add_crit hω 0)
  rw [e]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => (continuous_expPath ξ ω).intervalIntegrable a b) 0)

/-- On `critGood`, `A_t(w⁺) → ∞` (the forward exponential integral diverges). -/
theorem tendsto_fwdA_fwdPath_c (hω : ω ∈ critGood d ξ) : Tendsto (fwdA ξ (fwdPath ω.1)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fwdA_strictMono ξ _).monotone fun M => ?_
  by_contra! h
  apply hω.2
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0 (b := fun n : ℕ => (n : ℝ)) (l := atTop)
    (fun i => (continuous_expPath ξ ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := aInt_eq_fwdA ξ ω (Nat.cast_nonneg n)
  rw [aInt] at h1
  rw [h1]
  exact (h n).le

theorem tendsto_jInt_atTop_c (hω : ω ∈ critGood d ξ) : Tendsto (jInt ξ ω) atTop atTop := by
  have h := tendsto_atTop_add_const_left atTop (jInt ξ ω 0) (tendsto_fwdA_fwdPath_c hω)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (jInt_eq_fwdA_c hω ht).symm

theorem tendsto_jInt_atBot_c (hω : ω ∈ critGood d ξ) : Tendsto (jInt ξ ω) atBot (𝓝 0) := by
  have hlim := intervalIntegral_tendsto_integral_Iic (f := fun v => Real.exp (ξ * ω.1 v)) (a := id) 0 hω.1.2
    tendsto_id
  have h2 : Tendsto (fun t => jInt ξ ω 0 - ∫ v in id t..0, Real.exp (ξ * ω.1 v)) atBot
      (𝓝 (jInt ξ ω 0 - jInt ξ ω 0)) := tendsto_const_nhds.sub hlim
  rw [sub_self] at h2
  refine h2.congr fun t => ?_
  have := jInt_eq_add_crit hω t 0
  simp only [id]
  linarith

theorem uClock_eq_c (hω : ω ∈ critGood d ξ) :
    uClock ξ 0 ω = fun t => ξ⁻¹ * Real.log (jInt ξ ω t / jInt ξ ω 0) :=
  funext (uClock_of_mem hω.1.1)

theorem surjective_uClock_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : Function.Surjective (uClock ξ 0 ω) := by
  have hJ0 := jInt_pos_crit hω 0
  have hcont : Continuous (uClock ξ 0 ω) := by
    rw [uClock_eq_c hω]
    exact continuous_const.mul (((continuous_jInt_c hω).div_const _).log fun t =>
      (div_pos (jInt_pos_crit hω t) hJ0).ne')
  refine hcont.surjective ?_ ?_
  · rw [uClock_eq_c hω]
    exact Tendsto.const_mul_atTop (inv_pos.2 hξ) (Real.tendsto_log_atTop.comp
      ((tendsto_jInt_atTop_c hω).atTop_div_const hJ0))
  · rw [uClock_eq_c hω]
    refine Tendsto.const_mul_atBot (inv_pos.2 hξ) (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · simpa using (tendsto_jInt_atBot_c hω).div_const (jInt ξ ω 0)
    · exact div_pos (jInt_pos_crit hω t) hJ0

theorem uClock_tClock_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    uClock ξ 0 ω (tClock ξ 0 ω u) = u := by
  obtain ⟨t, ht⟩ := surjective_uClock_c hξ hω u
  rw [tClock_eq_of_uClock_eq_crit hξ hω ht, ht]

theorem tClock_le_iff_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {u t : ℝ} :
    tClock ξ 0 ω u ≤ t ↔ u ≤ uClock ξ 0 ω t := by
  rw [← (strictMono_uClock_crit hξ hω).le_iff_le, uClock_tClock_c hξ hω]

/-- `u(t)(θ_s ω) = u(s+t)(ω) − u(s)(ω)` on `critGood` (twin of `uClock_envFlow`). -/
theorem uClock_envFlow_c (hω : ω ∈ critGood d ξ) (s t : ℝ) :
    uClock ξ 0 (envFlow s ω) t = uClock ξ 0 ω (s + t) - uClock ξ 0 ω s := by
  rw [uClock_of_mem (envFlow_mem_goodSet hω.1.1 s), uClock_of_mem hω.1.1, uClock_of_mem hω.1.1, jInt_envFlow,
    jInt_envFlow, add_zero, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have h0 := (jInt_pos_crit hω 0).ne'
  have hs := (jInt_pos_crit hω s).ne'
  have hst := (jInt_pos_crit hω (s + t)).ne'
  rw [Real.log_div hst hs, Real.log_div hst h0, Real.log_div hs h0]
  ring

/-- `t(v)(θ_s ω) = t(u(s) + v)(ω) − s` on `critGood` (twin of `tClock_envFlow`). -/
theorem tClock_envFlow_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (s v : ℝ) :
    tClock ξ 0 (envFlow s ω) v = tClock ξ 0 ω (uClock ξ 0 ω s + v) - s := by
  refine tClock_eq_of_uClock_eq_crit hξ (envFlow_mem_critGood hω s) ?_
  rw [uClock_envFlow_c hω, add_sub_cancel, uClock_tClock_c hξ hω]
  ring

theorem uShift_mem_critGood (hω : ω ∈ critGood d ξ) (u : ℝ) : uShift ξ 0 u ω ∈ critGood d ξ :=
  envFlow_mem_critGood hω _

/-- `t(v)(Ψ_{u₀} ω) = t(u₀ + v)(ω) − t(u₀)(ω)` on `critGood`. -/
theorem tClock_uShift_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ v : ℝ) :
    tClock ξ 0 (uShift ξ 0 u₀ ω) v = tClock ξ 0 ω (u₀ + v) - tClock ξ 0 ω u₀ := by
  rw [uShift, tClock_envFlow_c hξ hω, uClock_tClock_c hξ hω]

/-- `Y_v(Ψ_{u₀} ω) = Y_{u₀+v}(ω)` on `critGood`. -/
theorem yProc_uShift_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ v : ℝ) :
    yProc ξ 0 (uShift ξ 0 u₀ ω) v = yProc ξ 0 ω (u₀ + v) := by
  rw [yProc, yProc, tClock_uShift_c hξ hω, uShift, qProc_envFlow]
  congr 2
  ring

theorem yProc_zero_pos_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : 0 < yProc ξ 0 ω 0 := by
  rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1]
  have := jInt_pos_crit hω 0
  positivity

theorem yProc_pos_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) : 0 < yProc ξ 0 ω u := by
  rw [yProc, qProc]
  have := jInt_pos_crit hω (tClock ξ 0 ω u)
  positivity

/-- `ξ² Y₀ J₀ = 1` on `critGood`. -/
theorem sq_mul_yProc_zero_mul_jInt_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    ξ ^ 2 * yProc ξ 0 ω 0 * jInt ξ ω 0 = 1 := by
  rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1]
  have := (jInt_pos_crit hω 0).ne'
  field_simp

/-- At the hitting time `τ(ℓ)` of the fresh start from `Y₀` along `w⁺`: `J_{τ(ℓ)} = e^{ξℓ} J₀` (`ℓ ≥ 0`). -/
theorem jInt_fwdTau_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    jInt ξ ω (fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ) = Real.exp (ξ * ℓ) * jInt ξ ω 0 := by
  have hhit : HitsLevel ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ :=
    hitsLevel_of_tendsto hξ.ne' (yProc_zero_pos_c hξ hω) (tendsto_fwdA_fwdPath_c hω) ℓ
  have hτ := fwdTau_eq hξ hhit hℓ
  have h1 := sq_mul_yProc_zero_mul_jInt_c hξ hω
  rw [jInt_eq_fwdA_c hω fwdTau_nonneg]
  linear_combination (-fwdA ξ (fwdPath ω.1) (fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ)) * h1 +
    jInt ξ ω 0 * hτ

/-- **Fresh start, times, on `critGood`** (twin of `tClock_eq_fwdTau`): `t(ℓ) = τ_ℓ(Y₀, w⁺)` for `ℓ ≥ 0`. -/
theorem tClock_eq_fwdTau_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    tClock ξ 0 ω ℓ = fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := by
  refine tClock_eq_of_uClock_eq_crit hξ hω ?_
  have hJ0 := (jInt_pos_crit hω 0).ne'
  rw [uClock_of_mem hω.1.1, jInt_fwdTau_c hξ hω hℓ, mul_div_cancel_right₀ _ hJ0, Real.log_exp]
  field_simp

/-- **Fresh start, the process `Y`, on `critGood`** (twin of `yProc_eq_fwdY`): `Y_ℓ = Y_ℓ(Y₀, w⁺)` for `ℓ ≥ 0`. -/
theorem yProc_eq_fwdY_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    yProc ξ 0 ω ℓ = fwdY ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := by
  have h1 := sq_mul_yProc_zero_mul_jInt_c hξ hω
  have hJ0 := (jInt_pos_crit hω 0).ne'
  have hτ0 : 0 ≤ fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := fwdTau_nonneg
  rw [yProc, tClock_eq_fwdTau_c hξ hω hℓ, qProc, jInt_fwdTau_c hξ hω hℓ, fwdY, fwdPath_apply,
    Real.coe_toNNReal _ hτ0, mul_sub, Real.exp_sub]
  set y := yProc ξ 0 ω 0
  have hy : y = 1 / (ξ ^ 2 * jInt ξ ω 0) := by
    field_simp
    linear_combination h1
  rw [hy]
  field_simp

/-- The line extension of the past of a `critGood` environment is in `critGood`. -/
theorem pastExt_pastMap_mem_critGood (hω : ω ∈ critGood d ξ) : pastExt 0 (pastMap ω) ∈ critGood d ξ := by
  have hfun : ∀ v : ℝ, (pastExt 0 (pastMap ω)).1 v = ω.1 (min v 0) := fun v => by
    show ω.1 (min (min v 0) 0) + 0 * max v 0 = ω.1 (min v 0)
    rw [min_eq_left (min_le_right v 0), zero_mul, add_zero]
  refine ⟨⟨pastExt_pastMap_mem_goodSet hω.1.1, ?_⟩, ?_⟩
  · show IntegrableOn (fun v => Real.exp (ξ * (pastExt 0 (pastMap ω)).1 v)) (Iic 0)
    refine hω.1.2.congr_fun (fun v (hv : v ≤ 0) => ?_) measurableSet_Iic
    simp only [hfun, min_eq_left hv]
  · intro hint
    have e : EqOn (fun v => Real.exp (ξ * (pastExt 0 (pastMap ω)).1 v)) (fun _ => (1 : ℝ)) (Ici 0) := by
      intro v (hv : 0 ≤ v)
      simp only [hfun, min_eq_right hv, hω.1.1.1, mul_zero, Real.exp_zero]
    have h1 := hint.congr_fun e measurableSet_Ici
    rw [integrableOn_const_iff] at h1
    rcases h1 with h1 | h1
    · simp at h1
    · simp at h1

/-- On `(−∞, 0]` (in `u`-time) the line extension of the past has the same clock `t(·)` (twin of
`tClock_pastExt_pastMap`). -/
theorem tClock_pastExt_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {v : ℝ} (hv : v ≤ 0) :
    tClock ξ 0 (pastExt 0 (pastMap ω)) v = tClock ξ 0 ω v := by
  have hη := pastExt_pastMap_mem_critGood hω
  have ht0 : tClock ξ 0 ω v ≤ 0 := (tClock_le_iff_c hξ hω).2 (by rw [uClock_zero]; exact hv)
  refine tClock_eq_of_uClock_eq_crit hξ hη ?_
  rw [uClock_of_mem hη.1.1, jInt_pastExt_pastMap ξ ω ht0, jInt_pastExt_pastMap ξ ω le_rfl,
    ← uClock_of_mem hω.1.1, uClock_tClock_c hξ hω]

/-- On `(−∞, 0]` the line extension of the past has the same `Y`. -/
theorem yProc_pastExt_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {v : ℝ} (hv : v ≤ 0) :
    yProc ξ 0 (pastExt 0 (pastMap ω)) v = yProc ξ 0 ω v := by
  have ht0 : tClock ξ 0 ω v ≤ 0 := (tClock_le_iff_c hξ hω).2 (by rw [uClock_zero]; exact hv)
  have hfun : (pastExt 0 (pastMap ω)).1 (tClock ξ 0 ω v) = ω.1 (tClock ξ 0 ω v) := by
    show ω.1 (min (min (tClock ξ 0 ω v) 0) 0) + 0 * max (tClock ξ 0 ω v) 0 = ω.1 (tClock ξ 0 ω v)
    rw [min_eq_left (min_le_right _ 0), min_eq_left ht0, zero_mul, add_zero]
  rw [yProc, yProc, tClock_pastExt_c hξ hω hv, qProc, qProc, jInt_pastExt_pastMap ξ ω ht0, hfun]

end CritGood

/-! ### Part 3: measurable regularizations off `critGood` -/

section Regular

variable {d : ℕ} {ξ : ℝ}

open Classical in
/-- `t(u)` on `critGood`, `0` elsewhere (jointly measurable, `measurable_tR_uncurry`). -/
def tR (ξ : ℝ) (ω : envSpace d) (u : ℝ) : ℝ := if ω ∈ critGood d ξ then tClock ξ 0 ω u else 0

/-- `Y_u = q(t(u))/ξ²` built from `tR`. -/
def yR (ξ : ℝ) (ω : envSpace d) (u : ℝ) : ℝ := qProc ξ ω (tR ξ ω u) / ξ ^ 2

/-- `Ψ_u` built from `tR`. -/
def uShiftR (ξ u : ℝ) (ω : envSpace d) : envSpace d := envFlow (tR ξ ω u) ω

theorem tR_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) : tR ξ ω u = tClock ξ 0 ω u := by
  simp [tR, hω]

theorem yR_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) : yR ξ ω u = yProc ξ 0 ω u := by
  rw [yR, tR_of_mem hω]; rfl

theorem uShiftR_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) : uShiftR ξ u ω = uShift ξ 0 u ω := by
  rw [uShiftR, tR_of_mem hω]; rfl

theorem measurable_tR_uncurry (hξ : 0 < ξ) : Measurable fun p : ℝ × envSpace d => tR ξ p.2 p.1 := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : (fun p : ℝ × envSpace d => tR ξ p.2 p.1) ⁻¹' Iic x =
      ({p | p.2 ∈ critGood d ξ} ∩ {p | p.1 ≤ uClock ξ 0 p.2 x}) ∪
        ({p | p.2 ∈ critGood d ξ}ᶜ ∩ {_p | (0 : ℝ) ≤ x}) := by
    ext p
    by_cases hp : p.2 ∈ critGood d ξ
    · simp [tR, hp, tClock_le_iff_c hξ hp]
    · simp [tR, hp]
  rw [e]
  have hG : MeasurableSet {p : ℝ × envSpace d | p.2 ∈ critGood d ξ} := measurable_snd (measurableSet_critGood ξ)
  exact (hG.inter (measurableSet_le measurable_fst ((measurable_uClock ξ 0 x).comp measurable_snd))).union
    (hG.compl.inter (MeasurableSet.const _))

theorem measurable_tR (hξ : 0 < ξ) (u : ℝ) : Measurable fun ω : envSpace d => tR ξ ω u :=
  (measurable_tR_uncurry hξ).comp (measurable_const.prodMk measurable_id)

theorem measurable_yR (hξ : 0 < ξ) (u : ℝ) : Measurable fun ω : envSpace d => yR ξ ω u :=
  ((measurable_qProc_uncurry ξ).comp ((measurable_tR hξ u).prodMk measurable_id)).div_const _

theorem measurable_uShiftR (hξ : 0 < ξ) (u : ℝ) : Measurable (uShiftR (d := d) ξ u) :=
  measurable_envFlow.comp ((measurable_tR hξ u).prodMk measurable_id)

/-- The product functional `∏_{i∈S} e^{−p (t(c_i) − t(b_i))} (Y_{c_i}/Y_{b_i})^κ` (regularized off `critGood`). -/
def gProd (ξ p κ : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) (ω : envSpace d) : ℝ≥0∞ :=
  ∏ i ∈ S, ENNReal.ofReal (Real.exp (-p * (tR ξ ω (c i) - tR ξ ω (b i))) * (yR ξ ω (c i) / yR ξ ω (b i)) ^ κ)

theorem measurable_gProd (hξ : 0 < ξ) (p κ : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) :
    Measurable (gProd (d := d) ξ p κ S b c) :=
  Finset.measurable_prod S fun _ _ => ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul ((measurable_tR hξ _).sub (measurable_tR hξ _)))).mul
      (((measurable_yR hξ _).div (measurable_yR hξ _)).pow_const κ))

/-- Shift of the product functional: `G_{S,b,c}(Ψ_u ω) = G_{S,u+b,u+c}(ω)` on `critGood`. -/
theorem gProd_uShift (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (p κ : ℝ) (S : Finset ℕ)
    (b c : ℕ → ℝ) (u : ℝ) :
    gProd ξ p κ S b c (uShift ξ 0 u ω) = gProd ξ p κ S (fun i => u + b i) (fun i => u + c i) ω := by
  have hΨ := uShift_mem_critGood (ξ := ξ) hω u
  refine Finset.prod_congr rfl fun _ _ => ?_
  rw [tR_of_mem hΨ, tR_of_mem hΨ, yR_of_mem hΨ, yR_of_mem hΨ, tR_of_mem hω, tR_of_mem hω, yR_of_mem hω,
    yR_of_mem hω, tClock_uShift_c hξ hω, tClock_uShift_c hξ hω, yProc_uShift_c hξ hω, yProc_uShift_c hξ hω]
  congr 4
  ring

/-- The product functional of intervals in `(−∞, 0]` is read off the line extension of the past. -/
theorem gProd_pastExt (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (p κ : ℝ) (S : Finset ℕ)
    (b c : ℕ → ℝ) (hb : ∀ i ∈ S, b i ≤ 0) (hc : ∀ i ∈ S, c i ≤ 0) :
    gProd ξ p κ S b c (pastExt 0 (pastMap ω)) = gProd ξ p κ S b c ω := by
  have hη := pastExt_pastMap_mem_critGood hω
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [tR_of_mem hη, tR_of_mem hη, yR_of_mem hη, yR_of_mem hη, tR_of_mem hω, tR_of_mem hω, yR_of_mem hω,
    yR_of_mem hω, tClock_pastExt_c hξ hω (hb i hi), tClock_pastExt_c hξ hω (hc i hi),
    yProc_pastExt_c hξ hω (hb i hi), yProc_pastExt_c hξ hω (hc i hi)]

end Regular

/-! ### Part 4: the measure-level statements -/

section Law

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

theorem gProd_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (ξ p κ : ℝ) (b c : ℕ → ℝ) (ω : envSpace d) :
    gProd ξ p κ (insert a s) b c ω =
      ENNReal.ofReal (Real.exp (-p * (tR ξ ω (c a) - tR ξ ω (b a))) * (yR ξ ω (c a) / yR ξ ω (b a)) ^ κ) *
        gProd ξ p κ s b c ω := by
  unfold gProd; exact Finset.prod_insert ha

theorem gProd_ne_top (ξ p κ : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) (ω : envSpace d) : gProd ξ p κ S b c ω ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem gProd_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (p κ : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) :
    gProd ξ p κ S b c ω = ∏ i ∈ S, ENNReal.ofReal (Real.exp (-p * (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))) *
      (yProc ξ 0 ω (c i) / yProc ξ 0 ω (b i)) ^ κ) := by
  unfold gProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tR_of_mem hω, tR_of_mem hω, yR_of_mem hω, yR_of_mem hω]

/-- The past of a glued environment does not depend on the forward path. -/
theorem pastMap_glueEnv (B B' X : C(ℝ≥0, ℝ)) (x : DistRd d × UnitAddCircle) :
    pastMap (glueEnv ((B, X), x)) = pastMap (glueEnv ((B', X), x)) := by
  refine Prod.ext ?_ rfl
  ext t
  show LBMHigherDim.Copy.twoSidedPath (B, X) (min t 0) = LBMHigherDim.Copy.twoSidedPath (B', X) (min t 0)
  rw [twoSidedPath_of_nonpos _ (min_le_right t 0), twoSidedPath_of_nonpos _ (min_le_right t 0)]

/-- The forward path of a glued environment is the forward Brownian input. -/
theorem fwdPath_glueEnv {B : C(ℝ≥0, ℝ)} (hB : B 0 = 0) (X : C(ℝ≥0, ℝ)) (x : DistRd d × UnitAddCircle) :
    fwdPath (glueEnv ((B, X), x)).1 = B := by
  ext t
  have h := twoSidedPath_of_nonneg (B, X) (NNReal.coe_nonneg t)
  simp only [Real.toNNReal_coe, hB, sub_zero] at h
  exact h

/-- **Independence of the forward path and the past under `P_*`** (by construction of `critLaw`; the `a = 0` twin of
`map_fwd_past_palmLaw`): for measurable `Φ`, `E_*[Φ(past, w⁺)] = E_*[∫ Φ(past, V) dW(V)]`. -/
theorem lintegral_past_fwd (hξ : 0 < ξ) [IsProbabilityMeasure μG] {Φ : envSpace d × C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (pastExt 0 (pastMap ω), fwdPath ω.1) ∂(critLaw d ξ μG) =
      ∫⁻ ω, ∫⁻ V, Φ (pastExt 0 (pastMap ω), V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) := by
  have := isProbabilityMeasure_critPastLaw hξ
  have hπ : Measurable fun ω : envSpace d => pastExt 0 (pastMap ω) := (measurable_pastExt 0).comp measurable_pastMap
  let ρ : C(ℝ≥0, ℝ) × (DistRd d × UnitAddCircle) → envSpace d := fun y =>
    pastExt 0 (pastMap (glueEnv (((0 : C(ℝ≥0, ℝ)), y.1), y.2)))
  have hρ : Measurable ρ := hπ.comp (measurable_glueEnv.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hG : Measurable fun η => ∫⁻ V, Φ (η, V) ∂BouRabeeGwynne.realWienerLaw := hΦ.lintegral_prod_right'
  have hpast : ∀ e : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle),
      pastExt 0 (pastMap (glueEnv e)) = ρ (e.1.2, e.2) := fun e => by
    show pastExt 0 (pastMap (glueEnv ((e.1.1, e.1.2), e.2))) = _
    rw [pastMap_glueEnv e.1.1 0 e.1.2 e.2]
  have hae : ∀ᵐ e ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)),
      e.1.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae LBMHigherDim.DMS.ae_realWiener_zero)
  have hA := (measurePreserving_prodAssoc BouRabeeGwynne.realWienerLaw (critPastLaw ξ) (μG.prod circleLaw))
  have hemb := MeasurableEquiv.measurableEmbedding
    (MeasurableEquiv.prodAssoc (α := C(ℝ≥0, ℝ)) (β := C(ℝ≥0, ℝ)) (γ := DistRd d × UnitAddCircle))
  have hm1 : Measurable fun ω : envSpace d => Φ (pastExt 0 (pastMap ω), fwdPath ω.1) :=
    hΦ.comp (hπ.prodMk (measurable_fwdPath.comp measurable_fst))
  have hm2 : Measurable fun ω : envSpace d => ∫⁻ V, Φ (pastExt 0 (pastMap ω), V) ∂BouRabeeGwynne.realWienerLaw :=
    hG.comp hπ
  unfold critLaw
  rw [lintegral_map hm1 measurable_glueEnv, lintegral_map hm2 measurable_glueEnv]
  calc ∫⁻ e, Φ (pastExt 0 (pastMap (glueEnv e)), fwdPath (glueEnv e).1)
        ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw))
      = ∫⁻ e, (fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) × (DistRd d × UnitAddCircle) => Φ (ρ z.2, z.1))
          (MeasurableEquiv.prodAssoc e)
          ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with e he
        rw [hpast]
        obtain ⟨⟨B, X⟩, x⟩ := e
        show Φ (ρ (X, x), fwdPath (glueEnv ((B, X), x)).1) = Φ (ρ (X, x), B)
        rw [fwdPath_glueEnv he]
    _ = ∫⁻ z, Φ (ρ z.2, z.1) ∂(BouRabeeGwynne.realWienerLaw.prod ((critPastLaw ξ).prod (μG.prod circleLaw))) :=
        hA.lintegral_comp_emb hemb (fun z => Φ (ρ z.2, z.1))
    _ = ∫⁻ y, ∫⁻ V, Φ (ρ y, V) ∂BouRabeeGwynne.realWienerLaw ∂((critPastLaw ξ).prod (μG.prod circleLaw)) :=
        lintegral_prod_symm' _ (hΦ.comp ((hρ.comp measurable_snd).prodMk measurable_fst))
    _ = ∫⁻ z, (fun y => ∫⁻ V, Φ (ρ y, V) ∂BouRabeeGwynne.realWienerLaw) z.2
          ∂(BouRabeeGwynne.realWienerLaw.prod ((critPastLaw ξ).prod (μG.prod circleLaw))) := by
        have hm4 : Measurable fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) × (DistRd d × UnitAddCircle) =>
            ∫⁻ V, Φ (ρ z.2, V) ∂BouRabeeGwynne.realWienerLaw := (hG.comp hρ).comp measurable_snd
        rw [lintegral_prod_symm' _ hm4]
        simp only [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ e, (fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) × (DistRd d × UnitAddCircle) =>
            ∫⁻ V, Φ (ρ z.2, V) ∂BouRabeeGwynne.realWienerLaw) (MeasurableEquiv.prodAssoc e)
          ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)) :=
        (hA.lintegral_comp_emb hemb (fun z => ∫⁻ V, Φ (ρ z.2, V) ∂BouRabeeGwynne.realWienerLaw)).symm
    _ = ∫⁻ e, ∫⁻ V, Φ (pastExt 0 (pastMap (glueEnv e)), V) ∂BouRabeeGwynne.realWienerLaw
          ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)) := by
        refine lintegral_congr fun e => ?_
        rw [hpast]
        rfl

variable [IsProbabilityMeasure μG]

theorem map_uShiftR (hξ : 0 < ξ) (hinv : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (u : ℝ) : (critLaw d ξ μG).map (uShiftR ξ u) = critLaw d ξ μG := by
  conv_rhs => rw [← hinv u]
  refine Measure.map_congr ?_
  filter_upwards [(ae_critGood_critLaw (μG := μG) hξ).2] with ω hω using uShiftR_of_mem hω u

/-- **Shift invariance of the product functional** (from Ψ_u-invariance, R2d). -/
theorem lintegral_gProd_shift (hξ : 0 < ξ)
    (hinv : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) (p κ : ℝ) (S : Finset ℕ)
    (b c : ℕ → ℝ) (u : ℝ) :
    ∫⁻ ω, gProd ξ p κ S (fun i => u + b i) (fun i => u + c i) ω ∂(critLaw d ξ μG) =
      ∫⁻ ω, gProd ξ p κ S b c ω ∂(critLaw d ξ μG) := by
  have h := lintegral_map (μ := critLaw d ξ μG) (measurable_gProd hξ p κ S b c) (measurable_uShiftR hξ u)
  rw [map_uShiftR hξ hinv u] at h
  rw [h]
  refine lintegral_congr_ae ?_
  filter_upwards [(ae_critGood_critLaw (μG := μG) hξ).2] with ω hω
  rw [uShiftR_of_mem hω, gProd_uShift hξ hω]

/-- The fresh-start factor `F_ℓ(y, V) = e^{−p τ_ℓ(y,V)} (Y_ℓ(y,V)/y)^κ`. -/
def fsF (ξ p κ ℓ y : ℝ) (V : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-p * fwdTau ξ y V ℓ) * (fwdY ξ y V ℓ / y) ^ κ)

theorem measurable_fsF (ξ p κ ℓ : ℝ) : Measurable fun z : ℝ × C(ℝ≥0, ℝ) => fsF ξ p κ ℓ z.1 z.2 :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (measurable_const.mul (measurable_fwdTau_snd ξ ℓ))).mul
    (((measurable_fwdY_snd ξ ℓ).div measurable_fst).pow_const κ))

theorem factor_eq_fsF (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (p κ : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ENNReal.ofReal (Real.exp (-p * (tR ξ ω ℓ - tR ξ ω 0)) * (yR ξ ω ℓ / yR ξ ω 0) ^ κ) =
      fsF ξ p κ ℓ (yR ξ (pastExt 0 (pastMap ω)) 0) (fwdPath ω.1) := by
  have hη := pastExt_pastMap_mem_critGood hω
  rw [fsF, tR_of_mem hω, tR_of_mem hω, yR_of_mem hω, yR_of_mem hω, yR_of_mem hη, yProc_pastExt_c hξ hω le_rfl,
    tClock_zero_crit hξ hω, sub_zero, tClock_eq_fwdTau_c hξ hω hℓ, yProc_eq_fwdY_c hξ hω hℓ]

/-- **One step of the chaining** (Markov at the deterministic `u`-time of the last interval's left end, which has been
shifted to `0`): `E_*[G_{insert a s}] ≤ e^{−λ ℓ} E_*[G_s]` when `I_a = [0, ℓ]` and all `I_j ⊂ (−∞, 0]`. -/
theorem lintegral_gProd_insert_le (hξ : 0 < ξ) {p : ℝ} (hp : 0 < p) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (b c : ℕ → ℝ) (hb0 : b a = 0) (hℓ : 0 ≤ c a) (hs : ∀ j ∈ s, b j ≤ 0 ∧ c j ≤ 0) :
    ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) (insert a s) b c ω ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (Real.exp (-(lamA 0 p * c a))) *
        ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) s b c ω ∂(critLaw d ξ μG) := by
  have hgood := (ae_critGood_critLaw (μG := μG) hξ).2
  let Φ : envSpace d × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun z =>
    fsF ξ p (lamA 0 p / ξ) (c a) (yR ξ z.1 0) z.2 * gProd ξ p (lamA 0 p / ξ) s b c z.1
  have hΦ : Measurable Φ :=
    ((measurable_fsF ξ p _ (c a)).comp (((measurable_yR hξ 0).comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_gProd hξ p _ s b c).comp measurable_fst)
  calc ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) (insert a s) b c ω ∂(critLaw d ξ μG)
      = ∫⁻ ω, Φ (pastExt 0 (pastMap ω), fwdPath ω.1) ∂(critLaw d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgood] with ω hω
        show _ = fsF ξ p (lamA 0 p / ξ) (c a) (yR ξ (pastExt 0 (pastMap ω)) 0) (fwdPath ω.1) *
          gProd ξ p (lamA 0 p / ξ) s b c (pastExt 0 (pastMap ω))
        rw [gProd_insert ha, hb0, factor_eq_fsF hξ hω p _ hℓ,
          gProd_pastExt hξ hω p _ s b c (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2)]
    _ = ∫⁻ ω, ∫⁻ V, Φ (pastExt 0 (pastMap ω), V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) :=
        lintegral_past_fwd hξ hΦ
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lamA 0 p * c a))) *
          gProd ξ p (lamA 0 p / ξ) s b c (pastExt 0 (pastMap ω)) ∂(critLaw d ξ μG) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood] with ω hω
        have hη := pastExt_pastMap_mem_critGood hω
        show ∫⁻ V, fsF ξ p (lamA 0 p / ξ) (c a) (yR ξ (pastExt 0 (pastMap ω)) 0) V *
          gProd ξ p (lamA 0 p / ξ) s b c (pastExt 0 (pastMap ω)) ∂BouRabeeGwynne.realWienerLaw ≤ _
        rw [lintegral_mul_const' _ _ (gProd_ne_top _ _ _ _ _ _ _)]
        gcongr
        rw [yR_of_mem hη]
        exact lintegral_ratio_fwd_le hξ (yProc_pos_c hξ hη 0) hp (c a)
    _ = ENNReal.ofReal (Real.exp (-(lamA 0 p * c a))) *
          ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) s b c ω ∂(critLaw d ξ μG) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hgood] with ω hω
        exact gProd_pastExt hξ hω p _ s b c (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2)

theorem le_of_toLex_le {b c : ℕ → ℝ} {i j : ℕ} (hle : toLex (b j, c j) ≤ toLex (b i, c i))
    (hbi : b i ≤ c i) (hd : c i ≤ b j ∨ c j ≤ b i) : c j ≤ b i := by
  rcases hd with h | h
  · rcases Prod.Lex.toLex_le_toLex.1 hle with h1 | ⟨h1, h2⟩
    · linarith
    · linarith
  · exact h

/-- **Chaining** (the exact `a = 0` replacement of `DecayProduct.decay_product`, forward ratio form):
`E_*[∏_{i∈S} e^{−p(t(c_i) − t(b_i))} (Y_{c_i}/Y_{b_i})^{λ/ξ}] ≤ ∏_{i∈S} e^{−λ (c_i − b_i)}`, `λ = λ₀(p)`. -/
theorem lintegral_gProd_le (hξ : 0 < ξ)
    (hinv : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) {p : ℝ} (hp : 0 < p)
    (S : Finset ℕ) (b c : ℕ → ℝ) (hbc : ∀ i ∈ S, b i ≤ c i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) :
    ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) S b c ω ∂(critLaw d ξ μG) ≤
      ∏ i ∈ S, ENNReal.ofReal (Real.exp (-(lamA 0 p * (c i - b i)))) := by
  have hP := (ae_critGood_critLaw (μG := μG) hξ).1
  revert hbc hdisj
  refine Finset.induction_on_max_value (fun i => toLex (b i, c i)) S ?_ ?_
  · intro _ _
    simp [gProd]
  · intro a s ha hmax ih hbc hdisj
    have has : a ∈ insert a s := Finset.mem_insert_self a s
    have hbc' : ∀ i ∈ s, b i ≤ c i := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i ≤ b j ∨ c j ≤ b i := fun i hi j hj =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hca : ∀ j ∈ s, c j ≤ b a := fun j hj =>
      le_of_toLex_le (hmax j hj) (hbc a has)
        (hdisj a has j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj)))
    rw [← lintegral_gProd_shift hξ hinv p _ (insert a s) b c (-b a), Finset.prod_insert ha]
    calc ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) (insert a s) (fun i => -b a + b i) (fun i => -b a + c i) ω
          ∂(critLaw d ξ μG)
        ≤ ENNReal.ofReal (Real.exp (-(lamA 0 p * (-b a + c a)))) *
            ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) s (fun i => -b a + b i) (fun i => -b a + c i) ω ∂(critLaw d ξ μG) :=
          lintegral_gProd_insert_le hξ hp ha _ _ (by simp) (by linarith [hbc a has])
            (fun j hj => ⟨by linarith [hbc' j hj, hca j hj], by linarith [hca j hj]⟩)
      _ = ENNReal.ofReal (Real.exp (-(lamA 0 p * (c a - b a)))) *
            ∫⁻ ω, gProd ξ p (lamA 0 p / ξ) s b c ω ∂(critLaw d ξ μG) := by
          rw [lintegral_gProd_shift hξ hinv p _ s b c (-b a), neg_add_eq_sub]
      _ ≤ _ := by gcongr; exact ih hbc' hdisj'

omit [IsProbabilityMeasure μG] in
theorem map_qBplus_critInput (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (critInput d ξ μG).map (fun p => (p.1.2.1, p.1.1)) = (qLaw ξ).prod BouRabeeGwynne.realWienerLaw := by
  have := isProbabilityMeasure_qLaw hξ
  have e : (fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => (p.1.2.1, p.1.1)) =
      Prod.swap ∘ (Prod.map id Prod.fst) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map measurable_swap ((measurable_id.prodMap measurable_fst).comp measurable_fst),
    ← Measure.map_map (measurable_id.prodMap measurable_fst) measurable_fst, critInput, Measure.map_fst_prod,
    measure_univ, one_smul, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.prod_swap]

/-- The forward product functional of `(q, B)`: `∏_{i∈S} e^{−p(τ_{β_i} − τ_{α_i})} (Y_{β_i}/Y_{α_i})^κ`, started from
`y = q/ξ²` along `B`. -/
def fProd (ξ p κ : ℝ) (S : Finset ℕ) (α β : ℕ → ℝ) (z : ℝ × C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ∏ i ∈ S, ENNReal.ofReal (Real.exp (-p * (fwdTau ξ (z.1 / ξ ^ 2) z.2 (β i) - fwdTau ξ (z.1 / ξ ^ 2) z.2 (α i))) *
    (fwdY ξ (z.1 / ξ ^ 2) z.2 (β i) / fwdY ξ (z.1 / ξ ^ 2) z.2 (α i)) ^ κ)

omit [IsProbabilityMeasure μG] in
theorem measurable_fProd (ξ p κ : ℝ) (S : Finset ℕ) (α β : ℕ → ℝ) : Measurable (fProd ξ p κ S α β) := by
  have hm : Measurable fun z : ℝ × C(ℝ≥0, ℝ) => (z.1 / ξ ^ 2, z.2) :=
    (measurable_fst.div_const _).prodMk measurable_snd
  have hτ : ∀ ℓ, Measurable fun z : ℝ × C(ℝ≥0, ℝ) => fwdTau ξ (z.1 / ξ ^ 2) z.2 ℓ := fun ℓ =>
    (measurable_fwdTau_snd ξ ℓ).comp hm
  have hY : ∀ ℓ, Measurable fun z : ℝ × C(ℝ≥0, ℝ) => fwdY ξ (z.1 / ξ ^ 2) z.2 ℓ := fun ℓ =>
    (measurable_fwdY_snd ξ ℓ).comp hm
  exact Finset.measurable_prod S fun i _ => ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul ((hτ _).sub (hτ _)))).mul (((hY _).div (hY _)).pow_const κ))

/-- **Time reversal** (CD-R R1.2 (c) mirror identity + `(q, B⁻) =_d (q, B⁺)`): the product functional with exponent
`−κ` of the intervals `[b_i − T, c_i − T] ⊂ (−∞, 0]` has the same `P_*`-mean as the one with exponent `+κ` of the
reflected intervals `[T − c_i, T − b_i] ⊂ [0, ∞)`. -/
theorem lintegral_gProd_neg_eq (hξ : 0 < ξ) (p κ : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) (T : ℝ)
    (hT : ∀ i ∈ S, b i ≤ T ∧ c i ≤ T) :
    ∫⁻ ω, gProd ξ p (-κ) S (fun i => -T + b i) (fun i => -T + c i) ω ∂(critLaw d ξ μG) =
      ∫⁻ ω, gProd ξ p κ S (fun i => T - c i) (fun i => T - b i) ω ∂(critLaw d ξ μG) := by
  have := isProbabilityMeasure_qLaw hξ
  have hΨ := measurable_fProd ξ p κ S (fun i => T - c i) (fun i => T - b i)
  have hm2 : Measurable fun x : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => x.1.2 :=
    measurable_snd.comp measurable_fst
  have hm3 : Measurable fun x : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => (x.1.2.1, x.1.1) :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst)
  rw [critLaw_eq_map hξ μG, lintegral_map (measurable_gProd hξ _ _ _ _ _) (measurable_critGlue ξ),
    lintegral_map (measurable_gProd hξ _ _ _ _ _) (measurable_critGlue ξ)]
  calc ∫⁻ x, gProd ξ p (-κ) S (fun i => -T + b i) (fun i => -T + c i) (critGlue d ξ x) ∂critInput d ξ μG
      = ∫⁻ x, fProd ξ p κ S (fun i => T - c i) (fun i => T - b i) x.1.2 ∂critInput d ξ μG := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_critInput hξ μG] with x hx
        obtain ⟨hq, h₁, h₂⟩ := hx
        have hω := glue_mem_critGood hξ hq h₁ h₂ x.2
        have hy : 0 < x.1.2.1 / ξ ^ 2 := div_pos hq (by positivity)
        simp only [critGlue] at hω ⊢
        rw [gProd_of_mem hω]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hb : 0 ≤ T - b i := by linarith [(hT i hi).1]
        have hc : 0 ≤ T - c i := by linarith [(hT i hi).2]
        have eb : -T + b i = -(T - b i) := by ring
        have ec : -T + c i = -(T - c i) := by ring
        have hYb := fwdY_pos' (ξ := ξ) hy x.1.2.2 (T - b i)
        have hYc := fwdY_pos' (ξ := ξ) hy x.1.2.2 (T - c i)
        rw [eb, ec, tClock_glue_neg hξ hq h₁ h₂ x.2 hb, tClock_glue_neg hξ hq h₁ h₂ x.2 hc,
          yProc_neg_eq_fwdY hξ hq h₁ h₂ x.2 hb, yProc_neg_eq_fwdY hξ hq h₁ h₂ x.2 hc,
          Real.rpow_neg (div_pos hYc hYb).le, ← Real.inv_rpow (div_pos hYc hYb).le, inv_div]
        congr 3
        ring
    _ = ∫⁻ z, fProd ξ p κ S (fun i => T - c i) (fun i => T - b i) z
          ∂((qLaw ξ).prod BouRabeeGwynne.realWienerLaw) := by
        rw [← map_qB_critInput hξ μG, lintegral_map hΨ hm2]
    _ = ∫⁻ x, fProd ξ p κ S (fun i => T - c i) (fun i => T - b i) (x.1.2.1, x.1.1) ∂critInput d ξ μG := by
        rw [← map_qBplus_critInput hξ μG, lintegral_map hΨ hm3]
    _ = ∫⁻ x, gProd ξ p κ S (fun i => T - c i) (fun i => T - b i) (critGlue d ξ x) ∂critInput d ξ μG := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_critInput hξ μG] with x hx
        obtain ⟨hq, h₁, h₂⟩ := hx
        have hω := glue_mem_critGood hξ hq h₁ h₂ x.2
        simp only [critGlue] at hω ⊢
        rw [gProd_of_mem hω]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hb : 0 ≤ T - b i := by linarith [(hT i hi).1]
        have hc : 0 ≤ T - c i := by linarith [(hT i hi).2]
        rw [tClock_glue_pos hξ hq h₁ h₂ x.2 hb, tClock_glue_pos hξ hq h₁ h₂ x.2 hc,
          yProc_glue_eq_fwdY hξ hq h₁ h₂ x.2 hb, yProc_glue_eq_fwdY hξ hq h₁ h₂ x.2 hc]

omit [IsProbabilityMeasure μG] in
/-- Pointwise `2 e^{−pΣΔ_i} ≤ e^{−pΣΔ_i}(R + R^{−1})` with `R = ∏ (Y_{c_i}/Y_{b_i})^κ`, in the `gProd` form. -/
theorem two_mul_le_gProd (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (p κ : ℝ) (S : Finset ℕ)
    (b c : ℕ → ℝ) :
    2 * ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i)))) ≤
      gProd ξ p κ S b c ω + gProd ξ p (-κ) S b c ω := by
  set Z := Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i)))
  set R := ∏ i ∈ S, (yProc ξ 0 ω (c i) / yProc ξ 0 ω (b i)) ^ κ
  have hr : ∀ i, 0 < yProc ξ 0 ω (c i) / yProc ξ 0 ω (b i) := fun i =>
    div_pos (yProc_pos_c hξ hω _) (yProc_pos_c hξ hω _)
  have hR : 0 < R := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hr i) _
  have hZ : 0 < Z := Real.exp_pos _
  have hexp : ∏ i ∈ S, Real.exp (-p * (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))) = Z := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have h1 : gProd ξ p κ S b c ω = ENNReal.ofReal (Z * R) := by
    rw [gProd_of_mem hω, ← ENNReal.ofReal_prod_of_nonneg fun i _ =>
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hr i) _)).le, Finset.prod_mul_distrib, hexp]
  have h2 : gProd ξ p (-κ) S b c ω = ENNReal.ofReal (Z * R⁻¹) := by
    rw [gProd_of_mem hω, ← ENNReal.ofReal_prod_of_nonneg fun i _ =>
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hr i) _)).le, Finset.prod_mul_distrib, hexp,
      ← Finset.prod_inv_distrib]
    congr 2
    exact Finset.prod_congr rfl fun i _ => Real.rpow_neg (hr i).le κ
  have h3 : 2 ≤ R + R⁻¹ := by
    have e : R + R⁻¹ - 2 = (R - 1) ^ 2 / R := by field_simp; ring
    have : 0 ≤ (R - 1) ^ 2 / R := by positivity
    linarith
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * Z = Z * 2 := mul_comm _ _
    _ ≤ Z * (R + R⁻¹) := mul_le_mul_of_nonneg_left h3 hZ.le
    _ = Z * R + Z * R⁻¹ := mul_add _ _ _

/-- **(3.10) exactly, under Ψ-invariance**: `E_* e^{−p Σ_i (t(c_i) − t(b_i))} ≤ e^{−√(2p) Σ_i (c_i − b_i)}` for every
`p > 0` and every finite family of pairwise disjoint intervals `[b_i, c_i]`. -/
theorem lintegral_exp_neg_sum_le (hξ : 0 < ξ)
    (hinv : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) {p : ℝ} (hp : 0 < p)
    (S : Finset ℕ) (b c : ℕ → ℝ) (hbc : ∀ i ∈ S, b i ≤ c i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
        ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * p) * ∑ i ∈ S, (c i - b i)))) := by
  have hgood := (ae_critGood_critLaw (μG := μG) hξ).2
  set κ := lamA 0 p / ξ
  set E := ∏ i ∈ S, ENNReal.ofReal (Real.exp (-(lamA 0 p * (c i - b i)))) with hEdef
  have hE : E = ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * p) * ∑ i ∈ S, (c i - b i)))) := by
    have hlam : lamA 0 p = Real.sqrt (2 * p) := by simp [lamA]
    rw [hEdef, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum, hlam,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hA := lintegral_gProd_le hξ hinv hp S b c hbc hdisj
  set T := ∑ i ∈ S, |c i|
  have hT : ∀ i ∈ S, b i ≤ T ∧ c i ≤ T := fun i hi => by
    have h1 : |c i| ≤ T := Finset.single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg (c j)) hi
    have h2 := le_abs_self (c i)
    exact ⟨by linarith [hbc i hi], by linarith⟩
  have hB : ∫⁻ ω, gProd ξ p (-κ) S b c ω ∂(critLaw d ξ μG) ≤ E := by
    rw [← lintegral_gProd_shift hξ hinv p (-κ) S b c (-T), lintegral_gProd_neg_eq hξ p κ S b c T hT]
    have h := lintegral_gProd_le hξ hinv hp S (fun i => T - c i) (fun i => T - b i)
      (fun i hi => by show T - c i ≤ T - b i; linarith [hbc i hi])
      (fun i hi j hj hij => by
        show T - b i ≤ T - c j ∨ T - b j ≤ T - c i
        rcases hdisj j hj i hi (Ne.symm hij) with h | h
        · left; linarith
        · right; linarith)
    refine h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    congr 3
    ring
  have h2 : 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
      ∂(critLaw d ξ μG) ≤ 2 * E := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    calc ∫⁻ ω, 2 * ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
          ∂(critLaw d ξ μG)
        ≤ ∫⁻ ω, (gProd ξ p κ S b c ω + gProd ξ p (-κ) S b c ω) ∂(critLaw d ξ μG) :=
          lintegral_mono_ae (by filter_upwards [hgood] with ω hω using two_mul_le_gProd hξ hω p κ S b c)
      _ = ∫⁻ ω, gProd ξ p κ S b c ω ∂(critLaw d ξ μG) + ∫⁻ ω, gProd ξ p (-κ) S b c ω ∂(critLaw d ξ μG) :=
          lintegral_add_left (measurable_gProd hξ p κ S b c) _
      _ ≤ E + E := add_le_add hA hB
      _ = 2 * E := (two_mul E).symm
  rw [← hE]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

end Law

end FreshStart

/-! ### The conditional node theorem and headline (early start, D-6 / CR16) -/

variable {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **`cd.prop.3.3@crit-1`, display (3.10)** (CD Proposition 3.3, `source/conformal-dimension-2026-11-23.txt`
l. 445–454, proof l. 456–468), conditional on the R2d headline `map_uShift_critLaw` (binder `hR2d`, verbatim):
for every `p > 0` and every finite family of pairwise disjoint intervals `I_i = [b_i, c_i]`,
`E_* exp(−p Σ_i [t(c_i) − t(b_i)]) ≤ exp(−λ₀(p) Σ_i |I_i|)`, `λ₀(p) = √(2p)` — exactly as stated in CD (no constant,
no loss in the rate, intervals of any length). The operator-norm identity (3.9) is not part of this theorem (GCR in the
R4 report: it is consumed only by the BYPASS spectral route). -/
theorem lintegral_exp_neg_sum_tClock_le_crit_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) {p : ℝ} (hp : 0 < p)
    (S : Finset ℕ) (b c : ℕ → ℝ) (hbc : ∀ i ∈ S, b i ≤ c i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
        ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * p) * ∑ i ∈ S, (c i - b i)))) :=
  FreshStart.lintegral_exp_neg_sum_le hξ (fun u => hR2d hξ hG u) hp S b c hbc hdisj

/-- **R4 headline, conditional form** (`decay_product_crit` of `planning/PACKETS-CD.md`, early start D-6 / CR16): the
only extra hypothesis `hR2d` is the R2d headline `map_uShift_critLaw`, verbatim. Holds with `C = 1` by the exact
(3.10) (`lintegral_exp_neg_sum_tClock_le_crit_of`) since `√(2p') ≤ √(2p)`. -/
theorem decay_product_crit_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) {p p' : ℝ}
    (hp' : 0 < p') (hpp : p' < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
          ∂(critLaw d ξ μG) ≤
        ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i - b i)))) := by
  refine ⟨1, zero_le_one, fun S b c hbc hdisj => ?_⟩
  have hp : 0 < p := hp'.trans hpp
  have hbc' : ∀ i ∈ S, b i ≤ c i := fun i hi => by linarith [hbc i hi]
  refine (lintegral_exp_neg_sum_tClock_le_crit_of hR2d hξ hG hp S b c hbc' hdisj).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [one_mul]
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsum : 0 ≤ ∑ i ∈ S, (c i - b i) := Finset.sum_nonneg fun i hi => by linarith [hbc' i hi]
  have hsq : Real.sqrt (2 * p') ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hsq hsum]

end CriticalCase.CD.Radial
