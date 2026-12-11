import LBMHigherDim.Sphere.Kernel
import GMCTilings.Field.MovingAverage
import GMCTilings.Field.MovingAverageLaw
import Mathlib

/-!
# The derivatives of the moving average, pathwise (blueprint L4, Proposition L4.15, Lemma L4.11)

For a continuous path `ω` of polynomial growth and `λ > 0`, `E_λ(ω)_t = ∫_0^∞ e^{−λu} ω(t − u) du` (`expAvg`) satisfies
`E_λ′ = ω − λ E_λ` (`hasDerivAt_expAvg`; no Itô calculus, only the fundamental theorem of calculus). With
`T_k = ∑_i κ_i (−λ_i)^k E_{λ_i}` (`tK`) and `q_d = ∑_i κ_i e^{−λ_i u}` (`qd_eq_gK`), `S_d(ω) = T_0 − T_0(0)` and, for
`1 ≤ k ≤ c`, `S_d(ω)^{(k)} = T_k + G^{(k−1)}(0) ω` (`iteratedDeriv_Sd`). Hence (Prop. L4.15):
* (a) `S_d(ω) ∈ C^c` (`contDiff_Sd`);
* (b) `(S_d(ω)′, …, S_d(ω)^{(c)}) = Ξ(ω)` (`derivVec_Sd_eq_xiFlat`);
* (c) the integral form of (2.3) (`solvesLangevin_derivVec_Sd`) and `𝒲(S_d(ω)) = ω` (`drivingPath_maPath`);
* (d) local Hölder continuity of `S_d(ω)^{(c)}` (`holder_iteratedDeriv_Sd`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

/-! ### Integrability against exponentials -/

section Integrability

/-- `e^{−λu} g(u)` is integrable on `(0, ∞)` if `|g(u)| ≤ C (1 + u)^N`. -/
theorem integrableOn_exp_mul {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {C : ℝ} {N : ℕ}
    (hb : ∀ u, 0 < u → |g u| ≤ C * (1 + u) ^ N) :
    IntegrableOn (fun u => Real.exp (-lam * u) * g u) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ N * Real.exp (-lam * u)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (N : ℝ)) (p := 1) (b := lam)
      (by have : (0 : ℝ) ≤ N := by positivity
          linarith) one_pos hlam
    refine this.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u _ => ?_)
    simp
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (-lam * u)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (0 : ℝ)) (p := 1) (b := lam) (by norm_num) one_pos hlam
    refine this.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u _ => ?_)
    simp
  have hdom : IntegrableOn (fun u : ℝ => |C| * 2 ^ N * (Real.exp (-lam * u) + u ^ N * Real.exp (-lam * u)))
      (Ioi 0) := (h0.add h1).const_mul _
  refine Integrable.mono' hdom ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hg) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
  have hu0 : (0 : ℝ) < u := hu
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have hpow : (1 + u) ^ N ≤ 2 ^ N * (1 + u ^ N) := by
    rcases le_total u 1 with h | h
    · calc (1 + u) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ ≤ 2 ^ N * (1 + u ^ N) := by
          have : (0 : ℝ) ≤ u ^ N := by positivity
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) N]
    · calc (1 + u) ^ N ≤ (2 * u) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = 2 ^ N * u ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (1 + u ^ N) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) N]
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hb 1 one_pos)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hgb := (hb u hu0).trans (mul_le_mul_of_nonneg_left hpow hC0)
  calc Real.exp (-lam * u) * |g u| ≤ Real.exp (-lam * u) * (C * (2 ^ N * (1 + u ^ N))) :=
        mul_le_mul_of_nonneg_left hgb (Real.exp_pos _).le
    _ = |C| * 2 ^ N * (Real.exp (-lam * u) + u ^ N * Real.exp (-lam * u)) := by
        rw [abs_of_nonneg hC0]; ring

variable {ω : ℝ → ℝ}

theorem integrableOn_exp_mul_path {lam : ℝ} (hlam : 0 < lam) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω)
    (a : ℝ) : IntegrableOn (fun u => Real.exp (-lam * u) * ω (a - u)) (Ioi 0) := by
  obtain ⟨C, N, hC⟩ := h.exists_bound_shift a
  exact integrableOn_exp_mul hlam (hc.comp (by fun_prop)).aestronglyMeasurable hC

theorem integrableOn_exp_mul_const (lam : ℝ) (hlam : 0 < lam) (b : ℝ) :
    IntegrableOn (fun u => Real.exp (-lam * u) * b) (Ioi 0) :=
  integrableOn_exp_mul hlam aestronglyMeasurable_const (C := |b|) (N := 0) fun u _ => by simp

theorem integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) : ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) = lam⁻¹ := by
  rw [integral_exp_mul_Ioi (by linarith) 0]; simp [div_eq_mul_inv]

end Integrability

/-! ### The exponential averages `E_λ` -/

section ExpAvg

variable {ω : ℝ → ℝ}

/-- `E_λ(ω)_t = ∫_0^∞ e^{−λu} ω(t − u) du`. -/
noncomputable def expAvg (lam : ℝ) (ω : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * ω (t - u)

/-- `∫_{(0,∞)} g(t − u) du = ∫_{(−∞,t)} g(v) dv`. -/
theorem setIntegral_Ioi_comp_sub (g : ℝ → ℝ) (t : ℝ) :
    ∫ u in Ioi (0 : ℝ), g (t - u) = ∫ v in Iio t, g v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
  have e : (Ioi (0 : ℝ)).indicator (fun u => g (t - u)) = fun u => (Iio t).indicator g (t - u) := by
    funext u; simp only [indicator, mem_Ioi, mem_Iio, sub_lt_self_iff]
  rw [e, integral_sub_left_eq_self (fun v => (Iio t).indicator g v) volume t]

theorem integrableOn_Iio_of_Ioi_comp_sub {g : ℝ → ℝ} {t : ℝ} (hg : IntegrableOn (fun u => g (t - u)) (Ioi 0)) :
    IntegrableOn g (Iio t) := by
  rw [← integrable_indicator_iff measurableSet_Iio]
  rw [← integrable_indicator_iff measurableSet_Ioi] at hg
  have e : (Ioi (0 : ℝ)).indicator (fun u => g (t - u)) = fun u => (Iio t).indicator g (t - u) := by
    funext u; simp only [indicator, mem_Ioi, mem_Iio, sub_lt_self_iff]
  rw [e] at hg
  have := hg.comp_sub_left t
  simpa using this

/-- `e^{λv} ω(v)` is integrable on `(−∞, a]`. -/
theorem integrableOn_Iic_exp_mul {lam : ℝ} (hlam : 0 < lam) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω)
    (a : ℝ) : IntegrableOn (fun v => Real.exp (lam * v) * ω v) (Iic a) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  refine integrableOn_Iio_of_Ioi_comp_sub ?_
  have : IntegrableOn (fun u => Real.exp (lam * a) * (Real.exp (-lam * u) * ω (a - u))) (Ioi 0) :=
    (integrableOn_exp_mul_path hlam hc h a).const_mul (Real.exp (lam * a))
  refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

theorem expAvg_eq (lam : ℝ) (ω : ℝ → ℝ) (t : ℝ) :
    expAvg lam ω t = Real.exp (-lam * t) * ∫ v in Iic t, Real.exp (lam * v) * ω v := by
  rw [integral_Iic_eq_integral_Iio, ← setIntegral_Ioi_comp_sub, expAvg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- **`E_λ′ = ω − λ E_λ`.** -/
theorem hasDerivAt_expAvg {lam : ℝ} (hlam : 0 < lam) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (t : ℝ) :
    HasDerivAt (expAvg lam ω) (ω t - lam * expAvg lam ω t) t := by
  set f : ℝ → ℝ := fun v => Real.exp (lam * v) * ω v with hf
  have hfc : Continuous f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  set C₀ : ℝ := ∫ v in Iic (0 : ℝ), f v
  have hF : ∀ s, ∫ v in Iic s, f v = C₀ + ∫ v in (0 : ℝ)..s, f v := fun s => by
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_Iic_exp_mul hlam hc h 0)
      (integrableOn_Iic_exp_mul hlam hc h s)]
    ring
  have hE : expAvg lam ω = fun s => Real.exp (-lam * s) * (C₀ + ∫ v in (0 : ℝ)..s, f v) := by
    funext s; rw [expAvg_eq, hF]
  have hd1 : HasDerivAt (fun s => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have := ((hasDerivAt_id t).const_mul (-lam)).exp
    simpa using this
  have hd2 : HasDerivAt (fun s => C₀ + ∫ v in (0 : ℝ)..s, f v) (f t) t :=
    ((hfc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add C₀
  rw [hE]
  refine (hd1.mul hd2).congr_deriv ?_
  simp only [hf]
  rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]
  ring

theorem continuous_expAvg {lam : ℝ} (hlam : 0 < lam) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) :
    Continuous (expAvg lam ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_expAvg hlam hc h t).continuousAt

end ExpAvg

/-! ### The operators `T_k` and the derivatives of `S_d` -/

section Moving

variable {d : ℕ} {ω : ℝ → ℝ}

/-- `T_k(ω)_t = ∑_i κ_i (−λ_i)^k E_{λ_i}(ω)_t = ∫_0^∞ G^{(k)}(u) ω(t − u) du`. -/
noncomputable def tK (d k : ℕ) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (cD d), kapD d i * (-lamD i) ^ k * expAvg (lamD i) ω t

theorem gK_zero (d k : ℕ) : gK d k 0 = ∑ i : Fin (cD d), kapD d i * (-lamD i) ^ k := by
  simp [gK, expSum]

theorem gK_zero_eq_vecB (hd : Even d) (hd4 : 4 ≤ d) (j : Fin (cD d)) : gK d j 0 = vecB d j := by
  rw [← vanD_mulVec_kapD hd hd4, gK_zero]
  simp only [mulVec, dotProduct, vanD]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gK_zero_of_lt (hd : Even d) (hd4 : 4 ≤ d) {j : ℕ} (hj : j + 1 < cD d) : gK d j 0 = 0 := by
  have := gK_zero_eq_vecB hd hd4 ⟨j, by omega⟩
  simp only [vecB, hj.ne, if_false] at this
  exact this

theorem gK_zero_last (hd : Even d) (hd4 : 4 ≤ d) : gK d (cD d - 1) 0 = bD d := by
  have h1 := (cD_spec hd hd4).2
  have := gK_zero_eq_vecB hd hd4 ⟨cD d - 1, by omega⟩
  simp only [vecB, show cD d - 1 + 1 = cD d by omega, if_true] at this
  exact this

theorem bD_pos (hd : Even d) (hd4 : 4 ≤ d) : 0 < bD d := by
  rw [bD_eq hd hd4]; positivity

theorem hasDerivAt_tK (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (k : ℕ) (t : ℝ) :
    HasDerivAt (tK d k ω) (gK d k 0 * ω t + tK d (k + 1) ω t) t := by
  unfold tK
  have : ∀ i : Fin (cD d), HasDerivAt (fun t => kapD d i * (-lamD i) ^ k * expAvg (lamD i) ω t)
      (kapD d i * (-lamD i) ^ k * (ω t - lamD i * expAvg (lamD i) ω t)) t := fun i =>
    (hasDerivAt_expAvg (lamD_pos i) hc h t).const_mul _
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => this i).congr_deriv ?_
  rw [gK_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]; ring

theorem continuous_tK (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (k : ℕ) : Continuous (tK d k ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_tK hc h k t).continuousAt

theorem differentiable_tK (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (k : ℕ) :
    Differentiable ℝ (tK d k ω) := fun t => (hasDerivAt_tK hc h k t).differentiableAt

/-- `∫_0^∞ G^{(k)}(u) ω(t − u) du = T_k(ω)_t`. -/
theorem integral_gK_mul (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (k : ℕ) (t : ℝ) :
    ∫ u in Ioi (0 : ℝ), gK d k u * ω (t - u) = tK d k ω t := by
  unfold gK expSum tK expAvg
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  · have := (integrableOn_exp_mul_path (lamD_pos i) hc h t).const_mul (kapD d i * (-lamD i) ^ k)
    refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
    ring

theorem integrableOn_gK_mul (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (k : ℕ) (t : ℝ) :
    IntegrableOn (fun u => gK d k u * ω (t - u)) (Ioi 0) := by
  unfold gK expSum
  simp_rw [Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  have := (integrableOn_exp_mul_path (lamD_pos i) hc h t).const_mul (kapD d i * (-lamD i) ^ k)
  refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
  ring

theorem integrableOn_gK (k : ℕ) : IntegrableOn (gK d k) (Ioi 0) := by
  have := integrableOn_gK_mul (d := d) (ω := fun _ => 1) continuous_const ⟨1, 0, fun _ => by simp⟩ k 0
  simpa using this

/-- `S_d(ω) = T_0 − T_0(0)`. -/
theorem Sd_eq_tK (hd : Even d) (hd4 : 4 ≤ d) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) (t : ℝ) :
    Copy.Sd d ω t = tK d 0 ω t - tK d 0 ω 0 := by
  have h3 : 3 ≤ d := by omega
  rw [Copy.Sd_eq, GMCTilings.Sd_eq_sub h3 hc h t]
  have e : ∀ a, ∫ u in Ioi (0 : ℝ), GMCTilings.qd d u * ω (a - u) = tK d 0 ω a := fun a => by
    rw [← integral_gK_mul hc h 0 a]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [← Copy.qd_eq, qd_eq_gK hd hd4]
  rw [e, e]

/-- **Proposition L4.15(a)**: `S_d(ω)^{(k)} = T_k + G^{(k−1)}(0) ω` for `1 ≤ k ≤ c`. -/
theorem iteratedDeriv_Sd (hd : Even d) (hd4 : 4 ≤ d) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) :
    ∀ k, 1 ≤ k → k ≤ cD d → iteratedDeriv k (Copy.Sd d ω) = fun t => tK d k ω t + gK d (k - 1) 0 * ω t := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hkc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [iteratedDeriv_one]; funext t
      have e : Copy.Sd d ω = fun s => tK d 0 ω s - tK d 0 ω 0 := funext (Sd_eq_tK hd hd4 hc h)
      rw [e, ((hasDerivAt_tK hc h 0 t).sub_const (tK d 0 ω 0)).deriv]
      simp only [Nat.sub_self]; ring
    · rw [iteratedDeriv_succ, ih hk (by omega)]
      funext t
      have h0 : gK d (k - 1) 0 = 0 := gK_zero_of_lt hd hd4 (by omega)
      simp only [h0, zero_mul, add_zero]
      rw [(hasDerivAt_tK hc h k t).deriv, Nat.add_sub_cancel]
      ring

/-- **Proposition L4.15(a)**: `S_d(ω) ∈ C^c`. -/
theorem contDiff_Sd (hd : Even d) (hd4 : 4 ≤ d) (hc : Continuous ω) (h : GMCTilings.PolyGrowth ω) :
    ContDiff ℝ (cD d) (Copy.Sd d ω) := by
  have hc1 := (cD_spec hd hd4).2
  have e0 : Copy.Sd d ω = fun s => tK d 0 ω s - tK d 0 ω 0 := funext (Sd_eq_tK hd hd4 hc h)
  refine contDiff_iff_iteratedDeriv.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hm' : m ≤ cD d := by exact_mod_cast hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [iteratedDeriv_zero, e0]; exact (continuous_tK hc h 0).sub continuous_const
    · rw [iteratedDeriv_Sd hd hd4 hc h m hm0 hm']
      exact (continuous_tK hc h m).add (continuous_const.mul hc)
  · have hm' : m < cD d := by exact_mod_cast hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [iteratedDeriv_zero, e0]; exact (differentiable_tK hc h 0).sub_const _
    · rw [iteratedDeriv_Sd hd hd4 hc h m hm0 hm'.le, gK_zero_of_lt hd hd4 (by omega)]
      simp only [zero_mul, add_zero]
      exact differentiable_tK hc h m

end Moving

/-! ### `𝐒 = Ξ♭(ω)`, the Langevin equation and the driving path (Prop. L4.15(b)–(d)) -/

section Langevin

variable {d : ℕ}

theorem integral_gK_succ (k : ℕ) : ∫ u in Ioi (0 : ℝ), gK d (k + 1) u = -gK d k 0 := by
  rw [gK_zero]
  unfold gK expSum
  rw [integral_finsetSum _ fun i _ => ?_]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_exp_neg_mul_Ioi (lamD_pos i), pow_succ]
    field_simp [(lamD_pos i).ne']
  · exact IntegrableOn.congr_fun ((integrableOn_exp_mul_const (lamD i) (lamD_pos i) 1).const_mul
      (kapD d i * (-lamD i) ^ (k + 1))) (fun u _ => by ring) measurableSet_Ioi

/-- `Ξ♭(ω)_t = (T_{j+1}(ω)_t + G^{(j)}(0) ω(t))_j` for `ω` of polynomial growth. -/
theorem xiFlat_apply (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (t : ℝ)
    (j : Fin (cD d)) : xiFlat d ω t j = tK d ((j : ℕ) + 1) ω t + gK d j 0 * ω t := by
  have hk := matA_mul_exp_mulVec_vecB hd hd4
  have hjint : ∀ j : Fin (cD d), IntegrableOn (fun u => (ω (t - u) - ω t) * gK d ((j : ℕ) + 1) u) (Ioi 0) :=
    fun j => by
      have := (integrableOn_gK_mul (d := d) ω.continuous h ((j : ℕ) + 1) t).sub
        ((integrableOn_gK (d := d) ((j : ℕ) + 1)).mul_const (ω t))
      exact this.congr_fun (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint : Integrable (fun u => (ω (t - u) - ω t) • (matA d * NormedSpace.exp (u • matA d)) *ᵥ vecB d)
      (volume.restrict (Ioi 0)) := by
    rw [integrable_pi_iff]; intro j
    simp only [hk, Pi.smul_apply, smul_eq_mul]
    exact hjint j
  have := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (cD d) => ℝ) j) hint
  simp only [ContinuousLinearMap.proj_apply] at this
  unfold xiFlat
  rw [← this]
  simp only [hk, Pi.smul_apply, smul_eq_mul]
  have e : ∀ u, (ω (t - u) - ω t) * gK d ((j : ℕ) + 1) u = gK d ((j : ℕ) + 1) u * ω (t - u) -
      gK d ((j : ℕ) + 1) u * ω t := fun u => by ring
  simp_rw [e]
  rw [integral_sub (integrableOn_gK_mul ω.continuous h _ t) ((integrableOn_gK _).mul_const _),
    integral_gK_mul ω.continuous h, integral_mul_const, integral_gK_succ]
  ring

theorem coe_maPath (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) :
    ⇑(Copy.maPath d ω) = Copy.Sd d ω := by
  unfold Copy.maPath; rw [dif_pos ⟨by omega, h⟩]; rfl

/-- **Proposition L4.15(b)**: `(S_d(ω)′, …, S_d(ω)^{(c)}) = Ξ♭(ω)`. -/
theorem derivVec_maPath (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (t : ℝ) :
    derivVec d (Copy.maPath d ω) t = xiFlat d ω t := by
  funext j
  unfold derivVec
  rw [coe_maPath hd4 h, iteratedDeriv_Sd hd hd4 ω.continuous h ((j : ℕ) + 1) (by omega) (by omega),
    xiFlat_apply hd hd4 h]
  simp

theorem xiFlat_eq_tK (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (t : ℝ) :
    xiFlat d ω t = fun j : Fin (cD d) => tK d ((j : ℕ) + 1) ω t + gK d j 0 * ω t :=
  funext (xiFlat_apply hd hd4 h t)

theorem continuous_xiFlat_apply (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω)
    (j : Fin (cD d)) : Continuous fun t => xiFlat d ω t j := by
  simp_rw [xiFlat_apply hd hd4 h]
  exact (continuous_tK ω.continuous h _).add (continuous_const.mul ω.continuous)

theorem continuous_xiFlat (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) :
    Continuous (xiFlat d ω) :=
  continuous_pi fun j => continuous_xiFlat_apply hd hd4 h j

/-- The last row: `T_c′ = (A Ξ♭)_c`. -/
theorem hasDerivAt_tK_last (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (u : ℝ)
    (i : Fin (cD d)) (hi : (i : ℕ) + 1 = cD d) :
    HasDerivAt (tK d (cD d) ω) ((matA d *ᵥ xiFlat d ω u) i) u := by
  refine (hasDerivAt_tK ω.continuous h (cD d) u).congr_deriv ?_
  rw [matA_mulVec_of_eq _ _ hi, xiFlat_eq_tK hd hd4 h]
  have r1 := charPolyD_root_sum hd hd4 (kapD d) (fun i => expAvg (lamD i) ω u) 1
  have r2 := charPolyD_root_sum hd hd4 (kapD d) (fun _ => 1) 0
  simp only [add_zero, mul_one] at r2
  have e1 : ∀ k : ℕ, tK d k ω u = ∑ i, kapD d i * (-lamD i) ^ k * expAvg (lamD i) ω u := fun k => rfl
  simp only [← e1, ← gK_zero] at r1 r2
  simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ k : Fin (cD d), (charPolyD d).coeff k * (gK d k 0 * ω u) =
      (∑ k : Fin (cD d), (charPolyD d).coeff k * gK d k 0) * ω u := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e2]
  linear_combination r1 + ω u * r2

/-- **Lemma L4.11(b) / Prop. L4.15(c)**, for all `s, t`: `Ξ♭_t − Ξ♭_s = ∫_s^t AΞ♭ + 𝐛 (ω_t − ω_s)`. -/
theorem xiFlat_sub (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (s t : ℝ)
    (i : Fin (cD d)) :
    xiFlat d ω t i - xiFlat d ω s i = (∫ u in s..t, (matA d *ᵥ xiFlat d ω u) i) + vecB d i * (ω t - ω s) := by
  have hcont : Continuous fun u => (matA d *ᵥ xiFlat d ω u) i :=
    ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const (continuous_xiFlat hd hd4 h)))
  by_cases hi : (i : ℕ) + 1 < cD d
  · have hv : vecB d i = 0 := by simp [vecB, hi.ne]
    rw [hv, zero_mul, add_zero]
    have hder : ∀ u, HasDerivAt (fun u => xiFlat d ω u i) ((matA d *ᵥ xiFlat d ω u) i) u := fun u => by
      simp_rw [xiFlat_apply hd hd4 h, gK_zero_of_lt hd hd4 hi, zero_mul, add_zero]
      refine (hasDerivAt_tK ω.continuous h _ u).congr_deriv ?_
      rw [matA_mulVec_of_lt _ _ hi, xiFlat_apply hd hd4 h]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) (hcont.intervalIntegrable _ _)]
  · have hi' : (i : ℕ) + 1 = cD d := by omega
    have hv : vecB d i = bD d := by simp [vecB, hi']
    have hg : gK d i 0 = bD d := by
      rw [← gK_zero_last hd hd4]; congr 1; omega
    rw [hv, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_tK_last hd hd4 h u i hi')
      (hcont.intervalIntegrable _ _), xiFlat_apply hd hd4 h, xiFlat_apply hd hd4 h, hg,
      show (i : ℕ) + 1 = cD d from hi']
    ring

/-- **Prop. L4.15(c)**: `𝐒 = Ξ♭(ω)` solves (2.3) in integral form. -/
theorem solvesLangevin_xiFlat (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) :
    SolvesLangevin d (xiFlat d ω) ω := fun s t _ i => xiFlat_sub hd hd4 h s t i

theorem solvesLangevin_derivVec_maPath (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) :
    SolvesLangevin d (derivVec d (Copy.maPath d ω)) ω := by
  have e : derivVec d (Copy.maPath d ω) = xiFlat d ω := funext (derivVec_maPath hd hd4 h)
  rw [e]; exact solvesLangevin_xiFlat hd hd4 h

/-- **Prop. L4.15(c)**: `𝒲(S_d(ω)) = ω` for `ω ∈ 𝔅`. -/
theorem drivingPath_maPath (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (h0 : ω 0 = 0) :
    drivingPath d (Copy.maPath d ω) = ω := by
  have hc1 := (cD_spec hd hd4).2
  set i0 : Fin (cD d) := ⟨cD d - 1, by omega⟩
  have hi0 : (i0 : ℕ) + 1 = cD d := by simp [i0]; omega
  have hY : ∀ u, iteratedDeriv (cD d) (Copy.maPath d ω) u = xiFlat d ω u i0 := fun u => by
    rw [← derivVec_maPath hd hd4 h u]; unfold derivVec; rw [hi0]
  have hsum : ∀ u, (∑ i : Fin (cD d), if (i : ℕ) + 1 = cD d then (matA d *ᵥ derivVec d (Copy.maPath d ω) u) i
      else 0) = (matA d *ᵥ xiFlat d ω u) i0 := fun u => by
    rw [Finset.sum_eq_single i0 (fun i _ hi => if_neg fun h' => hi (Fin.ext (by simp [i0]; omega)))
      (by simp), if_pos hi0, derivVec_maPath hd hd4 h]
  have hb := (bD_pos hd hd4).ne'
  have hf : (fun t : ℝ => (bD d)⁻¹ * (iteratedDeriv (cD d) (Copy.maPath d ω) t -
      iteratedDeriv (cD d) (Copy.maPath d ω) 0 - ∫ u in (0 : ℝ)..t, ∑ i : Fin (cD d),
        (if (i : ℕ) + 1 = cD d then (matA d *ᵥ derivVec d (Copy.maPath d ω) u) i else 0))) = ⇑ω := by
    funext t
    simp_rw [hsum, hY]
    have := xiFlat_sub hd hd4 h 0 t i0
    rw [show vecB d i0 = bD d by simp [vecB, hi0], h0, sub_zero] at this
    rw [this]; field_simp; ring
  unfold drivingPath
  simp only
  rw [dif_pos (hf ▸ ω.continuous)]
  ext t
  exact congrFun hf t

end Langevin

/-! ### Hölder continuity of `S_d(ω)^{(c)}` (Prop. L4.15(d)) -/

section Holder

variable {d : ℕ}

theorem le_rpow_mul_rpow {x L δ : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    x ≤ L ^ (1 - δ) * x ^ δ := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [Real.zero_rpow hδ0.ne', mul_zero]
  · have e : x = x ^ (1 - δ) * x ^ δ := by
      rw [← Real.rpow_add hx', sub_add_cancel, Real.rpow_one]
    calc x = x ^ (1 - δ) * x ^ δ := e
      _ ≤ L ^ (1 - δ) * x ^ δ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxL (by linarith)) (by positivity)

theorem iteratedDeriv_maPath_top (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) :
    iteratedDeriv (cD d) (Copy.maPath d ω) = fun t => tK d (cD d) ω t + bD d * ω t := by
  have hc1 := (cD_spec hd hd4).2
  rw [coe_maPath hd4 h, iteratedDeriv_Sd hd hd4 ω.continuous h (cD d) hc1 le_rfl, gK_zero_last hd hd4]

/-- **Proposition L4.15(d)**: if `ω` is `δ`-Hölder on `[−T, T]`, so is `S_d(ω)^{(c)}`. -/
theorem holder_iteratedDeriv_maPath (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω)
    {δ T Cω : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hω : ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |ω s - ω t| ≤ Cω * |s - t| ^ δ) :
    ∃ C, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |iteratedDeriv (cD d) (Copy.maPath d ω) s - iteratedDeriv (cD d) (Copy.maPath d ω) t| ≤ C * |s - t| ^ δ := by
  rw [iteratedDeriv_maPath_top hd hd4 h]
  set g : ℝ → ℝ := fun x => gK d (cD d) 0 * ω x + tK d (cD d + 1) ω x
  have hg : Continuous g := (continuous_const.mul ω.continuous).add (continuous_tK ω.continuous h _)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  have hlip : ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |tK d (cD d) ω s - tK d (cD d) ω t| ≤ |M| * |s - t| := by
    intro s hs t ht
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := tK d (cD d) ω) (s := Icc (-T) T) (C := |M|)
      (fun x _ => (hasDerivAt_tK ω.continuous h _ x).differentiableAt)
      (fun x hx => by rw [(hasDerivAt_tK ω.continuous h _ x).deriv]; exact (hM x hx).trans (le_abs_self M))
      (convex_Icc _ _) ht hs
    simpa [Real.norm_eq_abs] using this
  refine ⟨|M| * (2 * |T|) ^ (1 - δ) + bD d * Cω, fun s hs t ht => ?_⟩
  have hst : |s - t| ≤ 2 * |T| :=
    abs_sub_le_iff.2 ⟨by linarith [hs.1, hs.2, ht.1, ht.2, le_abs_self T, neg_abs_le T],
      by linarith [hs.1, hs.2, ht.1, ht.2, le_abs_self T, neg_abs_le T]⟩
  have h1 := le_rpow_mul_rpow (abs_nonneg (s - t)) hst hδ0 hδ1
  have h2 := hlip s hs t ht
  have h3 := hω s hs t ht
  have hb := (bD_pos hd hd4).le
  calc |tK d (cD d) ω s + bD d * ω s - (tK d (cD d) ω t + bD d * ω t)|
      ≤ |tK d (cD d) ω s - tK d (cD d) ω t| + bD d * |ω s - ω t| := by
        rw [show tK d (cD d) ω s + bD d * ω s - (tK d (cD d) ω t + bD d * ω t) =
          (tK d (cD d) ω s - tK d (cD d) ω t) + bD d * (ω s - ω t) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hb]
    _ ≤ |M| * ((2 * |T|) ^ (1 - δ) * |s - t| ^ δ) + bD d * (Cω * |s - t| ^ δ) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg M))
    _ = _ := by ring

end Holder

end LBMHigherDim
