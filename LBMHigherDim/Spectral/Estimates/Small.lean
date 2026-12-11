import LBMHigherDim.Spectral.Estimates.Kac
import LBMHigherDim.Spectral.Estimates.Bridge
import LBMHigherDim.Spectral.Estimates.Exit
import LBMHigherDim.Spectral.Estimates.Psi

/-!
# Block SPEC, part 2: Lemmas B.2, 5.19 and 5.20 in deterministic form (blueprint L3, Appendix B, §Theorem B)

For a measure `ν ∈ 𝒦_pb` (`d ≥ 2`) with the conclusion of Lemma B.3 at the origin (`HasOriginKernelBound ν κ`):
* **Lemma B.2 (b)** in `[0,∞]` form (`SpecEst.exists_heatTime_le_rpow`): for `θ > 0`, `G_t(x,y) ≤ C |x−y|^{−(d−2+θ)}` for
  `t ≤ 1` and ALL `x, y` (the right side is `∞` on the diagonal); from block PCAF's `PCAF.exists_heatTime_le`.
* **Lemma 5.19** (`kac_origin_bound`): `E_0[F_t^n 1{[B]_t ⊂ B(0,t^{1/2−δ})}] ≤ C t^{n(1/2−δ)(κ−η)}` for `t ∈ (0,1]`, every
  `n`, `δ ∈ (0,1/2)`, `η > 0` (blueprint (5.22) with `ε = (1/2−δ)η`).
* **Lemma 5.20** (`lintegral_small_time_lt_top`, `lintegral_large_time_lt_top`): `∫_0^1 E_{0,0,t}[ψ_χ(F_t)] p_t(0,0) dt < ∞`
  for `χ > (d−2)/κ`; for `d ≥ 3` also `∫_1^∞ … < ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **The conclusion of Lemma B.3 at the origin** (blueprint L3, Lemma B.3) with growth exponent `κ`: for every loss
`η > 0` there are `θ > 0` and `C` with `∫_{B(0,r)} |x−y|^{−(d−2+θ)} ν(dy) ≤ C r^{κ−η}` for `r ∈ (0,1]`, `x ∈ B(0,r)`.
(In `[0,∞]`: the integrand is `∞` at `y = x`, so the bound also excludes an atom of `ν` in `B(0,r)`.) -/
def HasOriginKernelBound (ν : Measure (Euc d)) (κ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball (0 : Euc d) r,
    ∫⁻ y in ball (0 : Euc d) r, ENNReal.ofReal ‖x - y‖ ^ (-((d : ℝ) - 2 + θ)) ∂ν ≤ ENNReal.ofReal (C * r ^ (κ - η))

namespace SpecEst

/-- **Lemma B.2 (b)**, `[0,∞]` form: for `θ > 0` there is `C` with `G_t(x,y) ≤ C |x−y|^{−(d−2+θ)}` for every `t ≤ 1` and all
`x, y` (`d ≥ 2`). -/
theorem exists_heatTime_le_rpow (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ t : ℝ, t ≤ 1 → ∀ x y : Euc d,
      PCAF.heatTime 0 t x y ≤ C * ENNReal.ofReal ‖x - y‖ ^ (-((d : ℝ) - 2 + θ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC0, hC⟩ := PCAF.exists_heatTime_le (d := d) (α := (d : ℝ) - 2 + θ) (by linarith) (by linarith) 1
  refine ⟨(max C 1).toNNReal, by simp, fun t ht x y => ?_⟩
  have hpos : (0 : ℝ≥0∞) < ((max C 1).toNNReal : ℝ≥0∞) := by simp
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hpos.ne']
    exact le_top
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    refine (heatTime_mono_right ht x y).trans ((hC 0 le_rfl x y hxy).trans ?_)
    rw [ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (le_max_of_le_right zero_le_one)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl

variable {ν : Measure (Euc d)}

/-- The iterated Green integral is bounded geometrically from a kernel bound and a ball bound. -/
theorem kacIter_le_pow {ϱ t ϑ : ℝ} {C₁ B : ℝ≥0∞}
    (hG : ∀ x y : Euc d, PCAF.heatTime 0 t x y ≤ C₁ * ENNReal.ofReal ‖x - y‖ ^ (-ϑ))
    (hB : ∀ x ∈ ball (0 : Euc d) ϱ, ∫⁻ y in ball (0 : Euc d) ϱ, ENNReal.ofReal ‖x - y‖ ^ (-ϑ) ∂ν ≤ B) (n : ℕ) :
    ∀ x ∈ ball (0 : Euc d) ϱ, kacIter ν ϱ t n x ≤ (C₁ * B) ^ n := by
  induction n with
  | zero => intro x _; simp [kacIter]
  | succ n ih =>
    intro x hx
    calc kacIter ν ϱ t (n + 1) x = ∫⁻ y in ball (0 : Euc d) ϱ, PCAF.heatTime 0 t x y * kacIter ν ϱ t n y ∂ν := rfl
      _ ≤ ∫⁻ y in ball (0 : Euc d) ϱ, C₁ * ENNReal.ofReal ‖x - y‖ ^ (-ϑ) * (C₁ * B) ^ n ∂ν :=
          setLIntegral_mono' measurableSet_ball fun y hy => mul_le_mul' (hG x y) (ih y hy)
      _ = C₁ * (C₁ * B) ^ n * ∫⁻ y in ball (0 : Euc d) ϱ, ENNReal.ofReal ‖x - y‖ ^ (-ϑ) ∂ν := by
          have hm : Measurable fun y : Euc d => ENNReal.ofReal ‖x - y‖ ^ (-ϑ) :=
            (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id).norm).pow_const _
          rw [← lintegral_const_mul _ hm]
          exact lintegral_congr fun y => by ring
      _ ≤ C₁ * (C₁ * B) ^ n * B := mul_le_mul' le_rfl (hB x hx)
      _ = (C₁ * B) ^ (n + 1) := by ring

end SpecEst

open SpecEst

variable {ν : Measure (Euc d)}

/-- **Lemma 5.19** (blueprint L3; deterministic form, every `d ≥ 2`): for `ν ∈ 𝒦_pb` with the origin kernel bound of
exponent `κ`, every `n`, `δ ∈ (0,1/2)` and `η > 0` there is `C` with
`E_0[(F^ν_t)^n 1{[B]_t ⊂ B(0,t^{1/2−δ})}] ≤ C t^{n(1/2−δ)(κ−η)}` for all `t ∈ (0,1]`. -/
theorem kac_origin_bound (hd : 2 ≤ d) (hν : IsKatoPB ν) {κ : ℝ} (hB : HasOriginKernelBound ν κ) (n : ℕ)
    {δ : ℝ} (hδ : δ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
      ∫⁻ ω, kacFun ν ((t : ℝ) ^ (1 / 2 - δ)) n t ω ∂(bm 0) ≤
        ENNReal.ofReal (C * (t : ℝ) ^ ((n : ℝ) * ((1 / 2 - δ) * (κ - η)))) := by
  obtain ⟨θ, hθ, C₀, hC₀⟩ := hB η hη
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_heatTime_le_rpow (d := d) hd hθ
  set C₀' := max C₀ 0 with hC₀'
  refine ⟨(n.factorial : ℝ) * ((C₁ : ℝ) * C₀') ^ n, by positivity, fun t ht ht1 => ?_⟩
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1R : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  set ϱ : ℝ := (t : ℝ) ^ (1 / 2 - δ) with hϱ
  have hϱ0 : 0 < ϱ := Real.rpow_pos_of_pos htR _
  have hϱ1 : ϱ ≤ 1 := Real.rpow_le_one htR.le ht1R (by linarith)
  have hball : ∀ x ∈ ball (0 : Euc d) ϱ, ∫⁻ y in ball (0 : Euc d) ϱ,
      ENNReal.ofReal ‖x - y‖ ^ (-((d : ℝ) - 2 + θ)) ∂ν ≤ ENNReal.ofReal (C₀' * ϱ ^ (κ - η)) := fun x hx =>
    (hC₀ ϱ ⟨hϱ0, hϱ1⟩ x hx).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hϱ0.le _)))
  have hiter := kacIter_le_pow (ν := ν) (ϱ := ϱ) (t := t) (fun x y => hC₁ t ht1R x y) hball n 0
    (mem_ball_self hϱ0)
  refine (kac_moment_bound hd hν ϱ n t 0).trans ((mul_le_mul' le_rfl hiter).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : ((t : ℝ) ^ (1 / 2 - δ)) ^ (κ - η) = (t : ℝ) ^ ((1 / 2 - δ) * (κ - η)) := (Real.rpow_mul htR.le _ _).symm
  have e2 : (t : ℝ) ^ ((n : ℝ) * ((1 / 2 - δ) * (κ - η))) = ((t : ℝ) ^ ((1 / 2 - δ) * (κ - η))) ^ n := by
    rw [mul_comm, Real.rpow_mul htR.le, Real.rpow_natCast]
  rw [e1, e2, mul_pow, mul_pow]
  ring

/-- **Lemma 5.20, Step 1** (blueprint (5.24); via the midpoint sandwich instead of (D4)): for `τ > 0` and `χ > 0`,
`E_{x,x,τ}[ψ_χ(F_τ)] ≤ 2^χ · 2 · 2^{d/2} E_x[ψ_χ(F_{τ/2})]`. -/
theorem lintegral_bridge_psi_le (hν : IsKatoPB ν) {χ : ℝ} (hχ : 0 < χ) (x : Euc d) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∫⁻ ω, psiChi χ (pcafClock ν ω τ).toReal ∂(bridge x x τ) ≤
      ENNReal.ofReal (2 ^ χ) * 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) *
        ∫⁻ ω, psiChi χ (pcafClock ν ω (τ / 2)).toReal ∂(bm x) := by
  have := hν.1
  set G : BrownianPath d → ℝ≥0∞ := fun ω => psiChi χ (pcafClock ν ω (τ / 2)).toReal with hG
  have hGs : Measurable[pathSigma d (τ / 2)] G :=
    (measurable_psiChi χ).comp (ENNReal.measurable_toReal.comp (PCAF.measurable_pcafClock_pathSigma (τ / 2)))
  have hGm : Measurable G := (measurable_psiChi χ).comp (ENNReal.measurable_toReal.comp (PCAF.measurable_pcafClock _))
  have hpt : ∀ ω, psiChi χ (pcafClock ν ω τ).toReal ≤ ENNReal.ofReal (2 ^ χ) * (G ω + G (revPath τ ω)) := by
    intro ω
    have h1 := pcafClock_le_add_rev (ν := ν) ω (NNReal.half_le_self τ)
    rw [nnreal_sub_half] at h1
    exact psiChi_sandwich hχ (PCAF.monotone_pcafClock ω (NNReal.half_le_self τ))
      (pcafClock_rev_le ω (NNReal.half_le_self τ)) h1
  have hrev : ∫⁻ ω, G (revPath τ ω) ∂(bridge x x τ) = ∫⁻ ω, G ω ∂(bridge x x τ) := by
    rw [← lintegral_map hGm (measurable_revPath τ), bridge_map_revPath x x hτ]
  calc ∫⁻ ω, psiChi χ (pcafClock ν ω τ).toReal ∂(bridge x x τ)
      ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ χ) * (G ω + G (revPath τ ω)) ∂(bridge x x τ) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ χ) * (2 * ∫⁻ ω, G ω ∂(bridge x x τ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hGm, hrev, two_mul]
    _ ≤ ENNReal.ofReal (2 ^ χ) * (2 * (ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ∫⁻ ω, G ω ∂(bm x))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_bridge_half_le x hτ hGs))
    _ = _ := by ring

/-- **Lemma 5.20, Steps 2–3** (blueprint (5.25), (5.26)): for `u > 0`, `ϱ`, `χ > 0` and an integer `n ≥ χ`,
`E_0[ψ_χ(F_u)] ≤ E_0[F_u^n 1{[B]_u ⊂ B(0,ϱ)}]^{χ/n} + χ^χ P_0(τ_ϱ ≤ u)` (Jensen). -/
theorem lintegral_bm_psi_le (hν : IsKatoPB ν) {χ : ℝ} (hχ : 0 < χ) {n : ℕ} (hn : χ ≤ n) (ϱ : ℝ) (u : ℝ≥0) :
    ∫⁻ ω, psiChi χ (pcafClock ν ω u).toReal ∂(bm 0) ≤
      (∫⁻ ω, kacFun ν ϱ n u ω ∂(bm (0 : Euc d))) ^ (χ / n) +
        ENNReal.ofReal (χ ^ χ) * bm (0 : Euc d) {ω | exitBall ϱ ω ≤ u} := by
  have := hν.1
  have hn0 : (0 : ℝ) < n := hχ.trans_le hn
  have hn1 : n ≠ 0 := by exact_mod_cast hn0.ne'
  set Y : BrownianPath d → ℝ≥0∞ := kacFun ν ϱ 1 u with hY
  have hYm : Measurable Y := (measurable_kacFun_uncurry ϱ 1).comp (measurable_const.prodMk measurable_id)
  have hmA : MeasurableSet {ω : BrownianPath d | exitBall ϱ ω ≤ u} :=
    measurableSet_le (PCAF.measurable_exitBall ϱ) measurable_const
  have hpt : ∀ ω, psiChi χ (pcafClock ν ω u).toReal ≤
      Y ω ^ χ + {ω : BrownianPath d | exitBall ϱ ω ≤ u}.indicator (fun _ => ENNReal.ofReal (χ ^ χ)) ω := by
    intro ω
    by_cases hA : (u : ℝ≥0∞) < exitBall ϱ ω
    · have hY1 : Y ω = pcafClock ν ω u := by simp [hY, kacFun, hA]
      rw [hY1]
      refine le_trans ?_ le_self_add
      refine (psiChi_le_rpow hχ ENNReal.toReal_nonneg).trans (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hχ.le)
    · rw [indicator_of_mem (show ω ∈ {ω : BrownianPath d | exitBall ϱ ω ≤ u} from not_lt.mp hA)]
      exact (psiChi_le_const hχ ENNReal.toReal_nonneg).trans le_add_self
  have hYn : ∀ ω, Y ω ^ (n : ℝ) = kacFun ν ϱ n u ω := by
    intro ω
    rw [ENNReal.rpow_natCast]
    simp only [hY, kacFun]
    split_ifs
    · ring
    · exact zero_pow hn1
  calc ∫⁻ ω, psiChi χ (pcafClock ν ω u).toReal ∂(bm 0)
      ≤ ∫⁻ ω, (Y ω ^ χ + {ω : BrownianPath d | exitBall ϱ ω ≤ u}.indicator
          (fun _ => ENNReal.ofReal (χ ^ χ)) ω) ∂(bm 0) := lintegral_mono hpt
    _ = ∫⁻ ω, Y ω ^ χ ∂(bm 0) + ENNReal.ofReal (χ ^ χ) * bm (0 : Euc d) {ω | exitBall ϱ ω ≤ u} := by
        rw [lintegral_add_right _ (measurable_const.indicator hmA), lintegral_indicator_const hmA]
    _ ≤ (∫⁻ ω, Y ω ^ (n : ℝ) ∂(bm 0)) ^ (χ / n) +
          ENNReal.ofReal (χ ^ χ) * bm (0 : Euc d) {ω | exitBall ϱ ω ≤ u} :=
        add_le_add (lintegral_rpow_le_rpow_lintegral hYm.aemeasurable hχ hn) le_rfl
    _ = _ := by simp_rw [hYn]

namespace SpecEst

/-- Real bound for the main term of Lemma 5.20: `(C u^{m})^{p} (2πt)^{−d/2} = C^p 2^{−mp} (2π)^{−d/2} t^{mp − d/2}` with
`u = t/2`. -/
theorem main_term_eq {C m p t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (D : ℝ) :
    (C * (t / 2) ^ m) ^ p * (2 * Real.pi * t) ^ (-D / 2) =
      C ^ p * 2 ^ (-(m * p)) * (2 * Real.pi) ^ (-D / 2) * t ^ (m * p - D / 2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity), Real.div_rpow ht.le h2.le,
    Real.mul_rpow (by positivity) ht.le, Real.rpow_sub ht, Real.rpow_neg h2.le]
  field_simp
  rw [mul_assoc, ← Real.rpow_add ht]
  norm_num

/-- Real bound for the exit term of Lemma 5.20: with `u = t/2`, `ϱ = u^{1/2−δ}` and `A = d/(4δ)`,
`e^{−ϱ²/(8du)} (2πt)^{−d/2} ≤ (8dA)^A (2π)^{−d/2}` for `t ∈ (0,1]`. -/
theorem exit_term_le {δ D t : ℝ} (hδ : 0 < δ) (hD : 0 < D) (ht : 0 < t) :
    Real.exp (-(((t / 2) ^ (1 / 2 - δ)) ^ 2 / (8 * D * (t / 2)))) * (2 * Real.pi * t) ^ (-D / 2) ≤
      (8 * D * (D / (4 * δ))) ^ (D / (4 * δ)) * (2 * Real.pi) ^ (-D / 2) := by
  set u := t / 2 with hu
  have hu0 : 0 < u := by positivity
  set A := D / (4 * δ) with hA
  have hA0 : 0 < A := by positivity
  have hy : ((u ^ (1 / 2 - δ)) ^ 2 / (8 * D * u)) = u ^ (-(2 * δ)) / (8 * D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, Real.rpow_neg hu0.le]
    have : u ^ ((1 / 2 - δ) * ((2 : ℕ) : ℝ)) = u * (u ^ (2 * δ))⁻¹ := by
      rw [← Real.rpow_neg hu0.le, show ((1 / 2 - δ) * ((2 : ℕ) : ℝ)) = 1 + -(2 * δ) by push_cast; ring,
        Real.rpow_add hu0, Real.rpow_one]
    rw [this]; field_simp
  rw [hy]
  have hy0 : 0 < u ^ (-(2 * δ)) / (8 * D) := by positivity
  have h1 := exp_neg_le_rpow hA0 hy0
  have h2 : (A / (u ^ (-(2 * δ)) / (8 * D))) ^ A = (8 * D * A) ^ A * u ^ (D / 2) := by
    rw [div_div_eq_mul_div, Real.rpow_neg hu0.le, div_inv_eq_mul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hu0.le]
    congr 2
    · ring
    · rw [hA]; field_simp; ring
  rw [h2] at h1
  have h3 : u ^ (D / 2) * (2 * Real.pi * t) ^ (-D / 2) ≤ (2 * Real.pi) ^ (-D / 2) := by
    rw [Real.mul_rpow (by positivity) ht.le, ← mul_assoc, mul_comm (u ^ (D / 2)), mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [show -D / 2 = -(D / 2) by ring, Real.rpow_neg ht.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact Real.rpow_le_rpow hu0.le (by rw [hu]; linarith) (by positivity)
  calc Real.exp (-(u ^ (-(2 * δ)) / (8 * D))) * (2 * Real.pi * t) ^ (-D / 2)
      ≤ (8 * D * A) ^ A * u ^ (D / 2) * (2 * Real.pi * t) ^ (-D / 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (8 * D * A) ^ A * (u ^ (D / 2) * (2 * Real.pi * t) ^ (-D / 2)) := by ring
    _ ≤ (8 * D * A) ^ A * (2 * Real.pi) ^ (-D / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)

end SpecEst

open SpecEst in
/-- **Lemma 5.20 (a)** (blueprint L3, corrected; deterministic form, every `d ≥ 2`): for `ν ∈ 𝒦_pb` with the origin kernel
bound of exponent `κ > 0` and every `χ > (d−2)/κ`, `∫_0^1 E_{0,0,t}[ψ_χ(F_t)] p_t(0,0) dt < ∞`. -/
theorem lintegral_small_time_lt_top (hd : 2 ≤ d) (hν : IsKatoPB ν) {κ : ℝ} (hκ : 0 < κ)
    (hB : HasOriginKernelBound ν κ) {χ : ℝ} (hχ : ((d : ℝ) - 2) / κ < χ) :
    ∫⁻ t in Ioc (0 : ℝ) 1, (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge (0 : Euc d) 0 t.toNNReal)) *
      ENNReal.ofReal (heat t (0 : Euc d) 0) < ⊤ := by
  have := hν.1
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have hχ0 : 0 < χ := lt_of_le_of_lt (div_nonneg (by linarith) hκ.le) hχ
  have hχκ : (d : ℝ) - 2 < χ * κ := by have := (div_lt_iff₀ hκ).mp hχ; linarith
  set g : ℝ := χ * κ / 2 - d / 2 + 1 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ : ℝ := min (1 / 4) (g / (4 * (χ * κ))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδg : δ * (χ * κ) ≤ g / 4 := by
    have := min_le_right (1 / 4 : ℝ) (g / (4 * (χ * κ)))
    calc δ * (χ * κ) ≤ g / (4 * (χ * κ)) * (χ * κ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = g / 4 := by field_simp
  set η : ℝ := g / (2 * χ) with hη
  have hη0 : 0 < η := by positivity
  set e : ℝ := (1 / 2 - δ) * (κ - η) with he
  have ha : -1 < e * χ - d / 2 := by
    have h1 : e * χ = χ * κ / 2 - δ * (χ * κ) - χ * η / 2 + χ * δ * η := by rw [he]; ring
    have hχη : χ * η = g / 2 := by rw [hη]; field_simp
    have h2 : 0 ≤ χ * δ * η := by positivity
    rw [h1]; linarith
  set n : ℕ := ⌈χ⌉₊ with hn
  have hnχ : χ ≤ n := Nat.le_ceil χ
  have hn0 : (0 : ℝ) < n := hχ0.trans_le hnχ
  obtain ⟨C, hC0, hC⟩ := kac_origin_bound hd hν hB n (δ := δ) (by linarith) hη0
  set k0 : ℝ := 2 ^ χ * 2 * 2 ^ ((d : ℝ) / 2) with hk0
  set A : ℝ := (d : ℝ) / (4 * δ) with hA
  set c1 : ℝ := k0 * (C ^ (χ / n) * 2 ^ (-((n * e) * (χ / n))) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) with hc1
  set c2 : ℝ := k0 * (χ ^ χ * (4 * d)) * ((8 * d * A) ^ A * (2 * Real.pi) ^ (-(d : ℝ) / 2)) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge (0 : Euc d) 0 t.toNNReal)) *
      ENNReal.ofReal (heat t (0 : Euc d) 0) ≤ ENNReal.ofReal (c1 * t ^ (e * χ - d / 2)) + ENNReal.ofReal c2 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    set τ : ℝ≥0 := t.toNNReal with hτdef
    have hτ : 0 < τ := Real.toNNReal_pos.mpr ht0
    have hτ2 : (0 : ℝ≥0) < τ / 2 := by positivity
    have hτ21 : τ / 2 ≤ 1 := by
      refine (NNReal.half_le_self τ).trans ?_
      rw [hτdef]; exact Real.toNNReal_le_one.mpr ht.2
    have hu : ((τ / 2 : ℝ≥0) : ℝ) = t / 2 := by rw [NNReal.coe_div, hτdef, Real.coe_toNNReal _ ht0.le]; rfl
    set ϱ : ℝ := ((τ / 2 : ℝ≥0) : ℝ) ^ (1 / 2 - δ) with hϱ
    have hϱ0 : 0 < ϱ := Real.rpow_pos_of_pos (by exact_mod_cast hτ2) _
    have hexit := bm_zero_exitBall_le (d := d) hd1 hϱ0 hτ2
    have hkac := hC (τ / 2) hτ2 hτ21
    set X : ℝ := C * ((τ / 2 : ℝ≥0) : ℝ) ^ ((n : ℝ) * ((1 / 2 - δ) * (κ - η))) with hX
    have hX0 : 0 ≤ X := by positivity
    set Y : ℝ := 4 * d * Real.exp (-(ϱ ^ 2 / (8 * d * ((τ / 2 : ℝ≥0) : ℝ)))) with hY
    have hY0 : 0 ≤ Y := by positivity
    calc (∫⁻ ω, psiChi χ (pcafClock ν ω τ).toReal ∂(bridge (0 : Euc d) 0 τ)) * ENNReal.ofReal (heat t (0 : Euc d) 0)
        ≤ (ENNReal.ofReal (2 ^ χ) * 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) *
            ∫⁻ ω, psiChi χ (pcafClock ν ω (τ / 2)).toReal ∂(bm 0)) * ENNReal.ofReal (heat t (0 : Euc d) 0) :=
          mul_le_mul' (lintegral_bridge_psi_le hν hχ0 0 hτ) le_rfl
      _ ≤ (ENNReal.ofReal (2 ^ χ) * 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) *
            (ENNReal.ofReal X ^ (χ / n) + ENNReal.ofReal (χ ^ χ) * ENNReal.ofReal Y)) *
            ENNReal.ofReal (heat t (0 : Euc d) 0) := by
          refine mul_le_mul' (mul_le_mul' le_rfl ((lintegral_bm_psi_le hν hχ0 hnχ ϱ (τ / 2)).trans ?_)) le_rfl
          exact add_le_add (ENNReal.rpow_le_rpow hkac (by positivity)) (mul_le_mul' le_rfl hexit)
      _ = ENNReal.ofReal (k0 * (X ^ (χ / n) + χ ^ χ * Y) * heat t 0 0) := by
          have hk : ENNReal.ofReal (2 ^ χ) * 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) = ENNReal.ofReal k0 := by
            rw [hk0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
          have hh0 : 0 ≤ heat t (0 : Euc d) 0 := by rw [heat_self]; positivity
          rw [hk, ENNReal.ofReal_rpow_of_nonneg hX0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (c1 * t ^ (e * χ - d / 2) + c2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [heat_self, hX, hu, hY, hϱ, hu]
          have hm := main_term_eq (C := C) (m := (n : ℝ) * ((1 / 2 - δ) * (κ - η))) (p := χ / n) hC0 ht0 d
          have hx := exit_term_le (δ := δ) (D := d) hδ0 hD ht0
          have hexp : (n : ℝ) * ((1 / 2 - δ) * (κ - η)) * (χ / n) = e * χ := by rw [he]; field_simp
          rw [hexp] at hm
          have hk00 : 0 ≤ k0 := by positivity
          calc k0 * ((C * (t / 2) ^ ((n : ℝ) * ((1 / 2 - δ) * (κ - η)))) ^ (χ / n) +
                χ ^ χ * (4 * d * Real.exp (-(((t / 2) ^ (1 / 2 - δ)) ^ 2 / (8 * d * (t / 2)))))) *
                (2 * Real.pi * t) ^ (-(d : ℝ) / 2)
              = k0 * ((C * (t / 2) ^ ((n : ℝ) * ((1 / 2 - δ) * (κ - η)))) ^ (χ / n) *
                  (2 * Real.pi * t) ^ (-(d : ℝ) / 2)) + k0 * (χ ^ χ * (4 * d)) *
                  (Real.exp (-(((t / 2) ^ (1 / 2 - δ)) ^ 2 / (8 * d * (t / 2)))) *
                  (2 * Real.pi * t) ^ (-(d : ℝ) / 2)) := by ring
            _ ≤ c1 * t ^ (e * χ - d / 2) + c2 := by
                refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (by positivity))
                rw [hm, hc1, hexp]; ring
      _ ≤ ENNReal.ofReal (c1 * t ^ (e * χ - d / 2)) + ENNReal.ofReal c2 := ENNReal.ofReal_add_le
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hpt) ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc]
  refine ENNReal.add_lt_top.mpr ⟨?_, by simp⟩
  have heq : ∀ t ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (c1 * t ^ (e * χ - d / 2)) =
      ENNReal.ofReal c1 * ENNReal.ofReal (t ^ (e * χ - d / 2)) := fun t _ => ENNReal.ofReal_mul hc10
  rw [setLIntegral_congr_fun measurableSet_Ioc heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_rpow_lt_top ha)

/-- `m_{ν,χ}(x)` splits at `t = 1`. -/
theorem specMoment_eq_add (ν : Measure (Euc d)) (χ : ℝ) (x : Euc d) :
    specMoment ν χ x x =
      (∫⁻ t in Ioc (0 : ℝ) 1, (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal)) *
        ENNReal.ofReal (heat t x x)) +
      ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal)) *
        ENNReal.ofReal (heat t x x) := by
  unfold specMoment psiKernel
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]

/-- **Lemma 5.20 (b)** (blueprint L3, every measure, `d ≥ 3`): `∫_1^∞ E_{x,x,t}[ψ_χ(F_t)] p_t(x,x) dt ≤ χ^χ ∫_1^∞ (2πt)^{−d/2} dt
< ∞` for `χ > 0`. -/
theorem lintegral_large_time_lt_top (hd : 3 ≤ d) (ν : Measure (Euc d)) {χ : ℝ} (hχ : 0 < χ) (x : Euc d) :
    ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal)) *
      ENNReal.ofReal (heat t x x) < ⊤ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpt : ∀ t ∈ Ioi (1 : ℝ), (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal)) *
      ENNReal.ofReal (heat t x x) ≤ ENNReal.ofReal (χ ^ χ * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hin : ∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge x x t.toNNReal) ≤ ENNReal.ofReal (χ ^ χ) :=
      (lintegral_mono fun ω => psiChi_le_const hχ ENNReal.toReal_nonneg).trans (by simp)
    rw [heat_self, Real.mul_rpow (by positivity) ht0.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul' hin le_rfl
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(d : ℝ) / 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)]
  exact ENNReal.ofReal_lt_top

/-- **Theorem B (iii), the finiteness part, deterministic form** (Lemma 5.20 (a), (b), `d ≥ 3`): for `ν ∈ 𝒦_pb` with the
origin kernel bound of exponent `κ > 0`, `m_{ν,χ}(0) < ∞` for every `χ > (d−2)/κ`. -/
theorem specMoment_lt_top_of_originBound (hd : 3 ≤ d) (hν : IsKatoPB ν) {κ : ℝ} (hκ : 0 < κ)
    (hB : HasOriginKernelBound ν κ) {χ : ℝ} (hχ : ((d : ℝ) - 2) / κ < χ) : specMoment ν χ 0 0 < ⊤ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hχ0 : 0 < χ := lt_of_le_of_lt (div_nonneg (by linarith) hκ.le) hχ
  rw [specMoment_eq_add]
  exact ENNReal.add_lt_top.mpr ⟨lintegral_small_time_lt_top (by omega) hν hκ hB hχ,
    lintegral_large_time_lt_top hd ν hχ0 0⟩

end LBMHigherDim
