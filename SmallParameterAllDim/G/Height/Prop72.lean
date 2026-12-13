import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Height.Young
import SmallParameterAllDim.G.Chain.Euclid
import SmallParameterAllDim.G.Geodesic.Unique
import HigherDimLQGMetric.Select.GeodSelector

/-!
# G Proposition 7.2: a first height bound (packet G2-P7c of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §7, Proposition 7.2 (statement p. 18, proof p. 19), every
`d ≥ 2`, one proof. Notation (G (4.1)): `ρ = rho D`, `Δ = sup_{B̄₃} |ρ(x,y) − |x−y||`, `M = STG.maxDev d η`,
`m_p = ‖M‖_{L^p}`, `L = log(e/ξ)`, `ℓ = |1 − ξ Q_ξ|`, `ω = ξL² + ℓ log(e/ℓ)`, `δ = ξ^{2/3}`, `S = δ + √ℓ`.

Main results (namespace `SmallParameterAllDim.G`):
* `prop72_firstHeightBound` (**(7.3)**): for every `p ≥ 4(d+1)` there are `ξ₃, C > 0` with
  `E M^p ≤ (C (ξ^{2/3} + √ℓ))^p` for `0 < ξ ≤ ξ₃`, every strong `D` and every a.s. constant-speed geodesic `η` from `0`
  to `e₁` (no measurability of `η` assumed: Lemma 4.1 gives a measurable version);
  `prop72_firstHeightBound_mpNorm`: the same as `m_p ≤ C (δ + √ℓ)`.
* `prop72_shellBound` (**(7.5)**): `P[R ≤ M ≤ 2R, G_K] ≤ C_p (ξ^{2p} R^{-3p} + B_{2p}^{2p} R^{-4p})`.
* Reusable pieces: `Prop72.shell_point` (the geometric step of p. 19: (4.3) ⇒ `0 < t < 1`, `t, 1−t ≥ |v| = M`, `R ≤ τ_J`,
  the detour (7.4) and the geodesic triangle equality), `Prop72.meas_le_add_le` (Markov at order `q` for `U + ξV`),
  `Prop72.meas_cylUnion_le` (Markov over all cylinders of (6.1) at one radius, `Σ_J τ_J^q ≤ 8`),
  `Prop72.lintegral_shell_le` and `Prop72.tsum_shell_le` (the dyadic shell sum), `Prop72.absorb_real` (the absorption).

Proof (G p. 19): `q = 2p`, `K = 4p` in Lemma 4.2, accuracy `1/6` in Lemma 6.1, then `A` with `C_p A^{-3p} ≤ 1/2`, then
`ξ`. On `G_K` (`Δ ≤ b = C_K ξ L`, `b ≤ 1/100`, `9b ≤ AS`) a height in `[R_j, 2R_j)`, `R_j = 2^j A S`, is attained at a
point of a cylinder `C(J, R_j)` with Euclidean detour `≥ R_j²/(3τ_J)` and zero metric defect, so (6.2) gives
`U + ξV ≥ R_j²/(6τ_J)`; Markov at order `2p` and the sums over `J` and `j`. Off `G_K`: `M^p ≤ ξ^p M^{2p} + ξ^{-p}` and
`P(G_K^c) ≤ C ξ^{4p}`. Then (7.2) (`young72`), `ξ^{2p} = δ^{3p} ≤ S^{3p}` and absorption, legitimate since `E M^p < ∞`
(PG-L42 `maxDev_moment_uniform`).

## Input taken as a named hypothesis (G2-P6c, running)
`Prop72.Lemma61Input d`: G's Lemma 6.1 ((6.2)–(6.4)) as planned in `blueprint/G2.md` §6.1 (a) with PLAN-G's fixes; see its
docstring. Discharged by the provider of `lemma61_endpointChains` (G2-P6c) once landed (up to the adapter described in the
report `planning/reports/G2-P7c.md`). `Prop72.omegaG`, `Prop72.mpNorm` are verbatim copies of PG-L43's `G.omegaG`,
`G.mpNorm` (`G/Remainder/Energy.lean`, not yet landed); the helpers `continuous_maxDev` and
`exists_measurable_ae_eq_geod` are copied from the same file.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

namespace Prop72

/-- `ω = ξ L² + ℓ log(e/ℓ)` (G (4.1)); verbatim copy of PG-L43's `SmallParameterAllDim.G.omegaG`
(`G/Remainder/Energy.lean`, not yet landed): the two are equal by `rfl` once both are imported. -/
def omegaG (d : ℕ) (ξ : ℝ) : ℝ :=
  ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
    |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)

/-- `m_p = ‖M‖_{L^p}` (G p. 11); verbatim copy of PG-L43's `SmallParameterAllDim.G.mpNorm`. -/
def mpNorm (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : ℝ :=
  (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)

/-- The interval `J_k` of (6.1) (`bb = false`) or its reflection `1 - J_k` (`bb = true`). -/
def Jb (k : ℕ) (bb : Bool) : Set ℝ := if bb then (fun t => 1 - t) ⁻¹' Chain.Jint k else Chain.Jint k

theorem le_tauK_of_mem_Jint {k : ℕ} {t : ℝ} (ht : t ∈ Chain.Jint k) : t ≤ Chain.tauK k := by
  unfold Chain.Jint Chain.tauK at *
  split_ifs at ht ⊢ with hk
  · linarith [ht.2]
  · exact ht.2

/-- The distance to `[0, e₁]` dominates the transverse part. -/
theorem norm_transv_le_infDist (hd : 1 ≤ d) (z : Rd d) :
    ‖transv z‖ ≤ Metric.infDist z (segment ℝ (0 : Rd d) (e₁ d)) := by
  refine (Metric.le_infDist ⟨0, left_mem_segment ℝ _ _⟩).2 fun w hw => ?_
  rw [segment_eq_image] at hw
  obtain ⟨b, -, rfl⟩ := hw
  simp only [smul_zero, zero_add]
  rw [dist_eq_norm]
  have : transv (z - b • e₁ d) = transv z := by
    rw [HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul_e₁ hd, sub_zero]
  calc ‖transv z‖ = ‖transv (z - b • e₁ d)‖ := by rw [this]
    _ ≤ ‖z - b • e₁ d‖ := HigherDimLFPP.Lower.norm_transv_le hd _

theorem one_third_lt_sqrt_two_sub_one : (1 / 3 : ℝ) < Real.sqrt 2 - 1 := by
  have : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **The geometric step of G p. 19** (the sentence before (7.4), (7.4) itself and the geodesic triangle equality): if
`η` is a `Δ`-Euclidean geodesic (`ApproxGeodRd`, `Δ = b`) and its height `M` lies in `[R, 2R]` with `9b ≤ R`, then a
point `z` of `η` attaining `M` lies in a cylinder `C(J, R)` of (6.1) (`J = J_k` or `1 - J_k`, `k ≠ 1`) with `R ≤ τ_k`,
has Euclidean detour at least `R²/(3τ_k)`, and satisfies `D(0,z) + D(z,e₁) - D(0,e₁) = 0`. -/
theorem shell_point (hd : 1 ≤ d) {D : Rd d × Rd d → ℝ} {η : C(unitInterval, Rd d)} {b R : ℝ}
    (hA : ApproxGeodRd d D η b) (hR : 0 < R) (hbR : 9 * b ≤ R)
    (hRM : R ≤ STG.maxDev d η) (hM2 : STG.maxDev d η ≤ 2 * R) :
    ∃ z : Rd d, ∃ k : ℕ, ∃ bb : Bool, k ≠ 1 ∧ R ≤ Chain.tauK k ∧ z ∈ Chain.cyl (Jb k bb) R ∧
      R ^ 2 / (3 * Chain.tauK k) ≤ ‖z‖ + ‖z - e₁ d‖ - 1 ∧
      D (0, z) + D (z, e₁ d) - D (0, e₁ d) = 0 := by
  set f : unitInterval → ℝ := fun t => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) with hfdef
  have hfc : Continuous f := (Metric.continuous_infDist_pt _).comp η.continuous
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hfc.continuousOn
  have hM : STG.maxDev d η = f t₀ :=
    le_antisymm (ciSup_le fun t => ht₀ (mem_univ t)) (le_ciSup (isCompact_range hfc).bddAbove t₀)
  set z := η t₀ with hz
  have hexc : ‖z‖ + ‖z - e₁ d‖ - 1 ≤ 3 * b := hA.norm_add_norm_sub_le hd t₀
  have hb0 : 0 ≤ b := hA.nonneg
  have hRf : R ≤ f t₀ := hM ▸ hRM
  have h0 : 0 ≤ horiz z := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have h1 : f t₀ ≤ ‖z‖ := by
      have := Metric.infDist_le_dist_of_mem (x := z) (left_mem_segment ℝ (0 : Rd d) (e₁ d))
      rwa [dist_zero_right] at this
    have h2 := one_sub_horiz_le_norm hd z
    linarith
  have h1 : horiz z ≤ 1 := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have h1 : f t₀ ≤ ‖z - e₁ d‖ := by
      have := Metric.infDist_le_dist_of_mem (x := z) (right_mem_segment ℝ (0 : Rd d) (e₁ d))
      rwa [dist_eq_norm] at this
    have h2 := horiz_le_norm hd z
    linarith
  have hfr : f t₀ ≤ ‖transv z‖ := by
    have := Metric.infDist_le_dist_of_mem (x := z) (smul_e₁_mem_segment (d := d) ⟨h0, h1⟩)
    rwa [dist_smul_horiz] at this
  have hrf : ‖transv z‖ ≤ f t₀ := norm_transv_le_infDist hd z
  have hsq := one_third_lt_sqrt_two_sub_one
  have hlt : ‖z‖ + ‖z - e₁ d‖ - 1 < (Real.sqrt 2 - 1) * ‖transv z‖ := by
    have : (1 / 3) * R < (Real.sqrt 2 - 1) * R := mul_lt_mul_of_pos_right hsq hR
    have : (Real.sqrt 2 - 1) * R ≤ (Real.sqrt 2 - 1) * ‖transv z‖ :=
      mul_le_mul_of_nonneg_left (hRf.trans hfr) (by linarith)
    linarith
  have hrh := lt_horiz_of_excess_lt hd hlt
  have hrh' := lt_one_sub_horiz_of_excess_lt hd hlt
  have hr0 : 0 ≤ ‖transv z‖ := norm_nonneg _
  have hh01 : horiz z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk1, hJ⟩ := Chain.Jint_cover hh01
  have hRr : R ≤ ‖transv z‖ := hRf.trans hfr
  have hcylr : ‖transv z‖ ≤ 2 * R := hrf.trans (hM ▸ hM2)
  have hT : D (0, z) + D (z, e₁ d) - D (0, e₁ d) = 0 := by
    rw [hz, hA.d_zero_eq t₀, hA.d_one_eq t₀]; ring
  rcases hJ with hJ | hJ
  · have hτ := le_tauK_of_mem_Jint hJ
    refine ⟨z, k, false, hk1, by linarith, ⟨by simpa [Jb] using hJ, hcylr⟩, ?_, hT⟩
    exact detour_lower hd hR.le hRr hrh.le hrh'.le ((min_le_left _ _).trans hτ)
  · have hτ := le_tauK_of_mem_Jint hJ
    refine ⟨z, k, true, hk1, by linarith, ⟨by simpa [Jb] using hJ, hcylr⟩, ?_, hT⟩
    exact detour_lower hd hR.le hRr hrh.le hrh'.le ((min_le_right _ _).trans hτ)

/-! ## Markov's inequality for `U + x V` from `L^q` bounds -/

theorem lintegral_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : α → ℝ≥0∞}
    {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (h : eLpNorm U (ENNReal.ofReal q) μ ≤ ENNReal.ofReal u) :
    ∫⁻ x, U x ^ q ∂μ ≤ ENNReal.ofReal (u ^ q) := by
  have hne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le] at h
  have h2 := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hu hq.le] at h2
  simpa only [enorm_eq_self] using h2

/-- Markov at order `q` for `U + x V`: `P(a ≤ U + xV) ≤ 2^q (u^q + x^q v^q)/a^q` when `‖U‖_q ≤ u`, `‖V‖_q ≤ v`. -/
theorem meas_le_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V : α → ℝ≥0∞}
    (hU : Measurable U) (hV : Measurable V) {q u v x a : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (ha : 0 < a)
    (hUq : eLpNorm U (ENNReal.ofReal q) μ ≤ ENNReal.ofReal u)
    (hVq : eLpNorm V (ENNReal.ofReal q) μ ≤ ENNReal.ofReal v) :
    μ {g | ENNReal.ofReal a ≤ U g + ENNReal.ofReal x * V g} ≤
      ENNReal.ofReal (2 ^ q * (u ^ q + x ^ q * v ^ q) / a ^ q) := by
  have hq0 : 0 < q := by linarith
  have hU' := lintegral_rpow_le_of_eLpNorm_le hq0 hu hUq
  have hV' := lintegral_rpow_le_of_eLpNorm_le hq0 hv hVq
  set W : α → ℝ≥0∞ := fun g => U g + ENNReal.ofReal x * V g with hW
  have hWm : Measurable W := hU.add (hV.const_mul _)
  have hsub : {g | ENNReal.ofReal a ≤ W g} ⊆ {g | ENNReal.ofReal a ^ q ≤ W g ^ q} :=
    fun g hg => ENNReal.rpow_le_rpow hg hq0.le
  have hapos : 0 < a ^ q := Real.rpow_pos_of_pos ha q
  have hEa : ENNReal.ofReal a ^ q = ENNReal.ofReal (a ^ q) := ENNReal.ofReal_rpow_of_nonneg ha.le hq0.le
  have h2 : (2 : ℝ≥0∞) ^ (q - 1) ≤ ENNReal.ofReal (2 ^ q) := by
    have e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [e, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hpt : ∀ g, W g ^ q ≤ ENNReal.ofReal (2 ^ q) * (U g ^ q + ENNReal.ofReal (x ^ q) * V g ^ q) := by
    intro g
    have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow (U g) (ENNReal.ofReal x * V g) hq
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hx hq0.le] at h1
    exact h1.trans (mul_le_mul_left h2 _)
  have hint : ∫⁻ g, W g ^ q ∂μ ≤ ENNReal.ofReal (2 ^ q * (u ^ q + x ^ q * v ^ q)) := by
    calc ∫⁻ g, W g ^ q ∂μ
        ≤ ∫⁻ g, ENNReal.ofReal (2 ^ q) * (U g ^ q + ENNReal.ofReal (x ^ q) * V g ^ q) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ q) * (∫⁻ g, U g ^ q ∂μ + ENNReal.ofReal (x ^ q) * ∫⁻ g, V g ^ q ∂μ) := by
          rw [lintegral_const_mul (f := fun g => U g ^ q + ENNReal.ofReal (x ^ q) * V g ^ q) _ (by fun_prop),
            lintegral_add_left (f := fun g => U g ^ q) (by fun_prop),
            lintegral_const_mul (f := fun g => V g ^ q) _ (by fun_prop)]
      _ ≤ ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (u ^ q) + ENNReal.ofReal (x ^ q) * ENNReal.ofReal (v ^ q)) := by
          gcongr
      _ = ENNReal.ofReal (2 ^ q * (u ^ q + x ^ q * v ^ q)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  calc μ {g | ENNReal.ofReal a ≤ U g + ENNReal.ofReal x * V g}
      ≤ μ {g | ENNReal.ofReal a ^ q ≤ W g ^ q} := measure_mono hsub
    _ ≤ (∫⁻ g, W g ^ q ∂μ) / ENNReal.ofReal a ^ q :=
        meas_ge_le_lintegral_div (hWm.pow_const q).aemeasurable
          (by rw [hEa]; exact (ENNReal.ofReal_pos.2 hapos).ne') (by rw [hEa]; exact ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (2 ^ q * (u ^ q + x ^ q * v ^ q)) / ENNReal.ofReal (a ^ q) := by
        rw [hEa]; gcongr
    _ = ENNReal.ofReal (2 ^ q * (u ^ q + x ^ q * v ^ q) / a ^ q) := (ENNReal.ofReal_div_of_pos hapos).symm

/-! ## Real inequalities -/

/-- `M^p ≤ ξ^p M^{2p} + ξ^{-p}` (split at `ξ M = 1`). -/
theorem rpow_le_mul_add_inv {M ξ p : ℝ} (hM : 0 ≤ M) (hξ : 0 < ξ) (hp : 0 < p) :
    M ^ p ≤ ξ ^ p * M ^ (2 * p) + (ξ ^ p)⁻¹ := by
  have hM2 : M ^ (2 * p) = M ^ p * M ^ p := by
    rw [two_mul, Real.rpow_add' hM (by linarith)]
  have hMp : 0 ≤ M ^ p := Real.rpow_nonneg hM p
  have hxp : 0 < ξ ^ p := Real.rpow_pos_of_pos hξ p
  rcases le_or_gt 1 (ξ * M) with h | h
  · have h1 : 1 ≤ ξ ^ p * M ^ p := by
      rw [← Real.mul_rpow hξ.le hM]; exact Real.one_le_rpow h hp.le
    have : M ^ p ≤ ξ ^ p * M ^ (2 * p) := by
      rw [hM2]; nlinarith
    linarith [inv_pos.2 hxp]
  · have hle : M ≤ ξ⁻¹ := by
      calc M = ξ * M * ξ⁻¹ := by field_simp
        _ ≤ 1 * ξ⁻¹ := mul_le_mul_of_nonneg_right h.le (inv_nonneg.2 hξ.le)
        _ = ξ⁻¹ := one_mul _
    have h1 : M ^ p ≤ (ξ ^ p)⁻¹ := by
      rw [← Real.inv_rpow hξ.le]; exact Real.rpow_le_rpow hM hle hp.le
    have h2 : 0 ≤ ξ ^ p * M ^ (2 * p) := by positivity
    linarith

/-- `ξ L ≤ 7 ξ^{1/6} ξ^{2/3}` for `0 < ξ ≤ 1` (`L = log(e/ξ)`). -/
theorem mul_logE_le_sixth {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ≤ 7 * ξ ^ ((1 : ℝ) / 6) * ξ ^ ((2 : ℝ) / 3) := by
  set a : ℝ := ξ ^ ((1 : ℝ) / 6) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hξ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hpow : ∀ k : ℕ, a ^ k = ξ ^ ((k : ℝ) / 6) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    congr 1; ring
  have hξa : ξ = a ^ 6 := by rw [hpow]; norm_num
  have hδ : ξ ^ ((2 : ℝ) / 3) = a ^ 4 := by rw [hpow]; norm_num
  have hlog : Real.log ξ⁻¹ ≤ (ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hinv : a * (ξ⁻¹) ^ ((1 : ℝ) / 6) = 1 := by
    rw [ha, Real.inv_rpow hξ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hξ _).ne']
  have hLeq : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
  have hal : a * Real.log ξ⁻¹ ≤ 6 := by
    calc a * Real.log ξ⁻¹ ≤ a * ((ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6)) := mul_le_mul_of_nonneg_left hlog ha0.le
      _ = 6 := by rw [div_eq_mul_inv, ← mul_assoc, hinv]; norm_num
  rw [hLeq, hδ]
  have e : ξ * (1 + Real.log ξ⁻¹) = a ^ 6 + a ^ 5 * (a * Real.log ξ⁻¹) := by rw [hξa]; ring
  rw [e]
  have h5 : a ^ 5 * (a * Real.log ξ⁻¹) ≤ a ^ 5 * 6 := mul_le_mul_of_nonneg_left hal (by positivity)
  have h6 : a ^ 6 ≤ a ^ 5 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  nlinarith

/-- `(x + y)^r ≤ 2^r (x^r + y^r)`. -/
theorem add_rpow_le_two_mul {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  have hm : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (x + y) ^ r ≤ (2 * max x y) ^ r := Real.rpow_le_rpow (by positivity) hm hr
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)] at h1
  have h2 : max x y ^ r ≤ x ^ r + y ^ r := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy r]
  calc (x + y) ^ r ≤ 2 ^ r * max x y ^ r := h1
    _ ≤ 2 ^ r * (x ^ r + y ^ r) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `τ_k^q ≤ 2 (1/2)^k` for `q ≥ 1`. -/
theorem tauK_rpow_le {q : ℝ} (hq : 1 ≤ q) (k : ℕ) : Chain.tauK k ^ q ≤ 2 * (1 / 2 : ℝ) ^ k := by
  unfold Chain.tauK
  split_ifs with hk
  · subst hk; simp
  · have h0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : ((1 / 2 : ℝ) ^ k) ^ q ≤ ((1 / 2 : ℝ) ^ k) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h0 h1 hq
    rw [Real.rpow_one] at this
    linarith

theorem summable_tauK_rpow {q : ℝ} (hq : 1 ≤ q) : Summable fun k => Chain.tauK k ^ q :=
  Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (Chain.tauK_pos k).le q) (tauK_rpow_le hq)
    (summable_geometric_two.mul_left 2)

theorem tsum_tauK_rpow_le {q : ℝ} (hq : 1 ≤ q) : ∑' k, Chain.tauK k ^ q ≤ 4 := by
  calc ∑' k, Chain.tauK k ^ q ≤ ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum (tauK_rpow_le hq) (summable_tauK_rpow hq) (summable_geometric_two.mul_left 2)
    _ = 4 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num

/-- The `j`-th shell term: with `ρ ≥ 2^j P₀`, `K (B₂/ρ³ + x₂/ρ²) ≤ K (B₂/P₀³ + x₂/P₀²) 2^{-j}`. -/
theorem shell_term_le {ρ P₀ B2 x2 K : ℝ} (j : ℕ) (hP₀ : 0 < P₀) (hρ : 2 ^ j * P₀ ≤ ρ) (hB2 : 0 ≤ B2)
    (hx2 : 0 ≤ x2) (hK : 0 ≤ K) :
    K * (B2 / ρ ^ 3 + x2 / ρ ^ 2) ≤ K * (B2 / P₀ ^ 3 + x2 / P₀ ^ 2) * (1 / 2) ^ j := by
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2j0 : (0 : ℝ) < 2 ^ j := by positivity
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have e3 : 2 ^ j * P₀ ^ 3 ≤ ρ ^ 3 := by
    calc 2 ^ j * P₀ ^ 3 ≤ (2 ^ j) ^ 3 * P₀ ^ 3 := by gcongr; exact le_self_pow₀ h2j (by norm_num)
      _ = (2 ^ j * P₀) ^ 3 := by ring
      _ ≤ ρ ^ 3 := by gcongr
  have e2 : 2 ^ j * P₀ ^ 2 ≤ ρ ^ 2 := by
    calc 2 ^ j * P₀ ^ 2 ≤ (2 ^ j) ^ 2 * P₀ ^ 2 := by gcongr; exact le_self_pow₀ h2j (by norm_num)
      _ = (2 ^ j * P₀) ^ 2 := by ring
      _ ≤ ρ ^ 2 := by gcongr
  have hh : (1 / 2 : ℝ) ^ j = (2 ^ j)⁻¹ := by rw [one_div, inv_pow]
  have t3 : B2 / ρ ^ 3 ≤ B2 / P₀ ^ 3 * (1 / 2) ^ j := by
    rw [hh, div_mul_eq_mul_div, mul_comm, ← div_eq_inv_mul, div_div]
    exact div_le_div_of_nonneg_left hB2 (by positivity) (by linarith)
  have t2 : x2 / ρ ^ 2 ≤ x2 / P₀ ^ 2 * (1 / 2) ^ j := by
    rw [hh, div_mul_eq_mul_div, mul_comm, ← div_eq_inv_mul, div_div]
    exact div_le_div_of_nonneg_left hx2 (by positivity) (by linarith)
  calc K * (B2 / ρ ^ 3 + x2 / ρ ^ 2) ≤ K * (B2 / P₀ ^ 3 * (1 / 2) ^ j + x2 / P₀ ^ 2 * (1 / 2) ^ j) := by
        gcongr
    _ = K * (B2 / P₀ ^ 3 + x2 / P₀ ^ 2) * (1 / 2) ^ j := by ring

/-- The Markov bound of one cylinder in the shape used by the shell sum (`q = 2p`). -/
theorem markov_shape {C B ξ R τ p : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hτ : 0 < τ) :
    2 ^ (2 * p) * ((C * B) ^ (2 * p) + ξ ^ (2 * p) * (C * √R) ^ (2 * p)) / (R ^ 2 / (6 * τ)) ^ (2 * p) =
      (12 * C) ^ (2 * p) * (B ^ (2 * p) + ξ ^ (2 * p) * R ^ p) / (R ^ p) ^ 4 * τ ^ (2 * p) := by
  have h1 : (C * B) ^ (2 * p) = C ^ (2 * p) * B ^ (2 * p) := Real.mul_rpow hC hB
  have h2 : (C * √R) ^ (2 * p) = C ^ (2 * p) * R ^ p := by
    rw [Real.mul_rpow hC (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
    congr 2; ring
  have h3 : (R ^ 2 / (6 * τ)) ^ (2 * p) = (R ^ p) ^ 4 / (6 ^ (2 * p) * τ ^ (2 * p)) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hτ.le]
    congr 1
    rw [← Real.rpow_natCast (R ^ p) 4, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    congr 1; push_cast; ring
  have h4 : (12 * C) ^ (2 * p) = 2 ^ (2 * p) * 6 ^ (2 * p) * C ^ (2 * p) := by
    rw [show (12 : ℝ) * C = 2 * 6 * C by ring, Real.mul_rpow (by positivity) hC,
      Real.mul_rpow (by norm_num) (by norm_num)]
  rw [h1, h2, h3, h4]
  have : 0 < (R ^ p) ^ 4 := by positivity
  have : 0 < (6 : ℝ) ^ (2 * p) := by positivity
  have : 0 < τ ^ (2 * p) := by positivity
  field_simp

/-- The final absorption (G p. 19, last display): `X ≤ a₀ s + 2K(B₂/(a₀s)³ + x₂/(a₀s)²) + r` with
`B₂ ≤ c₁(x₂ X + s⁴)`, `x₂ ≤ s³`, `r ≤ c s` and `a₀ ≥ max 1 (4 K c₁)` gives `X ≤ 2(a₀ + 1/2 + 2K + c) s`. -/
theorem absorb_real {X s a₀ K c₁ B2 x2 r c : ℝ} (hX0 : 0 ≤ X) (hs : 0 < s) (ha₀ : 1 ≤ a₀)
    (ha₀K : 4 * K * c₁ ≤ a₀) (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁)
    (hB2 : B2 ≤ c₁ * (x2 * X + s ^ 4)) (hx2 : x2 ≤ s ^ 3) (hr : r ≤ c * s)
    (hmain : X ≤ a₀ * s + 2 * (K * (B2 / (a₀ * s) ^ 3 + x2 / (a₀ * s) ^ 2)) + r) :
    X ≤ 2 * (a₀ + 1 / 2 + 2 * K + c) * s := by
  have ha0 : 0 < a₀ := by linarith
  have t1 : B2 / (a₀ * s) ^ 3 ≤ c₁ * (X + s) / a₀ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : B2 ≤ c₁ * (s ^ 3 * X + s ^ 4) :=
      hB2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc₁)
    calc B2 * a₀ ^ 3 ≤ c₁ * (s ^ 3 * X + s ^ 4) * a₀ ^ 3 := by gcongr
      _ = c₁ * (X + s) * (a₀ * s) ^ 3 := by ring
  have t2 : x2 / (a₀ * s) ^ 2 ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    calc x2 ≤ s ^ 3 := hx2
      _ = s * s ^ 2 * 1 := by ring
      _ ≤ s * s ^ 2 * a₀ ^ 2 := by gcongr; nlinarith
      _ = s * (a₀ * s) ^ 2 := by ring
  have t3 : K * (c₁ * (X + s) / a₀ ^ 3) ≤ (X + s) / 4 := by
    have ha3 : a₀ ≤ a₀ ^ 3 := le_self_pow₀ ha₀ (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hXs : 0 ≤ X + s := by linarith
    calc K * (c₁ * (X + s)) * 4 = (4 * K * c₁) * (X + s) := by ring
      _ ≤ a₀ ^ 3 * (X + s) := mul_le_mul_of_nonneg_right (ha₀K.trans ha3) hXs
      _ = (X + s) * a₀ ^ 3 := by ring
  have : K * (B2 / (a₀ * s) ^ 3 + x2 / (a₀ * s) ^ 2) ≤ (X + s) / 4 + K * s := by
    calc K * (B2 / (a₀ * s) ^ 3 + x2 / (a₀ * s) ^ 2) ≤ K * (c₁ * (X + s) / a₀ ^ 3 + s) := by gcongr
      _ = K * (c₁ * (X + s) / a₀ ^ 3) + K * s := by ring
      _ ≤ (X + s) / 4 + K * s := by linarith
  nlinarith

/-! ## Measurability of `M` and measurable geodesics (copies of PG-L43's helpers, `G/Remainder/Energy.lean`) -/

theorem bddAbove_infDist_seg (η : C(unitInterval, Rd d)) :
    BddAbove (range fun t : unitInterval => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) :=
  (isCompact_range ((Metric.continuous_infDist_pt _).comp η.continuous)).bddAbove

theorem maxDev_le_add (η η' : C(unitInterval, Rd d)) :
    STG.maxDev d η ≤ STG.maxDev d η' + dist η η' := by
  unfold STG.maxDev
  refine ciSup_le fun t => ?_
  calc Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))
      ≤ Metric.infDist (η' t) (segment ℝ (0 : Rd d) (e₁ d)) + dist (η t) (η' t) :=
        Metric.infDist_le_infDist_add_dist
    _ ≤ (⨆ s : unitInterval, Metric.infDist (η' s) (segment ℝ (0 : Rd d) (e₁ d))) + dist η η' :=
        add_le_add (le_ciSup (bddAbove_infDist_seg η') t) (ContinuousMap.dist_apply_le_dist t)

theorem continuous_maxDev : Continuous (STG.maxDev d) :=
  (LipschitzWith.of_le_add (maxDev_le_add (d := d))).continuous

/-- An a.s. geodesic agrees a.s. with a measurable one (G Lemma 4.1 = PG-L41 `ae_existsUnique_constSpeedGeod`, and
HDM's measurable selector `exists_measurable_geodSelector`). -/
theorem exists_measurable_ae_eq_geod (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {η : DistRd d → C(unitInterval, Rd d)}
    (hη : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) :
    ∃ η' : DistRd d → C(unitInterval, Rd d), Measurable η' ∧ (∀ᵐ g ∂(normLGFLaw d), η g = η' g) ∧
      ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have huniq := ae_existsUnique_constSpeedGeod hd hξ hD (normLGFLaw d) hspec.2.1
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodSelector (d := d) 0 (e₁ d)
  have hgeo' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (sel (D g).1) := by
    filter_upwards [huniq] with g hg
    exact (hsel (D g) hg.exists).1
  refine ⟨fun g => sel (D g).1, hselm.comp (measurable_subtype_coe.comp hD.measurable), ?_, hgeo'⟩
  filter_upwards [huniq, hη, hgeo'] with g hu h1 h2
  exact hu.unique h1 h2

/-! ## The input: Lemma 6.1 (packet G2-P6c, running) as a named hypothesis -/

/-- **G Lemma 6.1 (endpoint chains), (6.2)–(6.4)**, as planned (`blueprint/G2.md` §6.1 (a) with PLAN-G's fixes: constants
before `ξ`; "small `ξ`" = `∃ ξ₃ > 0, ∀ ξ ∈ (0, ξ₃]`; `ρ = rho D g` under `normLGFLaw d`; `C(J,R)` = `Chain.cyl`, the
intervals of (6.1) = `Chain.Jint k` (`k ≠ 1`) and their reflections `1 - J_k`, scale `τ = Chain.tauK k`; `U, V` measurable
`DistRd d → ℝ≥0∞`). For every accuracy `ε > 0` (G's `η`) and every `q ≥ 2` with `q > 32d/9` there are `ξ₃ > 0`, `C` and a
radius cap `R₀ > 0` ("R is used only below a fixed small constant") such that for `0 < ξ ≤ ξ₃`, every strong `D`, every
a.s. constant-speed geodesic family `η` (whose `m_{q/2}` enters (6.3)), every interval `J` of (6.1) and every
`0 < R ≤ min(τ, R₀)` there are `U_{J,R}`, `V_{J,R}` with, a.s. and simultaneously for `z ∈ C(J,R)`,
(6.2) `ρ(0,z) + ρ(z,e₁) − ρ(0,e₁) ≥ |z| + |z−e₁| − 1 − εR²/τ − U − ξV` (written as `(RHS − LHS)₊ ≤ U + ξV`),
(6.3) `‖U‖_q ≤ C (ξ √(m_{q/2} + ω) + ℓ + ξ²)`, (6.4) `‖V‖_q ≤ C √R`. -/
def Lemma61Input (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 2 ≤ q → 32 * (d : ℝ) / 9 < q →
    ∃ ξ₃ C R₀ : ℝ, 0 < ξ₃ ∧ 0 < R₀ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
    ∀ k : ℕ, k ≠ 1 → ∀ J : Set ℝ, (J = Chain.Jint k ∨ J = (fun t => 1 - t) ⁻¹' Chain.Jint k) →
    ∀ R : ℝ, 0 < R → R ≤ Chain.tauK k → R ≤ R₀ →
    ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
      (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl J R,
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / Chain.tauK k -
          ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
      eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal (C * (ξ * √(mpNorm (q / 2) η + omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2)) ∧
      eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * √R)


/-! ## The dyadic shells of G p. 19 -/

/-- The shell radii `R_j = 2^j T` (G p. 19, with `T = A S`). -/
def shellR (T : ℝ) (j : ℕ) : ℝ := 2 ^ j * T

theorem shellR_pos {T : ℝ} (hT : 0 < T) (j : ℕ) : 0 < shellR T j := by unfold shellR; positivity

/-- The cylinder event of G p. 19 at radius `R`: `{R²/(6τ_k) ≤ U + ξ V}` (`U, V` of Lemma 6.1 for `C(J, R)`,
`J = J_k` or `1 - J_k`). -/
def cylEventR {α : Type*} (U V : ℕ → Bool → ℝ → α → ℝ≥0∞) (ξ R : ℝ) (k : ℕ) (bb : Bool) : Set α :=
  {g | ENNReal.ofReal (R ^ 2 / (6 * Chain.tauK k)) ≤ U k bb R g + ENNReal.ofReal ξ * V k bb R g}

/-- The union over all cylinders of (6.1) at radius `R`. -/
def cylUnion {α : Type*} (U V : ℕ → Bool → ℝ → α → ℝ≥0∞) (ξ R : ℝ) : Set α :=
  ⋃ k, ⋃ bb, cylEventR U V ξ R k bb

/-- The cylinder event at the shell radius `R_j`. -/
def cylEvent {α : Type*} (U V : ℕ → Bool → ℝ → α → ℝ≥0∞) (ξ T : ℝ) (k : ℕ) (bb : Bool) (j : ℕ) : Set α :=
  cylEventR U V ξ (shellR T j) k bb

/-- The union over all cylinders of (6.1) at radius `R_j`. -/
def shellEvent {α : Type*} (U V : ℕ → Bool → ℝ → α → ℝ≥0∞) (ξ T : ℝ) (j : ℕ) : Set α :=
  ⋃ k, ⋃ bb, cylEvent U V ξ T k bb j

/-- **The shell decomposition of G p. 19, integrated.** On the good event `{Δ ≤ b}` (`b ≤ 1/100`, `9b ≤ T`,
`2√b ≤ R₀`) a height `M ∈ [R_j, 2R_j)` forces (geometric step `shell_point` + (6.2) at accuracy `1/6`) the cylinder
event `R_j²/(6τ) ≤ U + ξ V` for some interval of (6.1); off it `M^p ≤ ξ^p M^{2p} + ξ^{-p}`. Integrating:
`E M^p ≤ T^p + Σ_j (2R_j)^p P(shell j) + ξ^p E M^{2p} + ξ^{-p} P(Δ > b)`. -/
theorem lintegral_shell_le (hd : 2 ≤ d) {D : DistRd d → ContMetric d} {η' : DistRd d → C(unitInterval, Rd d)}
    (hη'm : Measurable η') (hη'geo : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g))
    {ξ p b T R₀ : ℝ} (hξ0 : 0 < ξ) (hp0 : 0 < p) (hb0 : 0 ≤ b) (hb100 : b ≤ 1 / 100) (hT0 : 0 < T)
    (h9b : 9 * b ≤ T) (h2b : 2 * √b ≤ R₀)
    (U V : ℕ → Bool → ℝ → DistRd d → ℝ≥0∞) (hUm : ∀ k bb R, Measurable (U k bb R))
    (hVm : ∀ k bb R, Measurable (V k bb R))
    (h62 : ∀ k bb R, (k ≠ 1 ∧ 0 < R ∧ R ≤ Chain.tauK k ∧ R ≤ R₀) → ∀ᵐ g ∂(normLGFLaw d),
      ∀ z ∈ Chain.cyl (Jb k bb) R,
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 6 * R ^ 2 / Chain.tauK k -
          ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U k bb R g + ENNReal.ofReal ξ * V k bb R g) :
    ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) ≤
      ENNReal.ofReal (T ^ p) +
        (∑' j, ENNReal.ofReal ((2 * shellR T j) ^ p) * normLGFLaw d (shellEvent U V ξ T j)) +
        ENNReal.ofReal (ξ ^ p) * ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) ∂(normLGFLaw d) +
        ENNReal.ofReal ((ξ ^ p)⁻¹) * normLGFLaw d (toMeasurable (normLGFLaw d)
          {g | ENNReal.ofReal b < supDistLU d 3 (rho D g).1 (euclidDistC d)}) := by
  have hd1 : 1 ≤ d := by omega
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  set P := normLGFLaw d with hP
  have hMm : Measurable fun g => STG.maxDev d (η' g) := continuous_maxDev.measurable.comp hη'm
  set Bad0 : Set (DistRd d) := {g | ENNReal.ofReal b < supDistLU d 3 (rho D g).1 (euclidDistC d)} with hBad0
  set Bad : Set (DistRd d) := toMeasurable P Bad0 with hBad
  -- measurability
  have hFm : ∀ j, MeasurableSet (shellEvent U V ξ T j) := fun j => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun bb =>
    measurableSet_le measurable_const ((hUm k bb (shellR T j)).add ((hVm k bb (shellR T j)).const_mul _))
  have hBadm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  -- (6.2) a.s. simultaneously for all cylinders used
  have h62' : ∀ᵐ g ∂P, ∀ k bb j, (k ≠ 1 ∧ 0 < shellR T j ∧ shellR T j ≤ Chain.tauK k ∧ shellR T j ≤ R₀) →
      ∀ z ∈ Chain.cyl (Jb k bb) (shellR T j),
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 6 * shellR T j ^ 2 / Chain.tauK k -
          ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U k bb (shellR T j) g + ENNReal.ofReal ξ * V k bb (shellR T j) g := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro bb; rw [ae_all_iff]; intro j
    by_cases hc : k ≠ 1 ∧ 0 < shellR T j ∧ shellR T j ≤ Chain.tauK k ∧ shellR T j ≤ R₀
    · filter_upwards [h62 k bb (shellR T j) hc] with g hg _ using hg
    · exact Eventually.of_forall fun g h => absurd h hc
  -- the pointwise shell decomposition (G p. 19)
  have hpt : ∀ᵐ g ∂P, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ≤
      ENNReal.ofReal (T ^ p) + (∑' j, (shellEvent U V ξ T j).indicator (fun _ => ENNReal.ofReal ((2 * shellR T j) ^ p)) g) +
        ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) +
        Bad.indicator (fun _ => ENNReal.ofReal ((ξ ^ p)⁻¹)) g := by
    filter_upwards [h62', hη'geo] with g hg62 hgeo
    have hM0 : 0 ≤ STG.maxDev d (η' g) := GoodEvent.maxDev_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg hM0 hp0.le]
    by_cases hB : g ∈ Bad
    · have hr := rpow_le_mul_add_inv hM0 hξ0 hp0
      calc ENNReal.ofReal (STG.maxDev d (η' g) ^ p)
          ≤ ENNReal.ofReal (ξ ^ p * STG.maxDev d (η' g) ^ (2 * p)) + ENNReal.ofReal ((ξ ^ p)⁻¹) :=
            (ENNReal.ofReal_le_ofReal hr).trans ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) +
              Bad.indicator (fun _ => ENNReal.ofReal ((ξ ^ p)⁻¹)) g := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hM0 (by positivity),
              Set.indicator_of_mem hB]
        _ ≤ _ := add_le_add le_add_self le_rfl
    · have hgood' : supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal b :=
        not_lt.1 fun h => hB (subset_toMeasurable P Bad0 h)
      have hρgeo : IsConstSpeedGeod (rho D g) 0 (e₁ d) (η' g) :=
        (isConstSpeedGeod_rho_iff D g 0 (e₁ d) _).2 hgeo
      have hAG := GoodEvent.approxGeodRd_of_supDistLU hρgeo hb0 hb100 hgood'
      have hM2b : STG.maxDev d (η' g) ≤ 2 * √b := hAG.iSup_infDist_le_sqrt hd1
      rcases lt_or_ge (STG.maxDev d (η' g)) (T) with hlt | hge
      · calc ENNReal.ofReal (STG.maxDev d (η' g) ^ p) ≤ ENNReal.ofReal (T ^ p) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hM0 hlt.le hp0.le)
          _ ≤ _ := le_add_right (le_add_right (le_add_right le_rfl))
      · have hx1 : 1 ≤ STG.maxDev d (η' g) / (T) := (one_le_div hT0).2 hge
        obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hx1 one_lt_two
        have hRjM : shellR T j ≤ STG.maxDev d (η' g) := (le_div_iff₀ hT0).1 hj1
        have hMRj : STG.maxDev d (η' g) ≤ 2 * shellR T j := by
          have := (div_lt_iff₀ hT0).1 hj2
          simp only [shellR]; rw [pow_succ] at this; linarith
        have h9 : 9 * b ≤ shellR T j := by
          refine h9b.trans ?_
          simp only [shellR]
          exact le_mul_of_one_le_left hT0.le (one_le_pow₀ (by norm_num))
        obtain ⟨z, k, bb, hk1, hRτ, hz, hdet, hT⟩ := shell_point hd1 hAG (shellR_pos hT0 j) h9 hRjM hMRj
        have hc : k ≠ 1 ∧ 0 < shellR T j ∧ shellR T j ≤ Chain.tauK k ∧ shellR T j ≤ R₀ := ⟨hk1, shellR_pos hT0 j, hRτ, by linarith⟩
        have h := hg62 k bb j hc z hz
        rw [hT, sub_zero] at h
        have hτ0 := Chain.tauK_pos k
        have hev : g ∈ cylEvent U V ξ T k bb j := by
          show ENNReal.ofReal (shellR T j ^ 2 / (6 * Chain.tauK k)) ≤ _
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
          have e : shellR T j ^ 2 / (6 * Chain.tauK k) =
              shellR T j ^ 2 / (3 * Chain.tauK k) - 1 / 6 * shellR T j ^ 2 / Chain.tauK k := by
            field_simp; ring
          linarith
        have hFj : g ∈ shellEvent U V ξ T j := by
          unfold shellEvent; exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨bb, hev⟩⟩
        calc ENNReal.ofReal (STG.maxDev d (η' g) ^ p) ≤ ENNReal.ofReal ((2 * shellR T j) ^ p) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hM0 hMRj hp0.le)
          _ = (shellEvent U V ξ T j).indicator (fun _ => ENNReal.ofReal ((2 * shellR T j) ^ p)) g := (Set.indicator_of_mem hFj (fun _ => ENNReal.ofReal ((2 * shellR T j) ^ p))).symm
          _ ≤ ∑' i, (shellEvent U V ξ T i).indicator (fun _ => ENNReal.ofReal ((2 * shellR T i) ^ p)) g :=
              ENNReal.le_tsum (f := fun i => (shellEvent U V ξ T i).indicator (fun _ => ENNReal.ofReal ((2 * shellR T i) ^ p)) g) j
          _ ≤ _ := le_add_right (le_add_right le_add_self)
  -- integrate
  have hMm2 : Measurable fun g => ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) :=
    (ENNReal.measurable_ofReal.comp hMm).pow_const _
  have hint : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂P ≤
      ENNReal.ofReal (T ^ p) + (∑' j, ENNReal.ofReal ((2 * shellR T j) ^ p) * P (shellEvent U V ξ T j)) +
        ENNReal.ofReal (ξ ^ p) * ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) ∂P +
        ENNReal.ofReal ((ξ ^ p)⁻¹) * P Bad := by
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    rw [lintegral_add_right _ (measurable_const.indicator hBadm), lintegral_add_right _ (hMm2.const_mul _),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun j => (measurable_const.indicator (hFm j)).aemeasurable,
      lintegral_const_mul _ hMm2, lintegral_indicator_const hBadm]
    simp_rw [lintegral_indicator_const (hFm _)]
  exact hint

/-- **Markov on every cylinder of (6.1) at one radius `R`** (G p. 19: "`P[such a point occurs in C(J,R), G_K] ≤
C_q (τ/R²)^q (ξ^q R^{q/2} + B_q^q)`. The sum of `τ^q` over (6.1) and their reflections is bounded"), `q = 2p`:
`P(⋃_J {R²/(6τ_J) ≤ U_J + ξ V_J}) ≤ 8 (12C)^{2p} (B^{2p} + ξ^{2p} R^p) / R^{4p}`. -/
theorem meas_cylUnion_le {α : Type*} [MeasurableSpace α] {P : Measure α} {ξ p R C B : ℝ} (hξ0 : 0 ≤ ξ)
    (hp1 : 1 ≤ p) (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (U V : ℕ → Bool → ℝ → α → ℝ≥0∞) (hUm : ∀ k bb, Measurable (U k bb R)) (hVm : ∀ k bb, Measurable (V k bb R))
    (hUq : ∀ k bb, eLpNorm (U k bb R) (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C * B))
    (hVq : ∀ k bb, eLpNorm (V k bb R) (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C * √R)) :
    P (cylUnion U V ξ R) ≤
      ENNReal.ofReal (8 * ((12 * C) ^ (2 * p) * (B ^ (2 * p) + ξ ^ (2 * p) * R ^ p) / (R ^ p) ^ 4)) := by
  set Z : ℝ := (12 * C) ^ (2 * p) * (B ^ (2 * p) + ξ ^ (2 * p) * R ^ p) / (R ^ p) ^ 4 with hZ
  have hZ0 : 0 ≤ Z := by have := Real.rpow_pos_of_pos hR p; positivity
  have hEv : ∀ k bb, P (cylEventR U V ξ R k bb) ≤ ENNReal.ofReal (Z * Chain.tauK k ^ (2 * p)) := by
    intro k bb
    have hτ0 := Chain.tauK_pos k
    have ha : 0 < R ^ 2 / (6 * Chain.tauK k) := by positivity
    have h := meas_le_add_le (μ := P) (hUm k bb) (hVm k bb) (q := 2 * p) (by linarith)
      (mul_nonneg hC hB) (mul_nonneg hC (Real.sqrt_nonneg _)) hξ0 ha (hUq k bb) (hVq k bb)
    rwa [markov_shape hC hB hR hτ0] at h
  have hτp : ∀ k, 0 ≤ Chain.tauK k ^ (2 * p) := fun k => Real.rpow_nonneg (Chain.tauK_pos k).le _
  unfold cylUnion
  calc P (⋃ k, ⋃ bb, cylEventR U V ξ R k bb) ≤ ∑' k, P (⋃ bb, cylEventR U V ξ R k bb) :=
        measure_iUnion_le _
    _ ≤ ∑' k, ∑' bb, P (cylEventR U V ξ R k bb) := ENNReal.tsum_le_tsum fun k => measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (2 * Z * Chain.tauK k ^ (2 * p)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [tsum_bool]
        have := mul_nonneg hZ0 (hτp k)
        calc P (cylEventR U V ξ R k false) + P (cylEventR U V ξ R k true) ≤
            ENNReal.ofReal (Z * Chain.tauK k ^ (2 * p)) + ENNReal.ofReal (Z * Chain.tauK k ^ (2 * p)) :=
              add_le_add (hEv k false) (hEv k true)
          _ = ENNReal.ofReal (2 * Z * Chain.tauK k ^ (2 * p)) := by
              rw [← ENNReal.ofReal_add this this]; congr 1; ring
    _ = ENNReal.ofReal (∑' k, 2 * Z * Chain.tauK k ^ (2 * p)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by linarith) (hτp k))
          ((summable_tauK_rpow (by linarith)).mul_left _)).symm
    _ ≤ ENNReal.ofReal (8 * Z) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left]
        have := tsum_tauK_rpow_le (q := 2 * p) (by linarith)
        nlinarith

/-- **Markov on every cylinder and the two sums of G p. 19.** With `‖U‖_{2p} ≤ C B`, `‖V‖_{2p} ≤ C √R` (Lemma 6.1 at
order `q = 2p`): `P(cyl event) ≤ (12C)^{2p} (B^{2p} + ξ^{2p} R^p) R^{-4p} τ^{2p}`, `Σ_J τ_J^{2p} ≤ 8` ("the sum of `τ^q`
over (6.1) and their reflections is bounded"), and the dyadic shell sum is geometric. -/
theorem tsum_shell_le {α : Type*} [MeasurableSpace α] {P : Measure α} {ξ p T C B : ℝ} (hξ0 : 0 ≤ ξ) (hp1 : 1 ≤ p)
    (hT0 : 0 < T) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (U V : ℕ → Bool → ℝ → α → ℝ≥0∞) (hUm : ∀ k bb R, Measurable (U k bb R))
    (hVm : ∀ k bb R, Measurable (V k bb R))
    (hUq : ∀ k bb R, eLpNorm (U k bb R) (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C * B))
    (hVq : ∀ k bb R, eLpNorm (V k bb R) (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C * √R)) :
    ∑' j, ENNReal.ofReal ((2 * shellR T j) ^ p) * P (shellEvent U V ξ T j) ≤
      ENNReal.ofReal (2 * (8 * 2 ^ p * (12 * C) ^ (2 * p) *
        (B ^ (2 * p) / (T ^ p) ^ 3 + ξ ^ (2 * p) / (T ^ p) ^ 2))) := by
  have hp0 : 0 < p := by linarith
  set K₃ : ℝ := 8 * 2 ^ p * (12 * C) ^ (2 * p) with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  -- Markov on each cylinder (G p. 19: `P[such a point occurs in C(J,R), G_K] ≤ C_q (τ/R²)^q (ξ^q R^{q/2} + B_q^q)`)
  set Z : ℕ → ℝ := fun j =>
    (12 * C) ^ (2 * p) * (B ^ (2 * p) + ξ ^ (2 * p) * shellR T j ^ p) / (shellR T j ^ p) ^ 4 with hZ
  have hPF : ∀ j, P (shellEvent U V ξ T j) ≤ ENNReal.ofReal (8 * Z j) := fun j =>
    meas_cylUnion_le hξ0 hp1 (shellR_pos hT0 j) hC hB U V (fun k bb => hUm k bb _) (fun k bb => hVm k bb _)
      (fun k bb => hUq k bb _) (fun k bb => hVq k bb _)
  have hZ0 : ∀ j, 0 ≤ Z j := fun j => by
    have := Real.rpow_pos_of_pos (shellR_pos hT0 j) p
    simp only [hZ]; positivity
  -- the dyadic shells `R_j = 2^j A S` (G p. 19: `Σ_j`)
  have hP₀0 : 0 < (T) ^ p := Real.rpow_pos_of_pos hT0 p
  have hterm : ∀ j, (2 * shellR T j) ^ p * (8 * Z j) ≤
      K₃ * (B ^ (2 * p) / (T ^ p) ^ 3 + ξ ^ (2 * p) / (T ^ p) ^ 2) * (1 / 2) ^ j := by
    intro j
    have hρ : 2 ^ j * (T) ^ p ≤ shellR T j ^ p := by
      simp only [shellR]
      rw [Real.mul_rpow (by positivity) hT0.le]
      refine mul_le_mul_of_nonneg_right ?_ hP₀0.le
      have h := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ j) hp1
      rwa [Real.rpow_one] at h
    have e : (2 * shellR T j) ^ p * (8 * Z j) =
        K₃ * (B ^ (2 * p) / (shellR T j ^ p) ^ 3 + ξ ^ (2 * p) / (shellR T j ^ p) ^ 2) := by
      have := Real.rpow_pos_of_pos (shellR_pos hT0 j) p
      rw [Real.mul_rpow (by norm_num) (shellR_pos hT0 j).le]
      simp only [hZ, hK₃]
      field_simp
    rw [e]
    exact shell_term_le j hP₀0 hρ (by positivity) (by positivity) hK₃0
  have hT2 : ∑' j, ENNReal.ofReal ((2 * shellR T j) ^ p) * P (shellEvent U V ξ T j) ≤
      ENNReal.ofReal (2 * (K₃ * (B ^ (2 * p) / (T ^ p) ^ 3 + ξ ^ (2 * p) / (T ^ p) ^ 2))) := by
    set H : ℝ := K₃ * (B ^ (2 * p) / (T ^ p) ^ 3 + ξ ^ (2 * p) / (T ^ p) ^ 2) with hH
    have hH0 : 0 ≤ H := by positivity
    calc ∑' j, ENNReal.ofReal ((2 * shellR T j) ^ p) * P (shellEvent U V ξ T j) ≤ ∑' j : ℕ, ENNReal.ofReal (H * (1 / 2) ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          have h2R : 0 ≤ (2 * shellR T j) ^ p := Real.rpow_nonneg (by linarith [shellR_pos hT0 j]) p
          calc ENNReal.ofReal ((2 * shellR T j) ^ p) * P (shellEvent U V ξ T j) ≤
              ENNReal.ofReal ((2 * shellR T j) ^ p) * ENNReal.ofReal (8 * Z j) := mul_le_mul_right (hPF j) _
            _ = ENNReal.ofReal ((2 * shellR T j) ^ p * (8 * Z j)) := (ENNReal.ofReal_mul h2R).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hterm j)
      _ = ENNReal.ofReal (∑' j : ℕ, H * (1 / 2) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_two.mul_left H)).symm
      _ = ENNReal.ofReal (2 * H) := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  exact hT2


/-- The smallness of `b = C_K ξ L` (G p. 19: "`Δ = o(S)`"): for `ξ ≤ ε₀⁶`, `b ≤ 1/100`, `9b ≤ A S` and `2√b ≤ R₀`. -/
theorem small_facts {ξ CK R₀ A S : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hCK : 0 < CK) (hR₀ : 0 < R₀)
    (hξε : ξ ≤ (min (1 / (700 * CK)) (R₀ ^ 2 / (28 * CK))) ^ 6) (hA1 : 1 ≤ A) (hδS : ξ ^ ((2 : ℝ) / 3) ≤ S) :
    0 ≤ CK * ξ * Real.log (Real.exp 1 / ξ) ∧ CK * ξ * Real.log (Real.exp 1 / ξ) ≤ 1 / 100 ∧
      9 * (CK * ξ * Real.log (Real.exp 1 / ξ)) ≤ A * S ∧ 2 * √(CK * ξ * Real.log (Real.exp 1 / ξ)) ≤ R₀ := by
  set ε₀ : ℝ := min (1 / (700 * CK)) (R₀ ^ 2 / (28 * CK)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hδ0 : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ0 _
  have hS0 : 0 < S := by linarith
  set b : ℝ := CK * ξ * Real.log (Real.exp 1 / ξ) with hb
  have hL1 : 1 ≤ Real.log (Real.exp 1 / ξ) := GoodEvent.one_le_logE hξ0 hξ1
  have hb0 : 0 ≤ b := by rw [hb]; have := hCK.le; positivity
  have hsix : ξ ^ ((1 : ℝ) / 6) ≤ ε₀ := by
    calc ξ ^ ((1 : ℝ) / 6) ≤ (ε₀ ^ 6) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow hξ0.le hξε (by norm_num)
      _ = ε₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε₀0.le]; norm_num
  have hδ1 : ξ ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by norm_num)
  have hble : b ≤ 7 * CK * ε₀ * ξ ^ ((2 : ℝ) / 3) := by
    have h := mul_logE_le_sixth hξ0 hξ1
    have h7 : 0 ≤ 7 * CK * ξ ^ ((2 : ℝ) / 3) := by positivity
    calc b = CK * (ξ * Real.log (Real.exp 1 / ξ)) := by rw [hb]; ring
      _ ≤ CK * (7 * ξ ^ ((1 : ℝ) / 6) * ξ ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left h hCK.le
      _ = 7 * CK * ξ ^ ((2 : ℝ) / 3) * ξ ^ ((1 : ℝ) / 6) := by ring
      _ ≤ 7 * CK * ξ ^ ((2 : ℝ) / 3) * ε₀ := mul_le_mul_of_nonneg_left hsix h7
      _ = 7 * CK * ε₀ * ξ ^ ((2 : ℝ) / 3) := by ring
  have hCKε1 : CK * ε₀ ≤ 1 / 700 := by
    have h : ε₀ ≤ 1 / (700 * CK) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hCKε2 : 28 * (CK * ε₀) ≤ R₀ ^ 2 := by
    have h : ε₀ ≤ R₀ ^ 2 / (28 * CK) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hCKε0 : 0 ≤ CK * ε₀ := by positivity
  have hb100 : b ≤ 1 / 100 := by
    have : 7 * CK * ε₀ * ξ ^ ((2 : ℝ) / 3) ≤ 7 * CK * ε₀ * 1 :=
      mul_le_mul_of_nonneg_left hδ1 (by positivity)
    linarith
  have h9b : 9 * b ≤ A * S := by
    have h1 : 9 * b ≤ 63 * (CK * ε₀) * ξ ^ ((2 : ℝ) / 3) := by linarith
    have h2 : 63 * (CK * ε₀) * ξ ^ ((2 : ℝ) / 3) ≤ 1 * ξ ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    have h3 : 1 * S ≤ A * S := mul_le_mul_of_nonneg_right hA1 hS0.le
    linarith
  have h2b : 2 * √b ≤ R₀ := by
    have hb4 : b ≤ (R₀ / 2) ^ 2 := by
      have : 7 * CK * ε₀ * ξ ^ ((2 : ℝ) / 3) ≤ 7 * CK * ε₀ * 1 :=
        mul_le_mul_of_nonneg_left hδ1 (by positivity)
      nlinarith
    have := Real.sqrt_le_sqrt hb4
    rw [Real.sqrt_sq (by linarith)] at this
    linarith
  exact ⟨hb0, hb100, h9b, h2b⟩

/-- The real-number end of G p. 19: (7.2) (`B_q ≤ C₁(ξ√m_p + S²)`), `ξ^{2p} = δ^{3p} ≤ S^{3p}`, the bad-event term
`O(ξ^p)`, and the absorption `X ≤ C_fin S^p` (`X = E M^p`, `m_p = X^{1/p}`). -/
theorem final_real {X ξ p S a₀ K₃ c₁ C₁ Bq Ca' CK : ℝ} (hX0 : 0 ≤ X) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hp1 : 1 ≤ p)
    (hS0 : 0 < S) (hδS : ξ ^ ((2 : ℝ) / 3) ≤ S) (ha₀1 : 1 ≤ a₀) (ha₀K : 4 * K₃ * c₁ ≤ a₀) (hK₃0 : 0 ≤ K₃)
    (hc₁ : c₁ = (2 * C₁) ^ (2 * p)) (hC₁ : 0 < C₁) (hBq0 : 0 ≤ Bq) (hCa0 : 0 ≤ Ca') (hCK : 0 < CK)
    (hBqle : Bq ≤ C₁ * (ξ * √(X ^ (1 / p)) + S ^ 2))
    (hXle : X ≤ a₀ * S ^ p + 2 * (K₃ * (Bq ^ (2 * p) / (a₀ * S ^ p) ^ 3 + ξ ^ (2 * p) / (a₀ * S ^ p) ^ 2)) +
      (ξ ^ p * Ca' + (ξ ^ p)⁻¹ * (CK * ξ ^ (4 * p)))) :
    X ≤ 2 * (a₀ + 1 / 2 + 2 * K₃ + (Ca' + CK)) * S ^ p := by
  have hp0 : 0 < p := by linarith
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hδ0 : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ0 _
  have hξp0 : 0 < ξ ^ p := Real.rpow_pos_of_pos hξ0 p
  set s : ℝ := S ^ p with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hS0 p
  have hB2 : Bq ^ (2 * p) ≤ c₁ * (ξ ^ (2 * p) * X + s ^ 4) := by
    have h1 : Bq ^ (2 * p) ≤ (C₁ * (ξ * √(X ^ (1 / p)) + S ^ 2)) ^ (2 * p) :=
      Real.rpow_le_rpow hBq0 hBqle (by positivity)
    rw [Real.mul_rpow hC₁.le (by positivity)] at h1
    have h2 := add_rpow_le_two_mul (x := ξ * √(X ^ (1 / p))) (y := S ^ 2) (r := 2 * p)
      (by positivity) (by positivity) (by positivity)
    have e1 : (ξ * √(X ^ (1 / p))) ^ (2 * p) = ξ ^ (2 * p) * X := by
      rw [Real.mul_rpow hξ0.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul hX0]
      congr 1
      rw [show 1 / p * (1 / 2 * (2 * p)) = 1 by field_simp]
      exact Real.rpow_one X
    have e2 : (S ^ 2) ^ (2 * p) = s ^ 4 := by
      rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS0.le, hs, ← Real.rpow_natCast (S ^ p) 4,
        ← Real.rpow_mul hS0.le]
      congr 1; push_cast; ring
    rw [e1, e2] at h2
    have e3 : c₁ = C₁ ^ (2 * p) * 2 ^ (2 * p) := by
      rw [hc₁, mul_comm 2 C₁, Real.mul_rpow hC₁.le (by norm_num)]
    calc Bq ^ (2 * p) ≤ C₁ ^ (2 * p) * (ξ * √(X ^ (1 / p)) + S ^ 2) ^ (2 * p) := h1
      _ ≤ C₁ ^ (2 * p) * (2 ^ (2 * p) * (ξ ^ (2 * p) * X + s ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = c₁ * (ξ ^ (2 * p) * X + s ^ 4) := by rw [e3]; ring
  -- `ξ^{2p} = δ^{3p} ≤ S^{3p}`
  have hx2 : ξ ^ (2 * p) ≤ s ^ 3 := by
    have e : ξ ^ (2 * p) = (ξ ^ ((2 : ℝ) / 3)) ^ (3 * p) := by
      rw [← Real.rpow_mul hξ0.le]; congr 1; ring
    rw [e, hs, ← Real.rpow_natCast (S ^ p) 3, ← Real.rpow_mul hS0.le]
    calc (ξ ^ ((2 : ℝ) / 3)) ^ (3 * p) ≤ S ^ (3 * p) := Real.rpow_le_rpow hδ0.le hδS (by positivity)
      _ = S ^ (p * ((3 : ℕ) : ℝ)) := by congr 1; push_cast; ring
  have hξs : ξ ^ p ≤ s := by
    have h1 : ξ ≤ ξ ^ ((2 : ℝ) / 3) := by
      have := Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (show (2 : ℝ) / 3 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    exact Real.rpow_le_rpow hξ0.le (h1.trans hδS) hp0.le
  have hξp1 : ξ ^ p ≤ 1 := Real.rpow_le_one hξ0.le hξ1 hp0.le
  -- the complement of `G_K` costs `O(ξ^p) = O(S^p)`
  have hr : ξ ^ p * Ca' + (ξ ^ p)⁻¹ * (CK * ξ ^ (4 * p)) ≤ (Ca' + CK) * s := by
    have e : ξ ^ (4 * p) = (ξ ^ p) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; congr 1; push_cast; ring
    rw [e]
    have e2 : (ξ ^ p)⁻¹ * (CK * (ξ ^ p) ^ 4) = CK * (ξ ^ p) ^ 3 := by field_simp
    rw [e2]
    have h3 : (ξ ^ p) ^ 3 ≤ ξ ^ p := by
      calc (ξ ^ p) ^ 3 ≤ (ξ ^ p) ^ 1 := pow_le_pow_of_le_one hξp0.le hξp1 (by norm_num)
        _ = ξ ^ p := pow_one _
    have h5 : ξ ^ p * Ca' ≤ s * Ca' := mul_le_mul_of_nonneg_right hξs hCa0
    have h6 : CK * (ξ ^ p) ^ 3 ≤ CK * s := mul_le_mul_of_nonneg_left (h3.trans hξs) hCK.le
    linarith
  -- absorption (G p. 19: choose `A` with `C_p A^{-3p} ≤ 1/2`)
  have hfinal := absorb_real hX0 hs0 ha₀1 ha₀K hK₃0 hc₁0 hB2 hx2 hr hXle
  exact hfinal

end Prop72


open Prop72

/-- **G2-P7c. Proposition 7.2 of G (a first height bound), (7.3)**: for every fixed `p ≥ 4(d+1)` there is `C_p` with
`m_p ≤ C_p (δ + √ℓ)` for small `ξ`, i.e. `E M^p ≤ (C_p (ξ^{2/3} + √|1 − ξQ_ξ|))^p`, for every strong `D` and every a.s.
constant-speed geodesic `η` from `0` to `e₁` (no measurability of `η` assumed). Lemma 6.1 (G2-P6c, running) enters as
the named hypothesis `Lemma61Input d`. -/
theorem prop72_firstHeightBound (hd : 2 ≤ d) (h61 : Lemma61Input d) :
    ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 < C ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
        ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal ((C * (ξ ^ ((2 : ℝ) / 3) + √|1 - ξ * distExp d ξ|)) ^ p) := by
  intro p hp
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  -- the order of the choices of G p. 19: `q = 2p`, `K = 4p`, accuracy `1/6`, then `A`, then `ξ`
  obtain ⟨ξ₆, C₆, R₀, hξ₆, hR₀, h6⟩ := h61 (1 / 6) (by norm_num) (2 * p) (by linarith) (by linarith)
  obtain ⟨ξg, CK, hξg, hCK, hgood⟩ := euclid_good_event hd (4 * p) (by linarith)
  obtain ⟨ξa, Ca, hξa, hMa⟩ := maxDev_moment_uniform hd (2 * p) (by linarith)
  obtain ⟨ξb, Cb, hξb, hMb⟩ := maxDev_moment_uniform hd p hp1
  obtain ⟨C₁, hC₁, hY⟩ := young72
  set C₆' : ℝ := max C₆ 1 with hC₆'
  have hC₆'0 : 0 ≤ C₆' := zero_le_one.trans (le_max_right _ _)
  set K₃ : ℝ := 8 * 2 ^ p * (12 * C₆') ^ (2 * p) with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  set c₁ : ℝ := (2 * C₁) ^ (2 * p) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set a₀ : ℝ := max 1 (4 * K₃ * c₁) with ha₀
  have ha₀1 : 1 ≤ a₀ := le_max_left _ _
  set A : ℝ := a₀ ^ (1 / p) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow ha₀1 (by positivity)
  have hAp : A ^ p = a₀ := by
    rw [hA, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  set Ca' : ℝ := max Ca 0 with hCa'
  set Cfin : ℝ := 2 * (a₀ + 1 / 2 + 2 * K₃ + (Ca' + CK)) with hCfin
  have hCfin0 : 0 < Cfin := by positivity
  set ε₀ : ℝ := min (1 / (700 * CK)) (R₀ ^ 2 / (28 * CK)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hX0 := unifXi_pos (d := d) hd
  refine ⟨min (min (min ξ₆ ξg) (min ξa ξb)) (min (min 1 (unifXi d)) (ε₀ ^ 6)), Cfin ^ (1 / p),
    by positivity, by positivity, ?_⟩
  intro ξ hξ D hD η hη
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξ6' : ξ ≤ ξ₆ := hξ3.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξg' : ξ ≤ ξg := hξ3.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξa' : ξ ≤ ξa := hξ3.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξb' : ξ ≤ ξb := hξ3.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξX : ξ ≤ unifXi d := hξ3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξε : ξ ≤ ε₀ ^ 6 := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hid : IsNormalizedLGF id (normLGFLaw d) := hspec.2.1
  have hsub : ξ ∈ subcritSet d := (unitScaleInput_unif hd).sub ξ ⟨hξ0, hξX⟩
  obtain ⟨η', hη'm, hηη', hη'geo⟩ := exists_measurable_ae_eq_geod hd hsub hD hη
  have hcongr : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) =
      ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) :=
    lintegral_congr_ae (by filter_upwards [hηη'] with g hg; rw [hg])
  rw [hcongr]
  set P := normLGFLaw d with hP
  have hMm : Measurable fun g => STG.maxDev d (η' g) := continuous_maxDev.measurable.comp hη'm
  have hEa := hMa ξ ⟨hξ0, hξa'⟩ D hD P id hid η' hη'geo
  have hEb := hMb ξ ⟨hξ0, hξb'⟩ D hD P id hid η' hη'geo
  have hEfin : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEb
  set X : ℝ := (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂P).toReal with hXdef
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hEX : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂P = ENNReal.ofReal X :=
    (ENNReal.ofReal_toReal hEfin).symm
  have hm : mpNorm p η' = X ^ (1 / p) := rfl
  -- Lemma 6.1 at accuracy `1/6`, order `q = 2p`, for the measurable geodesic `η'`
  set ℓ : ℝ := |1 - ξ * distExp d ξ| with hℓ
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  set Bq : ℝ := ξ * √(mpNorm p η' + omegaG d ξ) + ℓ + ξ ^ 2 with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  have h6' := h6 ξ ⟨hξ0, hξ6'⟩ D hD η' hη'geo
  have hp2 : 2 * p / 2 = p := by ring
  have hsel : ∀ (k : ℕ) (bb : Bool) (R : ℝ), ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
      eLpNorm U (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C₆' * Bq) ∧
      eLpNorm V (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C₆' * √R) ∧
      ((k ≠ 1 ∧ 0 < R ∧ R ≤ Chain.tauK k ∧ R ≤ R₀) → ∀ᵐ g ∂P, ∀ z ∈ Chain.cyl (Jb k bb) R,
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 6 * R ^ 2 / Chain.tauK k -
          ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) := by
    intro k bb R
    by_cases hc : k ≠ 1 ∧ 0 < R ∧ R ≤ Chain.tauK k ∧ R ≤ R₀
    · obtain ⟨hk, hR, hRτ, hR0⟩ := hc
      obtain ⟨U, V, hU, hV, h62, hUq, hVq⟩ :=
        h6' k hk (Jb k bb) (by cases bb <;> simp [Jb]) R hR hRτ hR0
      rw [hp2] at hUq
      refine ⟨U, V, hU, hV, hUq.trans (ENNReal.ofReal_le_ofReal ?_),
        hVq.trans (ENNReal.ofReal_le_ofReal ?_), fun _ => h62⟩
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBq0
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    · exact ⟨0, 0, measurable_const, measurable_const, by simp, by simp, fun h => absurd h hc⟩
  choose U V hUm hVm hUq hVq h62 using hsel
  -- shells, events, the good event
  set S : ℝ := ξ ^ ((2 : ℝ) / 3) + √ℓ with hS
  have hδ0 : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ0 _
  have hδS : ξ ^ ((2 : ℝ) / 3) ≤ S := by linarith [Real.sqrt_nonneg ℓ]
  have hS0 : 0 < S := by linarith
  have hAS0 : 0 < A * S := by positivity
  set b : ℝ := CK * ξ * Real.log (Real.exp 1 / ξ) with hb
  set Bad0 : Set (DistRd d) := {g | ENNReal.ofReal b < supDistLU d 3 (rho D g).1 (euclidDistC d)} with hBad0
  set Bad : Set (DistRd d) := toMeasurable P Bad0 with hBad
  have hPBad : P Bad ≤ ENNReal.ofReal (CK * ξ ^ (4 * p)) := by
    rw [hBad, measure_toMeasurable]; exact hgood ξ ⟨hξ0, hξg'⟩ D hD
  obtain ⟨hb0, hb100, h9b, h2b⟩ := small_facts hξ0 hξ1 hCK hR₀ hξε hA1 hδS
  have hint : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂P ≤
      ENNReal.ofReal ((A * S) ^ p) +
        (∑' j, ENNReal.ofReal ((2 * shellR (A * S) j) ^ p) * P (shellEvent U V ξ (A * S) j)) +
        ENNReal.ofReal (ξ ^ p) * ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) ∂P +
        ENNReal.ofReal ((ξ ^ p)⁻¹) * P Bad :=
    lintegral_shell_le hd hη'm hη'geo hξ0 hp0 hb0 hb100 hAS0 h9b h2b U V hUm hVm h62
  have hT2 : ∑' j, ENNReal.ofReal ((2 * shellR (A * S) j) ^ p) * P (shellEvent U V ξ (A * S) j) ≤
      ENNReal.ofReal (2 * (K₃ * (Bq ^ (2 * p) / ((A * S) ^ p) ^ 3 + ξ ^ (2 * p) / ((A * S) ^ p) ^ 2))) :=
    tsum_shell_le hξ0.le hp1 hAS0 hC₆'0 hBq0 U V hUm hVm hUq hVq
  -- collect (all numbers are finite)
  set s : ℝ := S ^ p with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hS0 p
  have hAS : (A * S) ^ p = a₀ * s := by rw [Real.mul_rpow (by linarith) hS0.le, hAp]
  have hξp0 : 0 < ξ ^ p := Real.rpow_pos_of_pos hξ0 p
  have hCa0 : 0 ≤ Ca' := le_max_right _ _
  have hall : ENNReal.ofReal X ≤ ENNReal.ofReal (a₀ * s +
      2 * (K₃ * (Bq ^ (2 * p) / (a₀ * s) ^ 3 + ξ ^ (2 * p) / (a₀ * s) ^ 2)) +
      (ξ ^ p * Ca' + (ξ ^ p)⁻¹ * (CK * ξ ^ (4 * p)))) := by
    rw [← hEX]
    refine hint.trans ?_
    rw [hAS] at hT2 ⊢
    have hEa' : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ (2 * p) ∂P ≤ ENNReal.ofReal Ca' :=
      hEa.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h1 : 0 ≤ 2 * (K₃ * (Bq ^ (2 * p) / (a₀ * s) ^ 3 + ξ ^ (2 * p) / (a₀ * s) ^ 2)) := by positivity
    have h4 : 0 ≤ CK * ξ ^ (4 * p) := by positivity
    calc _ ≤ ENNReal.ofReal (a₀ * s) +
          ENNReal.ofReal (2 * (K₃ * (Bq ^ (2 * p) / (a₀ * s) ^ 3 + ξ ^ (2 * p) / (a₀ * s) ^ 2))) +
          ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal Ca' +
          ENNReal.ofReal ((ξ ^ p)⁻¹) * ENNReal.ofReal (CK * ξ ^ (4 * p)) :=
        add_le_add (add_le_add (add_le_add le_rfl hT2) (mul_le_mul_right hEa' _)) (mul_le_mul_right hPBad _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hξp0.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hξp0.le),
            ← ENNReal.ofReal_add (by positivity) h1, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hXle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hall
  -- (7.2): `B_q ≤ C₁ (ξ √m_p + S²)`
  have hY' := hY ξ hξ0 hξ1 ℓ (mpNorm p η') hℓ0 (by rw [hm]; positivity)
  have hBqle : Bq ≤ C₁ * (ξ * √(X ^ (1 / p)) + S ^ 2) := hY'
  have hfinal := final_real hX0 hξ0 hξ1 hp1 hS0 hδS ha₀1 (le_max_right _ _) hK₃0 hc₁ hC₁ hBq0 hCa0 hCK
    hBqle hXle
  rw [hEX]
  have e : (Cfin ^ (1 / p) * S) ^ p = Cfin * s := by
    rw [Real.mul_rpow (by positivity) hS0.le, ← Real.rpow_mul hCfin0.le, one_div, inv_mul_cancel₀ hp0.ne',
      Real.rpow_one]
  rw [e]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- **G (7.5)**, the shell bound in the proof of Proposition 7.2: for `p ≥ 4(d+1)` there are `C_p` and a radius cap
`R₁ > 0` such that, for every constant `C_K > 0` of the good event `G_K = {Δ ≤ C_K ξ L}` (Lemma 4.2), small `ξ`, every
strong `D`, every a.s. constant-speed geodesic `η` and every `R` with `9 C_K ξ L ≤ R ≤ R₁`,
`P[R ≤ M ≤ 2R, G_K] ≤ C_p (ξ^{2p} R^{-3p} + B_{2p}^{2p} R^{-4p})`, `B_{2p} = ξ √(m_p + ω) + ℓ + ξ²` (outer measure;
`η` need not be measurable). G states the shell as `R < M ≤ 2R`; the closed shell is stronger. -/
theorem prop72_shellBound (hd : 2 ≤ d) (h61 : Lemma61Input d) :
    ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ C R₁ : ℝ, 0 < R₁ ∧ ∀ CK : ℝ, 0 < CK → ∃ ξ₃ : ℝ, 0 < ξ₃ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ R : ℝ, 0 < R → 9 * (CK * ξ * Real.log (Real.exp 1 / ξ)) ≤ R → R ≤ R₁ →
        normLGFLaw d {g | supDistLU d 3 (rho D g).1 (euclidDistC d) ≤
            ENNReal.ofReal (CK * ξ * Real.log (Real.exp 1 / ξ)) ∧
            R ≤ STG.maxDev d (η g) ∧ STG.maxDev d (η g) ≤ 2 * R} ≤
          ENNReal.ofReal (C * (ξ ^ (2 * p) / (R ^ p) ^ 3 +
            (ξ * √(mpNorm p η + omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2) ^ (2 * p) / (R ^ p) ^ 4)) := by
  intro p hp
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨ξ₆, C₆, R₀, hξ₆, hR₀, h6⟩ := h61 (1 / 6) (by norm_num) (2 * p) (by linarith) (by linarith)
  set C₆' : ℝ := max C₆ 1 with hC₆'
  have hC₆'0 : 0 ≤ C₆' := zero_le_one.trans (le_max_right _ _)
  refine ⟨8 * (12 * C₆') ^ (2 * p), R₀, hR₀, fun CK hCK => ?_⟩
  refine ⟨min ξ₆ (min 1 ((1 / (700 * CK)) ^ 6)), by positivity, ?_⟩
  intro ξ hξ D hD η hη R hR h9 hRR
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξ6' : ξ ≤ ξ₆ := hξ3.trans (min_le_left _ _)
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξε : ξ ≤ (1 / (700 * CK)) ^ 6 := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  set P := normLGFLaw d with hP
  set b : ℝ := CK * ξ * Real.log (Real.exp 1 / ξ) with hb
  have hL1 : 1 ≤ Real.log (Real.exp 1 / ξ) := GoodEvent.one_le_logE hξ0 hξ1
  have hb0 : 0 ≤ b := by rw [hb]; have := hCK.le; positivity
  have hb100 : b ≤ 1 / 100 := by
    have hsix : ξ ^ ((1 : ℝ) / 6) ≤ 1 / (700 * CK) := by
      calc ξ ^ ((1 : ℝ) / 6) ≤ ((1 / (700 * CK)) ^ 6) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow hξ0.le hξε (by norm_num)
        _ = 1 / (700 * CK) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h := mul_logE_le_sixth hξ0 hξ1
    have hδ1 : ξ ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by norm_num)
    have hs0 : 0 ≤ ξ ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hξ0.le _
    have h1 : ξ * Real.log (Real.exp 1 / ξ) ≤ 7 * ξ ^ ((1 : ℝ) / 6) :=
      h.trans (by nlinarith [Real.rpow_nonneg hξ0.le ((2 : ℝ) / 3)])
    have h2 : CK * (7 * ξ ^ ((1 : ℝ) / 6)) ≤ CK * (7 * (1 / (700 * CK))) :=
      mul_le_mul_of_nonneg_left (by linarith) hCK.le
    have h3 : CK * (7 * (1 / (700 * CK))) = 1 / 100 := by field_simp; norm_num
    calc b = CK * (ξ * Real.log (Real.exp 1 / ξ)) := by rw [hb]; ring
      _ ≤ CK * (7 * ξ ^ ((1 : ℝ) / 6)) := mul_le_mul_of_nonneg_left h1 hCK.le
      _ ≤ 1 / 100 := h2.trans h3.le
  set ℓ : ℝ := |1 - ξ * distExp d ξ| with hℓ
  set Bq : ℝ := ξ * √(mpNorm p η + omegaG d ξ) + ℓ + ξ ^ 2 with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  have h6' := h6 ξ ⟨hξ0, hξ6'⟩ D hD η hη
  have hp2 : 2 * p / 2 = p := by ring
  have hsel : ∀ (k : ℕ) (bb : Bool), ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
      eLpNorm U (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C₆' * Bq) ∧
      eLpNorm V (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal (C₆' * √R) ∧
      ((k ≠ 1 ∧ R ≤ Chain.tauK k) → ∀ᵐ g ∂P, ∀ z ∈ Chain.cyl (Jb k bb) R,
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 6 * R ^ 2 / Chain.tauK k -
          ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) := by
    intro k bb
    by_cases hc : k ≠ 1 ∧ R ≤ Chain.tauK k
    · obtain ⟨hk, hRτ⟩ := hc
      obtain ⟨U, V, hU, hV, h62, hUq, hVq⟩ :=
        h6' k hk (Jb k bb) (by cases bb <;> simp [Jb]) R hR hRτ hRR
      rw [hp2] at hUq
      refine ⟨U, V, hU, hV, hUq.trans (ENNReal.ofReal_le_ofReal ?_),
        hVq.trans (ENNReal.ofReal_le_ofReal ?_), fun _ => h62⟩
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBq0
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    · exact ⟨0, 0, measurable_const, measurable_const, by simp, by simp, fun h => absurd h hc⟩
  choose U₀ V₀ hUm hVm hUq hVq h62 using hsel
  set U : ℕ → Bool → ℝ → DistRd d → ℝ≥0∞ := fun k bb _ => U₀ k bb with hU
  set V : ℕ → Bool → ℝ → DistRd d → ℝ≥0∞ := fun k bb _ => V₀ k bb with hV
  have h62' : ∀ᵐ g ∂P, ∀ k bb, (k ≠ 1 ∧ R ≤ Chain.tauK k) → ∀ z ∈ Chain.cyl (Jb k bb) R,
      ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 6 * R ^ 2 / Chain.tauK k -
        ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
          U₀ k bb g + ENNReal.ofReal ξ * V₀ k bb g := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro bb
    by_cases hc : k ≠ 1 ∧ R ≤ Chain.tauK k
    · filter_upwards [h62 k bb hc] with g hg _ using hg
    · exact Eventually.of_forall fun g h => absurd h hc
  have hsub : {g | supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal b ∧
      R ≤ STG.maxDev d (η g) ∧ STG.maxDev d (η g) ≤ 2 * R} ≤ᵐ[P] cylUnion U V ξ R := by
    filter_upwards [h62', hη] with g hg62 hgeo hmem
    obtain ⟨hgood', hRM, hM2⟩ := hmem
    have hρgeo : IsConstSpeedGeod (rho D g) 0 (e₁ d) (η g) :=
      (isConstSpeedGeod_rho_iff D g 0 (e₁ d) _).2 hgeo
    have hAG := GoodEvent.approxGeodRd_of_supDistLU hρgeo hb0 hb100 hgood'
    obtain ⟨z, k, bb, hk1, hRτ, hz, hdet, hT⟩ := shell_point hd1 hAG hR h9 hRM hM2
    have h := hg62 k bb ⟨hk1, hRτ⟩ z hz
    rw [hT, sub_zero] at h
    have hτ0 := Chain.tauK_pos k
    have hev : g ∈ cylEventR U V ξ R k bb := by
      show ENNReal.ofReal (R ^ 2 / (6 * Chain.tauK k)) ≤ U₀ k bb g + ENNReal.ofReal ξ * V₀ k bb g
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
      have e : R ^ 2 / (6 * Chain.tauK k) = R ^ 2 / (3 * Chain.tauK k) - 1 / 6 * R ^ 2 / Chain.tauK k := by
        field_simp; ring
      linarith
    show g ∈ cylUnion U V ξ R
    unfold cylUnion
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨bb, hev⟩⟩
  refine (measure_mono_ae hsub).trans ((meas_cylUnion_le hξ0.le hp1 hR hC₆'0 hBq0 U V (fun k bb => hUm k bb)
    (fun k bb => hVm k bb) (fun k bb => hUq k bb) (fun k bb => hVq k bb)).trans (le_of_eq ?_))
  congr 1
  have hρ : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  field_simp
  ring

/-- **G (7.3) in G's notation**: `m_p ≤ C_p (δ + √ℓ)` for small `ξ` (`m_p = ‖M‖_{L^p}`, `Prop72.mpNorm` = PG-L43's
`mpNorm`, `δ = ξ^{2/3}`, `ℓ = |1 − ξ Q_ξ|`). -/
theorem prop72_firstHeightBound_mpNorm (hd : 2 ≤ d) (h61 : Lemma61Input d) :
    ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 < C ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
        mpNorm p η ≤ C * (ξ ^ ((2 : ℝ) / 3) + √|1 - ξ * distExp d ξ|) := by
  intro p hp
  obtain ⟨ξ₃, C, hξ₃, hC, h⟩ := prop72_firstHeightBound hd h61 p hp
  refine ⟨ξ₃, C, hξ₃, hC, fun ξ hξ D hD η hη => ?_⟩
  have hp0 : 0 < p := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have h1 := h ξ hξ D hD η hη
  have hξ0 := hξ.1
  have hS : 0 ≤ C * (ξ ^ ((2 : ℝ) / 3) + √|1 - ξ * distExp d ξ|) := by positivity
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hS p)] at h2
  unfold mpNorm
  calc (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)
      ≤ ((C * (ξ ^ ((2 : ℝ) / 3) + √|1 - ξ * distExp d ξ|)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg h2 (by positivity)
    _ = C * (ξ ^ ((2 : ℝ) / 3) + √|1 - ξ * distExp d ξ|) := by
        rw [← Real.rpow_mul hS, mul_one_div_cancel hp0.ne', Real.rpow_one]

end SmallParameterAllDim.G
