import MinkowskiContent.Coarse.Lemma31
import MinkowskiContent.Filtration.Brownian
import MinkowskiContent.Killed.Reflection
import ConformalDimension.Rooting.Instance

/-!
# Packet TILT: tilt tools for Lemma 6.1 at `Q = γ_c = √(2d)` (CD l. 880–950; blueprint `CD-C.md` §3.1)

Notation: `H_t(x) = bandField P W t x` (the coarse band field of the white noise, CD (6.1)), `γ = √(2d)`, so `γ²/2 = d`.

* `Deficit.defV`: the deficit `V_t(x) = γ t − H_t(x)`.
* **T1** `Deficit.lintegral_tilt_band_point` (headline): the one-point band tilt at `(n, z)` with `b = γ`:
  `E[F(H)] = e^{−dn} E[F(H + γ G_{min(·,n)}(· − z)) e^{−γ H_n(z)}]` for every measurable `F ≥ 0`.
* **(6.6)** `Deficit.map_bandField_eq_withDensity` (node `cd.lem.6.1#eq6.6`): `H_n(z)` has the density
  `u ↦ (2πn)^{-1/2} e^{−dn + γ v − v²/(2n)}` at `u = γ n − v` (`n > 0`); `Deficit.gaussianPDFReal_eq66` is the
  pointwise identity.
* **T2** `Deficit.lintegral_tilt_hbar_band`: the joint tilt of `(h̄, H)` at `(n, z)`: the shift of `h̄` is
  `γ · c_{n,z}` (`cTYC n z`), that of `H` is `γ G_{min(·,n)}(· − z)`.
* `Deficit.self_sub_bandG_le`: `0 ≤ t − G_t(w) ≤ (L/2) (e^t ‖w‖)²` (`L = bandL d`); `Deficit.abs_min_sub_bandG_le`:
  on the buffered column `‖y − z‖ ≤ C₀ e^{−n}` the tilt shift differs from `min(t, n)` by at most `L C₀²/2`.
* `Deficit.abs_cTY_sub_le`: `|c_{n,z}(y) − n| ≤ L C₀²/2 + log 2 + 2^d + 4` for `‖y − z‖ ≤ C₀ e^{−n}`.
* **B1** `Deficit.measure_ballot_le`: `P(H_t(z) < A ∀ t ∈ [0, n], H_n(z) ≥ −b) ≤ A (A + b)² / n^{3/2}`.
* **O1** `Deficit.cellC_tail`: the cell tail of `ConformalDimension.Chaos.cell_tail` on the buffered cell
  `[n, n+1] × B̄(z, C₀ e^{−n})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

open ConformalDimension HigherDimLQGMetric
open ConformalDimension.Chaos (bandField bandG bandT bandL bandL_nonneg isBandField_bandField IsBandField)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The deficit `V_t(x) = γ t − H_t(x)` at `γ = √(2d)` (CD l. 884; owner: TILT). -/
def Deficit.defV (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  Real.sqrt (2 * d) * t - bandField P W t x ω

theorem Deficit.sqrt_two_mul_sq (d : ℕ) : Real.sqrt (2 * d) ^ 2 = 2 * d :=
  Real.sq_sqrt (by positivity)

/-! ### T1: the one-point band tilt -/

/-- **T1 (TILT headline): the one-point band tilt at `(n, z)` with `b = γ = √(2d)`** (blueprint `CD-C.md` §3.1, T1;
CD l. 912–916). For every measurable `F ≥ 0` of the space–time band field,
`E[F(H)] = e^{−dn} E[F(H + γ G_{min(·,n)}(· − z)) e^{−γ H_n(z)}]`. -/
theorem Deficit.lintegral_tilt_band_point [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {n : ℝ} (hn : 0 ≤ n) (z : Rd d) {F : (ℝ × Rd d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (fun p => bandField P W p.1 p.2 ω) ∂P =
      ENNReal.ofReal (Real.exp (-(d * n))) *
        ∫⁻ ω, F (fun p => bandField P W p.1 p.2 ω + Real.sqrt (2 * d) * bandG (min p.1 n) (p.2 - z)) *
          ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * d) * bandField P W n z ω))) ∂P := by
  have _hd := hd
  set γ := Real.sqrt (2 * d) with hγ
  have hγ2 : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  -- the tilt lemma with `Φ(f) = F(f) e^{−γ f(n, z)}`
  set Φ : (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun f => F f * ENNReal.ofReal (Real.exp (-(γ * f (n, z)))) with hΦ
  have hΦm : Measurable Φ :=
    hF.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_neg.comp
        (Measurable.const_mul (measurable_pi_apply (X := fun _ : ℝ × Rd d => ℝ) ((n, z) : ℝ × Rd d)) γ))))
  have key := MinkowskiContent.Coarse.lintegral_mul_tilt_bandField hW hn z γ hΦm
  have hG0 : bandG (min n n) ((n, z).2 - z) = n := by
    simp only [min_self, sub_self]; exact ConformalDimension.Chaos.bandG_self hn
  -- left side: `e^{−γH} e^{γH − dn} = e^{−dn}`
  have hL : ∀ ω, Φ (fun p => bandField P W p.1 p.2 ω) *
      ENNReal.ofReal (Real.exp (γ * bandField P W n z ω - γ ^ 2 * n / 2)) =
      ENNReal.ofReal (Real.exp (-(d * n))) * F (fun p => bandField P W p.1 p.2 ω) := fun ω => by
    simp only [hΦ]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm]
    congr 3
    rw [hγ2]; ring
  -- right side: `e^{−γ(H + γn)} = e^{−2dn} e^{−γH}`
  have hR : ∀ ω, Φ (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) =
      ENNReal.ofReal (Real.exp (-(2 * d * n))) *
        (F (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) *
          ENNReal.ofReal (Real.exp (-(γ * bandField P W n z ω)))) := fun ω => by
    simp only [hΦ]
    rw [hG0, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    rw [mul_add, ← mul_assoc, ← sq, hγ2]; ring
  simp_rw [hL, hR] at key
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key
  -- cancel `e^{−dn}`: `e^{−dn} I = e^{−2dn} J` gives `I = e^{−dn} J`
  have hpos : ENNReal.ofReal (Real.exp (-(d * n))) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.exp_pos _
  have hsplit : ENNReal.ofReal (Real.exp (-(2 * d * n))) =
      ENNReal.ofReal (Real.exp (-(d * n))) * ENNReal.ofReal (Real.exp (-(d * n))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [hsplit, mul_assoc] at key
  exact (ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).1 key

/-! ### (6.6): the Gaussian density of `H_n(z)` -/

/-- The pointwise identity behind (6.6): the `N(0, n)` density at `γ n − v` is
`(2πn)^{-1/2} e^{−dn + γ v − v²/(2n)}` (`γ²/2 = d`, `n > 0`). -/
theorem Deficit.gaussianPDFReal_eq66 {n : ℝ} (hn : 0 < n) (v : ℝ) :
    gaussianPDFReal 0 n.toNNReal (Real.sqrt (2 * d) * n - v) =
      (Real.sqrt (2 * Real.pi * n))⁻¹ *
        Real.exp (-(d * n) + Real.sqrt (2 * d) * v - v ^ 2 / (2 * n)) := by
  have hγ2 := Deficit.sqrt_two_mul_sq d
  rw [gaussianPDFReal, Real.coe_toNNReal _ hn.le, sub_zero]
  congr 2
  field_simp
  linear_combination (-n ^ 2) * hγ2

/-- **(6.6) (node `cd.lem.6.1#eq6.6`, contract `cd.lem.6.1#eq6.6@crit-1`; CD l. 913–916)**: for `n > 0` and every
`z`, `H_n(z)` is `N(0, n)` with density at `γ_c n − v` equal to `(2πn)^{-1/2} e^{−dn + γ_c v − v²/(2n)}`: the law of
`H_n(z)` is `volume.withDensity` of `u ↦ (2πn)^{-1/2} e^{−dn + γ_c v − v²/(2n)}` with `v = γ_c n − u`. -/
theorem Deficit.map_bandField_eq_withDensity (hW : IsWhiteNoise P W) {n : ℝ} (hn : 0 < n) (z : Rd d) :
    P.map (bandField P W n z) =
      volume.withDensity fun u => ENNReal.ofReal ((Real.sqrt (2 * Real.pi * n))⁻¹ *
        Real.exp (-(d * n) + Real.sqrt (2 * d) * (Real.sqrt (2 * d) * n - u) -
          (Real.sqrt (2 * d) * n - u) ^ 2 / (2 * n))) := by
  rw [((isBandField_bandField hW).hasLaw hW hn.le z).map_eq,
    gaussianReal_of_var_ne_zero _ (by simpa using hn)]
  congr 1
  funext u
  rw [gaussianPDF, ← Deficit.gaussianPDFReal_eq66 hn, sub_sub_cancel]

/-! ### The tilt shift near the diagonal -/

/-- `t − G_t(w) = ½ ‖bandT t w − bandT t 0‖²` for `t ≥ 0`. -/
theorem Deficit.self_sub_bandG_eq {t : ℝ} (ht : 0 ≤ t) (w : Rd d) :
    t - bandG t w = ‖bandT t w - bandT t 0‖ ^ 2 / 2 := by
  rw [@norm_sub_sq_real, ConformalDimension.Chaos.norm_bandT_sq ht, ConformalDimension.Chaos.norm_bandT_sq ht,
    ConformalDimension.Chaos.inner_bandT, min_self, sub_zero]
  ring

/-- **`self_sub_bandG_le`** (blueprint `CD-C.md` §3.1, T1): `0 ≤ t − G_t(w) ≤ (L/2)(e^t ‖w‖)²` for `t ≥ 0`
(`L = bandL d`, the spatial increment constant of the band vectors). -/
theorem Deficit.self_sub_bandG_le {t : ℝ} (ht : 0 ≤ t) (w : Rd d) :
    0 ≤ t - bandG t w ∧ t - bandG t w ≤ bandL d / 2 * (Real.exp t * ‖w‖) ^ 2 := by
  rw [Deficit.self_sub_bandG_eq ht]
  refine ⟨by positivity, ?_⟩
  have h := ConformalDimension.Chaos.norm_bandT_sub_bandT_le_space (d := d) t w 0
  rw [sub_zero] at h
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  nlinarith

/-- **The tilt shift on the buffered column**: for `n ≥ 0`, `0 ≤ t ≤ n + 1` and `‖y − z‖ ≤ C₀ e^{−n}`,
`0 ≤ min(t, n) − G_{min(t,n)}(y − z) ≤ L C₀²/2`. -/
theorem Deficit.abs_min_sub_bandG_le {n t C₀ : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) {y z : Rd d}
    (hy : ‖y - z‖ ≤ C₀ * Real.exp (-n)) :
    |min t n - bandG (min t n) (y - z)| ≤ bandL d / 2 * C₀ ^ 2 := by
  have hm : 0 ≤ min t n := le_min ht hn
  obtain ⟨h0, h1⟩ := Deficit.self_sub_bandG_le hm (y - z)
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  have hL := bandL_nonneg (d := d)
  have hC : 0 ≤ C₀ * Real.exp (-n) := (norm_nonneg _).trans hy
  have h2 : Real.exp (min t n) * ‖y - z‖ ≤ C₀ := by
    have h3 : Real.exp (min t n) ≤ Real.exp n := Real.exp_le_exp.2 (min_le_right _ _)
    calc Real.exp (min t n) * ‖y - z‖ ≤ Real.exp n * (C₀ * Real.exp (-n)) := by gcongr
      _ = C₀ := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h4 : 0 ≤ Real.exp (min t n) * ‖y - z‖ := by positivity
  have h5 : (Real.exp (min t n) * ‖y - z‖) ^ 2 ≤ C₀ ^ 2 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ bandL d / 2)
  exact h6

/-- **`abs_cTY_sub_le`** (blueprint `CD-C.md` §3.1, T2): for `n ≥ 0` and `‖y − z‖ ≤ C₀ e^{−n}`,
`|c_{n,z}(y) − n| ≤ L C₀²/2 + log 2 + 2^d + 4`, where `c_{n,z}(y) = G_n(y − z) − b_z(n)` (`cTY`). -/
theorem Deficit.abs_cTY_sub_le (hd : 2 ≤ d) {n C₀ : ℝ} (hn : 0 ≤ n) {y z : Rd d}
    (hy : ‖y - z‖ ≤ C₀ * Real.exp (-n)) :
    |ConformalDimension.Chaos.cTY n z y - n| ≤ bandL d / 2 * C₀ ^ 2 + (Real.log 2 + 2 ^ d + 4) := by
  have h := Deficit.abs_min_sub_bandG_le (d := d) hn hn hy
  rw [min_self] at h
  have hb0 := ConformalDimension.Chaos.bX_nonneg (d := d) n z
  have hb1 := ConformalDimension.Chaos.bX_le hd n z
  rw [ConformalDimension.Chaos.cTY]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-! ### T2: the joint tilt of `(h̄, H)` -/

section Joint

variable [NeZero d]

open ConformalDimension.Rooting in
/-- **T2, Cameron–Martin form**: for `n ≥ 0`, `z` and every measurable `Φ ≥ 0` on `DistRd d × (ℝ × ℝ^d → ℝ)`,
`E[Φ(h̄, H) e^{γ H_n(z) − dn}] = E[Φ(h̄ + γ c_{n,z}, H + γ G_{min(·,n)}(· − z))]`, where `c_{n,z} = cTYC n z` is the
covariance density of `h̄` with `H_n(z)` (`ConformalDimension.Rooting.inner_kbar_bandT`). -/
theorem Deficit.lintegral_mul_tilt_hbar_band [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {n : ℝ} (hn : 0 ≤ n) (z : Rd d) {Φ : DistRd d × (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Chaos.hbar P W ω, fun p => bandField P W p.1 p.2 ω) *
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * bandField P W n z ω - d * n)) ∂P =
      ∫⁻ ω, Φ (addFun (Chaos.hbar P W ω) (Real.sqrt (2 * d) • cTYC n z),
        fun p => bandField P W p.1 p.2 ω + Real.sqrt (2 * d) * bandG (min p.1 n) (p.2 - z)) ∂P := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ2 : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  have hH := isBandField_bandField hW
  set Y : ℝ × Rd d → Ω → ℝ := fun p => bandField P W p.1 p.2 with hY
  have hJ : IsJointField P (Chaos.hbar P W) Y (fun p => cTYC p.1 p.2) := isJointField_band hH hd hW
  -- factor `Φ` through the joint coordinates
  have hΦc : Measurable[MeasurableSpace.comap jCoord MeasurableSpace.pi] Φ := by
    rw [comap_jCoord_eq]; exact hΦ
  obtain ⟨Ψ, hΨ, hΦΨ⟩ := hΦc.exists_eq_measurable_comp
  have key := LBMHigherDim.lintegral_mul_wick_one hJ.gaussian hJ.measurable_jProc (hJ.integral_jProc hd)
    (Sum.inr (n, z)) γ hΨ
  have hvar : cov[jProc (Chaos.hbar P W) Y (Sum.inr (n, z)), jProc (Chaos.hbar P W) Y (Sum.inr (n, z)); P] = n := by
    show cov[bandField P W n z, bandField P W n z; P] = n
    rw [hH.covariance_eq hW, min_self, sub_self, ConformalDimension.Chaos.bandG_self hn]
  rw [hvar] at key
  have hL : ∀ ω, Ψ (fun k => jProc (Chaos.hbar P W) Y k ω) *
      ENNReal.ofReal (Real.exp (γ * jProc (Chaos.hbar P W) Y (Sum.inr (n, z)) ω - γ ^ 2 * n / 2)) =
      Φ (Chaos.hbar P W ω, fun p => bandField P W p.1 p.2 ω) *
        ENNReal.ofReal (Real.exp (γ * bandField P W n z ω - d * n)) := fun ω => by
    rw [hΦΨ, Function.comp_apply]
    congr 3
    · funext k; rw [jProc_apply]; rfl
    · show γ * bandField P W n z ω - γ ^ 2 * n / 2 = γ * bandField P W n z ω - d * n
      rw [hγ2]; ring
  have hR : ∀ ω, Ψ (fun k => jProc (Chaos.hbar P W) Y k ω +
      γ * cov[jProc (Chaos.hbar P W) Y k, jProc (Chaos.hbar P W) Y (Sum.inr (n, z)); P]) =
      Φ (addFun (Chaos.hbar P W ω) (γ • cTYC n z),
        fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) := fun ω => by
    rw [hΦΨ, Function.comp_apply]
    congr 1
    funext k
    rcases k with φ | p
    · show Chaos.hbar P W ω φ + γ * cov[fun ω => Chaos.hbar P W ω φ, bandField P W n z; P] =
        addFun (Chaos.hbar P W ω) (γ • cTYC n z) φ
      rw [addFun_apply, hJ.cov (n, z) φ, ← integral_const_mul]
      congr 2
      funext x
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring
    · show bandField P W p.1 p.2 ω + γ * cov[bandField P W p.1 p.2, bandField P W n z; P] =
        bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)
      rw [hH.covariance_eq hW]
  simp_rw [hL, hR] at key
  exact key

open ConformalDimension.Rooting in
/-- **T2 (`lintegral_tilt_hbar_band`, blueprint `CD-C.md` §3.1): the joint tilt in the form of T1**: for `n ≥ 0`,
`z` and every measurable `Φ ≥ 0` on `DistRd d × (ℝ × ℝ^d → ℝ)`,
`E[Φ(h̄, H)] = e^{−dn} E[Φ(h̄ + γ c_{n,z}, H + γ G_{min(·,n)}(· − z)) e^{−γ H_n(z)}]`. -/
theorem Deficit.lintegral_tilt_hbar_band [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {n : ℝ} (hn : 0 ≤ n) (z : Rd d) {Φ : DistRd d × (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Chaos.hbar P W ω, fun p => bandField P W p.1 p.2 ω) ∂P =
      ENNReal.ofReal (Real.exp (-(d * n))) *
        ∫⁻ ω, Φ (addFun (Chaos.hbar P W ω) (Real.sqrt (2 * d) • cTYC n z),
            fun p => bandField P W p.1 p.2 ω + Real.sqrt (2 * d) * bandG (min p.1 n) (p.2 - z)) *
          ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * d) * bandField P W n z ω))) ∂P := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ2 : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  set Φ' : DistRd d × (ℝ × Rd d → ℝ) → ℝ≥0∞ :=
    fun q => Φ q * ENNReal.ofReal (Real.exp (-(γ * q.2 (n, z)))) with hΦ'
  have hΦ'm : Measurable Φ' :=
    hΦ.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_neg.comp
      (Measurable.const_mul ((measurable_pi_apply (X := fun _ : ℝ × Rd d => ℝ) ((n, z) : ℝ × Rd d)).comp
        measurable_snd) γ))))
  have key := Deficit.lintegral_mul_tilt_hbar_band hd hW hn z hΦ'm
  rw [← hγ] at key
  have hG0 : bandG (min n n) ((n, z).2 - z) = n := by
    simp only [min_self, sub_self]; exact ConformalDimension.Chaos.bandG_self hn
  have hL : ∀ ω, Φ' (Chaos.hbar P W ω, fun p => bandField P W p.1 p.2 ω) *
      ENNReal.ofReal (Real.exp (γ * bandField P W n z ω - d * n)) =
      ENNReal.ofReal (Real.exp (-(d * n))) * Φ (Chaos.hbar P W ω, fun p => bandField P W p.1 p.2 ω) := fun ω => by
    simp only [hΦ']
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm]
    congr 3
    ring
  have hR : ∀ ω, Φ' (addFun (Chaos.hbar P W ω) (γ • cTYC n z),
      fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) =
      ENNReal.ofReal (Real.exp (-(2 * d * n))) *
        (Φ (addFun (Chaos.hbar P W ω) (γ • cTYC n z),
            fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) *
          ENNReal.ofReal (Real.exp (-(γ * bandField P W n z ω)))) := fun ω => by
    simp only [hΦ']
    rw [hG0, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    rw [mul_add, ← mul_assoc, ← sq, hγ2]; ring
  simp_rw [hL, hR] at key
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key
  have hpos : ENNReal.ofReal (Real.exp (-(d * n))) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.exp_pos _
  have hsplit : ENNReal.ofReal (Real.exp (-(2 * d * n))) =
      ENNReal.ofReal (Real.exp (-(d * n))) * ENNReal.ofReal (Real.exp (-(d * n))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [hsplit, mul_assoc] at key
  exact (ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).1 key

end Joint

/-! ### B1: the ballot bound -/

/-- The killed density below the barrier: `p⁺_n(A, u) ≤ (2πn)^{-1/2} · 2Au/n` for `n > 0`, `A, u ≥ 0`. -/
theorem Deficit.killedDens_le_ballot {n A u : ℝ} (hn : 0 < n) (hA : 0 ≤ A) (hu : 0 ≤ u) :
    MinkowskiContent.Killed.killedDens n A u ≤ (Real.sqrt (2 * Real.pi * n))⁻¹ * (2 * A * u / n) := by
  rw [MinkowskiContent.Killed.killedDens_eq_mul hn, MinkowskiContent.Killed.heatDens]
  have h1 : Real.exp (-(u - A) ^ 2 / (2 * n)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - A)]) (by positivity)
  have h2 : 1 - Real.exp (-(2 * A * u / n)) ≤ 2 * A * u / n := by
    linarith [Real.add_one_le_exp (-(2 * A * u / n))]
  have h3 : 0 ≤ 1 - Real.exp (-(2 * A * u / n)) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
  have h4 : 0 ≤ (Real.sqrt (2 * Real.pi * n))⁻¹ := by positivity
  calc (Real.sqrt (2 * Real.pi * n))⁻¹ * Real.exp (-(u - A) ^ 2 / (2 * n)) * (1 - Real.exp (-(2 * A * u / n)))
      ≤ (Real.sqrt (2 * Real.pi * n))⁻¹ * 1 * (2 * A * u / n) := by gcongr
    _ = _ := by ring

/-- **B1 (`measure_ballot_le`, blueprint `CD-C.md` §3.1): the ballot bound for the band path at a point**: for
`A > 0`, `b ≥ 0`, `n > 0` and every `z`,
`P(H_t(z) < A for all t ∈ [0, n], H_n(z) ≥ −b) ≤ A (A + b)² / n^{3/2}`. -/
theorem Deficit.measure_ballot_le (hW : IsWhiteNoise P W) {A b n : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hn : 0 < n)
    (z : Rd d) :
    P {ω | (∀ t ∈ Icc 0 n, bandField P W t z ω < A) ∧ -b ≤ bandField P W n z ω} ≤
      ENNReal.ofReal (A * (A + b) ^ 2 / n ^ (3 / 2 : ℝ)) := by
  have := hW.isProbabilityMeasure
  set N : ℝ≥0 := n.toNNReal with hN
  have hNn : (N : ℝ) = n := Real.coe_toNNReal _ hn.le
  have hN0 : 0 < N := Real.toNNReal_pos.2 hn
  set B : Ω → C(ℝ≥0, ℝ) := fun ω => -MinkowskiContent.Filtration.incrPath P W 0 z ω with hB
  have hBm : Measurable B := MinkowskiContent.Filtration.measurable_neg_incrPath 0 z
  have hBapp : ∀ ω (u : ℝ≥0), B ω u = -bandField P W u z ω := fun ω u => by
    simp only [hB, ContinuousMap.neg_apply, MinkowskiContent.Filtration.incrPath_apply, zero_add,
      ConformalDimension.Chaos.bandField_of_nonpos le_rfl, sub_zero]
  set S : Set C(ℝ≥0, ℝ) := MinkowskiContent.Killed.survSet A 0 N ∩ {w | A + w N ≤ A + b} with hS
  have hSm : MeasurableSet S :=
    (MinkowskiContent.Killed.measurableSet_survSet A 0 N).inter
      (measurableSet_le (measurable_const.add (continuous_eval_const N).measurable) measurable_const)
  have hsub : {ω | (∀ t ∈ Icc 0 n, bandField P W t z ω < A) ∧ -b ≤ bandField P W n z ω} ⊆ B ⁻¹' S := by
    rintro ω ⟨h1, h2⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [hBapp, zero_mul, add_zero]
      have hu' : (u : ℝ) ≤ n := by rw [← hNn]; exact_mod_cast hu
      linarith [h1 u ⟨u.2, hu'⟩]
    · show A + B ω N ≤ A + b
      rw [hBapp, hNn]; linarith
  -- the law of `B` is the Wiener law; the killed density bounds the event
  set K : ℝ := (Real.sqrt (2 * Real.pi * n))⁻¹ * (2 * A * (A + b) / n) with hK
  have hK0 : 0 ≤ K := by positivity
  have hWS : BouRabeeGwynne.realWienerLaw S ≤ ENNReal.ofReal (K * (A + b)) := by
    have e1 : BouRabeeGwynne.realWienerLaw S =
        ∫⁻ w in MinkowskiContent.Killed.survSet A 0 N, (Iic (A + b)).indicator 1 (A + w N)
          ∂BouRabeeGwynne.realWienerLaw := by
      have hm : Measurable fun w : C(ℝ≥0, ℝ) => A + w N :=
        measurable_const.add (continuous_eval_const N).measurable
      have e : (fun w : C(ℝ≥0, ℝ) => (Iic (A + b)).indicator (1 : ℝ → ℝ≥0∞) (A + w N)) =
          ((fun w : C(ℝ≥0, ℝ) => A + w N) ⁻¹' Iic (A + b)).indicator 1 := by
        funext w; simp only [indicator, mem_preimage, Pi.one_apply]
      rw [e, lintegral_indicator_one (hm measurableSet_Iic), Measure.restrict_apply (hm measurableSet_Iic),
        hS, inter_comm]
      rfl
    rw [e1, MinkowskiContent.Killed.setLIntegral_survSet_eq hA hN0
      ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator measurableSet_Iic)]
    calc ∫⁻ u in Ioi 0, (Iic (A + b)).indicator 1 u *
          ENNReal.ofReal (MinkowskiContent.Killed.killedDens N A u)
        ≤ ∫⁻ u in Ioi 0, (Ioc 0 (A + b)).indicator (fun _ => ENNReal.ofReal K) u := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          by_cases hu' : u ≤ A + b
          · rw [indicator_of_mem (show u ∈ Iic (A + b) from hu'), indicator_of_mem (show u ∈ Ioc 0 (A + b) from ⟨hu, hu'⟩), Pi.one_apply,
              one_mul, hNn]
            refine ENNReal.ofReal_le_ofReal ((Deficit.killedDens_le_ballot hn hA.le (le_of_lt hu)).trans ?_)
            rw [hK]
            gcongr
          · rw [indicator_of_notMem (show u ∉ Iic (A + b) from hu'), zero_mul]
            exact zero_le
      _ ≤ ∫⁻ u, (Ioc 0 (A + b)).indicator (fun _ => ENNReal.ofReal K) u :=
          setLIntegral_le_lintegral (Ioi 0) _
      _ = ENNReal.ofReal K * volume (Ioc 0 (A + b)) := lintegral_indicator_const measurableSet_Ioc _
      _ = ENNReal.ofReal (K * (A + b)) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hK0]
  calc P {ω | (∀ t ∈ Icc 0 n, bandField P W t z ω < A) ∧ -b ≤ bandField P W n z ω}
      ≤ P (B ⁻¹' S) := measure_mono hsub
    _ = (P.map B) S := (Measure.map_apply hBm hSm).symm
    _ = BouRabeeGwynne.realWienerLaw S := by
        rw [show P.map B = BouRabeeGwynne.realWienerLaw from
          MinkowskiContent.Filtration.map_neg_incrPath hW le_rfl z]
    _ ≤ ENNReal.ofReal (K * (A + b)) := hWS
    _ ≤ ENNReal.ofReal (A * (A + b) ^ 2 / n ^ (3 / 2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        -- `K (A + b) = 2A(A+b)²/(√(2π) n^{3/2})` and `2 ≤ √(2π)`
        have hpi : 2 ≤ Real.sqrt (2 * Real.pi) := by
          calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
        have hn32 : n ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one, Real.sqrt_eq_rpow]
        have hs : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
          Real.sqrt_mul (by positivity) n
        have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
        rw [hK, hn32, hs]
        have hAb : 0 ≤ A * (A + b) ^ 2 := by positivity
        rw [show (Real.sqrt (2 * Real.pi) * Real.sqrt n)⁻¹ * (2 * A * (A + b) / n) * (A + b) =
            2 * (A * (A + b) ^ 2) / (Real.sqrt (2 * Real.pi) * (n * Real.sqrt n)) by field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hpi (by positivity : (0 : ℝ) ≤ A * (A + b) ^ 2 * (n * Real.sqrt n))]

/-! ### O1: cell tails with a buffer -/

section Cell

open ConformalDimension.Chaos (cellCoord cellCoord_sub_zero tail_cellCoord_sub norm_tail_sub_le norm_bandT_sub_le)

/-- The buffered space–time cell `[n, n+1] × B̄(z, C₀ e^{−n})`. -/
def Deficit.cellC (C₀ : ℝ) (n : ℕ) (z : Rd d) : Set (ℝ × Rd d) :=
  Icc (n : ℝ) (n + 1) ×ˢ closedBall z (C₀ * Real.exp (-n))

/-- The side `a_C = 2 max(1, C₀)` of the rescaled buffered cell. -/
def Deficit.cellSide (C₀ : ℝ) : ℝ := 2 * max 1 C₀

/-- The chaining constant of the buffered cells: `L_C = √(2 + 2 L e² d a_C)`. -/
def Deficit.cellLcC (d : ℕ) (C₀ : ℝ) : ℝ := √(2 + 2 * bandL d * Real.exp 2 * d * Deficit.cellSide C₀)

/-- The buffered cell chaining constant `M_C = 20 √5 L_C √(((d+1) + 1) a_C)`. -/
def Deficit.cellMC (d : ℕ) (C₀ : ℝ) : ℝ :=
  20 * √5 * Deficit.cellLcC d C₀ * √((((d + 1 : ℕ) : ℝ) + 1) * Deficit.cellSide C₀)

theorem Deficit.cellSide_pos (C₀ : ℝ) : 0 < Deficit.cellSide C₀ := by
  unfold Deficit.cellSide; positivity

theorem Deficit.cellLcC_sq (d : ℕ) (C₀ : ℝ) :
    Deficit.cellLcC d C₀ ^ 2 = 2 + 2 * bandL d * Real.exp 2 * d * Deficit.cellSide C₀ :=
  Real.sq_sqrt (by have := bandL_nonneg (d := d); have := Deficit.cellSide_pos C₀; positivity)

theorem Deficit.isCompact_cellC (C₀ : ℝ) (n : ℕ) (z : Rd d) : IsCompact (Deficit.cellC C₀ n z) :=
  isCompact_Icc.prod (isCompact_closedBall z _)

theorem Deficit.mem_cellC_self {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (n : ℕ) (z : Rd d) :
    ((n : ℝ), z) ∈ Deficit.cellC C₀ n z :=
  ⟨⟨le_rfl, by linarith⟩, mem_closedBall_self (by positivity)⟩

/-- The rescaled coordinates of a buffered cell have diameter at most `a_C = 2 max(1, C₀)`. -/
theorem Deficit.norm_cellCoord_sub_le_C {C₀ : ℝ} {n : ℕ} {z : Rd d} {p p' : ℝ × Rd d}
    (hp : p ∈ Deficit.cellC C₀ n z) (hp' : p' ∈ Deficit.cellC C₀ n z) :
    ‖cellCoord n z p - cellCoord n z p'‖ ≤ Deficit.cellSide C₀ := by
  have hx : ‖p.2 - p'.2‖ ≤ 2 * (C₀ * Real.exp (-n)) := by
    have h1 : dist p.2 z ≤ C₀ * Real.exp (-n) := hp.2
    have h2 : dist p'.2 z ≤ C₀ * Real.exp (-n) := hp'.2
    have := dist_triangle_right p.2 p'.2 z
    rw [dist_eq_norm] at this
    linarith
  have hm1 : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  have hm2 : C₀ ≤ max 1 C₀ := le_max_right _ _
  refine (pi_norm_le_iff_of_nonneg (Deficit.cellSide_pos C₀).le).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cellCoord_sub_zero, Real.norm_eq_abs, abs_le, Deficit.cellSide]
    constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2]
  · have h := congr_fun (tail_cellCoord_sub n z p p') j
    simp only [Fin.tail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Pi.sub_apply, h, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : ‖WithLp.ofLp (p.2 - p'.2) j‖ ≤ ‖p.2 - p'.2‖ := by
      have h4 := HigherDimLFPP.Osc.norm_ofLp_sub_le (p.2 - p'.2) 0
      rw [WithLp.ofLp_zero, sub_zero, sub_zero] at h4
      exact (norm_le_pi_norm _ j).trans h4
    calc Real.exp n * ‖WithLp.ofLp (p.2 - p'.2) j‖ ≤ Real.exp n * (2 * (C₀ * Real.exp (-n))) := by
          gcongr; exact h3.trans hx
      _ = 2 * C₀ := by
          rw [mul_left_comm, mul_left_comm (Real.exp n) C₀, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one]
      _ ≤ Deficit.cellSide C₀ := by rw [Deficit.cellSide]; linarith

/-- **Increments on a buffered cell**: `‖bandT t x − bandT t' x'‖² ≤ L_C² ‖q − q'‖_∞` in the rescaled coordinates. -/
theorem Deficit.norm_bandT_sub_le_cellC {C₀ : ℝ} {n : ℕ} {z : Rd d} {p p' : ℝ × Rd d}
    (hp : p ∈ Deficit.cellC C₀ n z) (hp' : p' ∈ Deficit.cellC C₀ n z) :
    ‖bandT p.1 p.2 - bandT p'.1 p'.2‖ ^ 2 ≤
      Deficit.cellLcC d C₀ ^ 2 * ‖cellCoord n z p - cellCoord n z p'‖ := by
  rw [Deficit.cellLcC_sq]
  have hL := bandL_nonneg (d := d)
  have ha := Deficit.cellSide_pos C₀
  set Δ := ‖cellCoord n z p - cellCoord n z p'‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hΔa : Δ ≤ Deficit.cellSide C₀ := Deficit.norm_cellCoord_sub_le_C hp hp'
  have ht : |p.1 - p'.1| ≤ Δ := by
    have h := norm_le_pi_norm (cellCoord n z p - cellCoord n z p') 0
    rwa [cellCoord_sub_zero, Real.norm_eq_abs] at h
  have hx : Real.exp (2 * n) * ‖p.2 - p'.2‖ ^ 2 ≤ d * Δ ^ 2 := by
    have h1 := HigherDimLFPP.norm_toLp_sq_le_dim_mul (d := d) (WithLp.ofLp (p.2 - p'.2))
    rw [WithLp.toLp_ofLp] at h1
    have h2 : Real.exp n * ‖WithLp.ofLp (p.2 - p'.2)‖ ≤ Δ := by
      have h := norm_tail_sub_le (cellCoord n z p) (cellCoord n z p')
      rwa [tail_cellCoord_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    have e : Real.exp (2 * n) = Real.exp n ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp n ^ 2 * ‖p.2 - p'.2‖ ^ 2 ≤ Real.exp n ^ 2 * (d * ‖WithLp.ofLp (p.2 - p'.2)‖ ^ 2) := by
          gcongr
      _ = d * (Real.exp n * ‖WithLp.ofLp (p.2 - p'.2)‖) ^ 2 := by ring
      _ ≤ d * Δ ^ 2 := by gcongr
  have key : ∀ q q' : ℝ × Rd d, q ∈ Deficit.cellC C₀ n z → q' ∈ Deficit.cellC C₀ n z → q'.1 ≤ q.1 →
      |q.1 - q'.1| ≤ Δ → Real.exp (2 * n) * ‖q.2 - q'.2‖ ^ 2 ≤ d * Δ ^ 2 →
      ‖bandT q.1 q.2 - bandT q'.1 q'.2‖ ^ 2 ≤ (2 + 2 * bandL d * Real.exp 2 * d * Deficit.cellSide C₀) * Δ := by
    intro q q' hq hq' hle htq hxq
    have hq0 : (0 : ℝ) ≤ q'.1 := (Nat.cast_nonneg n).trans hq'.1.1
    have h1 := norm_bandT_sub_le (d := d) hq0 hle q.2 q'.2
    have h2 : Real.exp (2 * q'.1) ≤ Real.exp 2 * Real.exp (2 * n) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hq'.1.2])
    have h3 : q.1 - q'.1 ≤ Δ := (le_abs_self _).trans htq
    have h4 : Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2 ≤ Real.exp 2 * (d * Δ ^ 2) := by
      calc Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2 ≤ Real.exp 2 * Real.exp (2 * n) * ‖q.2 - q'.2‖ ^ 2 := by
            gcongr
        _ = Real.exp 2 * (Real.exp (2 * n) * ‖q.2 - q'.2‖ ^ 2) := by ring
        _ ≤ Real.exp 2 * (d * Δ ^ 2) := by gcongr
    have h5 : Δ ^ 2 ≤ Deficit.cellSide C₀ * Δ := by nlinarith
    have hE := Real.exp_pos 2
    calc ‖bandT q.1 q.2 - bandT q'.1 q'.2‖ ^ 2
        ≤ 2 * (q.1 - q'.1) + 2 * bandL d * (Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2) := by linarith
      _ ≤ 2 * Δ + 2 * bandL d * (Real.exp 2 * (d * (Deficit.cellSide C₀ * Δ))) := by
          have h6 : Real.exp (2 * q'.1) * ‖q.2 - q'.2‖ ^ 2 ≤ Real.exp 2 * (d * (Deficit.cellSide C₀ * Δ)) :=
            h4.trans (by gcongr)
          have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * bandL d)
          linarith
      _ = (2 + 2 * bandL d * Real.exp 2 * d * Deficit.cellSide C₀) * Δ := by ring
  rcases le_total p'.1 p.1 with h | h
  · exact key p p' hp hp' h ht hx
  · have h' := key p' p hp' hp h (by rwa [abs_sub_comm]) (by rwa [norm_sub_rev])
    rwa [norm_sub_rev] at h'

/-- The variance on a buffered cell: `‖bandT t x − bandT n z‖² ≤ 2 + 2 L C₀²`. -/
theorem Deficit.norm_bandT_sub_center_le_C {C₀ : ℝ} {n : ℕ} {z : Rd d} {p : ℝ × Rd d}
    (hp : p ∈ Deficit.cellC C₀ n z) :
    ‖bandT p.1 p.2 - bandT n z‖ ^ 2 ≤ 2 + 2 * bandL d * C₀ ^ 2 := by
  have hL := bandL_nonneg (d := d)
  have h1 := norm_bandT_sub_le (d := d) (Nat.cast_nonneg n) hp.1.1 p.2 z
  have hx : ‖p.2 - z‖ ≤ C₀ * Real.exp (-n) := by rw [← dist_eq_norm]; exact hp.2
  have hC : 0 ≤ C₀ * Real.exp (-n) := (norm_nonneg _).trans hx
  have h2 : Real.exp (2 * n) * ‖p.2 - z‖ ^ 2 ≤ C₀ ^ 2 := by
    have e : Real.exp (2 * n) = Real.exp n ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e, ← mul_pow]
    have h3 : Real.exp n * ‖p.2 - z‖ ≤ C₀ := by
      calc Real.exp n * ‖p.2 - z‖ ≤ Real.exp n * (C₀ * Real.exp (-n)) := by gcongr
        _ = C₀ := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h4 : 0 ≤ Real.exp n * ‖p.2 - z‖ := by positivity
    nlinarith
  have h5 : 2 * bandL d * Real.exp (2 * n) * ‖p.2 - z‖ ^ 2 ≤ 2 * bandL d * C₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * bandL d)
    linarith [show 2 * bandL d * Real.exp (2 * n) * ‖p.2 - z‖ ^ 2 =
      2 * bandL d * (Real.exp (2 * n) * ‖p.2 - z‖ ^ 2) by ring]
  linarith [hp.1.2]

variable {H : ℝ → Rd d → Ω → ℝ}

/-- **O1 (`cellC_tail`, blueprint `CD-C.md` §3.1): the cell tail with a buffer** (chaining + Borell–TIS, as
`ConformalDimension.Chaos.cell_tail`): for `C₀ ≥ 0`, every `n`, `z` and `u ≥ 0`,
`P(∃ (t, x) ∈ [n, n+1] × B̄(z, C₀ e^{−n}), M_C + u < |H_t(x) − H_n(z)|) ≤ 2 exp(−u²/(2(2 + 2 L C₀²)))`. -/
theorem Deficit.cellC_tail (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (n : ℕ)
    (z : Rd d) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ p ∈ Deficit.cellC C₀ n z, Deficit.cellMC d C₀ + u < |H p.1 p.2 ω - H n z ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (2 + 2 * bandL d * C₀ ^ 2)))) := by
  have := hW.isProbabilityMeasure
  set K : Set (ℝ × Rd d) := Deficit.cellC C₀ n z with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 (Deficit.isCompact_cellC C₀ n z)
  have : Nonempty K := ⟨⟨((n : ℝ), z), Deficit.mem_cellC_self hC₀ n z⟩⟩
  set X : K → Ω → ℝ := fun p ω => H (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - H n z ω with hXdef
  have hX : IsGaussianProcess X P := hH.isGaussianProcess_sub hW (fun p : K => (p : ℝ × Rd d)) n z
  have h0 : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => by
    simp only [hXdef]
    rw [integral_sub (hH.integrable hW _ _) (hH.integrable hW _ _), hH.integral_eq_zero hW,
      hH.integral_eq_zero hW, sub_zero]
  have hc : ∀ ω, Continuous fun p => X p ω := fun ω =>
    ((hH.continuous ω).comp continuous_subtype_val).sub continuous_const
  have hXinc : ∀ p p' : K, ∫ ω, (X p ω - X p' ω) ^ 2 ∂P =
      ‖bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p' : ℝ × Rd d).1 (p' : ℝ × Rd d).2‖ ^ 2 := by
    intro p p'
    simp only [hXdef, sub_sub_sub_cancel_right]
    exact hH.integral_sub_sq hW _ _ _ _
  have hchain : ∀ Y : K → Ω → ℝ, IsGaussianProcess Y P → (∀ p, ∫ ω, Y p ω ∂P = 0) →
      (∀ p p' : K, ∫ ω, (Y p ω - Y p' ω) ^ 2 ∂P =
        ‖bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p' : ℝ × Rd d).1 (p' : ℝ × Rd d).2‖ ^ 2) →
      ∀ (m : ℕ) (t : Fin (m + 1) → K), ∫ ω, ⨆ i, Y (t i) ω ∂P ≤ Deficit.cellMC d C₀ := by
    intro Y hY hY0 hYinc m t
    have h := LQGMetric.SupTail.integral_iSup_family_le hY hY0 (n := m + 1) (d := d + 1)
      (Nat.succ_pos m) t (fun p => cellCoord n z (p : ℝ × Rd d)) (L := Deficit.cellLcC d C₀)
      (a := Deficit.cellSide C₀) (Real.sqrt_nonneg _)
      (fun i j => Deficit.norm_cellCoord_sub_le_C (t i).2 (t j).2) (fun i j => ?_)
    · simpa only [Deficit.cellMC] using h
    · rw [hYinc]
      exact Deficit.norm_bandT_sub_le_cellC (t i).2 (t j).2
  have hnX : IsGaussianProcess (fun p ω => -X p ω) P := LQGMetric.SupTail.isGaussianProcess_neg hX
  have hnX0 : ∀ p, ∫ ω, -X p ω ∂P = 0 := fun p => by rw [integral_neg, h0, neg_zero]
  have hnXinc : ∀ p p' : K, ∫ ω, (-X p ω - -X p' ω) ^ 2 ∂P =
      ‖bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p' : ℝ × Rd d).1 (p' : ℝ × Rd d).2‖ ^ 2 := by
    intro p p'
    have e : ∀ ω, (-X p ω - -X p' ω) ^ 2 = (X p ω - X p' ω) ^ 2 := fun ω => by ring
    simp_rw [e]
    exact hXinc p p'
  obtain ⟨hint, hM⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hX hc (hchain X hX h0 hXinc)
  obtain ⟨hint', hM'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hnX
    (fun ω => (hc ω).neg) (hchain _ hnX hnX0 hnXinc)
  have hσ : 0 ≤ 2 + 2 * bandL d * C₀ ^ 2 := by have := bandL_nonneg (d := d); positivity
  have hvar : ∀ p : K, Var[X p; P] ≤ (√(2 + 2 * bandL d * C₀ ^ 2)) ^ 2 := fun p => by
    rw [Real.sq_sqrt hσ]
    rw [show X p = fun ω => H (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - H n z ω from rfl, hH.variance_sub hW]
    exact Deficit.norm_bandT_sub_center_le_C p.2
  have htail := LQGMetric.SupTail.tail_iSup_abs_le hX h0 hc hint hint' hM hM' hvar hu
  have hsub : {ω | ∃ p ∈ Deficit.cellC C₀ n z, Deficit.cellMC d C₀ + u < |H p.1 p.2 ω - H n z ω|} ⊆
      {ω | Deficit.cellMC d C₀ + u ≤ ⨆ p, |X p ω|} := by
    rintro ω ⟨p, hp, hlt⟩
    have hb : BddAbove (range fun p : K => |X p ω|) :=
      (isCompact_range (continuous_abs.comp (hc ω))).bddAbove
    exact hlt.le.trans (le_ciSup (f := fun p : K => |X p ω|) hb ⟨p, hp⟩)
  calc P {ω | ∃ p ∈ Deficit.cellC C₀ n z, Deficit.cellMC d C₀ + u < |H p.1 p.2 ω - H n z ω|}
      ≤ P {ω | Deficit.cellMC d C₀ + u ≤ ⨆ p, |X p ω|} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | Deficit.cellMC d C₀ + u ≤ ⨆ p, |X p ω|}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (2 + 2 * bandL d * C₀ ^ 2)))) := by
        refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
        rw [Real.sq_sqrt hσ]

end Cell

end CriticalCase.CD
