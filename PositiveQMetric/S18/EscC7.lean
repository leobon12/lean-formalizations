import PositiveQMetric.S18.O11C7
import PositiveQMetric.S18.O1CertSScale

/-!
# EscC7: the escape shell (E) of O11C7's non-interleaving clause (a repair of a GAP in the paper)

O11C7 (`S18/O11C7.lean`, 868edb1df) proved the corrected O11 at C7 from one per-label premise,
the **escape shell** `c7EscapeShell`: at every selected label `i` (radius `r = 64^{j+1}`, centre `z`)
some middle shell `[s, 2s]` with `4r ≤ s` and `2s ≤ t18MesoRadius R (c7Nν ε ν)` has `D`-lower
crossing `≥ mE·u(r, z)`. Its producer was the open `T18F4EscC7` (`O11C7.lean:1358`). This file
proves it.

**Main theorem.** `escC7_holds : T18F4EscC7 p` — no hypothesis.

**Route (one shell at the top scale).** Take `s := t18MesoRadius R (c7Nν ε ν) / 2`. Then
`log(s/r) ≥ (1 − ν) log ε⁻¹ − 2 log 64 → ∞` (`escC7_log_ratio_ge`), uniformly in `R`, `z`, `j`.
Outside two events the shell `[s, 2s]` works:
* Lemma 13.2's lower quantile at the shell's own scale (`c7r_crossD`, ratio `ρ₁ = 1`): crossing
  `≥ ℓ·u(s, z)` outside probability `q₃/2`, with `ℓ > 0` free of `s`, `z`;
* the Gaussian increment `h_s(z) − h_r(z) ≥ −M`, `M = (Q/2)·log(s/r) − A₀`
  (Lemma 2.1's variance bound `log(s/r) + K`, `exists_variance_sphereAvg_sub_le`, and the exponential
  moment at `λ = Q/2`, `S15.lintegral_exp_abs_sphereAvg_sub_le`; `escC7_incr_tail`): failure
  `≤ 2 exp(−Q² log(s/r)/8 + B) ≤ q₃/2` for small `ε`.

On both events `ℓ·u(s, z) ≥ max(mE, 1)·u(r, z)`, because (13.2) with `η = ξQ/2`
(`t18pdcr_rawProfileRatio`) gives `c(r)/c(s) ≤ C (r/s)^{ξQ/2}` uniformly in the scales.

**Consumer forms (§4).**
* `escC7E_holds : T18F4EscC7E p` — at `E`'s profile, via the bridge `c7r_profileBridge_holds`
  (`Kc` absorbed into `mE`).
* `c7EscEvent`, `c7EscapeShell_iff`, `c7EscapeShell_of_good`: the premise `c7EscapeShell` is exactly
  "every label of `S0` lies in its per-label escape event"; labels selected outside the per-label
  bad event carry it.
* `escC7_label_failure_union` (budget `q₀/6` × 6) and `escC7_label_failure_add`: the per-label
  failure union of `c7r2_label_failure_union` with the escape event added.
* `escC7_union_labels`: on a finite deterministic label family `G` in the window, outside probability
  `|G|·q₃`, `c7EscapeShell` holds for every `S0 ⊆ G`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Lemma 2.1: the lower tail of a sphere-average increment at any exponential parameter -/

/-- **Lower tail of a sphere-average increment at exponential parameter `t ≥ 0`** (Lemma 2.1's
Gaussian exponential moments, `S15.lintegral_exp_abs_sphereAvg_sub_le`, and Markov):
`P(h_s(y) − h_r(w) < −M) ≤ 2 e^{V t²/2} e^{−tM}` whenever the increment's variance is `≤ V`.
(`o1certs_incr_tail` is the case `t = 1`.) -/
theorem escC7_incr_tail (p : Parameters) {s r V t : ℝ} (hs : 0 < s) (hr : 0 < r) (ht : 0 ≤ t)
    (y w : Space p.d)
    (hV : ProbabilityTheory.variance (fun h : Distribution p.d =>
      HigherDimLQGMetric.sphereAvg h s y - HigherDimLQGMetric.sphereAvg h r w) (i11Law p) ≤ V)
    (M : ℝ) :
    i11Law p {h | HigherDimLQGMetric.sphereAvg h s y - HigherDimLQGMetric.sphereAvg h r w < -M} ≤
      ENNReal.ofReal (2 * Real.exp (V * t ^ 2 / 2) * Real.exp (-(t * M))) := by
  have hd := i11_two_le_dim p
  have hid := (i11_isNormalizedLGF_id p).1
  set X : Distribution p.d → ℝ := fun h =>
    HigherDimLQGMetric.sphereAvg h s y - HigherDimLQGMetric.sphereAvg h r w with hX
  have hmom := S15.lintegral_exp_abs_sphereAvg_sub_le hd hid hs hr ht y w (V := V) hV
  have hXm : Measurable X :=
    (HigherDimLQGMetric.measurable_sphereAvg_left s y).sub
      (HigherDimLQGMetric.measurable_sphereAvg_left r w)
  have hfm : AEMeasurable (fun h : Distribution p.d =>
      ENNReal.ofReal (Real.exp (t * |X h|))) (i11Law p) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp hXm)))).aemeasurable
  have hmk := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal (Real.exp (t * M)))
  have hsub : {h | X h < -M} ⊆
      {h | ENNReal.ofReal (Real.exp (t * M)) ≤ ENNReal.ofReal (Real.exp (t * |X h|))} := by
    intro h hh
    simp only [mem_ofPred_eq] at hh ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : -X h ≤ |X h| := neg_le_abs _
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  have hmom' : ∫⁻ h, ENNReal.ofReal (Real.exp (t * |X h|)) ∂i11Law p ≤
      2 * ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) := hmom
  have heM : 0 < Real.exp (t * M) := Real.exp_pos _
  have key : ENNReal.ofReal (Real.exp (t * M)) * i11Law p {h | X h < -M} ≤
      2 * ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans hmom')
  have hne : ENNReal.ofReal (Real.exp (t * M)) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact heM
  have hnt : ENNReal.ofReal (Real.exp (t * M)) ≠ ∞ := ENNReal.ofReal_ne_top
  calc i11Law p {h | X h < -M}
      = (ENNReal.ofReal (Real.exp (t * M)))⁻¹ *
          (ENNReal.ofReal (Real.exp (t * M)) * i11Law p {h | X h < -M}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (t * M)))⁻¹ *
          (2 * ENNReal.ofReal (Real.exp (V * t ^ 2 / 2))) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (V * t ^ 2 / 2) * Real.exp (-(t * M))) := by
        rw [← ENNReal.ofReal_inv_of_pos heM, ← Real.exp_neg, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ## §2. The scale ratio between the label and the mesoscopic shell -/

/-- **The level gap below the mesoscopic top** (deterministic; the integer form of
`o11c7_depth_ge`): for `0 < ε < 1`, `0 ≤ ν`, `R > 0` and `64^{j+1} ≤ εR`,
`t18MesoLevel R (c7Nν ε ν) − (j + 1) > (1 − ν)·log₆₄ ε⁻¹ − 2`. -/
theorem escC7_level_gap {ε ν R : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν0 : 0 ≤ ν) (hR : 0 < R)
    {j : ℤ} (hr : (64 : ℝ) ^ (j + 1) ≤ ε * R) :
    (1 - ν) * Real.logb 64 ε⁻¹ - 2 < (((t18MesoLevel R (c7Nν ε ν) - (j + 1) : ℤ)) : ℝ) := by
  set Lε := Real.logb 64 ε⁻¹ with hLε
  have hL : 0 < Lε := Real.logb_pos (by norm_num) ((one_lt_inv₀ hε).mpr hε1)
  have hN : ((c7Nν ε ν : ℕ) : ℝ) < ν * Lε + 1 := by
    unfold c7Nν; exact Nat.ceil_lt_add_one (mul_nonneg hν0 hL.le)
  have hfl : Real.logb 64 R - 1 < ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
  have hj : ((j + 1 : ℤ) : ℝ) ≤ Real.logb 64 R - Lε := by
    have h1 : ((j + 1 : ℤ) : ℝ) ≤ Real.logb 64 (ε * R) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (mul_pos hε hR), Real.rpow_intCast]
      exact hr
    rw [Real.logb_mul hε.ne' hR.ne'] at h1
    have h2 : Real.logb 64 ε = -Lε := by rw [hLε, Real.logb_inv]; ring
    linarith
  have hcast : (((t18MesoLevel R (c7Nν ε ν) - (j + 1) : ℤ)) : ℝ) =
      ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) - ((c7Nν ε ν : ℕ) : ℝ) - ((j + 1 : ℤ) : ℝ) := by
    unfold t18MesoLevel; push_cast; ring
  rw [hcast]
  nlinarith

/-- **The log-ratio of the top shell to the label radius**: with `s = t18MesoRadius R (c7Nν ε ν)/2`
and `r = 64^{j+1} ≤ εR`, `log(s/r) ≥ (1 − ν) log ε⁻¹ − 2 log 64` (for `0 < ε < 1`, `0 ≤ ν`). -/
theorem escC7_log_ratio_ge {ε ν R : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν0 : 0 ≤ ν) (hR : 0 < R)
    {j : ℤ} (hr : (64 : ℝ) ^ (j + 1) ≤ ε * R) :
    (1 - ν) * Real.log ε⁻¹ - 2 * Real.log 64 ≤
      Real.log (t18MesoRadius R (c7Nν ε ν) / 2 / (64 : ℝ) ^ (j + 1)) := by
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hgap := escC7_level_gap hε hε1 hν0 hR hr
  set k : ℤ := t18MesoLevel R (c7Nν ε ν) - (j + 1) with hk
  have hratio : t18MesoRadius R (c7Nν ε ν) / 2 / (64 : ℝ) ^ (j + 1) = 2 * (64 : ℝ) ^ k := by
    unfold t18MesoRadius
    rw [hk, zpow_sub₀ h64.ne']
    field_simp
    ring
  rw [hratio, Real.log_mul (by norm_num) (zpow_pos h64 k).ne', Real.log_zpow]
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 64 ε⁻¹ * Real.log 64 = Real.log ε⁻¹ := by
    rw [Real.logb, div_mul_cancel₀ _ hlog64.ne']
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : ((1 - ν) * Real.logb 64 ε⁻¹ - 2) * Real.log 64 ≤ (k : ℝ) * Real.log 64 :=
    mul_le_mul_of_nonneg_right hgap.le hlog64.le
  have h2 : ((1 - ν) * Real.logb 64 ε⁻¹ - 2) * Real.log 64 =
      (1 - ν) * Real.log ε⁻¹ - 2 * Real.log 64 := by
    rw [← hlogb]; ring
  linarith

/-! ## §3. The main theorem -/

/-- **The deterministic core**: if the shell `[s, 2s]` has crossing `≥ ℓ·u(s, z)`, the profile ratio
`c(r)/c(s) ≤ C·e^{−aL}` holds and the increment satisfies `ξ(h_s(z) − h_r(z)) ≥ log(mC/ℓ) − aL`,
then the shell has crossing `≥ m·u(r, z)`. -/
theorem escC7_unit_le {p : Parameters} {c : ℝ → ℝ} {r s ℓ m C a L : ℝ} (_hr : 0 < c r)
    (hs : 0 < c s) (hℓ : 0 < ℓ) (hm : 0 < m) (hC : 0 < C)
    (hprof : c r / c s ≤ C * Real.exp (-(a * L))) (z : Space p.d) (ω : Distribution p.d)
    (hinc : Real.log (m * C / ℓ) - a * L ≤
      p.ξ.1 * (HigherDimLQGMetric.sphereAvg ω s z - HigherDimLQGMetric.sphereAvg ω r z)) :
    m * i11RawUnit p c r z ω ≤ ℓ * i11RawUnit p c s z ω := by
  unfold i11RawUnit
  set Er := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω r z) with hEr
  set X := HigherDimLQGMetric.sphereAvg ω s z - HigherDimLQGMetric.sphereAvg ω r z with hX
  have hEs : Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω s z) = Er * Real.exp (p.ξ.1 * X) := by
    rw [hEr, ← Real.exp_add, hX]; ring_nf
  rw [hEs]
  have hEr0 : 0 < Er := Real.exp_pos _
  have hcr : c r ≤ c s * (C * Real.exp (-(a * L))) := by
    rw [div_le_iff₀ hs] at hprof; linarith
  have hexp : m * C / ℓ * Real.exp (-(a * L)) ≤ Real.exp (p.ξ.1 * X) := by
    have hmc : 0 < m * C / ℓ := by positivity
    calc m * C / ℓ * Real.exp (-(a * L))
        = Real.exp (Real.log (m * C / ℓ) - a * L) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hmc]
      _ ≤ Real.exp (p.ξ.1 * X) := Real.exp_le_exp.mpr hinc
  calc m * (c r * Er) ≤ m * (c s * (C * Real.exp (-(a * L))) * Er) := by gcongr
    _ = ℓ * (c s * Er) * (m * C / ℓ * Real.exp (-(a * L))) := by field_simp
    _ ≤ ℓ * (c s * Er) * Real.exp (p.ξ.1 * X) := by gcongr
    _ = ℓ * (c s * (Er * Real.exp (p.ξ.1 * X))) := by ring

/-- **EscC7 PROVED** (`T18F4EscC7`, the producer of O11C7's premise (E)): at a canonical `PreStrong`
rule `D` with `Q > 0` and a rescaling profile `c` of `D`, for every `ν ∈ (0,1)`, `mE` and `q₃ > 0`
there is `ε₀ > 0` such that for `ε < ε₀`, every `R > 0`, site `z` and level `j` with
`64^{j+1} ≤ εR`, outside probability `q₃` the top shell `[s, 2s]`, `s = t18MesoRadius R (c7Nν ε ν)/2`,
has `D`-lower crossing `≥ mE·u(64^{j+1}, z)`. -/
theorem escC7_holds (p : Parameters) : T18F4EscC7 p := by
  intro hQ D hD _hDpre c hc ν hν hν1 mE q₃ hq₃
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd := i11_two_le_dim p
  have h1ν : 0 < 1 - ν := by linarith
  -- Lemma 13.2's quantile at the shell's own scale, failure `q₃/2`
  obtain ⟨ℓ, hℓ, hX⟩ := c7r_crossD p hQ hD hc one_pos (q₃ / 2) (by positivity)
  -- (13.2) at `η = ξQ/2`
  obtain ⟨C, hC1, hCr⟩ := t18pdcr_rawProfileRatio hQ hD hc (p.ξ.1 * Q p / 2) (by positivity)
  have hC0 : 0 < C := by linarith
  -- Lemma 2.1's variance constant
  obtain ⟨Kv, hKv⟩ := HigherDimLQGMetric.exists_variance_sphereAvg_sub_le hd
  -- the constants
  set m : ℝ := max mE 1 with hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  set A₀ : ℝ := Real.log (m * C / ℓ) / p.ξ.1 with hA₀
  set t : ℝ := Q p / 2 with ht
  have ht0 : 0 < t := by positivity
  set B : ℝ := Kv * t ^ 2 / 2 + t * A₀ with hB
  set L₀ : ℝ := max (Real.log 4) (2 * (B - Real.log (q₃ / 4)) / t ^ 2) with hL₀
  have hL₀4 : Real.log 4 ≤ L₀ := le_max_left _ _
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  set ε₀ : ℝ := Real.exp (-((L₀ + 2 * Real.log 64) / (1 - ν))) with hε₀
  refine ⟨ε₀, Real.exp_pos _, fun ε hε R hR z j hj => ?_⟩
  -- `ε < 1` and the log-ratio is at least `L₀`
  have hε₀1 : ε₀ < 1 := by
    have : 0 < (L₀ + 2 * Real.log 64) / (1 - ν) := div_pos (by linarith) h1ν
    calc ε₀ < Real.exp 0 := by rw [hε₀]; exact Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hε1 : ε < 1 := lt_trans hε.2 hε₀1
  have hlogε : (L₀ + 2 * Real.log 64) < (1 - ν) * Real.log ε⁻¹ := by
    have h1 : Real.log ε < -((L₀ + 2 * Real.log 64) / (1 - ν)) := by
      rw [← Real.log_exp (-((L₀ + 2 * Real.log 64) / (1 - ν)))]
      exact Real.log_lt_log hε.1 hε.2
    rw [Real.log_inv]
    have h2 : (L₀ + 2 * Real.log 64) / (1 - ν) < -Real.log ε := by linarith
    rw [div_lt_iff₀ h1ν] at h2
    linarith
  set r : ℝ := (64 : ℝ) ^ (j + 1) with hrdef
  set s : ℝ := t18MesoRadius R (c7Nν ε ν) / 2 with hsdef
  have hr0 : 0 < r := zpow_pos (by norm_num) _
  set L : ℝ := Real.log (s / r) with hLdef
  have hLge : L₀ ≤ L := by
    have := escC7_log_ratio_ge hε.1 hε1 hν.le hR hj
    linarith
  have hs0 : 0 < s := by
    have hmeso : 0 < t18MesoRadius R (c7Nν ε ν) := by unfold t18MesoRadius; positivity
    positivity
  have h4rs : 4 * r ≤ s := by
    have h1 : Real.log 4 ≤ Real.log (s / r) := le_trans hL₀4 hLge
    have h2 : (4 : ℝ) ≤ s / r := by
      rwa [Real.log_le_log_iff (by norm_num) (div_pos hs0 hr0)] at h1
    rwa [le_div_iff₀ hr0] at h2
  have hrs : r ≤ s := by linarith
  -- the profile ratio at `(r, s)`
  have hprof : c r / c s ≤ C * Real.exp (-(p.ξ.1 * Q p / 2 * L)) := by
    have h := (hCr r s hr0 hrs).2
    have he : p.ξ.1 * Q p - p.ξ.1 * Q p / 2 = p.ξ.1 * Q p / 2 := by ring
    rw [he] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [Real.rpow_def_of_pos (div_pos hr0 hs0)]
    have hlr : Real.log (r / s) = -L := by rw [hLdef, ← Real.log_inv, inv_div]
    rw [hlr]
    ring_nf
  -- the two bad events
  set M : ℝ := t * L - A₀ with hM
  set V : ℝ := L + Kv with hV
  have hsub : {ω : Distribution p.d | ¬ ∃ s' : ℝ, 4 * r ≤ s' ∧
      2 * s' ≤ t18MesoRadius R (c7Nν ε ν) ∧
      MiddleShellLowerCrossing (D ω).toExtMetric z s' (mE * i11RawUnit p c r z ω)} ⊆
      {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z (1 * s) (ℓ * i11RawUnit p c s z ω)} ∪
      {ω | HigherDimLQGMetric.sphereAvg ω s z - HigherDimLQGMetric.sphereAvg ω r z < -M} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hcon
    obtain ⟨hcross, hinc⟩ := hcon
    apply hω
    refine ⟨s, h4rs, le_of_eq (by rw [hsdef]; ring), ?_⟩
    have hunit : m * i11RawUnit p c r z ω ≤ ℓ * i11RawUnit p c s z ω := by
      refine escC7_unit_le (hc r hr0).1 (hc s hs0).1 hℓ hm0 hC0 hprof z ω ?_
      have e : Real.log (m * C / ℓ) = p.ξ.1 * A₀ := by
        rw [hA₀]; field_simp
      rw [e]
      have : p.ξ.1 * -M ≤ p.ξ.1 * (HigherDimLQGMetric.sphereAvg ω s z -
          HigherDimLQGMetric.sphereAvg ω r z) := mul_le_mul_of_nonneg_left hinc hξ.le
      have e2 : p.ξ.1 * -M = p.ξ.1 * A₀ - p.ξ.1 * Q p / 2 * L := by rw [hM, ht]; ring
      linarith
    have hu0 : 0 < i11RawUnit p c r z ω := by
      unfold i11RawUnit; exact mul_pos (hc r hr0).1 (Real.exp_pos _)
    have hmE : mE * i11RawUnit p c r z ω ≤ ℓ * i11RawUnit p c s z ω :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0.le) hunit
    intro x y hx hy
    refine le_trans (ENNReal.ofReal_le_ofReal hmE) (hcross x y ?_ ?_)
    · rw [one_mul]; exact hx
    · rw [one_mul]; exact hy
  -- the crossing failure
  have hA : i11Law p {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z (1 * s)
      (ℓ * i11RawUnit p c s z ω)} ≤ ENNReal.ofReal (q₃ / 2) := hX s hs0 z
  -- the increment failure
  have hVar : ProbabilityTheory.variance (fun h : Distribution p.d =>
      HigherDimLQGMetric.sphereAvg h s z - HigherDimLQGMetric.sphereAvg h r z) (i11Law p) ≤ V := by
    have h1 := (hKv (i11_isNormalizedLGF_id p).1 hs0 hr0 z z).2 hrs
    refine h1.trans (le_of_eq ?_)
    rw [sub_self, norm_zero, zero_div, Real.log_zero, max_self, mul_zero, add_zero]
  have hB' : i11Law p {ω | HigherDimLQGMetric.sphereAvg ω s z -
      HigherDimLQGMetric.sphereAvg ω r z < -M} ≤ ENNReal.ofReal (q₃ / 2) := by
    refine (escC7_incr_tail p hs0 hr0 ht0.le z z hVar M).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : V * t ^ 2 / 2 + -(t * M) = -(t ^ 2 / 2) * L + B := by
      rw [hV, hM, hB]; ring
    have hL2 : 2 * (B - Real.log (q₃ / 4)) / t ^ 2 ≤ L := le_trans (le_max_right _ _) hLge
    have ht2 : 0 < t ^ 2 := by positivity
    have hkey : -(t ^ 2 / 2) * L + B ≤ Real.log (q₃ / 4) := by
      rw [div_le_iff₀ ht2] at hL2
      nlinarith
    calc 2 * Real.exp (V * t ^ 2 / 2) * Real.exp (-(t * M))
        = 2 * Real.exp (-(t ^ 2 / 2) * L + B) := by
          rw [mul_assoc, ← Real.exp_add, hexp]
      _ ≤ 2 * Real.exp (Real.log (q₃ / 4)) := by gcongr
      _ = q₃ / 2 := by rw [Real.exp_log (by positivity)]; ring
  calc i11Law p {ω | ¬ ∃ s' : ℝ, 4 * (64 : ℝ) ^ (j + 1) ≤ s' ∧
        2 * s' ≤ t18MesoRadius R (c7Nν ε ν) ∧
        MiddleShellLowerCrossing (D ω).toExtMetric z s'
          (mE * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)}
      ≤ i11Law p ({ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z (1 * s)
          (ℓ * i11RawUnit p c s z ω)} ∪
          {ω | HigherDimLQGMetric.sphereAvg ω s z - HigherDimLQGMetric.sphereAvg ω r z < -M}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (q₃ / 2) + ENNReal.ofReal (q₃ / 2) :=
        (measure_union_le _ _).trans (add_le_add hA hB')
    _ = ENNReal.ofReal q₃ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ## §4. Consumer forms -/

/-- **EscC7 at the record's profile** (the form field 4 consumes, as `T18F4CrossC7E` for O1C7-X): the
crossing is in `D`, the unit uses `E`'s rescaling profile `c`. -/
def T18F4EscC7E (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, I11RescalingProfile p E c → ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ mE q₃ : ℝ, 0 < q₃ →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R → ∀ (z : Space p.d) (j : ℤ),
      (64 : ℝ) ^ (j + 1) ≤ ε * R →
      i11Law p {ω | ¬ ∃ s : ℝ, 4 * (64 : ℝ) ^ (j + 1) ≤ s ∧ 2 * s ≤ t18MesoRadius R (c7Nν ε ν) ∧
        MiddleShellLowerCrossing (D ω).toExtMetric z s
          (mE * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)} ≤ ENNReal.ofReal q₃

/-- **EscC7 at the record's profile, PROVED**: `escC7_holds` at `D`'s own profile `cD` from the bridge
`c7r_profileBridge_holds` (`c ≤ Kc·cD`), with the charge `max(mE, 0)·Kc`. -/
theorem escC7E_holds (p : Parameters) : T18F4EscC7E p := by
  intro hQ D E hD hDpre hE hEpre c hc ν hν hν1 mE q₃ hq₃
  obtain ⟨cD, hcD, Kc, _hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨ε₀, hε₀, H⟩ := escC7_holds p hQ hD hDpre cD hcD ν hν hν1 (max mE 0 * Kc) q₃ hq₃
  refine ⟨ε₀, hε₀, fun ε hε R hR z j hj => le_trans (measure_mono ?_) (H ε hε R hR z j hj)⟩
  intro ω hω hgood
  apply hω
  obtain ⟨s, h1, h2, h3⟩ := hgood
  refine ⟨s, h1, h2, fun x y hx hy => le_trans (ENNReal.ofReal_le_ofReal ?_) (h3 x y hx hy)⟩
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + 1) := zpow_pos (by norm_num) _
  have hu := c7r_unit_le (hKc _ hr).2 z ω
  have hu0 : 0 ≤ i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω := by
    unfold i11RawUnit; exact mul_nonneg (hc _ hr).1.le (Real.exp_pos _).le
  calc mE * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω
      ≤ max mE 0 * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
    _ ≤ max mE 0 * (Kc * i11RawUnit p cD ((64 : ℝ) ^ (j + 1)) z ω) :=
        mul_le_mul_of_nonneg_left hu (le_max_right _ _)
    _ = max mE 0 * Kc * i11RawUnit p cD ((64 : ℝ) ^ (j + 1)) z ω := by ring

/-- **The per-label escape event** at the label `(z, j)` (radius `64^{j+1}`): some middle shell
`[s, 2s]` with `4·64^{j+1} ≤ s`, `2s ≤ t18MesoRadius R (c7Nν ε ν)` has `D_ω`-lower crossing
`≥ mE·u(64^{j+1}, z)`. Its complement is `T18F4EscC7`'s failure event. -/
def c7EscEvent (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν mE ε R : ℝ) (z : Space p.d) (j : ℤ) :
    Set (Distribution p.d) :=
  {ω | ∃ s : ℝ, 4 * (64 : ℝ) ^ (j + 1) ≤ s ∧ 2 * s ≤ t18MesoRadius R (c7Nν ε ν) ∧
    MiddleShellLowerCrossing (D ω).toExtMetric z s (mE * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)}

/-- **O11C7's premise (E) is exactly "every label of `S0` lies in its escape event".** -/
theorem c7EscapeShell_iff (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν mE ε R : ℝ)
    (ω : Distribution p.d) (S0 : Finset (T18C4Lab p.d)) :
    c7EscapeShell p D c ν mE ε R ω S0 ↔ ∀ i ∈ S0, ω ∈ c7EscEvent p D c ν mE ε R i.1 i.2.1 :=
  Iff.rfl

/-- **Labels selected outside the per-label bad event carry (E)**: if every label of `S0` lies in a
set `Good` of labels whose escape events hold at `ω`, then `c7EscapeShell` holds on `S0`. -/
theorem c7EscapeShell_of_good (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν mE ε R : ℝ)
    (ω : Distribution p.d) (Good S0 : Finset (T18C4Lab p.d)) (hS0 : S0 ⊆ Good)
    (hGood : ∀ i ∈ Good, ω ∈ c7EscEvent p D c ν mE ε R i.1 i.2.1) :
    c7EscapeShell p D c ν mE ε R ω S0 :=
  (c7EscapeShell_iff p D c ν mE ε R ω S0).2 fun i hi => hGood i (hS0 hi)

/-- (E) is inherited by subsets. -/
theorem c7EscapeShell_mono {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ν mE ε R : ℝ}
    {ω : Distribution p.d} {S0 S1 : Finset (T18C4Lab p.d)} (h : S0 ⊆ S1)
    (h1 : c7EscapeShell p D c ν mE ε R ω S1) : c7EscapeShell p D c ν mE ε R ω S0 :=
  fun i hi => h1 i (h hi)

/-- **The per-label marginal in event form** (`escC7_holds` restated with `c7EscEvent`). -/
theorem escC7_marginal (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν < 1) (mE : ℝ) {q₃ : ℝ} (hq₃ : 0 < q₃) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R → ∀ (z : Space p.d) (j : ℤ),
      (64 : ℝ) ^ (j + 1) ≤ ε * R →
      i11Law p (c7EscEvent p D c ν mE ε R z j)ᶜ ≤ ENNReal.ofReal q₃ :=
  escC7_holds p hQ hD hDpre c hc ν hν hν1 mE q₃ hq₃

/-- **The per-label marginal at the record's profile, in event form** (`escC7E_holds`). -/
theorem escC7E_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (mE : ℝ) {q₃ : ℝ}
    (hq₃ : 0 < q₃) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R → ∀ (z : Space p.d) (j : ℤ),
      (64 : ℝ) ^ (j + 1) ≤ ε * R →
      i11Law p (c7EscEvent p D c ν mE ε R z j)ᶜ ≤ ENNReal.ofReal q₃ :=
  escC7E_holds p hQ hD hDpre hE hEpre c hc ν hν hν1 mE q₃ hq₃

/-- **The per-label failure union with the escape event added** (additive budget): the bad event of
`c7r2_label_failure_union` (`¬ Work ∪ ¬ occ`) at `q₀`, and `¬ esc` at `q₃`. -/
theorem escC7_label_failure_add (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO AH : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (z : Space p.d) (j : ℤ)
    (ν mE ε R : ℝ) {q₀ q₃ : ℝ} (hq₀ : 0 ≤ q₀) (hq₃ : 0 ≤ q₃)
    (hWO : i11Law p ({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
      (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ) ≤ ENNReal.ofReal q₀)
    (hesc : i11Law p (c7EscEvent p D c ν mE ε R z j)ᶜ ≤ ENNReal.ofReal q₃) :
    i11Law p (({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
      (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ) ∪ (c7EscEvent p D c ν mE ε R z j)ᶜ) ≤
      ENNReal.ofReal (q₀ + q₃) := by
  rw [ENNReal.ofReal_add hq₀ hq₃]
  exact (measure_union_le _ _).trans (add_le_add hWO hesc)

/-- **The per-label failure union at `q₀/6` × 6** (`c7r2_label_failure_union`'s five parts and the
escape event; K″1 item 5 with one more part). -/
theorem escC7_label_failure_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO AH : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (z : Space p.d) (j : ℤ)
    (ν mE ε R : ℝ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hev : i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 6))
    (henv : i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤
      ENNReal.ofReal (q₀ / 6))
    (hcr₁ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
      (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 6))
    (hcr₂ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
      (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 6))
    (hocc : i11Law p (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ ≤ ENNReal.ofReal (q₀ / 6))
    (hesc : i11Law p (c7EscEvent p D c ν mE ε R z j)ᶜ ≤ ENNReal.ofReal (q₀ / 6)) :
    i11Law p (({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
      (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ) ∪ (c7EscEvent p D c ν mE ε R z j)ᶜ) ≤
      ENNReal.ofReal q₀ := by
  have e : q₀ / 6 = 5 * q₀ / 6 / 5 := by ring
  have h5 := c7r2_label_failure_union p D E c aH aO AH K Θ z j (q₀ := 5 * q₀ / 6) (by positivity)
    (by rw [← e]; exact hev) (by rw [← e]; exact henv) (by rw [← e]; exact hcr₁)
    (by rw [← e]; exact hcr₂) (by rw [← e]; exact hocc)
  have h := escC7_label_failure_add p D E c aH aO AH K Θ z j ν mE ε R (by positivity)
    (by positivity) h5 hesc
  refine h.trans (le_of_eq ?_)
  congr 1; ring

/-- **(E) at every label of a finite deterministic family off a small event** (union bound): if each
label of `G` has escape failure `≤ q₃`, then outside probability `|G|·q₃` the premise
`c7EscapeShell` holds for every `S0 ⊆ G`. -/
theorem escC7_union_labels (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν mE ε R : ℝ)
    (G : Finset (T18C4Lab p.d)) {q₃ : ℝ}
    (hG : ∀ i ∈ G, i11Law p (c7EscEvent p D c ν mE ε R i.1 i.2.1)ᶜ ≤ ENNReal.ofReal q₃) :
    i11Law p {ω | ¬ ∀ S0 ⊆ G, c7EscapeShell p D c ν mE ε R ω S0} ≤
      ENNReal.ofReal ((G.card : ℝ) * q₃) := by
  have hsub : {ω | ¬ ∀ S0 ⊆ G, c7EscapeShell p D c ν mE ε R ω S0} ⊆
      ⋃ i ∈ G, (c7EscEvent p D c ν mE ε R i.1 i.2.1)ᶜ := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_contra hcon
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hcon
    exact hω fun S0 hS0 => c7EscapeShell_of_good p D c ν mE ε R ω G S0 hS0 hcon
  calc i11Law p {ω | ¬ ∀ S0 ⊆ G, c7EscapeShell p D c ν mE ε R ω S0}
      ≤ i11Law p (⋃ i ∈ G, (c7EscEvent p D c ν mE ε R i.1 i.2.1)ᶜ) := measure_mono hsub
    _ ≤ ∑ i ∈ G, i11Law p (c7EscEvent p D c ν mE ε R i.1 i.2.1)ᶜ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ G, ENNReal.ofReal q₃ := Finset.sum_le_sum hG
    _ = ENNReal.ofReal ((G.card : ℝ) * q₃) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- **(E) at every label of a finite family in the window, at the record's profile** (field 4's
consumer form): for `ε < ε₀` (`escC7E_holds` at failure `q₃`), every finite family `G` of labels with
`64^{j+1} ≤ εR` has, outside probability `|G|·q₃`, the premise `c7EscapeShell` on every `S0 ⊆ G`. -/
theorem escC7E_union_labels (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (mE : ℝ) {q₃ : ℝ}
    (hq₃ : 0 < q₃) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R → ∀ G : Finset (T18C4Lab p.d),
      (∀ i ∈ G, (64 : ℝ) ^ (i.2.1 + 1) ≤ ε * R) →
      i11Law p {ω | ¬ ∀ S0 ⊆ G, c7EscapeShell p D c ν mE ε R ω S0} ≤
        ENNReal.ofReal ((G.card : ℝ) * q₃) := by
  obtain ⟨ε₀, hε₀, H⟩ := escC7E_marginal p hQ hD hDpre hE hEpre hc hν hν1 mE hq₃
  exact ⟨ε₀, hε₀, fun ε hε R hR G hG => escC7_union_labels p D c ν mE ε R G
    fun i hi => H ε hε R hR i.1 i.2.1 (hG i hi)⟩

end PositiveQMetric

#print axioms PositiveQMetric.escC7_incr_tail
#print axioms PositiveQMetric.escC7_level_gap
#print axioms PositiveQMetric.escC7_log_ratio_ge
#print axioms PositiveQMetric.escC7_unit_le
#print axioms PositiveQMetric.escC7_holds
#print axioms PositiveQMetric.escC7E_holds
#print axioms PositiveQMetric.c7EscapeShell_iff
#print axioms PositiveQMetric.c7EscapeShell_of_good
#print axioms PositiveQMetric.c7EscapeShell_mono
#print axioms PositiveQMetric.escC7_marginal
#print axioms PositiveQMetric.escC7E_marginal
#print axioms PositiveQMetric.escC7_label_failure_add
#print axioms PositiveQMetric.escC7_label_failure_union
#print axioms PositiveQMetric.escC7_union_labels
#print axioms PositiveQMetric.escC7E_union_labels
