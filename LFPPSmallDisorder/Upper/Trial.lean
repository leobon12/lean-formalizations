import LFPPSmallDisorder.Parisi.Approx
import LFPPSmallDisorder.Defs.Periodic
import LFPPSmallDisorder.Defs.Profile
import LQGDimension.Statement.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# U8 — SD (2.10) at zero temperature for every finite family

Packet P-LS-U8 of `planning/PACKETS-LS.md` (source SD §2.3 l. 317–358).

Fix the cycle `M ≥ 3`, `h, a, μ > 0`, a compact mixture `B` and a trial `H` (`IsTrialH`).  At inverse
temperature `β` Route U runs in BAK normalization with `t = βa/h`, `µ' = βµh`, `B̃ = β²hB`.

**The trial (SD Prop 2.1, `SD:prop2.1#trial`).**  For `β` large there is `z_β > 0` with
`H(z_β) = β z_β` and `β z_β ≤ H(H(0))` (intermediate value theorem on `[0, H(H 0)/β]`; no uniqueness is
needed).  By concavity `β z ≤ H(z)` on `[0, z_β]` and `H' ≤ β` on `[z_β, ∞)`.  For a radius `r > 0` put
`g(z) = β` for `z ≤ z_β`, `g(z) = H'(z)` beyond, `x_{β,r}(u) = g(r − u)/β`, `ρ = min(r, z_β)` and the
cut `qs = r − ρ`.  Then `x` is admissible (nondecreasing, `0 ≤ x ≤ 1`, `x = 1` on `[qs, r]`) and
`β δ(u) = H(r − u)` on `[0, qs]` (`trial_delta_eq`).

**The evaluation (SD (2.9), `SD:eq2.10#ibp`, `SD:eq2.10#delta0-case`, `SD:eq2.10#trial-bound`).**
`2P_r(x) = log 2π − βµh r + Λ_t(ρ) + ∫_0^{qs} K_t(δ) + ∫_0^r x c`, where
* `Λ_t(ρ) = Λ_{a/h}(βρ) − log β ≤ Λ_{a/h}(H(H 0)) − log β` (β-scaling and monotonicity of `Λ`, U1);
* `∫_0^{qs} K_t(δ) = β ∫_ρ^r K_{a/h}(H) ≤ β ∫_0^r K_{a/h}(H)` (β-scaling of `K`, `K > 0`);
* `∫_0^r x c = 2βh ∫_0^r g(z)[−B'(2z)] dz ≤ 2βh · 2∫_0^∞ H(z)B''(2z) dz` (integration by parts on
  `[0, ρ]` and `[ρ, r]`, `βz ≤ H`, and `−B'(2r) = 2∫_r^∞ B''(2z) dz` since `B'(∞) = 0`).
Hence `2P_r(x) ≤ log 2π + Λ_{a/h}(H(H 0)) − log β + 2βh(2I + S)` for every `r > 0`
(`parisiPfun_trial_le`), uniformly in `r` — no case distinction in the final form.

**The witnesses (`SD:eq2.10`, R-3 of AUD-U7).**  U6 (`U6.exists_Afull2_le_parisiPfun`) turns the trial
into a `k`-level `ζ` with `|δ_ζ(0) − ∫_0^r x| ≤ θ := β⁻²/2` and Guerra bound at the explicit multiplier
`λ₀ = K_t(δ_ζ(0)) + d₁ − µ'` at most `2P_r(x) + θ`.  Since `∫_0^r x ≥ ρ ≥ β⁻²` (`β ≥ 1/H(0)`),
`δ_ζ(0) ≥ β⁻²/2`, so `λ₀ ≤ 2β² + 2β²h|B'(0)| ≤ β³` (`β ≥ 2 + 2h|B'(0)|`).

**The zero-temperature limit (`SD:eq2.10#e-beta-limit`, `SD:s2-scalar-fe#route-comparison`).**  U7 gives
`β E max ≤ mM(|A| + βh(2I + S) + C₀(1 + log β))` for all large `β`; divide by `β` and let `β → ∞`.

U7 has not landed: its probe statement is the hypothesis `hU7` of `P_U8_periodic_parisi_upper_of`
(early start).  Everything else used is landed (U1, U2, U6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

namespace U8

/-! ## Compact mixtures: scaling and `B'(∞) = 0` -/

/-- `s ↦ c B(s)` is a compact mixture for `c ≥ 0`. -/
theorem isCompactMixture_const_mul {B : ℝ → ℝ} (hB : IsCompactMixture B) {c : ℝ} (hc : 0 ≤ c) :
    IsCompactMixture (fun s => c * B s) := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  refine ⟨c.toNNReal • ν, L, inferInstance, ?_, fun s => ?_⟩
  · rw [Measure.smul_apply, hsupp, smul_zero]
  · show c * B s = _
    rw [integral_smul_nnreal_measure, hBν, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hc]

/-- `B'` is nondecreasing. -/
theorem deriv_monotone {B : ℝ → ℝ} (hB : IsCompactMixture B) : Monotone (deriv B) := by
  apply monotone_of_deriv_nonneg
  · simpa [iteratedDeriv_one] using hB.differentiable_iteratedDeriv 1
  · exact hB.deriv_deriv_nonneg

/-- `B'(s) → 0` as `s → ∞`: `B'` is nondecreasing and `≤ 0`; a negative limit `L` would give
`B(s) ≤ B(0) + L s < 0` for large `s`, against `B ≥ 0`. -/
theorem deriv_tendsto_zero {B : ℝ → ℝ} (hB : IsCompactMixture B) :
    Tendsto (deriv B) atTop (𝓝 0) := by
  have hmono := deriv_monotone hB
  have hbdd : BddAbove (range (deriv B)) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hB.deriv_nonpos s⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ s, deriv B s with hL
  have hL0 : L ≤ 0 := ciSup_le hB.deriv_nonpos
  have hle : ∀ s, deriv B s ≤ L := fun s => le_ciSup hbdd s
  suffices hL' : L = 0 by rwa [hL'] at hlim
  by_contra hne
  have hLneg : L < 0 := lt_of_le_of_ne hL0 hne
  -- `s ↦ B s - L s` is antitone
  have hanti : Antitone fun s => B s - L * s := by
    apply antitone_of_deriv_nonpos
    · exact hB.differentiable.sub (differentiable_id.const_mul L)
    · intro s
      have hd : HasDerivAt (fun s => B s - L * s) (deriv B s - L * 1) s :=
        (hB.differentiable s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul L)
      rw [hd.deriv, mul_one]
      linarith [hle s]
  set s₀ := (B 0 + 1) / (-L) with hs₀
  have hs₀pos : 0 ≤ s₀ := div_nonneg (by linarith [hB.nonneg 0]) (by linarith)
  have h1 := hanti hs₀pos
  simp only [mul_zero, sub_zero] at h1
  have h2 : L * s₀ = -(B 0 + 1) := by
    rw [hs₀]; field_simp
  have h3 := hB.nonneg s₀
  linarith

/-- `s ↦ B'(2s)` has derivative `2 B''(2s)`. -/
theorem hasDerivAt_deriv_two_mul {B : ℝ → ℝ} (hB : IsCompactMixture B) (z : ℝ) :
    HasDerivAt (fun z => deriv B (2 * z)) (2 * iteratedDeriv 2 B (2 * z)) z := by
  have h1 := hB.hasDerivAt_iteratedDeriv 1 (2 * z)
  rw [iteratedDeriv_one] at h1
  have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
  exact (h1.comp z h2).congr_deriv (by ring)

theorem continuous_deriv {B : ℝ → ℝ} (hB : IsCompactMixture B) : Continuous (deriv B) := by
  have := hB.differentiable_iteratedDeriv 1
  rw [iteratedDeriv_one] at this
  exact this.continuous

theorem continuous_iteratedDeriv_two {B : ℝ → ℝ} (hB : IsCompactMixture B) :
    Continuous (iteratedDeriv 2 B) :=
  (hB.differentiable_iteratedDeriv 2).continuous

/-! ## Facts about the trial function `H` -/

section TrialH

variable {H : ℝ → ℝ} (hH : IsTrialH H)
include hH

theorem H_hasDerivAt (z : ℝ) : HasDerivAt H (deriv H z) z :=
  ((hH.contDiff.differentiable (by norm_num)) z).hasDerivAt

theorem H_continuous : Continuous H := hH.contDiff.continuous

theorem H_deriv_continuous : Continuous (deriv H) := hH.contDiff.continuous_deriv le_rfl

theorem H_ge {z : ℝ} (hz : 0 ≤ z) : H 0 ≤ H z :=
  hH.mono (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz

theorem H_pos {z : ℝ} (hz : 0 ≤ z) : 0 < H z := hH.pos.trans_le (H_ge hH hz)

theorem H_deriv_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ deriv H z := by
  obtain ⟨l, hl, hl'⟩ := hH.slope
  exact hl.le.trans (hl' z (mem_Ici.2 hz))

theorem H_deriv_antitoneOn : AntitoneOn (deriv H) (Ici 0) :=
  hH.concave.antitoneOn_deriv fun z _ => (H_hasDerivAt hH z).differentiableAt

/-- A crossing point `z_β`: `H(z_β) = β z_β`, `0 < z_β`, `β z_β ≤ H(H 0)` (for `β ≥ H(H 0)/H(0)`). -/
theorem exists_cross {β : ℝ} (hβ0 : 0 < β) (hβ : H (H 0) / H 0 ≤ β) :
    ∃ zb : ℝ, 0 < zb ∧ H zb = β * zb ∧ β * zb ≤ H (H 0) := by
  have hH0 := hH.pos
  set Z := H (H 0) / β with hZ
  have hHH : 0 < H (H 0) := H_pos hH hH0.le
  have hZ0 : 0 ≤ Z := div_nonneg hHH.le hβ0.le
  have hZH : Z ≤ H 0 := by
    rw [hZ, div_le_iff₀ hβ0]
    rw [div_le_iff₀ hH0] at hβ
    linarith
  have hcont : ContinuousOn (fun z => β * z - H z) (Icc 0 Z) :=
    ((continuous_const.mul continuous_id).sub (H_continuous hH)).continuousOn
  have hfZ : 0 ≤ β * Z - H Z := by
    have : β * Z = H (H 0) := by rw [hZ]; field_simp
    rw [this]
    linarith [hH.mono (mem_Ici.2 hZ0) (mem_Ici.2 hH0.le) hZH]
  have hf0 : β * 0 - H 0 ≤ 0 := by linarith
  obtain ⟨zb, hzb, hfz⟩ := intermediate_value_Icc hZ0 hcont ⟨hf0, hfZ⟩
  have hzb0 : 0 < zb := by
    rcases hzb.1.eq_or_lt with h | h
    · subst h; simp at hfz; linarith
    · exact h
  refine ⟨zb, hzb0, by simp only at hfz; linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left hzb.2 hβ0.le
  have e : β * Z = H (H 0) := by rw [hZ]; field_simp
  linarith

variable {β zb : ℝ} (hβ0 : 0 < β) (hzb : 0 < zb) (hHzb : H zb = β * zb)
include hβ0 hzb hHzb

/-- `β z ≤ H(z)` on `[0, z_β]` (concavity and `H(0) > 0`). -/
theorem mul_le_H {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ zb) : β * z ≤ H z := by
  have hc := hH.concave.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hzb.le)
    (show 0 ≤ 1 - z / zb by rw [sub_nonneg, div_le_one hzb]; exact hz) (div_nonneg hz0 hzb.le)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hc
  have e1 : z / zb * zb = z := by field_simp
  rw [e1, hHzb] at hc
  have e2 : z / zb * (β * zb) = β * z := by field_simp
  have h3 : 0 ≤ (1 - z / zb) * H 0 :=
    mul_nonneg (by rw [sub_nonneg, div_le_one hzb]; exact hz) hH.pos.le
  linarith

omit hβ0 in
/-- `H' ≤ β` on `[z_β, ∞)` (concavity). -/
theorem deriv_le_of_ge {z : ℝ} (hz : zb ≤ z) : deriv H z ≤ β := by
  have h1 := H_deriv_antitoneOn hH (mem_Ici.2 hzb.le) (mem_Ici.2 (hzb.le.trans hz)) hz
  have h2 := hH.concave.deriv_le_slope (mem_Ici.2 le_rfl) (mem_Ici.2 hzb.le) hzb
    (H_hasDerivAt hH zb).differentiableAt
  rw [slope_def_field, sub_zero, hHzb] at h2
  have h3 : (β * zb - H 0) / zb ≤ β := by
    rw [div_le_iff₀ hzb]; linarith [hH.pos]
  linarith

end TrialH

/-! ## The trial distribution function `x_{β,r}` -/

/-- The slope of `H_β`: `β` on `(-∞, z_β]`, `H'` beyond. -/
def gSlope (H : ℝ → ℝ) (β zb z : ℝ) : ℝ := if z ≤ zb then β else deriv H z

/-- SD's trial `x_{β,r}(u) = H_β'(r − u)/β`. -/
def xTrial (H : ℝ → ℝ) (β zb r u : ℝ) : ℝ := gSlope H β zb (r - u) / β

theorem cut_nonneg (r zb : ℝ) : 0 ≤ r - min r zb := sub_nonneg.2 (min_le_left r zb)

theorem cut_lt {r zb : ℝ} (hr : 0 < r) (hzb : 0 < zb) : r - min r zb < r := sub_lt_self r (lt_min hr hzb)

section Trial

variable {H : ℝ → ℝ} (hH : IsTrialH H) {β zb : ℝ} (hβ0 : 0 < β) (hzb : 0 < zb)
  (hHzb : H zb = β * zb)
include hH hβ0 hzb hHzb

omit hβ0 in
theorem gSlope_le {z : ℝ} : gSlope H β zb z ≤ β := by
  unfold gSlope
  split_ifs with h
  · exact le_rfl
  · exact deriv_le_of_ge hH hzb hHzb (le_of_lt (not_le.1 h))

omit hzb hHzb in
theorem gSlope_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ gSlope H β zb z := by
  unfold gSlope
  split_ifs
  · exact hβ0.le
  · exact H_deriv_nonneg hH hz

omit hβ0 in
theorem gSlope_antitoneOn : AntitoneOn (gSlope H β zb) (Ici 0) := by
  intro z hz z' hz' hzz'
  by_cases h : z ≤ zb
  · have : gSlope H β zb z = β := ite_eq_left h
    rw [this]; exact gSlope_le hH hzb hHzb
  · have h' : ¬ z' ≤ zb := fun h' => h (hzz'.trans h')
    show gSlope H β zb z' ≤ gSlope H β zb z
    unfold gSlope
    rw [ite_eq_right h, ite_eq_right h']
    exact H_deriv_antitoneOn hH hz hz' hzz'

variable {r : ℝ} (hr : 0 < r)
include hr

omit hr in
theorem xTrial_mono : MonotoneOn (xTrial H β zb r) (Icc 0 r) := by
  intro u hu u' hu' huu'
  unfold xTrial
  apply div_le_div_of_nonneg_right _ hβ0.le
  exact gSlope_antitoneOn hH hzb hHzb (mem_Ici.2 (by linarith [hu'.2]))
    (mem_Ici.2 (by linarith [hu.2])) (by linarith)

omit hzb hHzb hr in
theorem xTrial_nonneg : ∀ u ∈ Icc 0 r, 0 ≤ xTrial H β zb r u := by
  intro u hu
  exact div_nonneg (gSlope_nonneg hH hβ0 (by linarith [hu.2])) hβ0.le

omit hH hzb hHzb hr in
theorem xTrial_eq_one : ∀ u ∈ Icc (r - min r zb) r, xTrial H β zb r u = 1 := by
  intro u hu
  unfold xTrial gSlope
  rw [ite_eq_left (by linarith [hu.1, min_le_right r zb]), div_self hβ0.ne']

/-- `∫_0^r x ≥ ρ = min(r, z_β)`. -/
theorem integral_xTrial_ge : min r zb ≤ ∫ v in (0 : ℝ)..r, xTrial H β zb r v := by
  have := U6.integral_x_ge (cut_nonneg r zb) (cut_lt hr hzb)
    (xTrial_mono hH hβ0 hzb hHzb (r := r)) (xTrial_nonneg hH hβ0 (r := r))
    (xTrial_eq_one hβ0 (H := H) (zb := zb) (r := r)) (u := 0) ⟨le_rfl, cut_nonneg r zb⟩
  simpa using this

omit hr in
/-- `β δ(u) = H(r − u)` on `[0, r − z_β]` (when `z_β ≤ r`). -/
theorem trial_delta_eq (hzr : zb ≤ r) {u : ℝ} (hu : u ∈ Icc 0 (r - zb)) :
    ∫ v in u..r, xTrial H β zb r v = H (r - u) / β := by
  have hmin : min r zb = zb := min_eq_right hzr
  have hx := xTrial_mono hH hβ0 hzb hHzb (r := r)
  have hu' : u ∈ Icc 0 r := ⟨hu.1, by linarith [hu.2]⟩
  have hq : r - zb ∈ Icc 0 r := ⟨by linarith, by linarith⟩
  rw [U6.integral_x_split hx hu' hq]
  have h1 := xTrial_eq_one hβ0 (H := H) (zb := zb) (r := r)
  rw [hmin] at h1
  rw [U6.integral_x_tail (by linarith) h1]
  have hFTC : ∫ v in u..(r - zb), xTrial H β zb r v = -H (r - (r - zb)) / β - -H (r - u) / β := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun v => -H (r - v) / β) hu.2
    · exact (((H_continuous hH).comp (continuous_const.sub continuous_id)).neg.div_const
        β).continuousOn
    · intro v hv
      have hsub : HasDerivAt (fun v : ℝ => r - v) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub r
      have hd : HasDerivAt (fun v => -H (r - v) / β) (-(deriv H (r - v) * (-1)) / β) v :=
        (((H_hasDerivAt hH (r - v)).comp v hsub).neg).div_const β
      have hxv : xTrial H β zb r v = deriv H (r - v) / β := by
        unfold xTrial gSlope
        rw [ite_eq_right (by linarith [hv.2])]
      rw [hxv]
      exact hd.congr_deriv (by ring)
    · exact U6.x_intervalIntegrable hx hu' hq
  rw [hFTC, sub_sub_cancel, hHzb]
  field_simp
  ring

end Trial

/-! ## The three terms of `2P_r(x_{β,r})` -/

/-- The `Λ`-term (β-scaling and monotonicity of `Λ`, U1): `Λ_{βa/h}(ρ) ≤ Λ_{a/h}(s₁) − log β` when
`βρ ≤ s₁`. -/
theorem LamFn_term_le (M : ℕ) (hM : 0 < M) {a h β ρ s₁ : ℝ} (ha : 0 < a) (hh : 0 < h) (hβ : 0 < β)
    (hρ : 0 < ρ) (hρs : β * ρ ≤ s₁) :
    LamFn M (β * a / h) ρ ≤ LamFn M (a / h) s₁ - Real.log β := by
  have ht : 0 ≤ a / h := (div_pos ha hh).le
  rw [mul_div_assoc, LamFn_mul_left M hM hβ ht hρ]
  have := (LamFn_strictMonoOn M hM ht).monotoneOn (mem_Ioi.2 (mul_pos hβ hρ))
    (mem_Ioi.2 ((mul_pos hβ hρ).trans_le hρs)) hρs
  linarith

theorem Kres_comp_H_intervalIntegrable (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) {H : ℝ → ℝ}
    (hH : IsTrialH H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun z => Kres M t (H z)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (Kres_continuousOn M hM ht).comp (H_continuous hH).continuousOn ?_
  intro z hz
  exact mem_Ioi.2 (H_pos hH ((le_min ha hb).trans hz.1))

/-- The `K`-term: `∫_0^{qs} K_{βa/h}(δ) = β ∫_ρ^r K_{a/h}(H) ≤ β ∫_0^r K_{a/h}(H)`. -/
theorem Kterm_le (M : ℕ) (hM : 0 < M) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {H : ℝ → ℝ}
    (hH : IsTrialH H) {β zb : ℝ} (hβ0 : 0 < β) (hzb : 0 < zb) (hHzb : H zb = β * zb) {r : ℝ}
    (hr : 0 < r) :
    ∫ u in (0 : ℝ)..(r - min r zb), Kres M (β * a / h) (∫ v in u..r, xTrial H β zb r v)
      ≤ β * ∫ z in (0 : ℝ)..r, Kres M (a / h) (H z) := by
  have ht : 0 ≤ a / h := (div_pos ha hh).le
  have hnn : ∀ c d : ℝ, 0 ≤ c → c ≤ d → 0 ≤ ∫ z in c..d, Kres M (a / h) (H z) := fun c d hc hcd =>
    intervalIntegral.integral_nonneg hcd
      (fun z hz => (Kres_pos M hM ht (H_pos hH (hc.trans hz.1))).le)
  rcases le_or_gt r zb with hrz | hzr
  · rw [min_eq_left hrz, sub_self, intervalIntegral.integral_same]
    exact mul_nonneg hβ0.le (hnn 0 r le_rfl hr.le)
  · rw [min_eq_right hzr.le]
    have hcongr : ∫ u in (0 : ℝ)..(r - zb), Kres M (β * a / h) (∫ v in u..r, xTrial H β zb r v)
        = ∫ u in (0 : ℝ)..(r - zb), β * Kres M (a / h) (H (r - u)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      have hHp : 0 < H (r - u) := H_pos hH (by linarith [hu.2])
      simp only
      rw [trial_delta_eq hH hβ0 hzb hHzb hzr.le hu, mul_div_assoc,
        Kres_mul_left M hM hβ0 ht (div_pos hHp hβ0)]
      have e : β * (H (r - u) / β) = H (r - u) := by field_simp
      rw [e]
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := r - zb)
      (fun z => Kres M (a / h) (H z)) r
    simp only [sub_sub_cancel, sub_zero] at hsub
    rw [hcongr, intervalIntegral.integral_const_mul, hsub]
    apply mul_le_mul_of_nonneg_left _ hβ0.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Kres_comp_H_intervalIntegrable M hM ht hH le_rfl hzb.le)
      (Kres_comp_H_intervalIntegrable M hM ht hH hzb.le hr.le)]
    linarith [hnn 0 zb le_rfl hzb.le]

/-- The `x`-term in `z = r − u`: `∫_0^r x c = 2βh ∫_0^r g(z)[−B'(2z)] dz`. -/
theorem xterm_eq {B : ℝ → ℝ} (hB : IsCompactMixture B) {H : ℝ → ℝ} {β zb h r : ℝ} (hβ0 : 0 < β) :
    ∫ u in (0 : ℝ)..r, xTrial H β zb r u * cLev (fun s => β ^ 2 * h * B s) r u
      = 2 * β * h * ∫ z in (0 : ℝ)..r, gSlope H β zb z * -deriv B (2 * z) := by
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := r)
    (fun u => xTrial H β zb r u * cLev (fun s => β ^ 2 * h * B s) r u) r
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [xTrial, cLev, sub_sub_cancel]
  rw [deriv_const_mul _ (hB.differentiable _)]
  have e : 2 * r - 2 * (r - z) = 2 * z := by ring
  rw [e]
  field_simp

/-- `−B'(2r) = 2 ∫_r^∞ B''(2z) dz`, and `2B''(2·)` is integrable on `(r, ∞)` (`B'(∞) = 0`). -/
theorem tail_identity {B : ℝ → ℝ} (hB : IsCompactMixture B) (r : ℝ) :
    IntegrableOn (fun z => 2 * iteratedDeriv 2 B (2 * z)) (Ioi r) ∧
      ∫ z in Ioi r, 2 * iteratedDeriv 2 B (2 * z) = -deriv B (2 * r) := by
  have hcont : ContinuousWithinAt (fun z => deriv B (2 * z)) (Ici r) r :=
    ((continuous_deriv hB).comp (continuous_const.mul continuous_id)).continuousWithinAt
  have hderiv : ∀ z ∈ Ioi r, HasDerivAt (fun z => deriv B (2 * z)) (2 * iteratedDeriv 2 B (2 * z)) z :=
    fun z _ => hasDerivAt_deriv_two_mul hB z
  have hpos : ∀ z ∈ Ioi r, 0 ≤ 2 * iteratedDeriv 2 B (2 * z) :=
    fun z _ => mul_nonneg zero_le_two (hB.iteratedDeriv_two_nonneg _)
  have hlim : Tendsto (fun z => deriv B (2 * z)) atTop (𝓝 0) :=
    (deriv_tendsto_zero hB).comp (tendsto_id.const_mul_atTop two_pos)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim, zero_sub]

/-- **`SD:eq2.10#ibp`**: `∫_0^r H_β'(z)[−B'(2z)] dz ≤ 2 ∫_0^∞ H(z) B''(2z) dz` (integration by parts on
`[0, ρ]` and `[ρ, r]`, `H_β ≤ H`, and the tail identity). -/
theorem ibp_bound {B : ℝ → ℝ} (hB : IsCompactMixture B) {H : ℝ → ℝ} (hH : IsTrialH H) {β zb : ℝ}
    (hβ0 : 0 < β) (hzb : 0 < zb) (hHzb : H zb = β * zb) {r : ℝ} (hr : 0 < r)
    (hI : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Ioi 0)) :
    ∫ z in (0 : ℝ)..r, gSlope H β zb z * -deriv B (2 * z)
      ≤ 2 * ∫ z in Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z) := by
  set ρ := min r zb with hρdef
  have hρ0 : 0 < ρ := lt_min hr hzb
  have hρr : ρ ≤ r := min_le_left r zb
  have hρz : ρ ≤ zb := min_le_right r zb
  have hc2 : Continuous fun z : ℝ => 2 * z := continuous_const.mul continuous_id
  have hb2c : Continuous fun z => iteratedDeriv 2 B (2 * z) := (continuous_iteratedDeriv_two hB).comp hc2
  have hb2 : ∀ z, 0 ≤ iteratedDeriv 2 B (2 * z) := fun z => hB.iteratedDeriv_two_nonneg _
  have hφc : Continuous fun z => -deriv B (2 * z) := ((continuous_deriv hB).comp hc2).neg
  have hφ : ∀ z, 0 ≤ -deriv B (2 * z) := fun z => by linarith [hB.deriv_nonpos (2 * z)]
  have hφd : ∀ z, HasDerivAt (fun z => -deriv B (2 * z)) (-(2 * iteratedDeriv 2 B (2 * z))) z :=
    fun z => (hasDerivAt_deriv_two_mul hB z).neg
  have hHc := H_continuous hH
  have hgint : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      IntervalIntegrable (fun z => gSlope H β zb z * -deriv B (2 * z)) volume c d := by
    intro c d hc hd
    apply IntervalIntegrable.mul_continuousOn _ hφc.continuousOn
    apply AntitoneOn.intervalIntegrable
    exact (gSlope_antitoneOn hH hzb hHzb).mono fun z hz => mem_Ici.2 ((le_min hc hd).trans hz.1)
  have hHb2c : Continuous fun z => H z * iteratedDeriv 2 B (2 * z) := hHc.mul hb2c
  -- the piece `[0, ρ]`, where `g = β`
  have hJ1 : ∫ z in (0 : ℝ)..ρ, gSlope H β zb z * -deriv B (2 * z)
      ≤ H ρ * -deriv B (2 * ρ) + 2 * ∫ z in (0 : ℝ)..ρ, H z * iteratedDeriv 2 B (2 * z) := by
    have hcongr : ∫ z in (0 : ℝ)..ρ, gSlope H β zb z * -deriv B (2 * z)
        = ∫ z in (0 : ℝ)..ρ, β * -deriv B (2 * z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hρ0.le] at hz
      have : gSlope H β zb z = β := ite_eq_left (hz.2.trans hρz)
      simp only [this]
    have i1 : IntervalIntegrable (fun z => β * -deriv B (2 * z)) volume 0 ρ :=
      (continuous_const.mul hφc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun z => 2 * (β * z * iteratedDeriv 2 B (2 * z))) volume 0 ρ :=
      (continuous_const.mul ((continuous_const.mul continuous_id).mul hb2c)).intervalIntegrable _ _
    have hFTC : ∫ z in (0 : ℝ)..ρ,
          (β * -deriv B (2 * z) - 2 * (β * z * iteratedDeriv 2 B (2 * z)))
        = β * ρ * -deriv B (2 * ρ) - β * 0 * -deriv B (2 * 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z => β * z * -deriv B (2 * z))
      · intro z _
        have h1 : HasDerivAt (fun z : ℝ => β * z) (β * 1) z := (hasDerivAt_id' z).const_mul β
        exact (h1.mul (hφd z)).congr_deriv (by ring)
      · exact i1.sub i2
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hFTC
    have hmono : ∫ z in (0 : ℝ)..ρ, β * z * iteratedDeriv 2 B (2 * z)
        ≤ ∫ z in (0 : ℝ)..ρ, H z * iteratedDeriv 2 B (2 * z) := by
      apply intervalIntegral.integral_mono_on hρ0.le
        (((continuous_const.mul continuous_id).mul hb2c).intervalIntegrable _ _)
        (hHb2c.intervalIntegrable _ _)
      intro z hz
      exact mul_le_mul_of_nonneg_right (mul_le_H hH hβ0 hzb hHzb hz.1 (hz.2.trans hρz)) (hb2 z)
    have hend : β * ρ * -deriv B (2 * ρ) ≤ H ρ * -deriv B (2 * ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_H hH hβ0 hzb hHzb hρ0.le hρz) (hφ ρ)
    rw [hcongr, intervalIntegral.integral_const_mul]
    simp only [mul_zero, zero_mul, sub_zero] at hFTC
    linarith
  -- the piece `[ρ, r]`, where `g = H'` on the open interval
  have hJ2 : ∫ z in ρ..r, gSlope H β zb z * -deriv B (2 * z)
      = H r * -deriv B (2 * r) - H ρ * -deriv B (2 * ρ)
        + 2 * ∫ z in ρ..r, H z * iteratedDeriv 2 B (2 * z) := by
    have i3 : IntervalIntegrable (fun z => 2 * (H z * iteratedDeriv 2 B (2 * z))) volume ρ r :=
      (continuous_const.mul hHb2c).intervalIntegrable _ _
    have hFTC : ∫ z in ρ..r, (gSlope H β zb z * -deriv B (2 * z)
          - 2 * (H z * iteratedDeriv 2 B (2 * z)))
        = H r * -deriv B (2 * r) - H ρ * -deriv B (2 * ρ) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun z => H z * -deriv B (2 * z))
        hρr (hHc.mul hφc).continuousOn
      · intro z hz
        have hzz : zb < z := by
          by_contra hcon
          have : z ≤ ρ := le_min hz.2.le (le_of_not_gt hcon)
          linarith [hz.1]
        have hg : gSlope H β zb z = deriv H z := ite_eq_right (not_le.2 hzz)
        rw [hg]
        exact ((H_hasDerivAt hH z).mul (hφd z)).congr_deriv (by ring)
      · exact (hgint ρ r hρ0.le hr.le).sub i3
    rw [intervalIntegral.integral_sub (hgint ρ r hρ0.le hr.le) i3,
      intervalIntegral.integral_const_mul] at hFTC
    linarith
  -- the tail
  obtain ⟨htint, htail⟩ := tail_identity hB r
  have hItail : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Ioi r) :=
    hI.mono_set (Ioi_subset_Ioi hr.le)
  have hT : H r * -deriv B (2 * r) ≤ 2 * ∫ z in Ioi r, H z * iteratedDeriv 2 B (2 * z) := by
    rw [← htail, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on (htint.const_mul (H r)) (hItail.const_mul 2) measurableSet_Ioi
    intro z hz
    have hHz : H r ≤ H z := hH.mono (mem_Ici.2 hr.le) (mem_Ici.2 (hr.le.trans (le_of_lt hz)))
      (le_of_lt hz)
    have := mul_le_mul_of_nonneg_right hHz (hb2 z)
    nlinarith
  -- assembling
  have hsplitI : ∫ z in Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)
      = (∫ z in (0 : ℝ)..r, H z * iteratedDeriv 2 B (2 * z))
        + ∫ z in Ioi r, H z * iteratedDeriv 2 B (2 * z) := by
    rw [intervalIntegral.integral_of_le hr.le, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self) hItail, Ioc_union_Ioi_eq_Ioi hr.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgint 0 ρ le_rfl hρ0.le)
    (hgint ρ r hρ0.le hr.le), hJ2, hsplitI]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hHb2c.intervalIntegrable 0 ρ)
    (hHb2c.intervalIntegrable ρ r)]
  linarith

/-! ## The trial bound (`SD:eq2.9`, `SD:eq2.10#delta0-case`, `SD:eq2.10#trial-bound`) -/

/-- **`SD:eq2.10#trial-bound`**: for every radius `r > 0`,
`2P_r(x_{β,r}) ≤ log 2π + Λ_{a/h}(s₁) − log β + 2βh(2I + S)`, where `β z_β ≤ s₁`.  Both cases of SD
(`r > z_β`: (2.9) and integration by parts; `r ≤ z_β`: the `δ₀` trial) are covered by the cut
`qs = r − min(r, z_β)`. -/
theorem parisiPfun_trial_le (M : ℕ) (hM : 3 ≤ M) {B : ℝ → ℝ} (hB : IsCompactMixture B)
    {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) {H : ℝ → ℝ} (hH : IsTrialH H) {S : ℝ}
    (hS : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z) ≤ S)
    (hI : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    {β zb s₁ : ℝ} (hβ0 : 0 < β) (hzb : 0 < zb) (hHzb : H zb = β * zb) (hs₁ : β * zb ≤ s₁)
    {r : ℝ} (hr : 0 < r) :
    parisiPfun M (β * a / h) (β * μ * h) (fun s => β ^ 2 * h * B s) r (xTrial H β zb r)
        (r - min r zb)
      ≤ Real.log (2 * Real.pi) + LamFn M (a / h) s₁ - Real.log β
        + 2 * β * h * (2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + S) := by
  have hM0 : 0 < M := by omega
  unfold parisiPfun
  rw [sub_sub_cancel, xterm_eq hB hβ0]
  have hL := LamFn_term_le M hM0 ha hh hβ0 (lt_min hr hzb)
    ((mul_le_mul_of_nonneg_left (min_le_right r zb) hβ0.le).trans hs₁)
  have hK := Kterm_le M hM0 ha hh hH hβ0 hzb hHzb hr
  have hX := mul_le_mul_of_nonneg_left (ibp_bound hB hH hβ0 hzb hHzb hr hI)
    (by positivity : (0 : ℝ) ≤ 2 * β * h)
  have hSr := mul_le_mul_of_nonneg_left (hS r hr.le) (by positivity : (0 : ℝ) ≤ 2 * β * h)
  have e : 2 * β * h * (-μ * r / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..r, Kres M (a / h) (H z))
      = -(β * μ * h * r) + β * ∫ z in (0 : ℝ)..r, Kres M (a / h) (H z) := by
    field_simp
  rw [e] at hSr
  nlinarith

/-! ## The witnesses of U7's hypothesis -/

/-- `d₁ ≤ c(q_k)`: `d₁ = Σ m_j (c_j − c_{j−1}) ≤ Σ (c_j − c_{j−1}) = c_k − c_0 ≤ c_k`. -/
theorem dLev_one_le_cLev_top {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) {k : ℕ} {r : ℝ}
    {q mm : ℕ → ℝ} (hk : IsKLevel k r q mm) :
    dLev k (fun l => cLev Bt r (q l)) mm 1 ≤ cLev Bt r (q k) := by
  unfold dLev
  have h1 : ∑ j ∈ Finset.Icc 1 k, mm j * (cLev Bt r (q j) - cLev Bt r (q (j - 1)))
      ≤ ∑ j ∈ Finset.Icc 1 k, (cLev Bt r (q j) - cLev Bt r (q (j - 1))) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hΔ : 0 ≤ cLev Bt r (q j) - cLev Bt r (q (j - 1)) :=
      sub_nonneg.2 (U6.cLev_mono hBt r (U6.klevel_q_mono hk (by omega) hj.2))
    have hm1 : mm j ≤ 1 := U6.klevel_mm_le_one hk (by omega)
    nlinarith
  have h2 : ∑ j ∈ Finset.Icc 1 k, (cLev Bt r (q j) - cLev Bt r (q (j - 1)))
      = cLev Bt r (q k) - cLev Bt r (q 0) := by
    rw [U6.sum_Icc_one_eq]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_range_sub (fun i => cLev Bt r (q i)) k
  have h3 := U6.cLev_nonneg hBt r (q 0)
  linarith

/-- `c(q_k) ≤ 2β²h|B'(0)|` for `B̃ = β²hB` (`B'` nondecreasing, `2r − 2q_k ≥ 0`). -/
theorem cLev_scaled_le {B : ℝ → ℝ} (hB : IsCompactMixture B) {β h r Q : ℝ} (hh : 0 < h)
    (hQ : Q ≤ r) :
    cLev (fun s => β ^ 2 * h * B s) r Q ≤ 2 * β ^ 2 * h * -deriv B 0 := by
  unfold cLev
  rw [deriv_const_mul _ (hB.differentiable _)]
  have := deriv_monotone hB (show (0 : ℝ) ≤ 2 * r - 2 * Q by linarith)
  have hb : 0 ≤ β ^ 2 * h := by positivity
  nlinarith

/-- **`SD:eq2.10`** (the trial family is a valid input of U7's hypothesis): for every `r ≥ β⁻²` there
are a `k`-level `ζ` and a multiplier `λ ≤ β³` with `W₀ > 0` and Guerra bound
`≤ log 2π + Λ_{a/h}(s₁) + 1 + 2βh(2I + S)`. -/
theorem trial_witness (M : ℕ) (hM : 3 ≤ M) {B : ℝ → ℝ} (hB : IsCompactMixture B)
    {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) {H : ℝ → ℝ} (hH : IsTrialH H) {S : ℝ}
    (hS : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z) ≤ S)
    (hI : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    {β zb s₁ : ℝ} (hβ1 : 1 ≤ β) (hzb : 0 < zb) (hHzb : H zb = β * zb) (hs₁ : β * zb ≤ s₁)
    (hβH : 1 / H 0 ≤ β) (hβB : 2 + 2 * h * -deriv B 0 ≤ β) {r : ℝ} (hr : (β⁻¹) ^ 2 ≤ r) :
    ∃ (k : ℕ) (q mm : ℕ → ℝ) (lam : ℝ), IsKLevel k r q mm ∧ lam ≤ β ^ 3 ∧
      0 < β * μ * h + lam - dLev k (fun l => cLev (fun s => β ^ 2 * h * B s) r (q l)) mm 1 ∧
      Afull2 M (β * a / h) (β * μ * h) (fun s => β ^ 2 * h * B s) r k q mm lam
        ≤ Real.log (2 * Real.pi) + LamFn M (a / h) s₁ + 1
          + 2 * β * h * (2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + S) := by
  have hM0 : 0 < M := by omega
  have hβ0 : 0 < β := one_pos.trans_le hβ1
  have hb2 : 0 < (β⁻¹) ^ 2 := by positivity
  have hr0 : 0 < r := hb2.trans_le hr
  have hBt := isCompactMixture_const_mul hB (by positivity : (0 : ℝ) ≤ β ^ 2 * h)
  have ht : 0 < β * a / h := by positivity
  have hμ' : 0 < β * μ * h := by positivity
  set θ : ℝ := (β⁻¹) ^ 2 / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨k, q, mm, hk, hδ, hA⟩ := U6.exists_Afull2_le_parisiPfun M hM _ hBt ht hμ'
    (cut_nonneg r zb) (cut_lt hr0 hzb) (xTrial H β zb r)
    (xTrial_mono hH hβ0 hzb hHzb (r := r)) (xTrial_nonneg hH hβ0 (r := r))
    (xTrial_eq_one hβ0 (H := H) (zb := zb) (r := r)) hθ0
  set δ₀ := deltaLev k r q mm 0 with hδ₀
  set d₁ := dLev k (fun l => cLev (fun s => β ^ 2 * h * B s) r (q l)) mm 1 with hd₁
  refine ⟨k, q, mm, Kres M (β * a / h) δ₀ + d₁ - β * μ * h, hk, ?_, ?_, ?_⟩
  · -- `λ₀ ≤ 1/δ₀ + c_k ≤ 2β² + 2β²h|B'(0)| ≤ β³`
    have hzbβ : (β⁻¹) ^ 2 ≤ zb := by
      have h1 : H 0 ≤ H zb := H_ge hH hzb.le
      have h2 : 1 ≤ β * H 0 := by rwa [div_le_iff₀ hH.pos] at hβH
      have h3 : 1 ≤ β * (β * zb) := by nlinarith
      rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    have hx := integral_xTrial_ge hH hβ0 hzb hHzb hr0
    have hmin : (β⁻¹) ^ 2 ≤ min r zb := le_min hr hzbβ
    have hδlow : (β⁻¹) ^ 2 / 2 ≤ δ₀ := by
      rw [abs_le] at hδ
      linarith [hδ.1]
    have hδpos : 0 < δ₀ := U6.deltaLev_pos hk 0
    have hK : Kres M (β * a / h) δ₀ ≤ 2 * β ^ 2 := by
      refine (Kres_le_inv M hM0 ht.le hδpos).trans ?_
      rw [inv_le_iff_one_le_mul₀ hδpos]
      have : (β⁻¹) ^ 2 * β ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (by positivity)]
      nlinarith
    have hd : d₁ ≤ 2 * β ^ 2 * h * -deriv B 0 :=
      (dLev_one_le_cLev_top hBt hk).trans (cLev_scaled_le hB hh (le_of_lt hk.2.2.1))
    have hβ2 : 0 ≤ β ^ 2 := by positivity
    have : β ^ 2 * (2 + 2 * h * -deriv B 0) ≤ β ^ 2 * β := mul_le_mul_of_nonneg_left hβB hβ2
    nlinarith
  · -- `W₀ = K(δ₀) > 0`
    have := Kres_pos M hM0 ht.le (U6.deltaLev_pos hk 0)
    linarith
  · have hP := parisiPfun_trial_le M hM hB hh ha hH hS hI hβ0 hzb hHzb hs₁ hr0
    have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ1
    have hθ1 : θ ≤ 1 := by
      have : (β⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ1)
      linarith
    linarith

end U8

-- `hU7` is the probe statement of U7 (`P_U7_routeU_finite`), not yet in the tree (early start).
/-- **U8** (SD Prop 2.1#trial, (2.9), (2.10) with its substeps; `SD:s2-scalar-fe` by route-comparison):
SD (2.10) at zero temperature, for every finite family; the supremum over `q` is the hypothesis `hS`.
CONDITIONAL on U7: `hU7` is the probe statement of `P_U7_routeU_finite`, verbatim.

Proof: for `β ≥ β₁` the trial family `x_{β,r}` (`r ≥ β⁻²`) gives witnesses for U7's hypothesis with
`P = A + βh(2I + S)` (`U8.trial_witness`), so `β E max ≤ mM(|A| + βh(2I + S) + C₀(1 + log β))`; divide by
`β` and let `β → ∞` (`(1 + log β)/β → 0`). -/
theorem P_U8_periodic_parisi_upper_of
    (hU7 : ∀ (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
      {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (F : Finset (Fin M → Rd m)),
      ∃ C₀ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ P : ℝ,
        (∀ r : ℝ, (β⁻¹) ^ 2 ≤ r → ∃ (k : ℕ) (q mm : ℕ → ℝ) (lam : ℝ), IsKLevel k r q mm ∧ lam ≤ β ^ 3 ∧
            0 < β * μ * h + lam - dLev k (fun l => cLev (fun s => β ^ 2 * h * B s) r (q l)) mm 1 ∧
            Afull2 M (β * a / h) (β * μ * h) (fun s => β ^ 2 * h * B s) r k q mm lam ≤ 2 * P) →
        β * gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
          ≤ m * M * (max P 0 + C₀ * (1 + Real.log β)))
    (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
    {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (H : ℝ → ℝ) (hH : IsTrialH H) (S : ℝ)
    (hS : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z) ≤ S)
    (hI : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    (F : Finset (Fin M → Rd m)) :
    gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
      ≤ m * M * h * (2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + S) := by
  obtain ⟨C₀, β₀, hβ₀1, hU⟩ := hU7 m M hm hM B hB hh ha hμ F
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (Real.log (2 * Real.pi) + LamFn M (a / h) (H (H 0)) + 1) / 2 :=
    ⟨_, rfl⟩
  rw [← hIdef]
  have hc0 : (0 : ℝ) ≤ m * M := by positivity
  have hI0 : 0 ≤ I := by
    rw [hIdef]
    exact setIntegral_nonneg measurableSet_Ioi fun z hz =>
      mul_nonneg (U8.H_pos hH (le_of_lt hz)).le (hB.iteratedDeriv_two_nonneg _)
  have hS0 : 0 ≤ S := by simpa using hS 0 le_rfl
  have hIS : 0 ≤ 2 * I + S := by linarith
  set β₁ := max (max β₀ (H (H 0) / H 0)) (max (1 / H 0) (2 + 2 * h * -deriv B 0)) with hβ₁
  have key : ∀ β : ℝ, β₁ ≤ β → β * gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
      ≤ m * M * (|A| + β * h * (2 * I + S) + C₀ * (1 + Real.log β)) := by
    intro β hβ
    have hβ0' : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
    have hβs : H (H 0) / H 0 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
    have hβH : 1 / H 0 ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
    have hβB : 2 + 2 * h * -deriv B 0 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
    have hβ1 : 1 ≤ β := hβ₀1.trans hβ0'
    have hβ0 : 0 < β := one_pos.trans_le hβ1
    obtain ⟨zb, hzb, hHzb, hzs⟩ := U8.exists_cross hH hβ0 hβs
    have hP := hU β hβ0' (A + β * h * (2 * I + S)) fun r hr => by
      obtain ⟨k, q, mm, lam, hk, hl, hW, hAf⟩ :=
        U8.trial_witness M hM hB hh ha hμ hH hS hI hβ1 hzb hHzb hzs hβH hβB hr
      rw [← hIdef] at hAf
      exact ⟨k, q, mm, lam, hk, hl, hW, by linarith⟩
    have hmax : max (A + β * h * (2 * I + S)) 0 ≤ |A| + β * h * (2 * I + S) := by
      have : 0 ≤ β * h * (2 * I + S) := mul_nonneg (mul_nonneg hβ0.le hh.le) hIS
      exact max_le (by linarith [le_abs_self A]) (by linarith [abs_nonneg A])
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ hc0)
    linarith
  -- `β → ∞`
  have hlim : Tendsto (fun β : ℝ => (m * M : ℝ) * h * (2 * I + S) + (m * M : ℝ) * (|A| + C₀) * β⁻¹
      + (m * M : ℝ) * C₀ * (Real.log β / β)) atTop (𝓝 ((m * M : ℝ) * h * (2 * I + S))) := by
    have h1 : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := (tendsto_const_nhds (x := (m * M : ℝ) * h * (2 * I + S))).add
      ((h1.const_mul ((m * M : ℝ) * (|A| + C₀))).add (h2.const_mul ((m * M : ℝ) * C₀)))
    simpa only [mul_zero, add_zero, add_assoc] using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max β₁ 1)] with β hβ
  have hβ1 : 1 ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 < β := one_pos.trans_le hβ1
  have hk := key β ((le_max_left _ _).trans hβ)
  apply le_of_mul_le_mul_left _ hβ0
  have e : β * ((m * M : ℝ) * h * (2 * I + S) + (m * M : ℝ) * (|A| + C₀) * β⁻¹
      + (m * M : ℝ) * C₀ * (Real.log β / β))
      = m * M * (|A| + β * h * (2 * I + S) + C₀ * (1 + Real.log β)) := by
    field_simp
    ring
  rw [e]
  exact hk

end LFPPSmallDisorder
