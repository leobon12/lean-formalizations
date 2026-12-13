import LFPPSmallDisorder.Profile.Mixture
import LFPPSmallDisorder.Defs.Action
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# U11 — Evaluation for the LFPP covariance: SD (2.17)–(2.20) and the factor `m^{2/3}`

Packet P-LS-U11 of `planning/PACKETS-LS.md` (nodes `SD:s2.5-trial-feps`, `SD:eq2.17`, `SD:eq2.18`,
`SD:eq2.19#trial-value`, `SD:eq2.19`, `SD:eq2.20`, `SD:s2.6-m-gain#rescaling`, `SD:s2.6-m-gain#prop`,
`SD:s2.6-m-gain`; source SD §2.5–2.6, l. 422–480). The headline `P_U11_meanMaxAction_heat_le` of the probe
`planning/drafts/PLAN-LS/Probe.lean` is proved here in the early-start form `P_U11_meanMaxAction_heat_le_of`:
its only hypothesis `hU10` is U10's probe headline `P_U10_prop21`, verbatim (U10 is not in the tree yet).

**Method.**
* **The trial (`SD:s2.5-trial-feps`).** Instead of SD's piecewise `f_ε` we use the simpler trial
  `f(z) = √(z + ε²) + z` for `z ≥ 0` (`trialF_eq`). It is defined on all of `ℝ` as
  `f(z) = ε + ∫_0^z g` with the continuous slope `g(t) = (2√(max t 0 + ε²))⁻¹ + 1` (`trialG`), so it is `C¹`
  by the fundamental theorem of calculus, monotone and concave on `[0, ∞)` (`g ≥ 1`, `g` antitone) — the
  hypotheses `IsTrialH` (`isTrialH_of_hasDerivAt`, `isTrialH_scaled`). The leading terms of (2.17), (2.18) are
  the same as for SD's `f_ε`; only the constant changes, and the headline has `∃ c`.
* **SD (2.17)** (`integral_trialF_inv_sq_le`): `f(z)² ≥ (z + ε²)(z + 1)`, and
  `∫_0^∞ dz/((z + ε²)(z + 1)) = 2 log ε⁻¹ / (1 − ε²) ≤ 2 log ε⁻¹ + 1` (improper integral of an explicit
  derivative, `integral_Ioi_of_hasDerivAt_of_tendsto`; `log x ≤ x − 1`).
* **SD (2.18)** (`integral_trialF_Bpp_le`): `f(z) ≤ √z + ε + z` (`phiM`), SD (2.16) for `B_ε''` (U2,
  `P_U2_Beps_mixture`), Fubini on `(0, ∞) × (ε², 1]` (`integral_integral_swap`, integrability by
  `integrable_prod_iff'`) and the Gamma integrals `∫_0^∞ w^{a−1} e^{−w/u} dw = u^a Γ(a)` for `a = 3/2, 1, 2`
  (`Real.integral_rpow_mul_exp_neg_mul_Ioi`, `Γ(3/2) = √π/2`):
  `∫_0^∞ f(z) B_ε''(2z) dz ≤ (√(π/2)/4)(√π log ε⁻¹ + 4)`.
* **SD (2.19)–(2.20)** (`coef_eq_Cinf`): with `α = 2^{1/6}/π^{1/3} = (√2/π)^{1/3}` the leading coefficient
  `1/(4α²) + απ/(2√2)` equals `C∞ = 3π^{2/3}/2^{7/3}`.
* **SD §2.6, the factor `m^{2/3}`** (headline): U10 for `B = B_ε`, `a = 1` and the rescaled trial
  `Ĥ(z) = α m^{−1/3} f(mz)`; the change of variables `w = mz` (`integral_comp_mul_left_Ioi`) gives
  `m[(1/8)∫Ĥ⁻² + 2∫Ĥ(z) m B_ε''(2mz) dz] = m^{2/3}[(1/(8α²))∫f⁻² + 2α∫f B_ε''(2·)]`, and the constant is
  `c = m^{2/3}(1/(8α²) + 2α√(π/2))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LFPPSmallDisorder
namespace U11

def trialG (ε t : ℝ) : ℝ := (2 * Real.sqrt (max t 0 + ε ^ 2))⁻¹ + 1

def trialF (ε z : ℝ) : ℝ := ε + ∫ t in (0 : ℝ)..z, trialG ε t

variable {ε : ℝ}

lemma trialG_sqrt_pos (hε : 0 < ε) (t : ℝ) : 0 < Real.sqrt (max t 0 + ε ^ 2) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (le_max_right _ _) (pow_pos hε 2))

lemma trialG_continuous (hε : 0 < ε) : Continuous (trialG ε) := by
  unfold trialG
  refine Continuous.add (Continuous.inv₀ (by fun_prop) fun t => ?_) continuous_const
  exact (mul_pos two_pos (trialG_sqrt_pos hε t)).ne'

lemma trialG_antitone (hε : 0 < ε) : Antitone (trialG ε) := by
  intro a b hab
  unfold trialG
  have h := inv_anti₀ (mul_pos two_pos (trialG_sqrt_pos hε a))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_left (max_le_max_right 0 hab) _))
      zero_le_two)
  linarith

lemma one_le_trialG (hε : 0 < ε) (t : ℝ) : 1 ≤ trialG ε t := by
  unfold trialG
  have := inv_pos.2 (mul_pos two_pos (trialG_sqrt_pos hε t))
  linarith

lemma trialF_hasDerivAt (hε : 0 < ε) (z : ℝ) : HasDerivAt (trialF ε) (trialG ε z) z :=
  ((trialG_continuous hε).integral_hasStrictDerivAt 0 z).hasDerivAt.const_add ε

lemma trialF_zero : trialF ε 0 = ε := by simp [trialF]

lemma trialF_eq (hε : 0 < ε) {z : ℝ} (hz : 0 ≤ z) :
    trialF ε z = Real.sqrt (z + ε ^ 2) + z := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) z,
      HasDerivAt (fun t => Real.sqrt (t + ε ^ 2) + t) (trialG ε x) x := by
    intro x hx
    rw [uIcc_of_le hz] at hx
    have hpos : 0 < x + ε ^ 2 := by have := hx.1; positivity
    have h1 := (((hasDerivAt_id' x).add_const (ε ^ 2)).sqrt hpos.ne').add (hasDerivAt_id' x)
    refine h1.congr_deriv ?_
    simp only [trialG, max_eq_left hx.1]
    ring
  rw [trialF, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((trialG_continuous hε).intervalIntegrable _ _)]
  simp [Real.sqrt_sq hε.le]

lemma isTrialH_of_hasDerivAt {H g : ℝ → ℝ} (hd : ∀ z, HasDerivAt H (g z) z) (hg : Continuous g)
    (hanti : AntitoneOn g (Ici 0)) {l : ℝ} (hl : 0 < l) (hlg : ∀ z ∈ Ici (0 : ℝ), l ≤ g z)
    (h0 : 0 < H 0) : IsTrialH H := by
  have hdiff : Differentiable ℝ H := fun z => (hd z).differentiableAt
  have hder : deriv H = g := funext fun z => (hd z).deriv
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  refine ⟨contDiff_one_iff_deriv.2 ⟨hdiff, by rw [hder]; exact hg⟩, ?_, ?_, h0,
    ⟨l, hl, fun z hz => by rw [hder]; exact hlg z hz⟩⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun z hz => ?_)
    rw [hder]
    rw [hint] at hz
    exact hl.le.trans (hlg z (mem_Ici.2 (le_of_lt (mem_Ioi.1 hz))))
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [hder, hint]
    exact hanti.mono Ioi_subset_Ici_self

/-- The scaled trial `Ĥ(z) = κ f_ε(μ z)` satisfies the hypotheses of SD Proposition 2.1. -/
lemma isTrialH_scaled (hε : 0 < ε) {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    IsTrialH (fun z => κ * trialF ε (μ * z)) := by
  have hd : ∀ z, HasDerivAt (fun z => κ * trialF ε (μ * z)) (κ * (trialG ε (μ * z) * μ)) z := by
    intro z
    have h := (trialF_hasDerivAt hε (μ * z)).comp z ((hasDerivAt_id' z).const_mul μ)
    simpa using h.const_mul κ
  refine isTrialH_of_hasDerivAt hd (by have := trialG_continuous hε; fun_prop) ?_
    (mul_pos hκ (mul_pos one_pos hμ)) ?_ (by simpa [trialF_zero] using mul_pos hκ hε)
  · intro a _ b _ hab
    have := trialG_antitone hε (mul_le_mul_of_nonneg_left hab hμ.le)
    have := mul_le_mul_of_nonneg_right this hμ.le
    exact mul_le_mul_of_nonneg_left this hκ.le
  · intro z _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (one_le_trialG hε _) hμ.le) hκ.le


/-! ## SD (2.17): `∫ f⁻² ≤ 2 log ε⁻¹ + 1` -/

lemma trialF_pos (hε : 0 < ε) {z : ℝ} (hz : 0 ≤ z) : 0 < trialF ε z := by
  rw [trialF_eq hε hz]
  have : 0 < Real.sqrt (z + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  linarith

lemma trialF_sq_ge (hε : ε ∈ Ioo (0 : ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    (z + ε ^ 2) * (z + 1) ≤ trialF ε z ^ 2 := by
  rw [trialF_eq hε.1 hz]
  have hs : 0 ≤ z + ε ^ 2 := by positivity
  have hsq := Real.sq_sqrt hs
  have hge : ε ≤ Real.sqrt (z + ε ^ 2) :=
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.1.le).symm
      _ ≤ Real.sqrt (z + ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hε2 : ε ^ 2 ≤ 2 * ε := by nlinarith [hε.1, hε.2]
  nlinarith [mul_nonneg hz (sub_nonneg.2 (hε2.trans (mul_le_mul_of_nonneg_left hge zero_le_two)))]

/-- The majorant `(1 − ε²)⁻¹ ((z + ε²)⁻¹ − (z + 1)⁻¹) = ((z + ε²)(z + 1))⁻¹`. -/
def majI (ε z : ℝ) : ℝ := (1 - ε ^ 2)⁻¹ * ((z + ε ^ 2)⁻¹ - (z + 1)⁻¹)

/-- Its primitive. -/
def primI (ε z : ℝ) : ℝ := (1 - ε ^ 2)⁻¹ * (Real.log (z + ε ^ 2) - Real.log (z + 1))

lemma majI_eq (hε : ε ∈ Ioo (0 : ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    majI ε z = ((z + ε ^ 2) * (z + 1))⁻¹ := by
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
  have h2 : 0 < z + ε ^ 2 := by have := hε.1; positivity
  have h3 : 0 < z + 1 := by linarith
  unfold majI
  field_simp
  ring

lemma primI_hasDerivAt (hε : ε ∈ Ioo (0 : ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (primI ε) (majI ε z) z := by
  have h2 : 0 < z + ε ^ 2 := by have := hε.1; positivity
  have h3 : 0 < z + 1 := by linarith
  have h := ((((hasDerivAt_id' z).add_const (ε ^ 2)).log h2.ne').sub
    (((hasDerivAt_id' z).add_const 1).log h3.ne')).const_mul ((1 - ε ^ 2)⁻¹)
  refine h.congr_deriv ?_
  simp [majI, one_div]

lemma primI_tendsto (ε : ℝ) : Tendsto (primI ε) atTop (𝓝 0) := by
  have h := ((Real.tendsto_log_comp_add_sub_log (ε ^ 2)).sub
    (Real.tendsto_log_comp_add_sub_log 1)).const_mul ((1 - ε ^ 2)⁻¹)
  rw [sub_zero, mul_zero] at h
  refine h.congr fun z => ?_
  simp only [primI]
  ring

lemma majI_nonneg (hε : ε ∈ Ioo (0 : ℝ) 1) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ majI ε z := by
  rw [majI_eq hε hz]
  have := hε.1
  positivity

lemma integrableOn_majI (hε : ε ∈ Ioo (0 : ℝ) 1) : IntegrableOn (majI ε) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (primI_hasDerivAt hε le_rfl).continuousAt.continuousWithinAt
    (fun _ hz => primI_hasDerivAt hε (le_of_lt hz)) (fun _ hz => majI_nonneg hε (le_of_lt hz))
    (primI_tendsto ε)

lemma integral_majI (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ z in Ioi (0 : ℝ), majI ε z = 2 * Real.log ε⁻¹ / (1 - ε ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (primI_hasDerivAt hε le_rfl).continuousAt.continuousWithinAt
    (fun z hz => primI_hasDerivAt hε (le_of_lt hz)) (integrableOn_majI hε) (primI_tendsto ε)]
  simp only [primI, zero_add, Real.log_one, sub_zero, Real.log_inv, Real.log_pow]
  push_cast
  ring

lemma log_inv_le (hε : ε ∈ Ioo (0 : ℝ) 1) : 2 * Real.log ε⁻¹ * ε ^ 2 ≤ 1 - ε ^ 2 := by
  have h0 : 0 < ε ^ 2 := pow_pos hε.1 2
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv, Real.log_pow] at h
  rw [Real.log_inv]
  have h' : -(2 * Real.log ε) * ε ^ 2 ≤ ((ε ^ 2)⁻¹ - 1) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (by push_cast at h; linarith) h0.le
  rw [sub_mul, inv_mul_cancel₀ h0.ne'] at h'
  linarith

lemma trialF_inv_sq_le (hε : ε ∈ Ioo (0 : ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    (trialF ε z)⁻¹ ^ 2 ≤ majI ε z := by
  rw [majI_eq hε hz, inv_pow]
  have h2 : 0 < z + ε ^ 2 := by have := hε.1; positivity
  exact inv_anti₀ (by positivity) (trialF_sq_ge hε hz)

lemma trialF_continuous (hε : 0 < ε) : Continuous (trialF ε) :=
  continuous_iff_continuousAt.2 fun z => (trialF_hasDerivAt hε z).continuousAt

lemma integrableOn_trialF_inv_sq (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z => (trialF ε z)⁻¹ ^ 2) (Ioi 0) := by
  refine (integrableOn_majI hε).mono' ?_ ?_
  · exact ((trialF_continuous hε.1).measurable.inv.pow_const 2).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact trialF_inv_sq_le hε (le_of_lt hz)

/-- **SD (2.17)** (in the form used): `∫_0^∞ f_ε⁻² ≤ 2 log ε⁻¹ + 1`. -/
lemma integral_trialF_inv_sq_le (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ z in Ioi (0 : ℝ), (trialF ε z)⁻¹ ^ 2 ≤ 2 * Real.log ε⁻¹ + 1 := by
  refine (setIntegral_mono_on (integrableOn_trialF_inv_sq hε) (integrableOn_majI hε)
    measurableSet_Ioi fun z hz => trialF_inv_sq_le hε (le_of_lt hz)).trans ?_
  rw [integral_majI hε]
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
  rw [div_le_iff₀ h1]
  nlinarith [log_inv_le hε]


/-! ## SD (2.18): Tonelli -/

/-- The majorant `√w + ε + w ≥ f_ε(w)`. -/
def phiM (ε w : ℝ) : ℝ := Real.sqrt w + ε + w

lemma trialF_le_phiM (hε : 0 < ε) {w : ℝ} (hw : 0 ≤ w) : trialF ε w ≤ phiM ε w := by
  rw [trialF_eq hε hw, phiM]
  have h : Real.sqrt (w + ε ^ 2) ≤ Real.sqrt w + ε := by
    calc Real.sqrt (w + ε ^ 2) ≤ Real.sqrt ((Real.sqrt w + ε) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
      _ = Real.sqrt w + ε := Real.sqrt_sq (by positivity)
  linarith

lemma integrableOn_rpow_exp {s r : ℝ} (hs : -1 < s) (hr : 0 < r) :
    IntegrableOn (fun w : ℝ => w ^ s * Real.exp (-(r * w))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hr).congr_fun (fun w _ => ?_)
    measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma integral_rpow_exp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ w in Ioi (0 : ℝ), w ^ (a - 1) * Real.exp (-(r * w)) = (1 / r) ^ a * Real.Gamma a :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr

lemma Gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

lemma phiM_exp_split (u w : ℝ) : phiM ε w * Real.exp (-(u⁻¹ * w)) =
    (w ^ (1 / 2 : ℝ) * Real.exp (-(u⁻¹ * w)) + ε * (w ^ (0 : ℝ) * Real.exp (-(u⁻¹ * w))))
      + w ^ (1 : ℝ) * Real.exp (-(u⁻¹ * w)) := by
  simp only [phiM, Real.rpow_zero, Real.rpow_one, Real.sqrt_eq_rpow]
  ring

lemma integrableOn_phiM_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun w => phiM ε w * Real.exp (-(u⁻¹ * w))) (Ioi 0) := by
  have hr : 0 < u⁻¹ := inv_pos.2 hu
  have h1 := integrableOn_rpow_exp (s := 1 / 2) (by norm_num) hr
  have h0 : IntegrableOn (fun w : ℝ => ε * (w ^ (0 : ℝ) * Real.exp (-(u⁻¹ * w)))) (Ioi 0) :=
    (integrableOn_rpow_exp (s := 0) (by norm_num) hr).const_mul ε
  have h2 := integrableOn_rpow_exp (s := 1) (by norm_num) hr
  have h01 : IntegrableOn (fun w : ℝ => w ^ (1 / 2 : ℝ) * Real.exp (-(u⁻¹ * w)) +
      ε * (w ^ (0 : ℝ) * Real.exp (-(u⁻¹ * w)))) (Ioi 0) := h1.add h0
  have h012 : IntegrableOn (fun w : ℝ => (w ^ (1 / 2 : ℝ) * Real.exp (-(u⁻¹ * w)) +
      ε * (w ^ (0 : ℝ) * Real.exp (-(u⁻¹ * w)))) + w ^ (1 : ℝ) * Real.exp (-(u⁻¹ * w))) (Ioi 0) :=
    h01.add h2
  exact h012.congr_fun (fun w _ => (phiM_exp_split u w).symm) measurableSet_Ioi

lemma integral_phiM_exp {u : ℝ} (hu : 0 < u) :
    ∫ w in Ioi (0 : ℝ), phiM ε w * Real.exp (-(u⁻¹ * w)) =
      Real.sqrt Real.pi / 2 * u ^ (3 / 2 : ℝ) + ε * u + u ^ 2 := by
  have hr : 0 < u⁻¹ := inv_pos.2 hu
  have h1 := integrableOn_rpow_exp (s := 1 / 2) (by norm_num) hr
  have h0 : IntegrableOn (fun w : ℝ => ε * (w ^ (0 : ℝ) * Real.exp (-(u⁻¹ * w)))) (Ioi 0) :=
    (integrableOn_rpow_exp (s := 0) (by norm_num) hr).const_mul ε
  have h2 := integrableOn_rpow_exp (s := 1) (by norm_num) hr
  have h01 : IntegrableOn (fun w : ℝ => w ^ (1 / 2 : ℝ) * Real.exp (-(u⁻¹ * w)) +
      ε * (w ^ (0 : ℝ) * Real.exp (-(u⁻¹ * w)))) (Ioi 0) := h1.add h0
  simp_rw [phiM_exp_split u]
  rw [integral_add h01 h2, integral_add h1 h0, integral_const_mul]
  have g1 := integral_rpow_exp (a := 3 / 2) (by norm_num) hr
  have g0 := integral_rpow_exp (a := 1) (by norm_num) hr
  have g2 := integral_rpow_exp (a := 2) (by norm_num) hr
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at g1
  rw [show (1 : ℝ) - 1 = 0 by norm_num] at g0
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at g2
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [g1, g0, g2, Gamma_three_halves, Real.Gamma_one, hG2, one_div, inv_inv,
    Real.rpow_one, Real.rpow_two]
  ring

/-- The Tonelli kernel `φ(w) u^{-5/2} e^{-w/u}`. -/
def kerT (ε w u : ℝ) : ℝ := phiM ε w * (u ^ (-(5 / 2 : ℝ)) * Real.exp (-(2 * w) / (2 * u)))

/-- The inner integral after Tonelli, `∫_0^∞ kerT dw`. -/
def psiT (ε u : ℝ) : ℝ :=
  Real.sqrt Real.pi / 2 * u⁻¹ + ε * u ^ (-(3 / 2 : ℝ)) + u ^ (-(1 / 2 : ℝ))

lemma kerT_eq {w u : ℝ} (hu : 0 < u) :
    kerT ε w u = u ^ (-(5 / 2 : ℝ)) * (phiM ε w * Real.exp (-(u⁻¹ * w))) := by
  unfold kerT
  rw [show -(2 * w) / (2 * u) = -(u⁻¹ * w) by field_simp]
  ring

lemma integral_kerT {u : ℝ} (hu : 0 < u) :
    ∫ w in Ioi (0 : ℝ), kerT ε w u = psiT ε u := by
  simp_rw [kerT_eq hu]
  rw [integral_const_mul, integral_phiM_exp hu, psiT]
  have e1 : u ^ (-(5 / 2 : ℝ)) * u ^ (3 / 2 : ℝ) = u⁻¹ := by
    rw [← Real.rpow_add hu]; norm_num [Real.rpow_neg_one]
  have e2 : u ^ (-(5 / 2 : ℝ)) * u = u ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add_one hu.ne']; norm_num
  have e3 : u ^ (-(5 / 2 : ℝ)) * u ^ 2 = u ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add_natCast hu.ne']; norm_num
  linear_combination (Real.sqrt Real.pi / 2) * e1 + ε * e2 + e3

lemma integrableOn_kerT {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun w => kerT ε w u) (Ioi 0) := by
  exact IntegrableOn.congr_fun ((integrableOn_phiM_exp (ε := ε) hu).const_mul (u ^ (-(5 / 2 : ℝ))))
    (fun w _ => (kerT_eq hu).symm) measurableSet_Ioi

lemma kerT_nonneg (hε : 0 < ε) {w u : ℝ} (hw : 0 ≤ w) (hu : 0 < u) : 0 ≤ kerT ε w u := by
  unfold kerT phiM
  have := Real.sqrt_nonneg w
  have := Real.rpow_pos_of_pos hu (-(5 / 2 : ℝ))
  positivity

lemma psiT_continuousOn (hε : ε ∈ Ioo (0 : ℝ) 1) : ContinuousOn (psiT ε) (Icc (ε ^ 2) 1) := by
  have hne : ∀ u ∈ Icc (ε ^ 2) 1, u ≠ 0 := fun u hu => (lt_of_lt_of_le (pow_pos hε.1 2) hu.1).ne'
  unfold psiT
  refine ((continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => hne u hu)).add
    (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu => Or.inl (hne u hu)))).add
    (continuousOn_id.rpow_const fun u hu => Or.inl (hne u hu))

lemma kerT_measurable : Measurable (Function.uncurry (kerT ε)) := by
  unfold kerT phiM
  fun_prop

lemma integrable_kerT (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Integrable (Function.uncurry (kerT ε))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (ε ^ 2) 1))) := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε.1 2
  rw [integrable_prod_iff' kerT_measurable.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact integrableOn_kerT (hε2.trans hu.1)
  · have hint : IntegrableOn (psiT ε) (Ioc (ε ^ 2) 1) :=
      ((psiT_continuousOn hε).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine hint.congr_fun (fun u hu => ?_) measurableSet_Ioc
    have hu0 : 0 < u := hε2.trans hu.1
    simp only [Function.uncurry_apply_pair]
    rw [← integral_kerT hu0]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    exact (Real.norm_of_nonneg (kerT_nonneg hε.1 (le_of_lt hw) hu0)).symm


lemma phiM_Bpp_eq (hε : ε ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    phiM ε w * Bpp ε (2 * w) =
      Real.sqrt (Real.pi / 2) / 4 * ∫ u in Ioc (ε ^ 2) 1, kerT ε w u := by
  have hε2 := bepsMix_eps_sq hε
  simp only [Bpp, kerT]
  rw [intervalIntegral.integral_of_le hε2.2, integral_const_mul]
  ring

lemma integrableOn_phiM_Bpp (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun w => phiM ε w * Bpp ε (2 * w)) (Ioi 0) := by
  have h := (integrable_kerT hε).integral_prod_left
  refine IntegrableOn.congr_fun (h.const_mul (Real.sqrt (Real.pi / 2) / 4)) (fun w _ => ?_)
    measurableSet_Ioi
  rw [phiM_Bpp_eq hε]
  rfl

lemma integral_phiM_Bpp (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ w in Ioi (0 : ℝ), phiM ε w * Bpp ε (2 * w) =
      Real.sqrt (Real.pi / 2) / 4 * ∫ u in Ioc (ε ^ 2) 1, psiT ε u := by
  simp_rw [phiM_Bpp_eq hε]
  rw [integral_const_mul, integral_integral_swap (integrable_kerT hε)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
    integral_kerT ((pow_pos hε.1 2).trans hu.1)

lemma integral_psiT_le (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ u in Ioc (ε ^ 2) 1, psiT ε u ≤ Real.sqrt Real.pi * Real.log ε⁻¹ + 4 := by
  have hε2 := bepsMix_eps_sq hε
  rw [← intervalIntegral.integral_of_le hε2.2]
  have hne : (0 : ℝ) ∉ uIcc (ε ^ 2) 1 := by
    rw [uIcc_of_le hε2.2]
    exact fun h => lt_irrefl (0 : ℝ) (hε2.1.trans_le h.1)
  have hsq : ∀ z : ℝ, (ε ^ 2) ^ z = ε ^ (2 * z) := fun z => by
    rw [← Real.rpow_natCast_mul hε.1.le]; norm_num
  have A : IntervalIntegrable (fun u : ℝ => Real.sqrt Real.pi / 2 * u⁻¹) volume (ε ^ 2) 1 :=
    (intervalIntegral.intervalIntegrable_inv (fun x hx h0 => hne (h0 ▸ hx))
      continuousOn_id).const_mul _
  have B : IntervalIntegrable (fun u : ℝ => ε * u ^ (-(3 / 2 : ℝ))) volume (ε ^ 2) 1 :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hne)).const_mul _
  have C : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (ε ^ 2) 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have AB : IntervalIntegrable (fun u : ℝ => Real.sqrt Real.pi / 2 * u⁻¹ +
      ε * u ^ (-(3 / 2 : ℝ))) volume (ε ^ 2) 1 := A.add B
  have i1 : ∫ u in ε ^ 2..1, u⁻¹ = 2 * Real.log ε⁻¹ := by
    rw [integral_inv_of_pos hε2.1 one_pos, one_div, Real.log_inv, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have i2 : ∫ u in ε ^ 2..1, u ^ (-(3 / 2 : ℝ)) = 2 * ε⁻¹ - 2 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hne⟩), Real.one_rpow, hsq]
    norm_num [Real.rpow_neg_one]
    ring
  have i3 : ∫ u in ε ^ 2..1, u ^ (-(1 / 2 : ℝ)) = 2 - 2 * ε := by
    rw [integral_rpow (Or.inl (by norm_num)), Real.one_rpow, hsq]
    norm_num
    ring
  unfold psiT
  rw [intervalIntegral.integral_add AB C, intervalIntegral.integral_add A B,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2, i3]
  have e : ε * (2 * ε⁻¹ - 2) = 2 - 2 * ε := by
    have h0 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.1.ne'
    linear_combination 2 * h0
  rw [e]
  have := hε.1
  nlinarith

lemma Bpp_continuous (hε : ε ∈ Ioo (0 : ℝ) 1) : Continuous (Bpp ε) := by
  have h := P_U2_Beps_mixture hε
  have e : Bpp ε = iteratedDeriv 2 (Beps ε) := funext fun s => (h.2 s).symm
  rw [e]
  exact (h.1.differentiable_iteratedDeriv 2).continuous

lemma Bpp_nonneg (hε : ε ∈ Ioo (0 : ℝ) 1) (s : ℝ) : 0 ≤ Bpp ε s := by
  have h := P_U2_Beps_mixture hε
  rw [← h.2 s]
  exact h.1.iteratedDeriv_two_nonneg s

lemma integrableOn_trialF_Bpp (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun w => trialF ε w * Bpp ε (2 * w)) (Ioi 0) := by
  refine (integrableOn_phiM_Bpp hε).mono' ?_ ?_
  · exact ((trialF_continuous hε.1).mul
      ((Bpp_continuous hε).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun w hw => ?_)
    have hw0 : 0 ≤ w := le_of_lt hw
    rw [Real.norm_of_nonneg (mul_nonneg (trialF_pos hε.1 hw0).le (Bpp_nonneg hε _))]
    exact mul_le_mul_of_nonneg_right (trialF_le_phiM hε.1 hw0) (Bpp_nonneg hε _)

/-- **SD (2.18)** (in the form used): `∫_0^∞ f_ε(z) B_ε''(2z) dz ≤ (√(π/2)/4)(√π log ε⁻¹ + 4)`. -/
lemma integral_trialF_Bpp_le (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ w in Ioi (0 : ℝ), trialF ε w * Bpp ε (2 * w) ≤
      Real.sqrt (Real.pi / 2) / 4 * (Real.sqrt Real.pi * Real.log ε⁻¹ + 4) := by
  refine (setIntegral_mono_on (integrableOn_trialF_Bpp hε) (integrableOn_phiM_Bpp hε)
    measurableSet_Ioi fun w hw => mul_le_mul_of_nonneg_right
      (trialF_le_phiM hε.1 (le_of_lt hw)) (Bpp_nonneg hε _)).trans ?_
  rw [integral_phiM_Bpp hε]
  exact mul_le_mul_of_nonneg_left (integral_psiT_le hε) (by positivity)


/-! ## SD (2.19)–(2.20): the optimal `α` -/

/-- At `α = 2^{1/6}/π^{1/3} = (√2/π)^{1/3}` the leading coefficient `1/(4α²) + απ/(2√2)` of
SD (2.19) equals `C∞` (SD (2.20)). -/
lemma coef_eq_Cinf :
    1 / (4 * (2 ^ (1 / 6 : ℝ) / Real.pi ^ (1 / 3 : ℝ)) ^ 2) +
      (2 ^ (1 / 6 : ℝ) / Real.pi ^ (1 / 3 : ℝ)) *
        (Real.sqrt (Real.pi / 2) * Real.sqrt Real.pi / 2) = Cinf := by
  have hsp : Real.sqrt (Real.pi / 2) * Real.sqrt Real.pi = Real.pi / Real.sqrt 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, div_mul_eq_mul_div, Real.mul_self_sqrt Real.pi_pos.le]
  have hs2 : Real.sqrt 2 = (2 ^ (1 / 6 : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hp3 : (Real.pi ^ (1 / 3 : ℝ)) ^ 3 = Real.pi := by
    rw [← Real.rpow_mul_natCast Real.pi_pos.le]
    norm_num
  have hC : Cinf = 3 * (Real.pi ^ (1 / 3 : ℝ)) ^ 2 / (2 ^ (1 / 6 : ℝ)) ^ 14 := by
    unfold Cinf
    rw [← Real.rpow_mul_natCast Real.pi_pos.le, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsp, hs2, hC]
  have hq0 : 0 < (2 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hp0 : 0 < Real.pi ^ (1 / 3 : ℝ) := by positivity
  have hq6 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  generalize (2 : ℝ) ^ (1 / 6 : ℝ) = q at hq0 hq6 ⊢
  generalize Real.pi ^ (1 / 3 : ℝ) = p at hp0 hp3 ⊢
  rw [← hp3]
  have hq14 : q ^ 14 = 4 * q ^ 2 := by
    have : q ^ 14 = (q ^ 6) ^ 2 * q ^ 2 := by ring
    rw [this, hq6]
    norm_num
  rw [hq14]
  field_simp
  ring

end U11

open U11 in
/-- **U11** (`SD:eq2.17`–`SD:eq2.20`, `SD:s2.6-m-gain`), early-start form: U10's probe headline
`P_U10_prop21` as the hypothesis `hU10`. -/
theorem P_U11_meanMaxAction_heat_le_of
    (hU10 : ∀ (m : ℕ) (hm : 1 ≤ m) (B : ℝ → ℝ) (hB : IsCompactMixture B) {a : ℝ} (ha : 0 < a)
      (H : ℝ → ℝ) (hH : IsTrialH H)
      (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
      (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (m * (2 * z))) (Set.Ioi 0)),
      meanMaxAction m a (fun x => B (‖x‖ ^ 2))
        ≤ ((m * ((8 * a)⁻¹ * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
            + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z))))) : ℝ) : EReal))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction m 1 (heatLineCov m ε) ≤ ((((m : ℝ) ^ (2 / 3 : ℝ) * Cinf) * Real.log ε⁻¹ + c : ℝ) : EReal) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (m : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.rpow_pos_of_pos hm0 _
  have hms : (m : ℝ) = s ^ 3 := by
    rw [hs, ← Real.rpow_mul_natCast hm0.le]; norm_num
  have hm23 : (m : ℝ) ^ (2 / 3 : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_mul_natCast hm0.le]; norm_num
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 ^ (1 / 6 : ℝ) / Real.pi ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hcoef := coef_eq_Cinf
  rw [← hα] at hcoef
  refine ⟨s ^ 2 * (1 / (8 * α ^ 2) + 2 * α * Real.sqrt (Real.pi / 2)), fun ε hε => ?_⟩
  obtain ⟨hB, hB2⟩ := P_U2_Beps_mixture hε
  have hκ0 : 0 < α / s := div_pos hα0 hs0
  have hH := isTrialH_scaled hε.1 hκ0 hm0
  have c1 := integral_comp_mul_left_Ioi (fun w => (trialF ε w)⁻¹ ^ 2) 0 hm0
  have c2 := integral_comp_mul_left_Ioi (fun w => trialF ε w * Bpp ε (2 * w)) 0 hm0
  rw [mul_zero, smul_eq_mul] at c1 c2
  have hI1 : IntegrableOn (fun z => ((α / s * trialF ε (m * z))⁻¹) ^ 2) (Ioi 0) := by
    have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun w => (trialF ε w)⁻¹ ^ 2) 0 hm0).2
      (by rw [mul_zero]; exact integrableOn_trialF_inv_sq hε)
    exact IntegrableOn.congr_fun (h1.const_mul ((α / s)⁻¹ ^ 2)) (fun z _ => by ring)
      measurableSet_Ioi
  have hI2 : IntegrableOn (fun z => α / s * trialF ε (m * z) * iteratedDeriv 2 (Beps ε) (m * (2 * z)))
      (Ioi 0) := by
    have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun w => trialF ε w * Bpp ε (2 * w)) 0 hm0).2
      (by rw [mul_zero]; exact integrableOn_trialF_Bpp hε)
    refine IntegrableOn.congr_fun (h2.const_mul (α / s)) (fun z _ => ?_) measurableSet_Ioi
    rw [hB2, show (m : ℝ) * (2 * z) = 2 * (m * z) by ring]
    ring
  have h := hU10 m hm (Beps ε) hB one_pos (fun z => α / s * trialF ε (m * z)) hH hI1 hI2
  beta_reduce at h
  refine le_trans h (EReal.coe_le_coe_iff.2 ?_)
  have e1 : ∫ z in Ioi (0 : ℝ), ((α / s * trialF ε (m * z))⁻¹) ^ 2 =
      (α / s)⁻¹ ^ 2 * ((m : ℝ)⁻¹ * ∫ w in Ioi (0 : ℝ), (trialF ε w)⁻¹ ^ 2) := by
    calc ∫ z in Ioi (0 : ℝ), ((α / s * trialF ε (m * z))⁻¹) ^ 2
        = ∫ z in Ioi (0 : ℝ), (α / s)⁻¹ ^ 2 * (trialF ε (m * z))⁻¹ ^ 2 := by
          congr 1; ext z; ring
      _ = _ := by rw [integral_const_mul, c1]
  have e2 : ∫ z in Ioi (0 : ℝ), α / s * trialF ε (m * z) * (m * iteratedDeriv 2 (Beps ε) (m * (2 * z))) =
      α / s * ∫ w in Ioi (0 : ℝ), trialF ε w * Bpp ε (2 * w) := by
    calc ∫ z in Ioi (0 : ℝ), α / s * trialF ε (m * z) * (m * iteratedDeriv 2 (Beps ε) (m * (2 * z)))
        = ∫ z in Ioi (0 : ℝ), (α / s * m) * (trialF ε (m * z) * Bpp ε (2 * (m * z))) := by
          congr 1; ext z
          rw [hB2, show (m : ℝ) * (2 * z) = 2 * (m * z) by ring]
          ring
      _ = (α / s * m) * ((m : ℝ)⁻¹ * ∫ w in Ioi (0 : ℝ), trialF ε w * Bpp ε (2 * w)) := by
          rw [integral_const_mul, c2]
      _ = _ := by field_simp
  rw [e1, e2, hm23]
  have I1 := integral_trialF_inv_sq_le hε
  have I2 := integral_trialF_Bpp_le hε
  generalize (∫ w in Ioi (0 : ℝ), (trialF ε w)⁻¹ ^ 2) = J1 at I1 ⊢
  generalize (∫ w in Ioi (0 : ℝ), trialF ε w * Bpp ε (2 * w)) = J2 at I2 ⊢
  have key : (m : ℝ) * ((8 * 1)⁻¹ * ((α / s)⁻¹ ^ 2 * ((m : ℝ)⁻¹ * J1)) + 2 * (α / s * J2)) =
      s ^ 2 * (J1 / (8 * α ^ 2) + 2 * α * J2) := by
    rw [hms]; field_simp
  rw [key]
  have hb : J1 / (8 * α ^ 2) + 2 * α * J2 ≤ (2 * Real.log ε⁻¹ + 1) / (8 * α ^ 2) +
      2 * α * (Real.sqrt (Real.pi / 2) / 4 * (Real.sqrt Real.pi * Real.log ε⁻¹ + 4)) := by
    gcongr
  calc s ^ 2 * (J1 / (8 * α ^ 2) + 2 * α * J2)
      ≤ s ^ 2 * ((2 * Real.log ε⁻¹ + 1) / (8 * α ^ 2) +
          2 * α * (Real.sqrt (Real.pi / 2) / 4 * (Real.sqrt Real.pi * Real.log ε⁻¹ + 4))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = s ^ 2 * Cinf * Real.log ε⁻¹ + s ^ 2 * (1 / (8 * α ^ 2) + 2 * α * Real.sqrt (Real.pi / 2)) := by
        rw [← hcoef]; ring

end LFPPSmallDisorder
