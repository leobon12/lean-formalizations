import MinkowskiContent.Field.Kernel
import MinkowskiContent.Field.Defs
import ConformalDimension.Chaos.BandKernel

/-!
# Profiles of the coarse field: definitions (blueprint C §C.12.0, §C.12.P; packet MC-5)

Source: [MC] §12 (pp. 32–35), blueprint `blueprint/C.md` §C.12.P–§C.12.M. The coarse field is ConformalDimension's band
field `X_t = bandField P W t` (MA-1's `coarseC`), log-time `t`, Euclidean scale `e^{-t}`.

* `PBall d ρ`: the profile domain `U = B̄(0, ρ)` as a (compact) type; profiles are elements of `C(U, ℝ)` with the sup
  norm `‖·‖`; `ballProj`/`extendP`: the radial retraction onto `U` and the induced extension `C(U) → C(ℝ^d)` (so that a
  profile can be added to a distribution with `addFun`, part A §A13.4).
* `prof P W ρ t x`: **`g_{t,x}(z) = X_t(x + e^{-t} z) − X_t(x)`**; `winIncr P W L t x = X_t(x) − X_{t−L}(x)`
  (**`B_L(t,x)`**); `winProf P W ρ L t x`: **the window `g^{[L]}_{t,x}`** (the profile of `X_t − X_{t−L}`);
  `pastProf P W ρ L t x`: **the omitted past `R_{t,L,x}`** (the profile of `X_{t−L}` at the scale `e^{-t}`);
  `prof = winProf + pastProf` (`prof_eq_add`).
* `meanT t z = G_t(e^{-t} z) − t = ∫_0^t (k(e^{-v} z) − 1) dv` (**`m_t`**, the tilt mean of the profile,
  `meanT_eq_integral`), `meanStar z = ∫_0^∞ (k(e^{-v} z) − 1) dv` (**`m_*`**); `|m_t − m_L| ≤ C|z|² e^{−2L}/2`,
  `|m_* − m_L| ≤ C|z|² e^{−2L}/2` (`kkC d` = the constant of the quadratic kernel bound (3.1)).
* `ProfChar ν φ γ η κ C r`: the hypotheses **(12.1)–(12.2)** at exponent `r` for a characteristic
  `φ(u, g, z)` against a mark law `ν`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField bandT bandG)
open ConformalDimension.Field (kk)

namespace MinkowskiContent.Profile

variable {d : ℕ}

/-! ## The profile domain -/

/-- The profile domain `U = B̄(0, ρ)` as a type (compact; `C(U, ℝ)` carries the sup norm). -/
abbrev PBall (d : ℕ) (ρ : ℝ) : Type := closedBall (0 : Rd d) ρ

theorem norm_pball_le {ρ : ℝ} (z : PBall d ρ) : ‖(z : Rd d)‖ ≤ ρ := mem_closedBall_zero_iff.1 z.2

/-- The radial retraction of `ℝ^d` onto `B̄(0, ρ)`: `z ↦ (ρ / max ρ ‖z‖) • z`. -/
def ballProj (ρ : ℝ) (z : Rd d) : Rd d := (ρ / max ρ ‖z‖) • z

theorem continuous_ballProj {ρ : ℝ} (hρ : 0 < ρ) : Continuous (ballProj (d := d) ρ) := by
  unfold ballProj
  refine Continuous.smul (continuous_const.div (continuous_const.max continuous_norm) fun z => ?_) continuous_id
  exact (lt_of_lt_of_le hρ (le_max_left _ _)).ne'

theorem ballProj_mem {ρ : ℝ} (hρ : 0 < ρ) (z : Rd d) : ballProj ρ z ∈ closedBall (0 : Rd d) ρ := by
  have hm : 0 < max ρ ‖z‖ := lt_of_lt_of_le hρ (le_max_left _ _)
  rw [mem_closedBall_zero_iff, ballProj, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hm.le),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

theorem ballProj_of_mem {ρ : ℝ} (hρ : 0 < ρ) {z : Rd d} (hz : z ∈ closedBall (0 : Rd d) ρ) :
    ballProj ρ z = z := by
  rw [mem_closedBall_zero_iff] at hz
  rw [ballProj, max_eq_left hz, div_self hρ.ne', one_smul]

/-- The retraction as a continuous map into `U`. -/
def ballProjC {ρ : ℝ} (hρ : 0 < ρ) : C(Rd d, PBall d ρ) :=
  ⟨fun z => ⟨ballProj ρ z, ballProj_mem hρ z⟩, (continuous_ballProj hρ).subtype_mk _⟩

/-- **Extension of a profile** to `ℝ^d`: `g ∘ ballProj` (continuous; equal to `g` on `U`). -/
def extendP {ρ : ℝ} (hρ : 0 < ρ) (g : C(PBall d ρ, ℝ)) : C(Rd d, ℝ) := g.comp (ballProjC hρ)

theorem extendP_apply {ρ : ℝ} (hρ : 0 < ρ) (g : C(PBall d ρ, ℝ)) (z : PBall d ρ) :
    extendP hρ g (z : Rd d) = g z := by
  simp only [extendP, ContinuousMap.comp_apply, ballProjC, ContinuousMap.coe_mk]
  congr 1
  exact Subtype.ext (ballProj_of_mem hρ z.2)

theorem continuous_extendP {ρ : ℝ} (hρ : 0 < ρ) : Continuous (extendP (d := d) hρ) :=
  ContinuousMap.continuous_precomp _

theorem measurable_extendP {ρ : ℝ} (hρ : 0 < ρ) : Measurable (extendP (d := d) hρ) :=
  (continuous_extendP hρ).measurable

/-! ## The tilt means `m_t`, `m_*` -/

/-- The constant `C` of the quadratic kernel bound (3.1): `0 ≤ 1 − k(v) ≤ C min(‖v‖², 1)`. -/
def kkC (d : ℕ) : ℝ := Classical.choose (MinkowskiContent.Field.exists_one_sub_kk_le (d := d))

theorem kkC_nonneg : 0 ≤ kkC d := (Classical.choose_spec (MinkowskiContent.Field.exists_one_sub_kk_le (d := d))).1

theorem one_sub_kk_le (v : Rd d) : 0 ≤ 1 - kk d v ∧ 1 - kk d v ≤ kkC d * min (‖v‖ ^ 2) 1 :=
  (Classical.choose_spec (MinkowskiContent.Field.exists_one_sub_kk_le (d := d))).2 v

/-- `|k(e^{-v} z) − 1| ≤ C e^{−2v} ‖z‖²`. -/
theorem abs_kk_exp_sub_one_le (v : ℝ) (z : Rd d) :
    |kk d (Real.exp (-v) • z) - 1| ≤ kkC d * ‖z‖ ^ 2 * Real.exp (-2 * v) := by
  obtain ⟨h0, h1⟩ := one_sub_kk_le (Real.exp (-v) • z)
  rw [abs_sub_comm, abs_of_nonneg h0]
  refine h1.trans ?_
  have hn : ‖Real.exp (-v) • z‖ ^ 2 = Real.exp (-2 * v) * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  calc kkC d * min (‖Real.exp (-v) • z‖ ^ 2) 1 ≤ kkC d * ‖Real.exp (-v) • z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) kkC_nonneg
    _ = kkC d * ‖z‖ ^ 2 * Real.exp (-2 * v) := by rw [hn]; ring

theorem continuous_kk_exp_sub_one (z : Rd d) : Continuous fun v : ℝ => kk d (Real.exp (-v) • z) - 1 :=
  (ConformalDimension.Field.continuous_kk.comp ((Real.continuous_exp.comp continuous_neg).smul
    continuous_const)).sub continuous_const

theorem integrableOn_kk_exp_sub_one (a : ℝ) (z : Rd d) :
    IntegrableOn (fun v : ℝ => kk d (Real.exp (-v) • z) - 1) (Ioi a) := by
  refine ((exp_neg_integrableOn_Ioi a two_pos).const_mul (kkC d * ‖z‖ ^ 2)).mono'
    (continuous_kk_exp_sub_one z).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_kk_exp_sub_one_le v z).trans_eq (by ring_nf)

/-- **The tilt mean** `m_t(z) = G_t(e^{-t} z) − t` (`= Cov(g_{t,x}(z), X_t(x))`). -/
def meanT (t : ℝ) (z : Rd d) : ℝ := bandG t (Real.exp (-t) • z) - t

theorem continuous_meanT (t : ℝ) : Continuous (meanT (d := d) t) :=
  ((ConformalDimension.Chaos.continuous_bandG_left t).comp (continuous_const_smul _)).sub continuous_const

/-- `m_t(z) = ∫_0^t (k(e^{-v} z) − 1) dv` (`t ≥ 0`). -/
theorem meanT_eq_integral {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    meanT t z = ∫ v in (0 : ℝ)..t, (kk d (Real.exp (-v) • z) - 1) := by
  rw [meanT, ConformalDimension.Chaos.bandG_eq_integral_exp ht]
  have e1 : ∀ u : ℝ, kk d (Real.exp u • Real.exp (-t) • z) = kk d (Real.exp (-(t - u)) • z) := by
    intro u
    rw [smul_smul, ← Real.exp_add]
    congr 3
    ring
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_left (fun v => kk d (Real.exp (-v) • z)) t, sub_self, sub_zero]
  have hc : Continuous fun v : ℝ => kk d (Real.exp (-v) • z) :=
    ConformalDimension.Field.continuous_kk.comp ((Real.continuous_exp.comp continuous_neg).smul continuous_const)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 t) intervalIntegrable_const]
  simp

theorem meanT_zero (z : Rd d) : meanT 0 z = 0 := by
  rw [meanT, ConformalDimension.Chaos.bandG_of_nonpos le_rfl, sub_zero]

/-- **The limiting mean** `m_*(z) = ∫_0^∞ (k(e^{-v} z) − 1) dv` (`= ∫_{−∞}^0 (k(e^s z) − 1) ds`). -/
def meanStar (z : Rd d) : ℝ := ∫ v in Ioi (0 : ℝ), (kk d (Real.exp (-v) • z) - 1)

theorem integral_exp_neg_two_mul_Ioi (a : ℝ) : ∫ v in Ioi a, Real.exp (-2 * v) = Real.exp (-2 * a) / 2 := by
  have h := integral_exp_mul_Ioi (a := -2) (by norm_num : (-2 : ℝ) < 0) a
  rw [h]
  ring

/-- `|∫_{(a, ∞)} (k(e^{-v} z) − 1) dv| ≤ C ‖z‖² e^{−2a} / 2`. -/
theorem abs_integral_Ioi_kk_le (a : ℝ) (z : Rd d) :
    |∫ v in Ioi a, (kk d (Real.exp (-v) • z) - 1)| ≤ kkC d * ‖z‖ ^ 2 * Real.exp (-2 * a) / 2 := by
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi a))
    (f := fun v => kk d (Real.exp (-v) • z) - 1) (g := fun v => kkC d * ‖z‖ ^ 2 * Real.exp (-2 * v))
    ((exp_neg_integrableOn_Ioi a two_pos).const_mul (kkC d * ‖z‖ ^ 2))
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact abs_kk_exp_sub_one_le v z)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_two_mul_Ioi]
  ring

/-- `m_* − m_t = ∫_t^∞ (k(e^{-v} z) − 1) dv` (`t ≥ 0`). -/
theorem meanStar_sub_meanT {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    meanStar z - meanT t z = ∫ v in Ioi t, (kk d (Real.exp (-v) • z) - 1) := by
  rw [meanStar, meanT_eq_integral ht, ← intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_kk_exp_sub_one 0 z) ht]
  ring

/-- **`|m_* − m_t| ≤ C ‖z‖² e^{−2t}/2`** (`t ≥ 0`). -/
theorem abs_meanStar_sub_meanT_le {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    |meanStar z - meanT t z| ≤ kkC d * ‖z‖ ^ 2 * Real.exp (-2 * t) / 2 := by
  rw [meanStar_sub_meanT ht]
  exact abs_integral_Ioi_kk_le t z

/-- **`|m_t − m_L| ≤ C ‖z‖² e^{−2L}/2`** (`0 ≤ L ≤ t`). -/
theorem abs_meanT_sub_meanT_le {t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (z : Rd d) :
    |meanT t z - meanT L z| ≤ kkC d * ‖z‖ ^ 2 * Real.exp (-2 * L) / 2 := by
  have e : meanT t z - meanT L z =
      (meanStar z - meanT L z) - (meanStar z - meanT t z) := by ring
  rw [e, meanStar_sub_meanT hL, meanStar_sub_meanT (hL.trans hLt), intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_kk_exp_sub_one L z) hLt]
  have hg : Continuous fun v : ℝ => kkC d * ‖z‖ ^ 2 * Real.exp (-2 * v) := by fun_prop
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun v => kk d (Real.exp (-v) • z) - 1) (g := fun v => kkC d * ‖z‖ ^ 2 * Real.exp (-2 * v)) hLt
    (ae_of_all _ fun v _ => by rw [Real.norm_eq_abs]; exact abs_kk_exp_sub_one_le v z)
    (hg.intervalIntegrable L t)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_Ioi_sub_Ioi
    (exp_neg_integrableOn_Ioi L two_pos) hLt, integral_exp_neg_two_mul_Ioi, integral_exp_neg_two_mul_Ioi]
  have h2 : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have h3 : 0 ≤ kkC d * ‖z‖ ^ 2 := mul_nonneg kkC_nonneg (sq_nonneg _)
  have h4 : kkC d * ‖z‖ ^ 2 * (Real.exp (-2 * L) / 2 - Real.exp (-2 * t) / 2) ≤
      kkC d * ‖z‖ ^ 2 * (Real.exp (-2 * L) / 2) := mul_le_mul_of_nonneg_left (by linarith) h3
  linarith

/-- `|m_t(z)| ≤ C ‖z‖² / 2` (`t ≥ 0`). -/
theorem abs_meanT_le {t : ℝ} (ht : 0 ≤ t) (z : Rd d) : |meanT t z| ≤ kkC d * ‖z‖ ^ 2 / 2 := by
  have h := abs_meanT_sub_meanT_le le_rfl ht z
  rwa [meanT_zero, sub_zero, mul_zero, Real.exp_zero, mul_one] at h

/-- `|m_*(z)| ≤ C ‖z‖² / 2`. -/
theorem abs_meanStar_le (z : Rd d) : |meanStar z| ≤ kkC d * ‖z‖ ^ 2 / 2 := by
  have h := abs_meanStar_sub_meanT_le le_rfl z
  rwa [meanT_zero, sub_zero, mul_zero, Real.exp_zero, mul_one] at h

/-- `m_t` on `U` as an element of `C(U, ℝ)`. -/
def meanTC (ρ t : ℝ) : C(PBall d ρ, ℝ) := ⟨fun z => meanT t (z : Rd d), (continuous_meanT t).comp continuous_subtype_val⟩

@[simp]
theorem meanTC_apply (ρ t : ℝ) (z : PBall d ρ) : meanTC ρ t z = meanT t (z : Rd d) := rfl

theorem continuous_meanStar_pball (ρ : ℝ) : Continuous fun z : PBall d ρ => meanStar (z : Rd d) := by
  have hb : Integrable (fun v : ℝ => kkC d * ρ ^ 2 * Real.exp (-2 * v)) (volume.restrict (Ioi 0)) :=
    (exp_neg_integrableOn_Ioi 0 two_pos).const_mul _
  refine continuous_of_dominated (F := fun (z : PBall d ρ) (v : ℝ) => kk d (Real.exp (-v) • (z : Rd d)) - 1)
    (fun z => (continuous_kk_exp_sub_one (z : Rd d)).aestronglyMeasurable) (fun z => ae_of_all _ fun v => ?_) hb
    (ae_of_all _ fun v => ?_)
  · rw [Real.norm_eq_abs]
    refine (abs_kk_exp_sub_one_le v (z : Rd d)).trans ?_
    have h2 : ‖(z : Rd d)‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_pball_le z) 2
    have h3 : 0 ≤ kkC d * Real.exp (-2 * v) := mul_nonneg kkC_nonneg (Real.exp_pos _).le
    calc kkC d * ‖(z : Rd d)‖ ^ 2 * Real.exp (-2 * v) = kkC d * Real.exp (-2 * v) * ‖(z : Rd d)‖ ^ 2 := by ring
      _ ≤ kkC d * Real.exp (-2 * v) * ρ ^ 2 := mul_le_mul_of_nonneg_left h2 h3
      _ = kkC d * ρ ^ 2 * Real.exp (-2 * v) := by ring
  · have hc : Continuous fun z : PBall d ρ => Real.exp (-v) • (z : Rd d) := by fun_prop
    exact (ConformalDimension.Field.continuous_kk.comp hc).sub continuous_const

/-- `m_*` on `U` as an element of `C(U, ℝ)`. -/
def meanStarC (ρ : ℝ) : C(PBall d ρ, ℝ) := ⟨fun z => meanStar (z : Rd d), continuous_meanStar_pball ρ⟩

@[simp]
theorem meanStarC_apply (ρ : ℝ) (z : PBall d ρ) : meanStarC ρ z = meanStar (z : Rd d) := rfl

theorem norm_meanTC_le {ρ t : ℝ} (ht : 0 ≤ t) : ‖(meanTC ρ t : C(PBall d ρ, ℝ))‖ ≤ kkC d * ρ ^ 2 / 2 := by
  refine (ContinuousMap.norm_le _ (by have := kkC_nonneg (d := d); positivity)).2 fun z => ?_
  rw [meanTC_apply, Real.norm_eq_abs]
  refine (abs_meanT_le ht _).trans ?_
  have h := norm_pball_le z
  have := kkC_nonneg (d := d)
  gcongr

theorem norm_meanStarC_le (ρ : ℝ) : ‖(meanStarC ρ : C(PBall d ρ, ℝ))‖ ≤ kkC d * ρ ^ 2 / 2 := by
  refine (ContinuousMap.norm_le _ (by have := kkC_nonneg (d := d); positivity)).2 fun z => ?_
  rw [meanStarC_apply, Real.norm_eq_abs]
  refine (abs_meanStar_le _).trans ?_
  have h := norm_pball_le z
  have := kkC_nonneg (d := d)
  gcongr

theorem norm_meanStarC_sub_meanTC_le {ρ t : ℝ} (ht : 0 ≤ t) :
    ‖(meanStarC ρ - meanTC ρ t : C(PBall d ρ, ℝ))‖ ≤ kkC d * ρ ^ 2 * Real.exp (-2 * t) / 2 := by
  refine (ContinuousMap.norm_le _ (by have := kkC_nonneg (d := d); positivity)).2 fun z => ?_
  rw [ContinuousMap.sub_apply, meanTC_apply, meanStarC_apply, Real.norm_eq_abs]
  refine (abs_meanStar_sub_meanT_le ht _).trans ?_
  have h := norm_pball_le z
  have := kkC_nonneg (d := d)
  gcongr

theorem norm_meanTC_sub_meanTC_le {ρ t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) :
    ‖(meanTC ρ t - meanTC ρ L : C(PBall d ρ, ℝ))‖ ≤ kkC d * ρ ^ 2 * Real.exp (-2 * L) / 2 := by
  refine (ContinuousMap.norm_le _ (by have := kkC_nonneg (d := d); positivity)).2 fun z => ?_
  rw [ContinuousMap.sub_apply, meanTC_apply, meanTC_apply, Real.norm_eq_abs]
  refine (abs_meanT_sub_meanT_le hL hLt _).trans ?_
  have h := norm_pball_le z
  have := kkC_nonneg (d := d)
  gcongr

/-- `G_t(e^{-t} z) − G_{t−L}(e^{-t} z) = G_L(e^{-L} z)` (`0 ≤ L ≤ t`): the window part of the tilt mean. -/
theorem bandG_sub_bandG_eq {t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (z : Rd d) :
    bandG t (Real.exp (-t) • z) - bandG (t - L) (Real.exp (-t) • z) = bandG L (Real.exp (-L) • z) := by
  have hcont : Continuous fun u : ℝ => kk d (Real.exp u • Real.exp (-t) • z) :=
    ConformalDimension.Field.continuous_kk.comp (Real.continuous_exp.smul continuous_const)
  rw [ConformalDimension.Chaos.bandG_eq_integral_exp (hL.trans hLt),
    ConformalDimension.Chaos.bandG_eq_integral_exp (sub_nonneg.2 hLt),
    ConformalDimension.Chaos.bandG_eq_integral_exp hL,
    intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e : ∀ u : ℝ, kk d (Real.exp u • Real.exp (-L) • z) =
      kk d (Real.exp (u + (t - L)) • Real.exp (-t) • z) := by
    intro u
    rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
    congr 3
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_right (fun u => kk d (Real.exp u • Real.exp (-t) • z)) (t - L),
    zero_add, add_sub_cancel]

/-- `m_t − m_L = G_{t−L}(e^{-t} z) − (t − L)` (`0 ≤ L ≤ t`): the tilt mean of the omitted past. -/
theorem meanT_sub_meanT_eq {t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (z : Rd d) :
    meanT t z - meanT L z = bandG (t - L) (Real.exp (-t) • z) - (t - L) := by
  have h := bandG_sub_bandG_eq hL hLt z
  rw [meanT, meanT]
  linarith

/-! ## The profiles of the coarse field -/

section Profiles

variable {Ω : Type*} [MeasurableSpace Ω]

theorem continuous_bandField_affine (P : Measure Ω) (W : WN d → Ω → ℝ) (s t : ℝ) (x : Rd d) (ρ : ℝ) (ω : Ω) :
    Continuous fun z : PBall d ρ => bandField P W s (x + Real.exp (-t) • (z : Rd d)) ω := by
  have h := MinkowskiContent.Field.continuous_bandField (P := P) (W := W) ω
  have h2 : Continuous fun z : PBall d ρ => ((s, x + Real.exp (-t) • (z : Rd d)) : ℝ × Rd d) := by fun_prop
  exact h.comp h2

/-- **The profile** `g_{t,x}(z) = X_t(x + e^{-t} z) − X_t(x)` on `U = B̄(0, ρ)`. -/
def prof (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ t : ℝ) (x : Rd d) (ω : Ω) : C(PBall d ρ, ℝ) :=
  ⟨fun z => bandField P W t (x + Real.exp (-t) • (z : Rd d)) ω - bandField P W t x ω,
    (continuous_bandField_affine P W t t x ρ ω).sub continuous_const⟩

@[simp]
theorem prof_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ t : ℝ) (x : Rd d) (ω : Ω) (z : PBall d ρ) :
    prof P W ρ t x ω z = bandField P W t (x + Real.exp (-t) • (z : Rd d)) ω - bandField P W t x ω := rfl

/-- **The band increment** `B_L(t, x) = X_t(x) − X_{t−L}(x)`. -/
def winIncr (P : Measure Ω) (W : WN d → Ω → ℝ) (L t : ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  bandField P W t x ω - bandField P W (t - L) x ω

/-- **The window** `g^{[L]}_{t,x}(z) = B_L(t, x + e^{-t} z) − B_L(t, x)`. -/
def winProf (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L t : ℝ) (x : Rd d) (ω : Ω) : C(PBall d ρ, ℝ) :=
  ⟨fun z => winIncr P W L t (x + Real.exp (-t) • (z : Rd d)) ω - winIncr P W L t x ω, by
    unfold winIncr
    exact ((continuous_bandField_affine P W t t x ρ ω).sub
      (continuous_bandField_affine P W (t - L) t x ρ ω)).sub continuous_const⟩

@[simp]
theorem winProf_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L t : ℝ) (x : Rd d) (ω : Ω) (z : PBall d ρ) :
    winProf P W ρ L t x ω z = winIncr P W L t (x + Real.exp (-t) • (z : Rd d)) ω - winIncr P W L t x ω := rfl

/-- **The omitted past** `R_{t,L,x}(z) = X_{t−L}(x + e^{-t} z) − X_{t−L}(x)`. -/
def pastProf (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L t : ℝ) (x : Rd d) (ω : Ω) : C(PBall d ρ, ℝ) :=
  ⟨fun z => bandField P W (t - L) (x + Real.exp (-t) • (z : Rd d)) ω - bandField P W (t - L) x ω,
    (continuous_bandField_affine P W (t - L) t x ρ ω).sub continuous_const⟩

@[simp]
theorem pastProf_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L t : ℝ) (x : Rd d) (ω : Ω) (z : PBall d ρ) :
    pastProf P W ρ L t x ω z =
      bandField P W (t - L) (x + Real.exp (-t) • (z : Rd d)) ω - bandField P W (t - L) x ω := rfl

/-- **`g = g^{[L]} + R`** (every `ω`). -/
theorem prof_eq_add (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L t : ℝ) (x : Rd d) (ω : Ω) :
    prof P W ρ t x ω = winProf P W ρ L t x ω + pastProf P W ρ L t x ω := by
  ext z
  simp only [prof_apply, ContinuousMap.add_apply, winProf_apply, pastProf_apply, winIncr]
  ring

/-- At `t = L` the window is the whole profile (`X_0 = 0`). -/
theorem winProf_self (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L : ℝ) (x : Rd d) (ω : Ω) :
    winProf P W ρ L L x ω = prof P W ρ L x ω := by
  ext z
  simp only [winProf_apply, prof_apply, winIncr, sub_self,
    ConformalDimension.Chaos.bandField_of_nonpos (le_refl (0 : ℝ)), sub_zero]

theorem winIncr_self (P : Measure Ω) (W : WN d → Ω → ℝ) (L : ℝ) (x : Rd d) (ω : Ω) :
    winIncr P W L L x ω = bandField P W L x ω := by
  rw [winIncr, sub_self, ConformalDimension.Chaos.bandField_of_nonpos le_rfl, sub_zero]

end Profiles

/-! ## The hypotheses (12.1)–(12.2) -/

/-- **(12.1)–(12.2)** at exponent `r` for a characteristic `φ(u, g, z)` (`u ∈ ℝ`, `g ∈ C(U)`, `z` a mark) against the
mark law `ν`: `∫|φ(u,g,·)|^r dν ≤ C e^{C‖g‖} e^{−γu−η|u|}` and
`∫|φ(u,g,·) − φ(u,g',·)|^r dν ≤ C ‖g − g'‖^κ e^{C(‖g‖+‖g'‖)} e^{−γu−η|u|}`, with joint measurability. -/
structure ProfChar {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵) {ρ : ℝ}
    (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ) (γ η κ C r : ℝ) : Prop where
  measurable : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2
  bound : ∀ u g, ∫⁻ z, ENNReal.ofReal (|φ u g z| ^ r) ∂ν ≤
    ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|))
  lip : ∀ u g g', ∫⁻ z, ENNReal.ofReal (|φ u g z - φ u g' z| ^ r) ∂ν ≤
    ENNReal.ofReal (C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|))

end MinkowskiContent.Profile
