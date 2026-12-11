import PositiveQMetric.S18.T18O2F4
import PositiveQMetric.S18.T18WorkR5
import PositiveQMetric.S21.ShellQuantileCanonicalQ
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.S14.InverseHolder
import PositiveQMetric.Interfaces.TranslationLawCanonical

/-!
# O2W-Marginal: field 4's obligation O2 in its weakest correct form — PROVED

O2-F4 (2453f3065) proved that O2 is false for `T18ArmEnvC5` and proposed the weakest correct arm
environment `T18O2ArmEnvW` (`S18/T18O2F4.lean`): in the internal metric of the closed collar
`{ρc r ≤ ρ(· − z) ≤ 2ρc r}` of the field recentred on `∂B(z, r)`,
(i′) the pairwise lower barrier `D[col](a, b) ≥ ℓp c r (‖a − b‖/(Hm r))^{1/αm}`, and
(ii′) the crossing lower bound `D[col](a, b) ≥ ℓm c r` from the collector level to the outer level.

This file proves its marginal: for a canonical `PreStrong` rule `D` with rescaling profile `c`, a
collector level `0 < ρc ≤ 1/2` and a clock ceiling `ℓp > 0`, for every failure level `q > 0` there
are `Hm αm ℓm` (with `0 < αm ≤ 1`, `0 < ℓm ≤ ℓp`) such that `P(¬ T18O2ArmEnvW … z r)` is at most `q` at
**every** centre `z` and **every** radius `r > 0`, for every constant record agreeing with
`ρc ℓp Hm αm ℓm` (`t18o2w_marginal`). Consequences:
* `t18o2w_statementW` : O2-F4's corrected statement `T18O2StatementW` (with `ρc < 1/2`);
* `t18o2w_F4O2G` : the shape of G4-Gate's `T18F4O2G` (R8's constants `T18C5Consts`, `ρc < 1/4`,
  through the bridge `t18o2wToO2`, which is G4-Gate's `t18gToO2` verbatim).

Route.
1. **Scale one, uniformly over canonical rules** (`t18o2w_unit_uniform`).
   * (i′): a quantitative form of SV-14.2. The first inverse crossing moment at every dyadic scale
     `r ≤ 1` and every centre of a bounded set is `≤ B r^{-t}`, `t = ξQ + 1 + ξ²`, with `B` uniform
     over canonical rules (`t18o2w_firstMoment_uniform`: S14's Cauchy–Schwarz step with the
     constant chosen before the metric; the second moment is `i11_canonical_cross_momentA`). A
     union bound over all dyadic scales and grid points with threshold `κ r^{t+d+2}` fails with
     probability `≤ κ B 9^d 4/3` (`t18o2w_grid_bad_le`), and off that event every pair of the
     collar has `D ≥ κ (‖a − b‖/C₀)^{t+d+2}` (`t18o2w_barrier_of_grid`, no random onset).
   * (ii′): X-ShellQ's uniform canonical annulus quantile `s21sq_canonical_annulus_uniformA`.
2. **Every radius at centre 0** (`t18o2w_raw_zero`): the rescaling profile writes
   `D_h(R·, R·) = c_R e^{ξ h_R(0)} E'_{T_R h}` with `E'` canonical and `T_R h ∼ h`.
3. **Every centre** (`t18o2w_raw_translate`): the translation law of canonical rules
   (`tl_canonical_shift`, `tl_ae_sphereAvg_shift`, `tl_map_shift`), as in E-24's
   `e24_crossingEvent_le`.
4. **Raw to recentred internal** (`t18o2w_armEnvW_of_raw`): `D(t18wlRec r z h) = e^{−ξ h_r(z)} D_h`
   (`t18wl_rec_eq_scale_ae`) and `D ≤ D[col]` (`t18pdc3bR4_le_weightedDistOn`).

Report: `planning/reports/O2W-Marginal.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. Grid crossings at every dyadic scale give a lower barrier (deterministic) -/

/-- **A lower barrier from the grid crossings at every dyadic scale** (SV-13.16's deterministic step,
`S13.compact_inverseHolder_of_dyadic_crossings`, without a random onset): if at every scale `2⁻ⁿ`
and every grid point of the cube of radius `m` the crossing `(2⁻ⁿ, 2·2⁻ⁿ)` is at least
`κ (2⁻ⁿ)^β`, then every `x` in the cube and every `y` with `‖x − y‖ ≤ C₀ = 16(√d + 1)` have
`D(x, y) ≥ κ (‖x − y‖/C₀)^β`. -/
theorem t18o2w_barrier_of_grid {d m : ℕ} (D : LSCMetric (Space d)) (hL : D.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → Space d}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hgood : ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid d m n,
      ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ β) ≤
        S13.cross D.toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))
    {x y : Space d} (hx : x ∈ HigherDimLFPP.DGZ.cbox 0 m)
    (hxy : ‖x - y‖ ≤ 16 * (Real.sqrt d + 1)) :
    ENNReal.ofReal (κ * (‖x - y‖ / (16 * (Real.sqrt d + 1))) ^ β) ≤ D (x, y) := by
  set C₀ : ℝ := 16 * (Real.sqrt d + 1) with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  by_cases heq : x = y
  · subst heq
    simp [Real.zero_rpow hβ.ne']
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hnorm hC₀) ((div_le_one hC₀).mpr hxy)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hr : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlarge : 8 * (Real.sqrt d + 1) * ((2 : ℝ)⁻¹ ^ n) < ‖x - y‖ := by
    rw [pow_succ] at hnlo
    have ht := (lt_div_iff₀ hC₀).mp hnlo
    rw [hC₀def] at ht
    nlinarith
  obtain ⟨v, hv, hvnear⟩ := S13.exists_dyadicGrid_near hx (n := n)
  let z := HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v
  have hxrad : HigherDimLQGMetric.DGZ.linfDist z x ≤ (2 : ℝ)⁻¹ ^ n := by
    dsimp [z]
    linarith
  have hyrad : 2 * ((2 : ℝ)⁻¹ ^ n) ≤ HigherDimLQGMetric.DGZ.linfDist z y := by
    by_contra hn
    have hybox := (HigherDimLQGMetric.DGZ.linfDist_lt_iff (by positivity :
      0 < 2 * ((2 : ℝ)⁻¹ ^ n))).mp (lt_of_not_ge hn)
    have hxbox := (HigherDimLQGMetric.DGZ.linfDist_lt_iff (by positivity :
      0 < (2 : ℝ)⁻¹ ^ n / 4)).mp hvnear
    have hnormle : ‖x - y‖ ≤ Real.sqrt d * (3 * ((2 : ℝ)⁻¹ ^ n)) := by
      apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
      intro i
      have hxi := hxbox i
      change |x i - z i| < (2 : ℝ)⁻¹ ^ n / 4 at hxi
      have hyi := hybox i
      have htri : |x i - y i| ≤ |x i - z i| + |y i - z i| := by
        simpa only [abs_sub_comm (z i) (y i)] using abs_sub_le (x i) (z i) (y i)
      linarith
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hcost := (hgood n v hv).trans
    (S13.cross_le_dist_of_inside_outside D hL hcont z hr hxrad hyrad)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcost
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_pos hnorm hC₀).le hnhi hβ.le) hκ

/-! ## §2. The first inverse crossing moment with a constant chosen before the metric -/

open S13 S14 in
/-- **S14's first inverse crossing moment, with `B` chosen before the metric**
(`S14.canonical_inverse_crossing_firstMoment` verbatim, with the quantifier over `M` moved after
`∃ B`; the constant `B = (k² C)^{1/2} A^{1/2}` depends only on `d, ξ, Q, c, C₀, C, R`). -/
theorem t18o2w_firstMoment_uniform {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Distribution d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (ξ Q : ℝ) (hξ : 0 < ξ) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprofile : ∀ s r : ℝ, 0 < s → s ≤ r → C₀⁻¹ * (s / r) ^ (ξ * Q + 1) ≤ c s / c r)
    {C : ℝ≥0∞} (hC : C < ⊤) (R : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ M : Ω → ExtMetric (Space d),
      (∀ (r : Scale) (z : Space d), AEMeasurable (fun ω => cross (M ω) z r.1 (2 * r.1)) P) →
      (∀ (r : Scale), r.1 ≤ 1 → ∀ (z : Space d),
        ∫⁻ ω, (ENNReal.ofReal (profileUnit c ξ (h ω) r z) /
          cross (M ω) z r.1 (2 * r.1)) ^ (2 : ℝ) ∂P ≤ C) →
      ∀ r : Scale, r.1 ≤ 1 → ∀ z : Space d, ‖z‖ ≤ R →
        ∫⁻ ω, (cross (M ω) z r.1 (2 * r.1))⁻¹ ∂P ≤
          B * ENNReal.ofReal (r.1 ^ (-((ξ * Q + 1) + ξ ^ 2))) := by
  set Q' : ℝ := Q + ξ⁻¹ with hQ'
  have hξQ' : ξ * Q' = ξ * Q + 1 := by rw [hQ']; field_simp
  have hc1 := hc 1 one_pos
  set k : ℝ := C₀ / c 1 with hk
  have hk0 : 0 < k := div_pos hC₀ hc1
  let A := Real.exp (2 * ξ ^ 2 *
    (2 * HigherDimLQGMetric.sphEnergy d + 2 * Real.log (max R 0 + 2)))
  have hA : 0 < A := Real.exp_pos _
  let C' : ℝ≥0∞ := ENNReal.ofReal k ^ (2 : ℝ) * C
  have hC' : C' < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hC
  refine ⟨C' ^ (1 / 2 : ℝ) * ENNReal.ofReal A ^ (1 / 2 : ℝ),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC'.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), ?_⟩
  intro M hm hsecond r hr z hz
  let S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (HigherDimLQGMetric.sNorm ξ Q' (h ω) r.1 z)
  let U : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (profileUnit c ξ (h ω) r z)
  let X : Ω → ℝ≥0∞ := fun ω => cross (M ω) z r.1 (2 * r.1)
  have hS0 (ω) : S ω ≠ 0 := (ENNReal.ofReal_pos.mpr
    (HigherDimLQGMetric.sNorm_pos ξ Q' (h ω) r.2 z)).ne'
  have hSt (ω) : S ω ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSm : AEMeasurable S P :=
    (ENNReal.measurable_ofReal.comp
      (MinkowskiContent.Moments.measurable_sNorm hh.1.measurable ξ Q' r.1 z)).aemeasurable
  have hSU (ω) : S ω ≤ ENNReal.ofReal k * U ω := by
    rw [← ENNReal.ofReal_mul hk0.le]
    apply ENNReal.ofReal_le_ofReal
    simp only [HigherDimLQGMetric.sNorm, profileUnit, hξQ']
    have hp := power_le_profile hC₀ hc1 hprofile r.2 hr
    have he : 0 < Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r.1 z) := Real.exp_pos _
    calc r.1 ^ (ξ * Q + 1) * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r.1 z)
        ≤ (k * c r.1) * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r.1 z) :=
          mul_le_mul_of_nonneg_right hp he.le
      _ = _ := by ring
  have hsec' : (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P) ≤ C' := by
    calc (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P)
        ≤ ∫⁻ ω, ENNReal.ofReal k ^ (2 : ℝ) * (U ω / X ω) ^ (2 : ℝ) ∂P := by
          apply lintegral_mono
          intro ω
          show (S ω / X ω) ^ (2 : ℝ) ≤ ENNReal.ofReal k ^ (2 : ℝ) * (U ω / X ω) ^ (2 : ℝ)
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          apply ENNReal.rpow_le_rpow _ (by norm_num)
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
            mul_comm (ENNReal.ofReal k) _, mul_assoc]
          exact mul_le_mul' le_rfl (by simpa only [mul_comm] using hSU ω)
      _ = ENNReal.ofReal k ^ (2 : ℝ) * ∫⁻ ω, (U ω / X ω) ^ (2 : ℝ) ∂P :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
            ENNReal.ofReal_ne_top)
      _ ≤ C' := mul_le_mul' le_rfl (hsecond r hr z)
  have hprod (ω) : (X ω)⁻¹ = (S ω / X ω) * (S ω)⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((X ω)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (hS0 ω) (hSt ω), one_mul]
  have hG : (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) ≤
      ENNReal.ofReal A * ENNReal.ofReal (r.1 ^ (-2 * (ξ * Q' + ξ ^ 2))) := by
    have hsphere := MinkowskiContent.Moments.lintegral_ofReal_sNorm_rpow_le
      hd hh ξ Q' r.2 hr z (-2)
    have he : (-2 : ℝ) * ξ * Q' - (-2 * ξ) ^ 2 / 2 = -2 * (ξ * Q' + ξ ^ 2) := by ring
    have hconst : Real.exp ((-2 * ξ) ^ 2 / 2 * MinkowskiContent.Moments.sphK d z) ≤ A := by
      dsimp [A, MinkowskiContent.Moments.sphK]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (‖z‖ + 2) ≤ Real.log (max R 0 + 2) :=
        Real.log_le_log (by positivity) (by linarith [le_max_left R 0])
      nlinarith [sq_nonneg ξ]
    calc
      (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) = ∫⁻ ω, S ω ^ (-2 : ℝ) ∂P := by
        simp only [ENNReal.inv_rpow, ENNReal.rpow_neg]
      _ ≤ ENNReal.ofReal (Real.exp ((-2 * ξ) ^ 2 / 2 *
          MinkowskiContent.Moments.sphK d z) * r.1 ^ (-2 * (ξ * Q' + ξ ^ 2))) := by
        simpa only [S, he] using hsphere
      _ ≤ ENNReal.ofReal (A * r.1 ^ (-2 * (ξ * Q' + ξ ^ 2))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst
          (Real.rpow_nonneg r.2.le _))
      _ = _ := ENNReal.ofReal_mul hA.le
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (hSm.div (hm r z)) hSm.inv
  calc
    (∫⁻ ω, (X ω)⁻¹ ∂P) = ∫⁻ ω, (S ω / X ω) * (S ω)⁻¹ ∂P := by
      exact lintegral_congr fun ω => hprod ω
    _ ≤ (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hHolder
    _ ≤ C' ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal A * ENNReal.ofReal (r.1 ^ (-2 * (ξ * Q' + ξ ^ 2)))) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul' (ENNReal.rpow_le_rpow hsec' (by norm_num))
        (ENNReal.rpow_le_rpow hG (by norm_num))
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal A) _ (by norm_num),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos r.2 _),
        ← Real.rpow_mul r.2.le]
      have he : -2 * (ξ * Q' + ξ ^ 2) * (1 / 2 : ℝ) = -((ξ * Q + 1) + ξ ^ 2) := by
        rw [hξQ']; ring
      rw [he]
      exact (mul_assoc _ _ _).symm

/-! ## §3. The quantitative dyadic union bound (all scales `2⁻ⁿ ≤ 1`, no Borel–Cantelli) -/

/-- **The grid crossings fail at some dyadic scale with probability `≤ κ B (8m+1)^d · 4/3`**
(`S13.ae_dyadic_crossing_lower`'s union bound with threshold `κ (2⁻ⁿ)^{t+d+2}`, summed over every
`n ≥ 0`). -/
theorem t18o2w_grid_bad_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → ExtMetric (Space d)) (t : ℝ)
    (hm : ∀ (n : ℕ) (v : Fin d → ℤ),
      AEMeasurable (fun ω => S13.cross (M ω)
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)) P)
    {B : ℝ≥0∞}
    (hfirst : ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid d m n,
      ∫⁻ ω, (S13.cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂P ≤
        B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t)))
    {κ : ℝ} (hκ : 0 < κ) :
    P {ω | ¬ ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid d m n,
      ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) ≤
        S13.cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)} ≤
      ENNReal.ofReal κ * B * ENNReal.ofReal ((8 * (m : ℝ) + 1) ^ d) * ENNReal.ofReal (4 / 3) := by
  classical
  let E : ℕ → Set Ω := fun n => ⋃ v ∈ S13.dyadicGrid d m n,
    {ω | S13.cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
      ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
        ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2))}
  have hprob (n : ℕ) : P (E n) ≤ ENNReal.ofReal κ * B * ENNReal.ofReal ((8 * (m : ℝ) + 1) ^ d) *
      ENNReal.ofReal (((1 : ℝ) / 4) ^ n) := by
    have hr : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
    have hsite (v) (hv : v ∈ S13.dyadicGrid d m n) :
        P {ω | S13.cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
            ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2))} ≤
          ENNReal.ofReal κ * B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) := by
      calc
        _ ≤ ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) *
            ∫⁻ ω, (S13.cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
              ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂P :=
          S13.measure_lt_le_inverseMoment P (hm n v)
            (mul_pos hκ (Real.rpow_pos_of_pos hr _))
        _ ≤ ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) *
            (B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t))) :=
          mul_le_mul' le_rfl (hfirst n v hv)
        _ = _ := by
          rw [ENNReal.ofReal_mul hκ.le, mul_assoc, mul_left_comm _ B,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, ← mul_assoc]
          have he : (t + (d : ℝ) + 2) + -t = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [he, Real.rpow_natCast]
    calc
      P (E n) ≤ ∑ v ∈ S13.dyadicGrid d m n, P {ω | S13.cross (M ω)
          (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
            ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2))} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ S13.dyadicGrid d m n,
          ENNReal.ofReal κ * B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) :=
        Finset.sum_le_sum hsite
      _ = ENNReal.ofReal κ * B * ENNReal.ofReal ((S13.dyadicGrid d m n).card *
          ((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        ring
      _ ≤ ENNReal.ofReal κ * B * ENNReal.ofReal ((((8 * (m : ℝ) + 1) * 2 ^ n) ^ d) *
          ((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) := by
        gcongr
        exact S13.dyadicGrid_card_le d m n
      _ = _ := by
        rw [mul_assoc (ENNReal.ofReal κ * B), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [mul_pow, pow_add]
        have hcancel : ((2 : ℝ) ^ n) ^ d * (((2 : ℝ)⁻¹ ^ n) ^ d) = 1 := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        have hsquare : (((2 : ℝ)⁻¹ ^ n) ^ 2) = ((1 : ℝ) / 4) ^ n := by
          rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
          norm_num
        calc
          _ = (8 * (m : ℝ) + 1) ^ d *
              (((2 : ℝ) ^ n) ^ d * (((2 : ℝ)⁻¹ ^ n) ^ d)) *
                (((2 : ℝ)⁻¹ ^ n) ^ 2) := by ring
          _ = _ := by rw [hcancel, hsquare, mul_one]
  have hsub : {ω | ¬ ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid d m n,
      ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) ≤
        S13.cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)} ⊆ ⋃ n, E n := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨n, v, hv, hlt⟩ := hω
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨v, hv, hlt⟩⟩
  have hgeom : (∑' n : ℕ, ENNReal.ofReal (((1 : ℝ) / 4) ^ n)) = ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc _ ≤ P (⋃ n, E n) := measure_mono hsub
    _ ≤ ∑' n, P (E n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal κ * B * ENNReal.ofReal ((8 * (m : ℝ) + 1) ^ d) *
          ENNReal.ofReal (((1 : ℝ) / 4) ^ n) := ENNReal.tsum_le_tsum hprob
    _ = _ := by rw [ENNReal.tsum_mul_left, hgeom]

/-! ## §4. The raw environment and its scale-one marginal, uniformly over canonical rules -/

/-- **The arm environment's two lower bounds for a metric `A` in a raw unit `u`**, about `z` at
radius `r`: (i′) `A(a, b) ≥ ℓp u (‖a − b‖/(Hm r))^{1/αm}` on the closed collar
`t18o2Col ρc z r`; (ii′) `A(a, b) ≥ ℓm u` from the collector level `ρc r` to the outer level
`2ρc r`. With `A = D_h` and `u = c_r e^{ξ h_r(z)}` it implies `T18O2ArmEnvW`
(`t18o2w_armEnvW_of_raw`). -/
def t18o2wRaw {d : ℕ} (A : ExtMetric (Space d)) (ρc Hm αm ℓp ℓm r u : ℝ) (z : Space d) : Prop :=
  (∀ a ∈ t18o2Col ρc z r, ∀ b ∈ t18o2Col ρc z r,
    ENNReal.ofReal (ℓp * u * (‖a - b‖ / (Hm * r)) ^ (1 / αm)) ≤ A (a, b)) ∧
  (∀ a b : Space d, cubicalRadius (a - z) = ρc * r → cubicalRadius (b - z) = 2 * ρc * r →
    ENNReal.ofReal (ℓm * u) ≤ A (a, b))

/-- A coordinate is at most the cubical radius. -/
theorem t18o2w_abs_le_cr {d : ℕ} (a : Space d) (i : Fin d) : |a i| ≤ cubicalRadius a := by
  unfold cubicalRadius
  exact (Real.norm_eq_abs (a i)).symm.le.trans (norm_le_pi_norm (fun i => a i) i)

/-- The unit collar lies in the unit cube when `ρc ≤ 1/2`. -/
theorem t18o2w_col_cbox {d : ℕ} {ρc : ℝ} (h1 : ρc ≤ 1 / 2) {a : Space d}
    (ha : a ∈ t18o2Col ρc 0 1) : a ∈ HigherDimLFPP.DGZ.cbox 0 ((1 : ℕ) : ℝ) := by
  intro i
  have h2 := ha.2
  rw [sub_zero, mul_one] at h2
  have := t18o2w_abs_le_cr a i
  simp only [PiLp.zero_apply, sub_zero, Nat.cast_one]
  linarith

/-- Two points of the unit cube are at Euclidean distance at most `C₀ = 16(√d + 1)`. -/
theorem t18o2w_norm_le_C₀ {d : ℕ} {a b : Space d}
    (ha : a ∈ HigherDimLFPP.DGZ.cbox 0 ((1 : ℕ) : ℝ))
    (hb : b ∈ HigherDimLFPP.DGZ.cbox 0 ((1 : ℕ) : ℝ)) : ‖a - b‖ ≤ 16 * (Real.sqrt d + 1) := by
  have h : ‖a - b‖ ≤ Real.sqrt d * 2 := by
    apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
    intro i
    have hai : |a i| ≤ 1 := by simpa only [PiLp.zero_apply, sub_zero, Nat.cast_one] using ha i
    have hbi : |b i| ≤ 1 := by simpa only [PiLp.zero_apply, sub_zero, Nat.cast_one] using hb i
    have := abs_sub (a i) (b i)
    linarith
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- **The scale-one environment, uniformly over canonical rules.** Given the transfer bundle and the
uniform estimates (both proved from `0 < Q p`), for a collector level `0 < ρc ≤ 1/2`, a clock
ceiling `ℓp > 0` and a failure level `q > 0` there are `Hm > 0`, `0 < αm ≤ 1` and `0 < ℓm ≤ ℓp` such
that for **every** canonical rule `E'`, `t18o2wRaw (E' g) ρc Hm αm ℓp ℓm 1 1 0` fails with
probability `≤ q`. The exponent is `αm = (ξQ + 1 + ξ² + d + 2)⁻¹` (SV-13.16's). -/
theorem t18o2w_unit_uniform {p : Parameters} (H : XferS11InputsA p) (est : UniformEstimates p)
    {ρc : ℝ} (h0 : 0 < ρc) (h1 : ρc ≤ 1 / 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ E' : Rule p, Canonical p E' →
        i11Law p {g | ¬ t18o2wRaw (E' g).toExtMetric ρc Hm αm ℓp ℓm 1 1 0} ≤
          ENNReal.ofReal q := by
  intro q hq
  have hd2 := i11_two_le_dim p
  have hξ := p.ξ.2
  have hQ := H.hQ
  set t : ℝ := (p.ξ.1 * Q p + 1) + p.ξ.1 ^ 2 with ht
  have ht0 : 0 < t := by positivity
  set β : ℝ := t + p.d + 2 with hβdef
  have hβ1 : 1 ≤ β := by
    have : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
    linarith
  have hβ : 0 < β := by linarith
  obtain ⟨Mc, hMc, hmom⟩ := i11_canonical_cross_momentA H est
  have hprof : ∀ s r : ℝ, 0 < s → s ≤ r →
      (1 : ℝ)⁻¹ * (s / r) ^ (p.ξ.1 * Q p + 1) ≤ i11PowProfile p s / i11PowProfile p r := by
    intro s r hs hsr
    have hr : 0 < r := hs.trans_le hsr
    simp only [i11PowProfile, inv_one, one_mul]
    rw [Real.div_rpow hs.le hr.le]
  obtain ⟨B, hB, hfirstU⟩ := t18o2w_firstMoment_uniform hd2 (i11Law p) id
    (i11_isNormalizedLGF_id p) p.ξ.1 (Q p) hξ (i11PowProfile p)
    (fun r hr => Real.rpow_pos_of_pos hr _) one_pos hprof hMc (Real.sqrt p.d * 1)
  set X : ℝ := B.toReal * (8 * ((1 : ℕ) : ℝ) + 1) ^ p.d * (4 / 3) with hX
  have hX0 : 0 ≤ X := by positivity
  set κ : ℝ := (q / 2) / (X + 1) with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨ℓ, hℓ, hcr⟩ := s21sq_canonical_annulus_uniformA H h0 (by linarith : ρc < 2 * ρc)
    (q / 2) (half_pos hq)
  set C₀ : ℝ := 16 * (Real.sqrt p.d + 1) with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀ * (ℓp / κ) ^ β⁻¹, β⁻¹, min ℓ ℓp, by positivity, inv_pos.mpr hβ,
    inv_le_one_of_one_le₀ hβ1, lt_min hℓ hℓp, min_le_right _ _, ?_⟩
  intro E' hE'
  have hB' : BorelRule E' := hE'.1
  have hm : ∀ (n : ℕ) (v : Fin p.d → ℤ),
      AEMeasurable (fun g => S13.cross (E' g).toExtMetric
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)) (i11Law p) :=
    fun n v => (i11_measurable_cross hB' _ _ _).aemeasurable
  have hfirst : ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid p.d 1 n,
      ∫⁻ g, (S13.cross (E' g).toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂(i11Law p) ≤
        B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t)) := by
    intro n v hv
    have hnorm := S13.dyadicGrid_norm_le hv
    push_cast at hnorm
    exact hfirstU (fun g => (E' g).toExtMetric)
      (fun r z => (i11_measurable_cross hB' z r.1 (2 * r.1)).aemeasurable)
      (fun r hr z => hmom E' hE' r hr z) ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
      (pow_le_one₀ (by norm_num) (by norm_num)) _ hnorm
  have hgrid := t18o2w_grid_bad_le (i11Law p) (fun g => (E' g).toExtMetric) t hm hfirst hκ
  have hgrid' : i11Law p {g | ¬ ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid p.d 1 n,
      ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ β) ≤
        S13.cross (E' g).toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)} ≤ ENNReal.ofReal (q / 2) := by
    refine hgrid.trans ?_
    rw [← ENNReal.ofReal_toReal hB.ne, ← ENNReal.ofReal_mul hκ.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hXe : κ * B.toReal * (8 * ((1 : ℕ) : ℝ) + 1) ^ p.d * (4 / 3) = κ * X := by
      rw [hX]; ring
    rw [hXe]
    have : κ * (X + 1) = q / 2 := by
      rw [hκdef]; field_simp
    nlinarith
  have hcr' := hcr E' hE'
  have hgeo : ∀ᵐ g ∂i11Law p, (E' g).toExtMetric.IsLength ∧
      ∀ {γ : ℝ → Space p.d}, (E' g).toExtMetric.IsCurve γ 0 1 →
        (E' g).toExtMetric.len γ 0 1 < ⊤ → ContinuousOn γ (Icc 0 1) := by
    filter_upwards [I13CanonicalBoundedBallsInput_holdsA H E' hE', xfer_ae_isLengthA H hE']
      with g hBg hLg
    refine ⟨hLg, fun {γ} hγ _ => ?_⟩
    have hval := (i11_unitSpeedGeodesic_of_balls (E' g) hLg hBg).1
    exact hval.comp_continuousOn hγ.2
  calc i11Law p {g | ¬ t18o2wRaw (E' g).toExtMetric ρc (C₀ * (ℓp / κ) ^ β⁻¹) β⁻¹ ℓp
        (min ℓ ℓp) 1 1 0}
      ≤ i11Law p ({g | ¬ ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid p.d 1 n,
          ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ β) ≤
            S13.cross (E' g).toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
              ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)} ∪
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = ρc → cubicalRadius y = 2 * ρc →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)}) := by
        refine measure_mono_ae (hgeo.mono fun g hg hbad => ?_)
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
        obtain ⟨hgood, hcross⟩ := hnot
        apply hbad
        refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
        · have ha' := t18o2w_col_cbox h1 ha
          have hb' := t18o2w_col_cbox h1 hb
          have hbar := t18o2w_barrier_of_grid (E' g) hg.1 hg.2 hβ hκ.le hgood ha'
            (t18o2w_norm_le_C₀ ha' hb')
          refine le_trans (le_of_eq ?_) hbar
          congr 1
          set s := ‖a - b‖ with hs
          have hs0 : 0 ≤ s := norm_nonneg _
          have hk0 : 0 < (ℓp / κ) ^ β⁻¹ := by positivity
          rw [one_div, inv_inv, mul_one, mul_one, ← div_div,
            Real.div_rpow (div_nonneg hs0 hC₀.le) hk0.le,
            Real.rpow_inv_rpow (by positivity) hβ.ne']
          field_simp
          rfl
        · have hx : cubicalRadius a = ρc := by rw [← sub_zero a, ha, mul_one]
          have hy : cubicalRadius b = 2 * ρc := by rw [← sub_zero b, hb, mul_one]
          rw [mul_one]
          exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hcross a b hx hy)
    _ ≤ ENNReal.ofReal (q / 2) + ENNReal.ofReal (q / 2) :=
        (measure_union_le _ _).trans (add_le_add hgrid' hcr')
    _ = ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ## §5. Every radius at centre `0` (the rescaling profile) -/

/-- `cubicalRadius (R⁻¹ • w − 0) = cubicalRadius (w − 0) / R`. -/
theorem t18o2w_cr_inv_smul {d : ℕ} {R : ℝ} (hR : 0 < R) (w : Space d) :
    cubicalRadius (R⁻¹ • w - 0) = cubicalRadius (w - 0) / R := by
  rw [sub_zero, sub_zero, i11_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hR)]
  field_simp

/-- **Deterministic rescaling**: if `A(R x, R y) = k A'(x, y)` then the scale-one environment of
`A'` (unit `1`) gives the radius-`R` environment of `A` about `0` in the unit `k`. -/
theorem t18o2w_raw_scale {d : ℕ} {A A' : ExtMetric (Space d)} {R k : ℝ} (hR : 0 < R)
    (hk : 0 ≤ k) (hAA : ∀ x y : Space d, A (R • x, R • y) = ENNReal.ofReal k * A' (x, y))
    {ρc Hm αm ℓp ℓm : ℝ} (h1 : t18o2wRaw A' ρc Hm αm ℓp ℓm 1 1 0) :
    t18o2wRaw A ρc Hm αm ℓp ℓm R k 0 := by
  have hmem : ∀ w : Space d, w ∈ t18o2Col ρc 0 R → R⁻¹ • w ∈ t18o2Col ρc 0 1 := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨?_, ?_⟩
    · rw [t18o2w_cr_inv_smul hR, le_div_iff₀ hR]; linarith
    · rw [t18o2w_cr_inv_smul hR, div_le_iff₀ hR]; linarith
  refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
  · have h := h1.1 _ (hmem a ha) _ (hmem b hb)
    have hab := hAA (R⁻¹ • a) (R⁻¹ • b)
    rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hab
    rw [hab]
    have hn : ‖a - b‖ / (Hm * R) = ‖R⁻¹ • a - R⁻¹ • b‖ / (Hm * 1) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
      field_simp
    rw [hn, show ℓp * k * (‖R⁻¹ • a - R⁻¹ • b‖ / (Hm * 1)) ^ (1 / αm) =
      k * (ℓp * 1 * (‖R⁻¹ • a - R⁻¹ • b‖ / (Hm * 1)) ^ (1 / αm)) by ring,
      ENNReal.ofReal_mul hk]
    exact mul_le_mul' le_rfl h
  · have ha' : cubicalRadius (R⁻¹ • a - 0) = ρc * 1 := by
      rw [t18o2w_cr_inv_smul hR, ha]; field_simp
    have hb' : cubicalRadius (R⁻¹ • b - 0) = 2 * ρc * 1 := by
      rw [t18o2w_cr_inv_smul hR, hb]; field_simp
    have h := h1.2 _ _ ha' hb'
    have hab := hAA (R⁻¹ • a) (R⁻¹ • b)
    rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hab
    rw [hab, show ℓm * k = k * (ℓm * 1) by ring, ENNReal.ofReal_mul hk]
    exact mul_le_mul' le_rfl h

/-- **The environment at centre `0` and every radius** in the raw unit `c_R e^{ξ h_R(0)}`, from the
scale-one uniform bound and the rescaling profile (`D_h(R·, R·) = c_R e^{ξ h_R(0)} E'_{T_R h}`, `E'`
canonical, `T_R h ∼ h`). -/
theorem t18o2w_raw_zero {p : Parameters} {D : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p D c) {ρc Hm αm ℓp ℓm q : ℝ}
    (hunif : ∀ E' : Rule p, Canonical p E' →
      i11Law p {g | ¬ t18o2wRaw (E' g).toExtMetric ρc Hm αm ℓp ℓm 1 1 0} ≤ ENNReal.ofReal q)
    {R : ℝ} (hR : 0 < R) :
    i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R 0 h) 0} ≤
      ENNReal.ofReal q := by
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R 0 h) 0}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ t18o2wRaw (E' g).toExtMetric ρc Hm αm ℓp ℓm 1 1 0}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        have hk : 0 ≤ i11RawUnit p c R 0 h := mul_nonneg hcR.le (Real.exp_pos _).le
        refine t18o2w_raw_scale hR hk (fun x y => ?_) hgood
        have e := hh x y
        rw [i11RawUnit, ENNReal.ofReal_mul hcR.le, mul_assoc]
        exact e
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ t18o2wRaw (E' g).toExtMetric ρc Hm αm ℓp ℓm 1 1 0} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ t18o2wRaw (E' g).toExtMetric ρc Hm αm ℓp ℓm 1 1 0} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal q := hunif E' hE'c

/-! ## §6. Every centre (the translation law of canonical rules) -/

/-- **Deterministic translation**: if `A(x + v, y + v) = l A'(x, y)` and `u = l u'`, the environment
of `A'` about `z − v` in the unit `u'` gives the environment of `A` about `z` in the unit `u`. -/
theorem t18o2w_raw_shift {d : ℕ} {A A' : ExtMetric (Space d)} {v z : Space d} {l u u' : ℝ}
    (hl : 0 ≤ l) (hAA : ∀ x y : Space d, A (x + v, y + v) = ENNReal.ofReal l * A' (x, y))
    (hu : u = l * u') {ρc Hm αm ℓp ℓm r : ℝ}
    (h1 : t18o2wRaw A' ρc Hm αm ℓp ℓm r u' (z - v)) : t18o2wRaw A ρc Hm αm ℓp ℓm r u z := by
  have hmem : ∀ w : Space d, w ∈ t18o2Col ρc z r → w - v ∈ t18o2Col ρc (z - v) r := by
    intro w hw
    show ρc * r ≤ cubicalRadius ((w - v) - (z - v)) ∧
      cubicalRadius ((w - v) - (z - v)) ≤ 2 * ρc * r
    rw [sub_sub_sub_cancel_right]
    exact hw
  refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
  · have h := h1.1 _ (hmem a ha) _ (hmem b hb)
    have hab := hAA (a - v) (b - v)
    rw [sub_add_cancel, sub_add_cancel] at hab
    rw [sub_sub_sub_cancel_right] at h
    rw [hab, hu, show ℓp * (l * u') * (‖a - b‖ / (Hm * r)) ^ (1 / αm) =
      l * (ℓp * u' * (‖a - b‖ / (Hm * r)) ^ (1 / αm)) by ring, ENNReal.ofReal_mul hl]
    exact mul_le_mul' le_rfl h
  · have ha' : cubicalRadius ((a - v) - (z - v)) = ρc * r := by
      rw [sub_sub_sub_cancel_right]; exact ha
    have hb' : cubicalRadius ((b - v) - (z - v)) = 2 * ρc * r := by
      rw [sub_sub_sub_cancel_right]; exact hb
    have h := h1.2 _ _ ha' hb'
    have hab := hAA (a - v) (b - v)
    rw [sub_add_cancel, sub_add_cancel] at hab
    rw [hab, hu, show ℓm * (l * u') = l * (ℓm * u') by ring, ENNReal.ofReal_mul hl]
    exact mul_le_mul' le_rfl h

/-- **The environment's failure at any centre is at most its failure at `0`** (canonical rule,
`R > 0`): exact covariance under `T_z h = h(· + z) − h_1(z)`, which preserves the pinned law. -/
theorem t18o2w_raw_translate {p : Parameters} {D : Rule p} (hD : Canonical p D) (c : ℝ → ℝ)
    {ρc Hm αm ℓp ℓm R : ℝ} (hR : 0 < R) (z : Space p.d) :
    i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R z h) z} ≤
      i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R 0 h) 0} := by
  have hsub : ∀ᵐ h ∂i11Law p,
      h ∈ {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R z h) z} →
      h ∈ tlShift z ⁻¹'
        {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R 0 h) 0} := by
    filter_upwards [tl_canonical_shift p hD z, tl_ae_sphereAvg_shift p z z hR] with h hAh hu hW
    simp only [mem_preimage, mem_ofPred_eq] at hW ⊢
    intro h0
    apply hW
    refine t18o2w_raw_shift (v := z) (Real.exp_pos _).le (fun x y => hAh x y) ?_
      (by rwa [sub_self])
    unfold i11RawUnit
    rw [hu, sub_self, mul_add, Real.exp_add]
    ring
  calc _ ≤ i11Law p (tlShift z ⁻¹'
        {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R 0 h) 0}) :=
        measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift z)
        {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm R (i11RawUnit p c R 0 h) 0} :=
        Measure.le_map_apply (tl_measurable_shift z).aemeasurable _
    _ = _ := by rw [tl_map_shift p z]

/-! ## §7. From the raw environment to `T18O2ArmEnvW` (recentring and the internal metric) -/

/-- **The raw environment gives O2-F4's weakest-form environment** at the same `(z, r)`, on the
Weyl-scaling event `D(t18wlRec r z h) = e^{−ξ h_r(z)} D_h` (`t18wl_rec_eq_scale_ae`): the unit
`c_r e^{ξ h_r(z)}` becomes `c_r`, and `D ≤ D[col]` (`t18pdc3bR4_le_weightedDistOn`). -/
theorem t18o2w_armEnvW_of_raw {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18O2C5Consts}
    {z : Space p.d} {r : ℝ} {h : Distribution p.d}
    (hscale : (D (t18wlRec r z h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _))
    (hraw : t18o2wRaw (D h).toExtMetric K.ρc K.Hm K.αm K.ℓp K.ℓm r (i11RawUnit p c r z h) z) :
    T18O2ArmEnvW p D c K z r h := by
  set e := Real.exp (p.ξ.1 * -sphereAvg h r z) with he
  have he0 : 0 < e := Real.exp_pos _
  have hcancel : e * Real.exp (p.ξ.1 * sphereAvg h r z) = 1 := by
    rw [he, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  have hle : ∀ a b : Space p.d, ENNReal.ofReal e * (D h).toExtMetric (a, b) ≤
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) (a, b) := by
    intro a b
    have h1 := t18pdc3bR4_le_weightedDistOn (D (t18wlRec r z h)).toExtMetric (fun _ => (1 : ℝ))
      (t18o2Col K.ρc z r) (c := 1) (fun _ _ => le_rfl) a b
    have h2 : (D (t18wlRec r z h)).toExtMetric (a, b) =
        ENNReal.ofReal e * (D h).toExtMetric (a, b) := by
      rw [hscale, ExtMetric.scale_apply]
    rw [ENNReal.ofReal_one, one_mul, h2] at h1
    exact h1
  refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
  · refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl (hraw.1 a ha b hb)).trans (hle a b))
    rw [← ENNReal.ofReal_mul he0.le]
    congr 1
    unfold i11RawUnit
    calc K.ℓp * c r * (‖a - b‖ / (K.Hm * r)) ^ (1 / K.αm)
        = K.ℓp * c r * (‖a - b‖ / (K.Hm * r)) ^ (1 / K.αm) *
            (e * Real.exp (p.ξ.1 * sphereAvg h r z)) := by rw [hcancel, mul_one]
      _ = _ := by ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl (hraw.2 a b ha hb)).trans (hle a b))
    rw [← ENNReal.ofReal_mul he0.le]
    congr 1
    unfold i11RawUnit
    calc K.ℓm * c r = K.ℓm * c r * (e * Real.exp (p.ξ.1 * sphereAvg h r z)) := by
          rw [hcancel, mul_one]
      _ = _ := by ring

/-! ## §8. The marginal (O2 in its weakest correct form) -/

/-- **O2's marginal for O2-F4's weakest-form environment, at every centre and every radius.** For a
canonical `PreStrong` rule `D` with rescaling profile `c` (`0 < Q p`), a collector level
`0 < ρc ≤ 1/2`, a clock ceiling `ℓp > 0` and a failure level `q > 0`, there are `Hm > 0`,
`0 < αm ≤ 1` and `0 < ℓm ≤ ℓp` such that for every constant record `K` agreeing with
`ρc ℓp Hm αm ℓm`, every radius `r > 0` and every centre `z`,
`P(¬ T18O2ArmEnvW p D c K z r) ≤ q`. -/
theorem t18o2w_marginal (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρc : ℝ}
    (h0 : 0 < ρc) (h1 : ρc ≤ 1 / 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ K : T18O2C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ T18O2ArmEnvW p D c K z r h} ≤ ENNReal.ofReal q := by
  intro q hq
  have H := s21sq_xferA_of_pos p hQ
  have est : UniformEstimates p := _root_.PositiveQMetric.s09_uniformEstimates_holds p hQ
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hunif⟩ :=
    t18o2w_unit_uniform H est h0 h1 hℓp q hq
  refine ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, ?_⟩
  intro K hKρ hKℓ hKH hKα hKm r hr z
  calc i11Law p {h | ¬ T18O2ArmEnvW p D c K z r h}
      ≤ i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm r
          (i11RawUnit p c r z h) z} := by
        refine measure_mono_ae ((t18wl_rec_eq_scale_ae p D hDpre).mono fun h hs hbad => ?_)
        intro hraw
        apply hbad
        rw [← hKρ, ← hKℓ, ← hKH, ← hKα, ← hKm] at hraw
        exact t18o2w_armEnvW_of_raw (hs r z) hraw
    _ ≤ i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm r
          (i11RawUnit p c r 0 h) 0} := t18o2w_raw_translate hD c hr z
    _ ≤ ENNReal.ofReal q := t18o2w_raw_zero hc hunif hr

/-- **Good levels**: every level `J ∈ ℤ` (at radius `64^J`, or any other positive radius) is good for
the weakest-form environment. -/
theorem t18o2w_goodLevels (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρc : ℝ}
    (h0 : 0 < ρc) (h1 : ρc ≤ 1 / 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ K : T18O2C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
        ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃
          (fun h z J => T18O2ArmEnvW p D c K z ((64 : ℝ) ^ J) h) := by
  intro q₃ hq₃
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hK⟩ :=
    t18o2w_marginal p hQ hD hDpre hc h0 h1 hℓp q₃ hq₃
  exact ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, fun K hKρ hKℓ hKH hKα hKm J z =>
    hK K hKρ hKℓ hKH hKα hKm _ (zpow_pos (by norm_num) J) z⟩

/-- **Larger `Hm` and smaller `ℓm` weaken the environment** (same `ρc ℓp αm`, `c r ≥ 0`). -/
theorem t18o2w_armEnvW_mono {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K K' : T18O2C5Consts}
    {z : Space p.d} {r : ℝ} (hr : 0 < r) (hcr : 0 ≤ c r) {h : Distribution p.d}
    (hρ : K'.ρc = K.ρc) (hℓ : K'.ℓp = K.ℓp) (hα : K'.αm = K.αm) (hH : K.Hm ≤ K'.Hm)
    (hm : K'.ℓm ≤ K.ℓm) (henv : T18O2ArmEnvW p D c K z r h) : T18O2ArmEnvW p D c K' z r h := by
  obtain ⟨hHpos, hαpos, -, -⟩ := K.h_mod
  have hℓp : 0 ≤ K.ℓp := (K.h_clk.1.trans_le K.h_clk.2).le
  refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
  · rw [hρ] at ha hb
    rw [hρ, hℓ, hα]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (henv.1 a ha b hb)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (norm_nonneg _) (mul_pos (hHpos.trans_le hH) hr).le) ?_
      (one_div_pos.mpr hαpos).le) (mul_nonneg hℓp hcr)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hH hr.le)
  · rw [hρ] at ha hb
    rw [hρ]
    exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm hcr))
      (henv.2 a b ha hb)

/-- **The marginal, monotone form** ("as the constants grow"): with the `Hm₀ αm ℓm₀` of
`t18o2w_marginal`, every record with the same `ρc ℓp αm`, `Hm ≥ Hm₀` and `ℓm ≤ ℓm₀` has
`P(¬ T18O2ArmEnvW … z r) ≤ q` at every centre and radius. -/
theorem t18o2w_marginal_mono (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρc : ℝ}
    (h0 : 0 < ρc) (h1 : ρc ≤ 1 / 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
      ∀ K : T18O2C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.αm = αm → Hm₀ ≤ K.Hm → K.ℓm ≤ ℓm₀ →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ T18O2ArmEnvW p D c K z r h} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨Hm₀, αm, ℓm₀, hHm, hα0, hα1, hℓm, hℓmp, hK⟩ :=
    t18o2w_marginal p hQ hD hDpre hc h0 h1 hℓp q hq
  refine ⟨Hm₀, αm, ℓm₀, hHm, hα0, hα1, hℓm, hℓmp, ?_⟩
  intro K hKρ hKℓ hKα hKH hKm r hr z
  let K₀ : T18O2C5Consts := ⟨K.a_f, K.b_f, K.ρc, Hm₀, K.αm, K.βm, ℓm₀, K.ℓp, K.a', K.b', K.A',
    K.rI, K.rG, K.Λ', K.wm, K.h_af, K.h_band, ⟨hHm, K.h_mod.2.1, K.h_mod.2.2.1, K.h_mod.2.2.2⟩,
    ⟨hℓm, hℓmp.trans hKℓ.ge⟩, K.h_thr, K.h_span, K.h_wm⟩
  have hcr : 0 ≤ c r := ((hc r hr).1).le
  have hsub : {h | ¬ T18O2ArmEnvW p D c K z r h} ⊆ {h | ¬ T18O2ArmEnvW p D c K₀ z r h} :=
    fun h hbad henv =>
      hbad (t18o2w_armEnvW_mono (K := K₀) (K' := K) hr hcr rfl rfl rfl hKH hKm henv)
  exact (measure_mono hsub).trans (hK K₀ hKρ hKℓ rfl hKα rfl r hr z)

/-! ## §9. The two consumer statements -/

/-- A constant record of O2-F4's copy with prescribed `ρc Hm αm ℓm ℓp` (`ρc < 1/2`); the other
fields are fixed admissible values. -/
def t18o2wConsts (ρc Hm αm ℓm ℓp : ℝ) (h0 : 0 < ρc) (h1 : ρc < 1 / 2) (hH : 0 < Hm)
    (hα0 : 0 < αm) (hα1 : αm ≤ 1) (hℓm : 0 < ℓm) (hℓmp : ℓm ≤ ℓp) : T18O2C5Consts where
  a_f := ρc / 2
  b_f := (2 * ρc + 1) / 2
  ρc := ρc
  Hm := Hm
  αm := αm
  βm := 1
  ℓm := ℓm
  ℓp := ℓp
  a' := 1
  b' := 1
  A' := 2
  rI := 1
  rG := 1
  Λ' := 1
  wm := 2
  h_af := by positivity
  h_band := ⟨by linarith, by linarith, by linarith⟩
  h_mod := ⟨hH, hα0, hα1, one_pos⟩
  h_clk := ⟨hℓm, hℓmp⟩
  h_thr := ⟨one_pos, one_pos, two_pos, one_pos, one_pos⟩
  h_span := by norm_num
  h_wm := le_rfl

/-- **O2-F4's corrected statement `T18O2StatementW` is PROVED.** -/
theorem t18o2w_statementW : T18O2StatementW := by
  intro p hQ D hD hDpre c hc ρc h0 h1 ℓp hℓp q₃ hq₃
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hK⟩ :=
    t18o2w_goodLevels p hQ hD hDpre hc h0 h1.le hℓp q₃ hq₃
  exact ⟨t18o2wConsts ρc Hm αm ℓm ℓp h0 h1 hHm hα0 hα1 hℓm hℓmp, rfl, rfl,
    hK _ rfl rfl rfl rfl rfl⟩

/-- R8's constants (`T18C5Consts`, `b_f < 1/2`) as O2-F4's copy (`b_f < 1`): G4-Gate's
`t18gToO2` verbatim (`S18/T18F4Gate.lean`). -/
def t18o2wToO2 (K : T18C5Consts) : T18O2C5Consts :=
  ⟨K.a_f, K.b_f, K.ρc, K.Hm, K.αm, K.βm, K.ℓm, K.ℓp, K.a', K.b', K.A', K.rI, K.rG, K.Λ', K.wm,
    K.h_af, ⟨K.h_band.1, K.h_band.2.1, K.h_band.2.2.trans (by norm_num)⟩, K.h_mod, K.h_clk,
    K.h_thr, K.h_span, K.h_wm⟩

/-- **Field 4's O2 in the gate's form** (the statement of G4-Gate's `T18F4O2G`, with
`T18ArmEnvG p D c K = T18O2ArmEnvW p D c (t18gToO2 K)` unfolded and `t18gToO2` replaced by its
verbatim copy `t18o2wToO2`): O2's marginal clause of `S18/T18F4Obligations.lean` with `T18ArmEnvC5`
replaced by `T18O2ArmEnvW`, at R8's constants and `ρc < 1/4`. -/
theorem t18o2w_F4O2G (p : Parameters) :
    0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
      I11RescalingProfile p D c → ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 4 → ∀ ℓp : ℝ, 0 < ℓp →
      ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
        ∀ K : T18C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
          ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃
            (fun h z J => T18O2ArmEnvW p D c (t18o2wToO2 K) z ((64 : ℝ) ^ J) h) := by
  intro hQ D hD hDpre c hc ρc h0 h1 ℓp hℓp q₃ hq₃
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hK⟩ :=
    t18o2w_goodLevels p hQ hD hDpre hc h0 (by linarith) hℓp q₃ hq₃
  exact ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, fun K hKρ hKℓ hKH hKα hKm =>
    hK (t18o2wToO2 K) hKρ hKℓ hKH hKα hKm⟩

end PositiveQMetric

end

#print axioms PositiveQMetric.t18o2w_barrier_of_grid
#print axioms PositiveQMetric.t18o2w_firstMoment_uniform
#print axioms PositiveQMetric.t18o2w_grid_bad_le
#print axioms PositiveQMetric.t18o2wRaw
#print axioms PositiveQMetric.t18o2w_abs_le_cr
#print axioms PositiveQMetric.t18o2w_col_cbox
#print axioms PositiveQMetric.t18o2w_norm_le_C₀
#print axioms PositiveQMetric.t18o2w_unit_uniform
#print axioms PositiveQMetric.t18o2w_cr_inv_smul
#print axioms PositiveQMetric.t18o2w_raw_scale
#print axioms PositiveQMetric.t18o2w_raw_zero
#print axioms PositiveQMetric.t18o2w_raw_shift
#print axioms PositiveQMetric.t18o2w_raw_translate
#print axioms PositiveQMetric.t18o2w_armEnvW_of_raw
#print axioms PositiveQMetric.t18o2w_marginal
#print axioms PositiveQMetric.t18o2w_goodLevels
#print axioms PositiveQMetric.t18o2w_armEnvW_mono
#print axioms PositiveQMetric.t18o2w_marginal_mono
#print axioms PositiveQMetric.t18o2wConsts
#print axioms PositiveQMetric.t18o2w_statementW
#print axioms PositiveQMetric.t18o2wToO2
#print axioms PositiveQMetric.t18o2w_F4O2G
