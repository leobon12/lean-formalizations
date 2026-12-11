import LBMHigherDim.GMC.Moments.Inputs
import LBMHigherDim.GMC.Ident.Inputs

/-!
# MOM's named input `MomGMCFacts` discharged (packet LBM-MOM2, task (4))

**Field part** `MomFieldFacts d` (blueprint L1, Lemma L1.2(ii), Lemma L1.3(a) for spherical averages, Lemma L1.3b), for every
`d ≥ 2`, from the host's sphere-average covariance (`IsWholeSpaceLGF.covariance_sphereAvg_sub`, `logEnergy_sphMeas`):
for a normalized LGF and `ε > 0`,
`Cov(h_ε(x), h_ε(y)) = log(1/ε) + A((x − y)/ε) − B_ε(x) − B_ε(y) + c_d`, with `A(w) = ∫ F₁(w + u) dσ(u)`,
`B_ε(x) = ∫ F₁(x + εu) dσ(u)` (`F₁ = sphPot d`, `c_d = sphEnergy d`), and `|A(w) + log max(1,|w|)| ≤ 2^d + log 4`.

**GMC part**: `IsGMCOf P α h univ (canonGMC α ∘ h)` from GMC2B (`canonIsGMCOfInput_of_subcritical`; in the `L²` phase
`α² < d` outright, in the `L¹` phase given `CanonL1PhaseInput`), local finiteness from `isLocallyFiniteMeasure_canonGMC`.

Main results: `momFieldFacts`, `momGMCFacts`, `momGMCFacts_of_sq_lt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Covariance only depends on the a.e. classes of the two variables. -/
theorem covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  have e1 : ∫ ω, X ω ∂P = ∫ ω, X' ω ∂P := integral_congr_ae hX
  have e2 : ∫ ω, Y ω ∂P = ∫ ω, Y' ω ∂P := integral_congr_ae hY
  simp only [covariance, e1, e2]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- `A(w) = ∫ F₁(w + u) dσ(u)`: the mutual energy of two unit spheres at offset `w`, up to sign conventions. -/
noncomputable def sphPotAvg (d : ℕ) (w : Rd d) : ℝ := ∫ u, sphPot d (w + u) ∂(unitSphereProb d)

/-- `B_ε(x) = ∫ F₁(x + εu) dσ(u)`. -/
noncomputable def sphPotOff (d : ℕ) (ε : ℝ) (x : Rd d) : ℝ := ∫ u, sphPot d (x + ε • u) ∂(unitSphereProb d)

theorem continuous_sphPotAvg (hd : 2 ≤ d) : Continuous (sphPotAvg d) := by
  refine continuous_integral_unitSphereProb (g := fun w u => sphPot d (w + u)) ?_
  exact (continuous_sphPot hd).comp (continuous_fst.add continuous_snd)

theorem continuous_sphPotOff (hd : 2 ≤ d) (ε : ℝ) : Continuous (sphPotOff d ε) := by
  refine continuous_integral_unitSphereProb (g := fun x u => sphPot d (x + ε • u)) ?_
  exact (continuous_sphPot hd).comp (continuous_fst.add (continuous_snd.const_smul ε))

/-- `F₁(v) ≤ −log(|v| − 1)` for `|v| ≥ 2`. -/
theorem sphPot_le_neg_log_sub_one (hd : 2 ≤ d) {v : Rd d} (hv : 2 ≤ ‖v‖) :
    sphPot d v ≤ -Real.log (‖v‖ - 1) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hi := (integrable_log_norm_sub_unitSphereProb hd v).neg
  have hle : ∀ᵐ y ∂(unitSphereProb d), -Real.log ‖v - y‖ ≤ -Real.log (‖v‖ - 1) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with y hy
    rw [neg_le_neg_iff]
    refine Real.log_le_log (by linarith) ?_
    have := norm_sub_norm_le v y
    linarith
  have := integral_mono_ae hi (integrable_const _) hle
  rwa [integral_const, probReal_univ, one_smul] at this

theorem sphPotAvg_le (hd : 2 ≤ d) (w : Rd d) : sphPotAvg d w ≤ 2 ^ d := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hc : Continuous fun u : Rd d => sphPot d (w + u) := (continuous_sphPot hd).comp (by fun_prop)
  have := integral_mono (integrable_unitSphereProb_of_continuous hc) (integrable_const (2 ^ d : ℝ))
    (fun u => sphPot_le hd (w + u))
  rwa [integral_const, probReal_univ, one_smul] at this

theorem neg_log_le_sphPotAvg (hd : 2 ≤ d) (w : Rd d) : -Real.log (‖w‖ + 2) ≤ sphPotAvg d w := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hc : Continuous fun u : Rd d => sphPot d (w + u) := (continuous_sphPot hd).comp (by fun_prop)
  have hle : ∀ᵐ u ∂(unitSphereProb d), -Real.log (‖w‖ + 2) ≤ sphPot d (w + u) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    refine le_trans ?_ (neg_log_le_sphPot hd (w + u))
    rw [neg_le_neg_iff]
    refine Real.log_le_log (by linarith [norm_nonneg (w + u)]) ?_
    have := norm_add_le w u
    linarith
  have := integral_mono_ae (integrable_const _) (integrable_unitSphereProb_of_continuous hc) hle
  rwa [integral_const, probReal_univ, one_smul] at this

theorem sphPotAvg_le_of_four_le (hd : 2 ≤ d) {w : Rd d} (hw : 4 ≤ ‖w‖) :
    sphPotAvg d w ≤ -Real.log ‖w‖ + Real.log 2 := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hc : Continuous fun u : Rd d => sphPot d (w + u) := (continuous_sphPot hd).comp (by fun_prop)
  have hle : ∀ᵐ u ∂(unitSphereProb d), sphPot d (w + u) ≤ -Real.log ‖w‖ + Real.log 2 := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    have h1 : ‖w‖ - 1 ≤ ‖w + u‖ := by
      have := norm_sub_norm_le w (-u)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    refine (sphPot_le_neg_log_sub_one hd (by linarith)).trans ?_
    have h2 : ‖w‖ / 2 ≤ ‖w + u‖ - 1 := by linarith
    have h3 : Real.log (‖w‖ / 2) ≤ Real.log (‖w + u‖ - 1) := Real.log_le_log (by linarith) h2
    rw [Real.log_div (by linarith) two_ne_zero] at h3
    linarith
  have := integral_mono_ae (integrable_unitSphereProb_of_continuous hc) (integrable_const _) hle
  rwa [integral_const, probReal_univ, one_smul] at this

/-- **The two-sided bound** `|A(w) + log max(1,|w|)| ≤ 2^d + log 4`. -/
theorem abs_sphPotAvg_add_log_le (hd : 2 ≤ d) (w : Rd d) :
    |sphPotAvg d w + Real.log (max 1 ‖w‖)| ≤ 2 ^ d + Real.log 4 := by
  have hm1 : (1 : ℝ) ≤ max 1 ‖w‖ := le_max_left _ _
  have hl0 : 0 ≤ Real.log (max 1 ‖w‖) := Real.log_nonneg hm1
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2d : (0 : ℝ) ≤ 2 ^ d := by positivity
  rw [abs_le]
  constructor
  · -- lower bound: `A(w) ≥ −log(|w| + 2) ≥ −log 3 − log max(1,|w|)`
    have hA := neg_log_le_sphPotAvg hd w
    have h3 : ‖w‖ + 2 ≤ 3 * max 1 ‖w‖ := by
      have := le_max_right 1 ‖w‖
      linarith
    have h5 : Real.log (‖w‖ + 2) ≤ Real.log 3 + Real.log (max 1 ‖w‖) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith [norm_nonneg w]) h3
    have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  · rcases le_or_gt 4 ‖w‖ with hw | hw
    · have hA := sphPotAvg_le_of_four_le hd hw
      have e : max 1 ‖w‖ = ‖w‖ := max_eq_right (by linarith)
      rw [e]
      have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    · have hA := sphPotAvg_le hd w
      have h5 : Real.log (max 1 ‖w‖) ≤ Real.log 4 :=
        Real.log_le_log (by linarith) (max_le (by norm_num) hw.le)
      linarith

/-- `|B_ε(x)| ≤ 2^d + log(R + 2)` for `|x| ≤ R`, `0 ≤ ε ≤ 1`. -/
theorem abs_sphPotOff_le (hd : 2 ≤ d) {ε R : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {x : Rd d} (hx : ‖x‖ ≤ R) :
    |sphPotOff d ε x| ≤ 2 ^ d + Real.log (R + 2) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hc : Continuous fun u : Rd d => sphPot d (x + ε • u) := (continuous_sphPot hd).comp (by fun_prop)
  have hle : ∀ᵐ u ∂(unitSphereProb d), ‖sphPot d (x + ε • u)‖ ≤ 2 ^ d + Real.log (R + 2) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    rw [Real.norm_eq_abs]
    refine (abs_sphPot_le hd _).trans ?_
    have h1 : ‖x + ε • u‖ ≤ R + 1 := by
      calc ‖x + ε • u‖ ≤ ‖x‖ + ‖ε • u‖ := norm_add_le _ _
        _ = ‖x‖ + ε := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hε]
        _ ≤ R + 1 := by linarith
    have h2 : Real.log (‖x + ε • u‖ + 1) ≤ Real.log (R + 2) :=
      Real.log_le_log (by linarith [norm_nonneg (x + ε • u)]) (by linarith)
    linarith
  have := norm_integral_le_of_norm_le (integrable_const (2 ^ d + Real.log (R + 2) : ℝ)) hle
  rw [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at this
  exact this

/-! ### The sphere averages of a normalized LGF -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem ae_sphereAvg_eq_sub_normalized (hh : IsNormalizedLGF h P) (ε : ℝ) (x : Rd d) :
    (fun ω => sphereAvg (h ω) ε x) =ᵐ[P] fun ω => sphereAvg (h ω) ε x - sphereAvg (h ω) 1 0 := by
  filter_upwards [hh.2] with ω hω
  rw [hω, sub_zero]

/-- **Lemma L1.2(ii) (Gaussianity)**: `x ↦ h_ε(x)` is a Gaussian process for a normalized LGF, `ε > 0`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.isGaussianProcess_sphereAvg (hd : 2 ≤ d)
    (hh : IsNormalizedLGF h P) {ε : ℝ} (hε : 0 < ε) :
    IsGaussianProcess (fun x ω => sphereAvg (h ω) ε x) P := by
  have hG := (hh.1.isGaussianProcess_sphereAvg_sub hd).comp_right
    (fun x : Rd d => (Sum.inl (⟨((ε, x), ((1 : ℝ), (0 : Rd d))), hε, one_pos⟩ : SphPair d) :
      SphPair d ⊕ TestRd0 d))
  refine hG.congr fun x => ?_
  filter_upwards [hh.2] with ω hω
  show sphereAvg (h ω) ε x - sphereAvg (h ω) 1 0 = sphereAvg (h ω) ε x
  rw [hω, sub_zero]

/-- The sphere averages of a normalized LGF are centred. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.integral_sphereAvg (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    {ε : ℝ} (hε : 0 < ε) (x : Rd d) : ∫ ω, sphereAvg (h ω) ε x ∂P = 0 := by
  rw [integral_congr_ae (ae_sphereAvg_eq_sub_normalized hh ε x)]
  exact (hh.1.hasGaussianLaw_sphereAvg_sub hd hε one_pos x 0).2

/-- **The covariance of the sphere averages of a normalized LGF** (Lemma L1.2(ii) for spheres):
`Cov(h_ε(x), h_ε(y)) = log(1/ε) + A((x − y)/ε) − B_ε(x) − B_ε(y) + c_d`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.covariance_sphereAvg_eq (hd : 2 ≤ d)
    (hh : IsNormalizedLGF h P) {ε : ℝ} (hε : 0 < ε) (x y : Rd d) :
    cov[fun ω => sphereAvg (h ω) ε x, fun ω => sphereAvg (h ω) ε y; P] =
      -Real.log ε + sphPotAvg d (ε⁻¹ • (x - y)) - sphPotOff d ε x - sphPotOff d ε y + sphEnergy d := by
  have := isProbabilityMeasure_sphMeas (show 1 ≤ d by omega) 1 (0 : Rd d)
  have := isProbabilityMeasure_sphMeas (show 1 ≤ d by omega) ε y
  rw [covariance_congr_ae (ae_sphereAvg_eq_sub_normalized hh ε x) (ae_sphereAvg_eq_sub_normalized hh ε y),
    hh.1.covariance_sphereAvg_sub hd hε one_pos hε one_pos x 0 y 0, logCov_eq_logEnergy,
    logEnergy_comm (sphMeas 1 0) (sphMeas ε y), logEnergy_sphMeas hd hε hε x y,
    logEnergy_sphMeas hd hε one_pos x 0, logEnergy_sphMeas hd hε one_pos y 0, logEnergy_sphMeas_self hd one_pos 0]
  have e : ∀ u : Rd d, ε⁻¹ • (x + ε • u - y) = ε⁻¹ • (x - y) + u := fun u => by
    rw [show x + ε • u - y = (x - y) + ε • u by abel, smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  simp only [Real.log_one, neg_zero, inv_one, one_smul, sub_zero, zero_add, e]
  unfold sphPotAvg sphPotOff
  ring

theorem log_one_div_max_eq {ε : ℝ} (hε : 0 < ε) (v : Rd d) :
    Real.log (1 / max ε ‖v‖) = -Real.log ε - Real.log (max 1 ‖ε⁻¹ • v‖) := by
  have hm : max ε ‖v‖ = ε * max 1 ‖ε⁻¹ • v‖ := by
    rw [mul_max_of_nonneg _ _ hε.le, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε), ←
      mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [hm, one_div, Real.log_inv, Real.log_mul hε.ne' (by positivity)]
  ring

end Field

/-- **MOM's field facts** (`MomFieldFacts d`, blueprint L1, Lemmas L1.2(ii), L1.3(a), L1.3b) hold for every `d ≥ 2`. -/
theorem momFieldFacts (hd : 2 ≤ d) : MomFieldFacts d := by
  intro Ω _ P _ h hh
  refine ⟨fun ε hε _ => ⟨hh.isGaussianProcess_sphereAvg hd hε, fun x => hh.integral_sphereAvg hd hε x, ?_⟩,
    fun R => ?_⟩
  · simp_rw [hh.covariance_sphereAvg_eq hd hε]
    have h1 : Continuous fun p : Rd d × Rd d => sphPotAvg d (ε⁻¹ • (p.1 - p.2)) :=
      (continuous_sphPotAvg hd).comp (by fun_prop)
    have h2 : Continuous fun p : Rd d × Rd d => sphPotOff d ε p.1 :=
      (continuous_sphPotOff hd ε).comp continuous_fst
    have h3 : Continuous fun p : Rd d × Rd d => sphPotOff d ε p.2 :=
      (continuous_sphPotOff hd ε).comp continuous_snd
    exact (((continuous_const.add h1).sub h2).sub h3).add continuous_const
  · have hl : 0 ≤ Real.log (|R| + 2) := Real.log_nonneg (by linarith [abs_nonneg R])
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    refine ⟨2 ^ d + Real.log 4 + 2 * (2 ^ d + Real.log (|R| + 2)) + |sphEnergy d|, by positivity,
      fun ε hε hε1 x y hx hy => ?_⟩
    rw [hh.covariance_sphereAvg_eq hd hε, log_one_div_max_eq hε]
    have hA := abs_sphPotAvg_add_log_le hd (ε⁻¹ • (x - y))
    have hBx := abs_sphPotOff_le hd hε.le hε1 (hx.trans (le_abs_self R))
    have hBy := abs_sphPotOff_le hd hε.le hε1 (hy.trans (le_abs_self R))
    have hE := le_abs_self (sphEnergy d)
    have hE' := neg_abs_le (sphEnergy d)
    rw [abs_le] at hA hBx hBy ⊢
    constructor <;> linarith [hA.1, hA.2, hBx.1, hBx.2, hBy.1, hBy.2]

/-- **MOM's named input discharged** (`MomGMCFacts d α`, packet LBM-MOM2 (4)): for `d ≥ 2`, given GMC2B's `L¹`-phase input
when `α² ≥ d` (only `d = 2`, `α ∈ [√2, 2)` on the targets' path). -/
theorem momGMCFacts (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α) :
    MomGMCFacts d α :=
  ⟨momFieldFacts hd, fun _ _ h hh =>
    ⟨canonIsGMCOfInput_of_subcritical hd hL1 hh, fun ω => isLocallyFiniteMeasure_canonGMC hd α (h ω)⟩⟩

/-- `MomGMCFacts d α` in the `L²` phase `α² < d`, with no input. -/
theorem momGMCFacts_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : MomGMCFacts d α :=
  momGMCFacts hd fun h => absurd h (not_le.2 hα)

section Outputs

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Lemma A.2 (`n = ∞`) for the canonical GMC, every subcritical `α`** (GMC-6), given the `L¹`-phase input when
`α² ≥ d`. -/
theorem ae_isLocalPowerBound_canonGMC_of_subcritical (hd : 2 ≤ d) {α : ℝ}
    (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α) (hα : 0 < α) (hα' : α < Real.sqrt (2 * d))
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + α ^ 2 / 2 - Real.sqrt (2 * d) * α → IsLocalPowerBound (canonGMC α (h ω)) a :=
  ae_isLocalPowerBound_canonGMC (momGMCFacts hd hL1) hα hα' hh

/-- **Prop L1.18 (upper bound) for the canonical GMC, every subcritical `α`** (GMC-5). -/
theorem exists_lintegral_canonGMC_ball_rpow_le_of_subcritical (hd : 2 ≤ d) {α : ℝ}
    (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α) (hh : IsNormalizedLGF h P)
    {q : ℝ} (hq : 1 ≤ q) (hqα : α ^ 2 * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      AEMeasurable (fun ω => canonGMC α (h ω) (ball z r)) P ∧
        ∫⁻ ω, canonGMC α (h ω) (ball z r) ^ q ∂P ≤ ENNReal.ofReal (K * r ^ xiExp d (α ^ 2) q) :=
  exists_lintegral_canonGMC_ball_rpow_le (momGMCFacts hd hL1) hh hq hqα R

end Outputs

end LBMHigherDim
