import MinkowskiContent.Identify.Limit
import MinkowskiContent.Chaos.Measure
import LBMHigherDim.Field.GMCScaling

/-!
# Identification of the chaos with LBM's canonical GMC (packet MC-7; blueprint A §A14.3 = C §C.10.ID)

**Main theorem** (`canonGMC_hbar_eq`): on every white-noise space `(Ω, P, W)`, for `d ≥ 2`, `0 < γ`, `γ² < 2d`,
almost surely
  `canonGMC γ h̄ = M_X.withDensity (x ↦ c_K e^{γ F(x)})`,
with `h̄ = hbar P W`, `F = couplingF P W` (MA-1: `h̄ = X + F`), `M_X = chaosMeasure P W γ` (MC-3) and the deterministic
constant `c_K = cK d γ ∈ (0, ∞)` (`cK_pos`), which depends only on `(d, γ)`:
`c_K = lim_{s ↓ 0} gmcConst · s^{γ²/2} · E e^{γ ⟨X, ρ_{s,0}⟩}` (`tendsto_cKFun`).

Route (blueprint A14.3, route 1, with GMCTilings' mollifier in place of sphere averages and `𝓖_t = 𝓕_t ⊔ σ(X₁(0))`):
* for `f ≥ 0` in `C_c` vanishing near the unit sphere, `E[µ(f) | 𝓖_n] = c_K ∫ f e^{γF} dA_n` a.s.
  (`condExp_integral_canonGMC_ae_eq` and `exp_mul_condMass0_eq`, `A_n = chaosApprox P W γ n`);
* Lévy's upward theorem (`ae_tendsto_condExp_gSigma`) and the a.s. vague convergence `A_n → M_X` (MC-3) give
  `µ(f) = c_K ∫ f e^{γF} dM_X` a.s. (`ae_integral_canonGMC_eq_of_support`);
* the unit sphere is null for both measures (first moments), and the countable family `offFam` (GMCTilings' `vagueFam`
  times cutoffs `sphCut m` vanishing near the sphere, positive and negative parts) determines locally finite measures
  not charging the sphere (`eq_of_integral_offFam_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)
open ConformalDimension.Chaos (hbar bandField)
open MinkowskiContent.Field
open MinkowskiContent.Chaos (chaosApprox chaosMeasure chaosDens isParam_of)
open GMCTilings (mollField mollTest gmcDens gmcInt gmcConst vagueFam)
open LBMHigherDim (canonGMC)

namespace MinkowskiContent.Identify

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The martingale identity in terms of the chaos approximations -/

/-- `e^{−γ²t/2} e^{−γX₁(0)} ∫ f e^{γ(X_t + G)} = ∫ f e^{γF} dA_t` on the good event. -/
theorem exp_mul_condMass0_eq [NeZero d] (hd1 : 1 ≤ d) {ω : Ω} (hω : ω ∈ goodSet P W) (γ t : ℝ)
    (f : Rd d → ℝ) :
    Real.exp (-(γ ^ 2 / 2 * t)) * condMass0 P W γ t f ω =
      ∫ x, f x * Real.exp (γ * couplingF P W ω x) ∂(chaosApprox P W γ t ω) := by
  rw [MinkowskiContent.Chaos.integral_chaosApprox, condMass0, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [chaosDens]
  have hc : cShift P W t ω x = xAvg P W ω + (bandField P W t x ω + couplingF P W ω x) := by
    linarith [cShift_sub_xAvg hd1 hω t x]
  have e1 : Real.exp (γ * (xAvg P W ω + (bandField P W t x ω + couplingF P W ω x))) =
      Real.exp (γ * xAvg P W ω) * Real.exp (γ * bandField P W t x ω) * Real.exp (γ * couplingF P W ω x) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) =
      Real.exp (γ * bandField P W t x ω) * Real.exp (-(γ ^ 2 / 2 * t)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(γ * xAvg P W ω)) * Real.exp (γ * xAvg P W ω) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hc, e1, e2]
  linear_combination (Real.exp (-(γ ^ 2 / 2 * t)) * f x * Real.exp (γ * bandField P W t x ω) *
    Real.exp (γ * couplingF P W ω x)) * e3

/-! ## The identity for one test function -/

theorem exp_neg_le_of_le {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 8 / η ≤ n) : Real.exp (-(n : ℝ)) ≤ η / 8 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have h2 := Real.add_one_le_exp (n : ℝ)
  calc (η / 8)⁻¹ = 8 / η := by rw [inv_div]
    _ ≤ n := hn
    _ ≤ Real.exp n := by linarith

/-- **`µ(f) = c_K ∫ f e^{γF} dM_X` a.s.** for `f ≥ 0` in `C_c` vanishing on the `η`-neighbourhood of the unit sphere. -/
theorem ae_integral_canonGMC_eq_of_support [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ}
    (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) {η : ℝ} (hη : 0 < η) (hfη : ∀ x, f x ≠ 0 → η ≤ |‖x‖ - 1|) :
    ∀ᵐ ω ∂P, ∫ x, f x ∂(canonGMC γ (hbar P W ω)) =
      cK d γ * ∫ x, f x * Real.exp (γ * couplingF P W ω x) ∂(chaosMeasure P W γ ω) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨N, hN⟩ := exists_nat_ge (8 / η)
  set μf : Ω → ℝ := fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) with hμf
  have hB3 : ∀ᵐ ω ∂P, ∀ n : ℕ, N ≤ n →
      P[μf | gSigma P W n] ω = Real.exp (-(γ ^ 2 / 2 * n)) * cK d γ * condMass0 P W γ n f ω := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · filter_upwards [condExp_integral_canonGMC_ae_eq hd hW hγ hγd hf hfc hf0 hη hfη (Nat.cast_nonneg n)
        (exp_neg_le_of_le hη (hN.trans (by exact_mod_cast hn)))] with ω hω _
      exact hω
    · exact ae_of_all _ fun ω h => absurd h hn
  filter_upwards [hB3, ae_tendsto_condExp_gSigma hd hW hγ hγd hf hfc hf0,
    MinkowskiContent.Chaos.ae_isVagueLimitSeq_chaosMeasure hW (isParam_of hγ hγd), ae_mem_goodSet hd hW]
    with ω h3 hlev hvag hω
  have hK : Tendsto (fun n : ℕ => ∫ x, f x * Real.exp (γ * couplingF P W ω x) ∂(chaosApprox P W γ n ω)) atTop
      (𝓝 (∫ x, f x * Real.exp (γ * couplingF P W ω x) ∂(chaosMeasure P W γ ω))) :=
    hvag.2 _ (hf.mul ((couplingF P W ω).continuous.const_mul γ).rexp) hfc.mul_right
  have heq : ∀ n : ℕ, N ≤ n → P[μf | gSigma P W n] ω =
      cK d γ * ∫ x, f x * Real.exp (γ * couplingF P W ω x) ∂(chaosApprox P W γ n ω) := by
    intro n hn
    rw [h3 n hn, ← exp_mul_condMass0_eq hd1 hω]
    ring
  refine tendsto_nhds_unique hlev ((hK.const_mul (cK d γ)).congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (heq n hn).symm

/-- **`c_K > 0`.** -/
theorem cK_pos [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d) : 0 < cK d γ := by
  have hnn : 0 ≤ cK d γ := by
    refine ge_of_tendsto (tendsto_cKFun hd hγ hγd) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact cKFun_nonneg γ (le_of_lt hs)
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have := hW.isProbabilityMeasure
  have hh := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hid := ae_integral_canonGMC_eq_of_support hd hW hγ hγd continuous_bump0 hasCompactSupport_bump0
    bump0_nonneg one_pos (fun x hx => bump0_support x hx)
  rw [← h0] at hid
  simp only [zero_mul] at hid
  have hE := LBMHigherDim.integral_integral_canonGMC_of_sq_lt_two_mul hd hγd hh continuous_bump0
    hasCompactSupport_bump0 bump0_nonneg
  rw [integral_congr_ae hid, integral_zero] at hE
  have hpos : 0 < ∫ x, bump0 d x * LBMHigherDim.gmcWeight d γ x :=
    (continuous_bump0.mul (LBMHigherDim.continuous_gmcWeight hd γ)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hasCompactSupport_bump0.mul_right
      (fun x => mul_nonneg (bump0_nonneg x) (LBMHigherDim.gmcWeight_pos d γ x).le)
      (x := EuclideanSpace.single (0 : Fin d) (3 : ℝ))
      (by rw [bump0_center, one_mul]; exact (LBMHigherDim.gmcWeight_pos d γ _).ne')
  linarith

/-! ## A countable family of test functions away from the unit sphere -/

/-- `χ_m(x) = min(1, max(0, m ||x| − 1| − 1))`: continuous, `0` on the `1/m`-neighbourhood of the unit sphere, `→ 1`
off the sphere. -/
def sphCut (d : ℕ) (m : ℕ) (x : Rd d) : ℝ := min 1 (max 0 ((m : ℝ) * |‖x‖ - 1| - 1))

theorem continuous_sphCut (m : ℕ) : Continuous (sphCut d m) := by
  unfold sphCut; fun_prop

theorem sphCut_nonneg (m : ℕ) (x : Rd d) : 0 ≤ sphCut d m x :=
  le_min zero_le_one (le_max_left _ _)

theorem sphCut_le_one (m : ℕ) (x : Rd d) : sphCut d m x ≤ 1 := min_le_left _ _

theorem sphCut_support {m : ℕ} {x : Rd d} (hx : sphCut d m x ≠ 0) : 1 / ((m : ℝ) + 1) ≤ |‖x‖ - 1| := by
  have h1 : 0 < (m : ℝ) * |‖x‖ - 1| - 1 := by
    by_contra hn
    exact hx (by unfold sphCut; rw [max_eq_left (not_lt.1 hn)]; simp)
  have hm : (0 : ℝ) < m := by
    by_contra hm
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 hm) (Nat.cast_nonneg m)
    rw [this, zero_mul] at h1
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (‖x‖ - 1)]

theorem tendsto_sphCut {x : Rd d} (hx : x ∉ Metric.sphere (0 : Rd d) 1) :
    Tendsto (fun m : ℕ => sphCut d m x) atTop (𝓝 1) := by
  have hpos : 0 < |‖x‖ - 1| := by
    rw [abs_pos, sub_ne_zero]
    intro h
    exact hx (by rw [mem_sphere_zero_iff_norm]; exact h)
  obtain ⟨M, hM⟩ := exists_nat_ge (2 / |‖x‖ - 1|)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop M] with m hm
  have h2 : 2 ≤ (m : ℝ) * |‖x‖ - 1| := by
    have : (2 / |‖x‖ - 1|) ≤ m := hM.trans (by exact_mod_cast hm)
    rwa [div_le_iff₀ hpos] at this
  unfold sphCut
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- The countable family: positive (`b = true`) and negative parts of `vagueFam d n k · χ_m`. -/
def offFam (d : ℕ) (n k m : ℕ) (b : Bool) (x : Rd d) : ℝ :=
  bif b then max (vagueFam d n k x * sphCut d m x) 0 else max (-(vagueFam d n k x * sphCut d m x)) 0

theorem continuous_offFam (n k m : ℕ) (b : Bool) : Continuous (offFam d n k m b) := by
  have h := (GMCTilings.continuous_vagueFam (d := d) n k).mul (continuous_sphCut (d := d) m)
  cases b
  · exact h.neg.max continuous_const
  · exact h.max continuous_const

theorem offFam_nonneg (n k m : ℕ) (b : Bool) (x : Rd d) : 0 ≤ offFam d n k m b x := by
  cases b <;> exact le_max_right _ _

theorem offFam_eq_zero {n k m : ℕ} {b : Bool} {x : Rd d} (hx : vagueFam d n k x * sphCut d m x = 0) :
    offFam d n k m b x = 0 := by
  cases b <;> simp [offFam, hx]

theorem hasCompactSupport_offFam (n k m : ℕ) (b : Bool) : HasCompactSupport (offFam d n k m b) := by
  refine (GMCTilings.hasCompactSupport_vagueFam (d := d) n k).mono fun x hx => ?_
  intro h0
  exact hx (offFam_eq_zero (by rw [h0, zero_mul]))

theorem offFam_support {n k m : ℕ} {b : Bool} {x : Rd d} (hx : offFam d n k m b x ≠ 0) :
    1 / ((m : ℝ) + 1) ≤ |‖x‖ - 1| := by
  refine sphCut_support fun h0 => hx (offFam_eq_zero (by rw [h0, mul_zero]))

theorem offFam_sub (n k m : ℕ) (x : Rd d) :
    offFam d n k m true x - offFam d n k m false x = vagueFam d n k x * sphCut d m x :=
  max_zero_sub_max_neg_zero_eq_self _

/-- **Two locally finite measures not charging the unit sphere and agreeing on `offFam` are equal.** -/
theorem eq_of_integral_offFam_eq {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hμ : μ (Metric.sphere 0 1) = 0) (hν : ν (Metric.sphere 0 1) = 0)
    (h : ∀ n k m : ℕ, ∀ b : Bool, ∫ x, offFam d n k m b x ∂μ = ∫ x, offFam d n k m b x ∂ν) : μ = ν := by
  refine LBMHigherDim.ext_of_integral_vagueFam_eq fun n k => ?_
  have key : ∀ (ρ : Measure (Rd d)) [IsLocallyFiniteMeasure ρ], ρ (Metric.sphere 0 1) = 0 →
      Tendsto (fun m : ℕ => ∫ x, offFam d n k m true x ∂ρ - ∫ x, offFam d n k m false x ∂ρ) atTop
        (𝓝 (∫ x, vagueFam d n k x ∂ρ)) := by
    intro ρ _ hρ
    have hv := GMCTilings.continuous_vagueFam (d := d) n k
    have hvc := GMCTilings.hasCompactSupport_vagueFam (d := d) n k
    have e : ∀ m : ℕ, ∫ x, offFam d n k m true x ∂ρ - ∫ x, offFam d n k m false x ∂ρ =
        ∫ x, vagueFam d n k x * sphCut d m x ∂ρ := by
      intro m
      rw [← integral_sub ((continuous_offFam n k m true).integrable_of_hasCompactSupport
        (hasCompactSupport_offFam n k m true)) ((continuous_offFam n k m false).integrable_of_hasCompactSupport
        (hasCompactSupport_offFam n k m false))]
      simp_rw [offFam_sub]
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun x => |vagueFam d n k x|)
      (fun m => (hv.mul (continuous_sphCut m)).aestronglyMeasurable)
      (hv.abs.integrable_of_hasCompactSupport hvc.abs) (fun m => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphCut_nonneg m x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (sphCut_le_one m x)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
      simpa using (tendsto_sphCut hx).const_mul (vagueFam d n k x)
  have h1 := key μ hμ
  have h2 := key ν hν
  simp_rw [h n k _ true, h n k _ false] at h1
  exact tendsto_nhds_unique h1 h2

/-! ## The main theorem -/

/-- The unit sphere is a null set for `canonGMC γ h̄`, almost surely (its mean measure is `∫_S w_γ = 0`). -/
theorem ae_canonGMC_hbar_sphere [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 < 2 * d) :
    ∀ᵐ ω ∂P, canonGMC γ (hbar P W ω) (Metric.sphere 0 1) = 0 := by
  have := hW.isProbabilityMeasure
  have hh := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hS : MeasurableSet (Metric.sphere (0 : Rd d) 1) := Metric.isClosed_sphere.measurableSet
  have h := LBMHigherDim.lintegral_canonGMC_apply_of_sq_lt_two_mul hd hγd hh hS
  have hvol : (volume : Measure (Rd d)) (Metric.sphere 0 1) = 0 := Measure.addHaar_sphere volume 0 1
  rw [setLIntegral_measure_zero _ _ hvol] at h
  have hm : Measurable fun ω => canonGMC γ (hbar P W ω) (Metric.sphere 0 1) :=
    (Measure.measurable_coe hS).comp ((LBMHigherDim.measurable_canonGMC' γ).comp hh.1.measurable)
  exact (lintegral_eq_zero_iff hm).1 h

/-- **Identification of the chaos with LBM's canonical GMC** (blueprint A14.3 = C.10.ID): on every white-noise space,
for `d ≥ 2`, `0 < γ`, `γ² < 2d`, almost surely `canonGMC γ h̄ = c_K e^{γF} · M_X`, with the deterministic constant
`c_K = cK d γ > 0` (`cK_pos`). -/
theorem canonGMC_hbar_eq [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 < 2 * d) :
    ∀ᵐ ω ∂P, canonGMC γ (hbar P W ω) =
      (chaosMeasure P W γ ω).withDensity fun x => ENNReal.ofReal (cK d γ * Real.exp (γ * couplingF P W ω x)) := by
  have := hW.isProbabilityMeasure
  have hfam : ∀ᵐ ω ∂P, ∀ n k m : ℕ, ∀ b : Bool, ∫ x, offFam d n k m b x ∂(canonGMC γ (hbar P W ω)) =
      cK d γ * ∫ x, offFam d n k m b x * Real.exp (γ * couplingF P W ω x) ∂(chaosMeasure P W γ ω) := by
    simp only [ae_all_iff]
    intro n k m b
    exact ae_integral_canonGMC_eq_of_support hd hW hγ hγd (continuous_offFam n k m b)
      (hasCompactSupport_offFam n k m b) (offFam_nonneg n k m b) (η := 1 / ((m : ℝ) + 1)) (by positivity)
      (fun x hx => offFam_support hx)
  have hS : MeasurableSet (Metric.sphere (0 : Rd d) 1) := Metric.isClosed_sphere.measurableSet
  have hMS := MinkowskiContent.Chaos.ae_chaosMeasure_null hW (isParam_of hγ hγd) hS
    (Measure.addHaar_sphere volume 0 1)
  filter_upwards [hfam, ae_canonGMC_hbar_sphere hd hW hγd, hMS] with ω h1 h2 h3
  have hρc : Continuous fun x => cK d γ * Real.exp (γ * couplingF P W ω x) :=
    continuous_const.mul ((couplingF P W ω).continuous.const_mul γ).rexp
  have hρm : Measurable fun x => ENNReal.ofReal (cK d γ * Real.exp (γ * couplingF P W ω x)) :=
    hρc.measurable.ennreal_ofReal
  have : IsLocallyFiniteMeasure (canonGMC γ (hbar P W ω)) :=
    LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ _
  have : IsLocallyFiniteMeasure ((chaosMeasure P W γ ω).withDensity fun x =>
      ENNReal.ofReal (cK d γ * Real.exp (γ * couplingF P W ω x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hρc
  refine eq_of_integral_offFam_eq h2 ?_ fun n k m b => ?_
  · rw [withDensity_apply _ hS]
    exact setLIntegral_measure_zero _ _ h3
  · rw [h1 n k m b, integral_withDensity_eq_integral_toReal_smul hρm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (cK_pos hd hγ hγd).le (Real.exp_pos _).le), smul_eq_mul]
    ring

/-- **The form consumed by MA-8**: a deterministic `c_K ∈ (0, ∞)` with `canonGMC γ h̄ = M_X.withDensity(c_K e^{γF})`
almost surely, for `0 < γ < √(2d)`. -/
theorem exists_canonGMC_hbar_eq [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ < Real.sqrt (2 * d)) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ᵐ ω ∂P, canonGMC γ (hbar P W ω) =
      (chaosMeasure P W γ ω).withDensity fun x => ENNReal.ofReal (cK * Real.exp (γ * couplingF P W ω x)) := by
  have hγ2 : γ ^ 2 < 2 * d := (Real.lt_sqrt hγ.le).1 hγd
  exact ⟨cK d γ, cK_pos hd hγ hγ2, canonGMC_hbar_eq hd hW hγ hγ2⟩

end MinkowskiContent.Identify
