import LBMHigherDim.Frozen.LbmA1
import LBMHigherDim.Frozen.LbmA4
import LBMHigherDim.Frozen.IsGMCOfCanonGMC
import LBMHigherDim.Params.Basic
import LBMHigherDim.PCAF.Main
import LBMHigherDim.PCAF.Clock
import LBMHigherDim.GMC.FirstMoment
import LBMHigherDim.Tidy.Bridges
import GMCTilings.Clock.Exists
import ParameterizedWalk.Brownian.PCAFUniqueness
import ParameterizedWalk.Glue.PCAFStrictMono
import ParameterizedWalk.Paper.S1Admissible
import ParameterizedWalk.Revised.FullSupport

/-!
# The setting of §8.2 of the revised paper: the γ-GMC `µ_{h,γ}` on `D` (packet PW2-G)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §8.2, PDF p. 54: "Fix a dimension `d ≥ 2` and let
`γ ∈ (0, √(2d) − √(2d−2))`. Fix bounded domains `U ⋐ V ⋐ D` with `U` Lipschitz. Let `h` be the restriction to `D` of the
whole-space log-correlated Gaussian field with unit sphere average zero at the origin, and let `µ_{h,γ}` be its γ-GMC measure on
`D`."

* The field: a whole-space log-correlated Gaussian field normalized by `h_1(0) = 0` is `IsNormalizedLGF h P`
  (HigherDimLQGMetric; any probability space). Its γ-GMC is LBMHigherDim's canonical GMC `canonGMC γ (h ω)`, certified to be the
  spherical-average GMC (`∫ ψ ε^{γ²/2} e^{γ h_ε} dx → ∫ ψ dM` in probability, `LBMHigherDim.isGMCOf_canonGMC`). The GMC of the
  restriction of `h` to `D` is the restriction to `D` of the whole-space GMC: `gmcOn γ (h ω) D = (canonGMC γ (h ω)).restrict D`
  (`isGMCOf_gmcOn`: it is the spherical-average GMC of `h` on `D`, test functions supported in `D`).
* Parameters: the printed `γ` is LBMHigherDim's GMC parameter `α`; the LQG parameter with `α(d, γ_L) = γ` is
  `gammaL d γ = gammaOfAlpha d γ` (LBMHigherDim Lemma L0.2(c)), subcritical since `γ < √(2d) − √(2d−2) < α_c(d)`; so
  `lbmGMC d (gammaL d γ) = canonGMC γ` (`lbmGMC_gammaL`).
* (8.27): `d + γ²/2 − √(2d)γ > d − 1` (`InGMCRange.exponent_gt`).
* Decay (Proposition 8.9's proof, [BG25] Lemma A.2): `ae_decayCondition` from `lbm_a1`.
* Full support / strict increase from every start ([BG25] Theorem 5.12 (B1, B3)): `ae_hasFullSupport` from `lbm_a4`, through
  GMCTilings' identification `ae_measurePCAF_eq_pwClock'` of PW's PCAF of `2ν|_D` with the killed clock of `ν` (`ν = µ/2`:
  speed-2 convention, "the clock is `F(2t)/2`") and LBMHigherDim's `coe_clock_eq_pcafClock`, `pcafClock_smul`.
* `ae_isAdmissible`, `ae_definition_1_3`: a.s. `µ_{h,γ}` is admissible (frozen `IsAdmissible`, and printed Definition 1.3 via
  `Paper.definition_1_3_iff_isAdmissible`) on every bounded open `D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalkGMC

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-! ### The measure and the parameter range -/

/-- **`µ_{h,γ}`, the γ-GMC of `h` on `D`**: the canonical (spherical-average) γ-GMC of the whole-space field, restricted to
`D`. -/
noncomputable def gmcOn (γ : ℝ) (g : DistRd d) (D : Set (Euc d)) : Measure (Euc d) :=
  (LBMHigherDim.canonGMC γ g).restrict D

/-- The printed range of §8.2: `0 < γ < √(2d) − √(2d−2)`. -/
def InGMCRange (d : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ γ < Real.sqrt (2 * d) - Real.sqrt (2 * d - 2)

/-- The LQG parameter `γ_L` with `α(d, γ_L) = γ` (LBMHigherDim Lemma L0.2(c)). -/
noncomputable def gammaL (d : ℕ) (γ : ℝ) : ℝ := LBMHigherDim.gammaOfAlpha d γ

namespace InGMCRange

variable {γ : ℝ}

theorem pos (h : InGMCRange d γ) : 0 < γ := h.1

theorem lt_sqrt (h : InGMCRange d γ) : γ < Real.sqrt (2 * d) := by
  have : 0 ≤ Real.sqrt (2 * d - 2) := Real.sqrt_nonneg _
  linarith [h.2]

theorem lt_two_mul_sqrt (h : InGMCRange d γ) : γ < 2 * Real.sqrt (2 * d) := by
  have := h.lt_sqrt
  have : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
  linarith

/-- `γ < α_c(d) = √(2d) − √(2d−4)`. -/
theorem lt_alphaC (hd : 2 ≤ d) (h : InGMCRange d γ) : γ < LBMHigherDim.alphaC d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Real.sqrt (2 * d - 4) < Real.sqrt (2 * d - 2) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  unfold LBMHigherDim.alphaC
  linarith [h.2]

theorem mem_Ioo_alphaC (hd : 2 ≤ d) (h : InGMCRange d γ) : γ ∈ Set.Ioo 0 (LBMHigherDim.alphaC d) :=
  ⟨h.1, h.lt_alphaC hd⟩

/-- **(8.27)**: `d + γ²/2 − √(2d)γ > d − 1`. -/
theorem exponent_gt (hd : 2 ≤ d) (h : InGMCRange d γ) :
    (d : ℝ) - 1 < d + γ ^ 2 / 2 - Real.sqrt (2 * d) * γ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt (2 * d - 2) ^ 2 = 2 * d - 2 := Real.sq_sqrt (by linarith)
  have h0 : 0 ≤ Real.sqrt (2 * d - 2) := Real.sqrt_nonneg _
  have hlt : Real.sqrt (2 * d - 2) < Real.sqrt (2 * d) - γ := by linarith [h.2]
  have hsq : Real.sqrt (2 * d - 2) ^ 2 < (Real.sqrt (2 * d) - γ) ^ 2 := by
    exact pow_lt_pow_left₀ hlt h0 two_ne_zero
  nlinarith

/-- The upper exponent is below `d`: `d + γ²/2 − √(2d)γ < d`. -/
theorem exponent_lt (h : InGMCRange d γ) :
    (d : ℝ) + γ ^ 2 / 2 - Real.sqrt (2 * d) * γ < d := by
  have h1 := h.lt_two_mul_sqrt
  have h0 := h.pos
  nlinarith

/-- The LQG parameter is subcritical and has `α(d, γ_L) = γ`. -/
theorem subcritical_gammaL (hd : 2 ≤ d) (h : InGMCRange d γ) : LBMHigherDim.Subcritical d (gammaL d γ) :=
  (LBMHigherDim.subcritical_gammaOfAlpha hd (h.mem_Ioo_alphaC hd)).1

theorem alpha_gammaL (hd : 2 ≤ d) (h : InGMCRange d γ) : GMCTilings.alpha d (gammaL d γ) = γ :=
  (LBMHigherDim.subcritical_gammaOfAlpha hd (h.mem_Ioo_alphaC hd)).2.2

/-- The Revuz measure of LBMHigherDim at `γ_L` is the γ-GMC. -/
theorem lbmGMC_gammaL (hd : 2 ≤ d) (h : InGMCRange d γ) (g : DistRd d) :
    LBMHigherDim.lbmGMC d (gammaL d γ) g = LBMHigherDim.canonGMC γ g := by
  unfold LBMHigherDim.lbmGMC
  rw [h.alpha_gammaL hd]

end InGMCRange

/-! ### Faithfulness: `gmcOn` is the spherical-average GMC of `h` on `D` -/

/-- **`µ_{h,γ}` is the γ-GMC of `h` on `D`** in the sense of Definition L0.5 of LBMHigherDim (`IsGMCOf`): for every
continuous `ψ` with compact support in `D`, `∫ ψ ε^{γ²/2} e^{γ h_ε} dx → ∫ ψ dµ_{h,γ}` in probability. -/
theorem isGMCOf_gmcOn (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < Real.sqrt (2 * d)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (D : Set (Euc d)) :
    LBMHigherDim.IsGMCOf P γ h D fun ω => gmcOn γ (h ω) D := by
  intro ψ hψ hψc hψD
  have hmain := LBMHigherDim.isGMCOf_canonGMC hd hγ hγ' hh ψ hψ hψc (subset_univ _)
  have heq : ∀ ω, ∫ x, ψ x ∂(gmcOn γ (h ω) D) = ∫ x, ψ x ∂(LBMHigherDim.canonGMC γ (h ω)) := by
    intro ω
    unfold gmcOn
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hne
    exact hx (hψD (subset_tsupport ψ hne))
  simp_rw [heq]
  exact hmain

/-! ### Upper ball bounds: the decay condition -/

/-- A local power bound with exponent `a ∈ (d − 1, d)` gives the decay condition (1.15) on every bounded `D`, with
`δ = d − a ∈ (0, 1)`. -/
theorem decayCondition_of_isLocalPowerBound {μ : Measure (Euc d)} {a : ℝ} (ha : LBMHigherDim.IsLocalPowerBound μ a)
    (ha1 : (d : ℝ) - 1 < a) (ha2 : a < d) {D : Set (Euc d)} (hDb : Bornology.IsBounded D) {ν : Measure (Euc d)}
    (hν : ν ≤ μ) : ∃ C : ℝ, DecayCondition D ν ((d : ℝ) - a) C := by
  obtain ⟨R, hR⟩ := hDb.subset_closedBall (0 : Euc d)
  obtain ⟨C, hC⟩ := ha (max R 1) (by positivity)
  refine ⟨max C 1, by linarith, by linarith, by positivity, fun z hz r hr0 hr1 => ?_⟩
  rcases hr0.eq_or_lt with hr | hr
  · subst hr
    simp
  have hz' : z ∈ closedBall (0 : Euc d) (max R 1) := closedBall_subset_closedBall (le_max_left _ _) (hR hz)
  have h1 := hC z hz' r ⟨hr, hr1.le⟩
  have e : (d : ℝ) - ((d : ℝ) - a) = a := by ring
  rw [e]
  refine (hν _).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  have : 0 ≤ r ^ a := Real.rpow_nonneg hr.le a
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

/-- A local power bound with exponent `a ∈ (d − 1, d)` gives GMCTilings' `IsLocallyDecaying (d − a)` for every measure below
it. -/
theorem isLocallyDecaying_of_isLocalPowerBound {μ : Measure (Euc d)} {a : ℝ} (ha : LBMHigherDim.IsLocalPowerBound μ a)
    (ha1 : (d : ℝ) - 1 < a) (ha2 : a < d) {ν : Measure (Euc d)} (hν : ν ≤ μ) :
    GMCTilings.IsLocallyDecaying ((d : ℝ) - a) ν :=
  fun _ => decayCondition_of_isLocalPowerBound ha ha1 ha2 isBounded_ball hν

/-- The midpoint exponent `a_γ ∈ (d − 1, d + γ²/2 − √(2d)γ)` used for the upper bounds. -/
noncomputable def decayExponent (d : ℕ) (γ : ℝ) : ℝ :=
  ((d : ℝ) - 1 + (d + γ ^ 2 / 2 - Real.sqrt (2 * d) * γ)) / 2

namespace InGMCRange

variable {γ : ℝ}

theorem decayExponent_gt (hd : 2 ≤ d) (h : InGMCRange d γ) : (d : ℝ) - 1 < decayExponent d γ := by
  have := h.exponent_gt hd
  unfold decayExponent
  linarith

theorem decayExponent_lt (hd : 2 ≤ d) (h : InGMCRange d γ) :
    decayExponent d γ < d + γ ^ 2 / 2 - Real.sqrt (2 * d) * γ := by
  have := h.exponent_gt hd
  unfold decayExponent
  linarith

theorem decayExponent_lt_d (hd : 2 ≤ d) (h : InGMCRange d γ) : decayExponent d γ < d :=
  (h.decayExponent_lt hd).trans h.exponent_lt

end InGMCRange

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

/-- **The upper ball bound of [BG25] Lemma A.2** (`lbm_a1`), at the exponent `decayExponent d γ ∈ (d − 1, d)`. -/
theorem ae_isLocalPowerBound (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + γ ^ 2 / 2 - Real.sqrt (2 * d) * γ →
      LBMHigherDim.IsLocalPowerBound (LBMHigherDim.canonGMC γ (h ω)) a := by
  filter_upwards [LBMHigherDim.lbm_a1 (hγ.subcritical_gammaL hd) hh] with ω hω a ha
  have h1 := hω.1 a (by rwa [hγ.alpha_gammaL hd])
  rwa [hγ.lbmGMC_gammaL hd] at h1

/-- **The decay condition (1.15)** for `µ_{h,γ}` (Proposition 8.9's proof, first part): almost surely, on every bounded `D`,
with `δ = d − decayExponent d γ ∈ (0, 1)`. -/
theorem ae_decayCondition (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ D : Set (Euc d), Bornology.IsBounded D →
      ∃ C : ℝ, DecayCondition D (gmcOn γ (h ω) D) ((d : ℝ) - decayExponent d γ) C := by
  filter_upwards [ae_isLocalPowerBound hd hγ hh] with ω hω D hDb
  exact decayCondition_of_isLocalPowerBound (hω _ (hγ.decayExponent_lt hd)) (hγ.decayExponent_gt hd)
    (hγ.decayExponent_lt_d hd) hDb Measure.restrict_le_self

/-- The strict increase of the LBM clock from every start ([BG25] Theorem 5.12 (B3), `lbm_a4`), for the γ-GMC and the paths
`x + W` of the standard Brownian motion `W`. -/
theorem ae_pcafClock_strictMono (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d,
      LBMHigherDim.pcafClock (LBMHigherDim.canonGMC γ (h ω)) (GMCTilings.pathFrom x w) 0 = 0 ∧
        StrictMono (LBMHigherDim.pcafClock (LBMHigherDim.canonGMC γ (h ω)) (GMCTilings.pathFrom x w)) := by
  filter_upwards [LBMHigherDim.lbm_a4 (hγ.subcritical_gammaL hd) hh] with ω hω x
  have hx := hω x
  rw [LBMHigherDim.bm_eq_map_pathFrom] at hx
  have hx' := ae_of_ae_map (GMCTilings.measurable_pathFrom x).aemeasurable hx
  filter_upwards [hx'] with w hw
  rw [hγ.lbmGMC_gammaL hd] at hw
  exact ⟨hw.1, hw.2.2.2.1⟩

end Field

/-! ### Full support of the PCAF -/

/-- The scalar `2⁻¹ • µ` is locally finite with `µ`. -/
theorem isLocallyFiniteMeasure_half_smul (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure ((2⁻¹ : ℝ≥0∞) • μ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hfin⟩ := μ.finiteAt_nhds x
  refine ⟨s, hs, ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) hfin

/-- `2 • (2⁻¹ • µ)|_D = µ|_D`: GMCTilings' `twoRestrict` of the half measure. -/
theorem twoRestrict_half_smul (μ : Measure (Euc d)) (D : Set (Euc d)) :
    GMCTilings.twoRestrict ((2⁻¹ : ℝ≥0∞) • μ) D = μ.restrict D := by
  unfold GMCTilings.twoRestrict
  rw [Measure.restrict_smul, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

/-- **Full support from strict increase of the clock**: if `µ` has a local power bound with exponent `a ∈ (d − 1, d)` and,
from every start `x`, the clock `pcafClock µ` along `x + W` is a.s. `0` at `0` and strictly increasing, then PW's PCAF of
`µ|_D` has full support on every bounded open `D` (`d ≥ 2`). The speed-2 convention: PW's PCAF of `µ|_D` is the killed clock
of `µ/2` at time `2s`, which is `F^µ_{2s}/2` (GMCTilings' `ae_measurePCAF_eq_pwClock'`, LBMHigherDim's `pcafClock_smul`). -/
theorem hasFullSupport_of_strictMono (hd : 2 ≤ d) {μ : Measure (Euc d)} [IsLocallyFiniteMeasure μ] {a : ℝ}
    (ha : LBMHigherDim.IsLocalPowerBound μ a) (ha1 : (d : ℝ) - 1 < a) (ha2 : a < d)
    (hstrict : ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d,
      LBMHigherDim.pcafClock μ (GMCTilings.pathFrom x w) 0 = 0 ∧
        StrictMono (LBMHigherDim.pcafClock μ (GMCTilings.pathFrom x w)))
    {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    HasFullSupport D (measurePCAF (μ.restrict D) D) := by
  set ν : Measure (Euc d) := (2⁻¹ : ℝ≥0∞) • μ with hνdef
  have : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_half_smul μ
  have hνle : ν ≤ μ := by
    intro s
    rw [hνdef, Measure.smul_apply, smul_eq_mul]
    calc (2⁻¹ : ℝ≥0∞) * μ s ≤ 1 * μ s := by gcongr; norm_num
      _ = μ s := one_mul _
  have hdec := isLocallyDecaying_of_isLocalPowerBound ha ha1 ha2 hνle
  have hδ0 : 0 < (d : ℝ) - a := by linarith
  intro x hx
  filter_upwards [GMCTilings.ae_measurePCAF_eq_pwClock' hd hδ0 hdec hD hDb hx,
    GMCTilings.ae_clockExists hd hδ0 hdec x, hstrict x, ae_startAt_zero x] with w hpw hex hF h0 t ht
  have htw := twoRestrict_half_smul μ D
  rw [← htw, hpw t]
  unfold GMCTilings.pwClock
  rw [GMCTilings.halfSpeed_startAt]
  obtain ⟨t₀, ht₀, hle⟩ := exists_pos_le_pathExitTime hD (f := startAt x w) (by rw [h0]; exact hx)
  have hmin : (0 : ℝ≥0) < min t t₀ := lt_min ht ht₀
  have hle2 : min t t₀ ≤ (min (t : ℝ≥0∞) (pathExitTime D (startAt x w))).toNNReal := by
    have hcoe : ((min t t₀ : ℝ≥0) : ℝ≥0∞) ≤ min (t : ℝ≥0∞) (pathExitTime D (startAt x w)) := by
      rw [ENNReal.coe_min]
      exact min_le_min le_rfl hle
    have hne : min (t : ℝ≥0∞) (pathExitTime D (startAt x w)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have := ENNReal.toNNReal_mono hne hcoe
    rwa [ENNReal.toNNReal_coe] at this
  set u : ℝ≥0 := 2 * (min (t : ℝ≥0∞) (pathExitTime D (startAt x w))).toNNReal with hu
  have hpos : 0 < u := mul_pos (by norm_num) (hmin.trans_le hle2)
  -- the clock of `ν` at `u` is half the strictly positive clock of `µ`
  have hc := LBMHigherDim.PCAF.coe_clock_eq_pcafClock hex u
  rw [hνdef, LBMHigherDim.pcafClock_smul (by norm_num)] at hc
  have hμpos : 0 < LBMHigherDim.pcafClock μ (GMCTilings.pathFrom x w) u := by
    have := hF.2 hpos
    rwa [hF.1] at this
  have hprod : (0 : ℝ≥0∞) < 2⁻¹ * LBMHigherDim.pcafClock μ (GMCTilings.pathFrom x w) u :=
    ENNReal.mul_pos (by norm_num) hμpos.ne'
  rw [← hc] at hprod
  exact_mod_cast hprod

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

/-- **Full support of the PCAF of `µ_{h,γ}`** (Proposition 8.9's proof, second part; [BG25] Theorem 5.12 (B1, B3)): almost
surely, on every bounded open `D`, PW's PCAF of `µ_{h,γ}` (speed-2 Brownian motion killed on leaving `D`) is positive at all
positive times from every start in `D`. -/
theorem ae_hasFullSupport (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D →
      HasFullSupport D (measurePCAF (gmcOn γ (h ω) D) D) := by
  filter_upwards [ae_isLocalPowerBound hd hγ hh, ae_pcafClock_strictMono hd hγ hh] with ω hpb hstrict D hD hDb
  have := LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ (h ω)
  exact hasFullSupport_of_strictMono hd (hpb _ (hγ.decayExponent_lt hd)) (hγ.decayExponent_gt hd)
    (hγ.decayExponent_lt_d hd) hstrict hD hDb

/-- **`µ_{h,γ}` is admissible** (frozen encoding `IsAdmissible`): almost surely, on every bounded open `D` (`d ≥ 2`). -/
theorem ae_isAdmissible (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D → IsAdmissible D (gmcOn γ (h ω) D) := by
  filter_upwards [ae_decayCondition hd hγ hh, ae_hasFullSupport hd hγ hh] with ω hdec hfull D hD hDb
  refine (isAdmissible_iff_hasFullSupport_measurePCAF hd hD hDb).2 ⟨?_, ?_, hfull D hD hDb⟩
  · unfold gmcOn
    rw [Measure.restrict_apply hD.measurableSet.compl, compl_inter_self, measure_empty]
  · obtain ⟨C, hC⟩ := hdec D hDb
    exact ⟨_, C, hC⟩

/-- **`µ_{h,γ}` is admissible in the printed sense of Definition 1.3** (decay condition and full quasi-support): almost surely,
on every bounded open `D` (`d ≥ 2`). Proof: `ae_isAdmissible` and `Paper.definition_1_3_iff_isAdmissible` (bridge B2). -/
theorem ae_definition_1_3 (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D → Paper.definition_1_3 D (gmcOn γ (h ω) D) := by
  filter_upwards [ae_isAdmissible hd hγ hh] with ω hω D hD hDb
  exact (Paper.definition_1_3_iff_isAdmissible hd hD hDb).2 (hω D hD hDb)

/-- **Export for Remark 1.5's GMC claim** (packet PW2-G): almost surely, on every bounded open `D`, `µ_{h,γ}` satisfies the
decay condition (1.15) (with `δ = d − decayExponent d γ ∈ (0, 1)`), and every PCAF `A` of `µ_{h,γ}` (`IsRevuzPCAF`) is, from
every start `x ∈ D`, almost surely strictly increasing on `[0, τ_D]` (and positive at all positive times). -/
theorem ae_decayCondition_and_strictMono (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D →
      (∃ C : ℝ, DecayCondition D (gmcOn γ (h ω) D) ((d : ℝ) - decayExponent d γ) C) ∧
      ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D (gmcOn γ (h ω) D) A →
        HasFullSupport D A ∧ ∀ x ∈ D, ∀ᵐ w ∂euclideanWienerLaw d,
          ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ pathExitTime D (startAt x w) → A (startAt x w) s < A (startAt x w) t := by
  filter_upwards [ae_decayCondition hd hγ hh, ae_isAdmissible hd hγ hh] with ω hdec hadm D hD hDb
  refine ⟨hdec D hDb, fun A hA => ?_⟩
  have hF : HasFullSupport D A := Revised.hasFullSupport_of_isAdmissible hd hD hDb (hadm D hD hDb) hA
  refine ⟨hF, fun x hx => ?_⟩
  filter_upwards [hA.ae_path_properties (by omega) hF hD hDb hx] with w hw
  exact hw.2.2.2.1

end Field

end ParameterizedWalkGMC
