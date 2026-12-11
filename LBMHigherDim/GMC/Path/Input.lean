import LBMHigherDim.GMC.Path.PathRooted
import LBMHigherDim.GMC.Ident.Inputs

/-!
# `PathGMCInput d α`: the path GMC and the rooted measure (blueprint L1, Props L1.13, L1.14; ARCHITECTURE §4)

On the canonical space `(DistRd d, normLGFLaw d)`, with `µ_g = Ψ_α(g)` (`canonGMC α g`), `w_α` (`gmcWeight d α`), the
insertion `αK(z,·)` (GMCTilings' `Normalizer.insF α z`) and the LBM clock `F_g = pcafClock µ_g b` along a Brownian path `b`:
* `rooted` — **Prop L1.13 (4)** (GMC-11, weighted, triple `(ℝ^d, Leb, id)`): `E ∫ F(g,z) µ_g(dz) = ∫ w_α(z) E F(g + αK(z,·), z) dz`;
* `clockExists` — the clock exists (Theorem L2.10's set `Λ`: locally uniform dyadic limit, hence `F_g` continuous,
  nondecreasing, finite, `F_g(0) = 0`) for a.e. field, for `P_x`-a.e. path, every `x` (Prop L1.14 (b), first part);
* `firstMoment` — **Prop L1.14 (b)**: for every `x`, `P_x`-a.s., `E F_g(t) = ∫_0^t w_α(b_u) du` for all `t`;
* `pathRooted` — **Prop L1.13 for the path triple, with Prop L1.14 and the (a6) identification** (the path GMC
  `w_α(b_t) M^b(dt)` is the LBM clock `dF_g`): for every `x`, `P_x`-a.s., for every Borel `Φ ≥ 0`,
  `E ∫ Φ(g,t) dF_g(t) = ∫_{t>0} w_α(b_t) E Φ(g + αK(b_t,·), t) dt` (the form used by Lemma L6.13 (d), Theorem E).

`pathGMCInput` proves it for every `d ≥ 2` and every `α` from (N1) `CanonIsGMCOfInput d α`, the first moment
`CanonFirstMoment d α` and `CanonKatoInput d α` (a.s. `µ_g` is in the Kato class, Lemma 5.8 = LBM-ASM's
`ae_isKatoPB_lbmGMC`); `pathGMCInput_of_sq_lt` needs only `CanonKatoInput` in the `L²` phase `α² < d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

/-- **Lemma 5.8 on the canonical space**: a.s. `Ψ_α(g)` is in the Kato class `𝒦_pb` (LBM-ASM's `ae_isKatoPB_lbmGMC`,
from `MomFieldFacts` and, in the `L¹` phase, `CanonL1PhaseInput`). -/
def CanonKatoInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (canonGMC α g)

/-- **The path GMC and the rooted measure** (Props L1.13, L1.14; ARCHITECTURE §4, row `PathGMCInput`). -/
structure PathGMCInput (d : ℕ) (α : ℝ) : Prop where
  rooted : ∀ {F : DistRd d × Rd d → ℝ≥0∞}, Measurable F →
    ∫⁻ g, ∫⁻ z, F (g, z) ∂(canonGMC α g) ∂(normLGFLaw d) =
      ∫⁻ z, ENNReal.ofReal (gmcWeight d α z) * ∫⁻ g, F (g + GMCTilings.Normalizer.insF α z, z) ∂(normLGFLaw d)
  clockExists : ∀ x : Euc d, ∀ᵐ b ∂(bm x), ∀ᵐ g ∂(normLGFLaw d), GMCTilings.ClockExists (canonGMC α g) b
  firstMoment : ∀ x : Euc d, ∀ᵐ b ∂(bm x), ∀ t : ℝ≥0,
    ∫⁻ g, pcafClock (canonGMC α g) b t ∂(normLGFLaw d) =
      ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (gmcWeight d α (b u.toNNReal))
  pathRooted : ∀ x : Euc d, ∀ᵐ b ∂(bm x), ∀ {Φ : DistRd d × ℝ → ℝ≥0∞}, Measurable Φ →
    ∫⁻ g, ∫⁻ t, Φ (g, t) ∂clockMeasure (pcafClock (canonGMC α g) b) ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) *
        ∫⁻ g, Φ (g + GMCTilings.Normalizer.insF α (b t.toNNReal), t) ∂(normLGFLaw d)

/-- On `Λ`, `F_g((0, t]) = F_g(t)`. -/
theorem clockMeasure_Ioc_zero_eq (hd : 2 ≤ d) {g : DistRd d} {b : BrownianPath d}
    (hg : GMCTilings.ClockExists (canonGMC α g) b) (t : ℝ≥0) :
    clockMeasure (pcafClock (canonGMC α g) b) (Ioc 0 t) = pcafClock (canonGMC α g) b t := by
  have := isLocallyFiniteMeasure_canonGMC hd α g
  rw [PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock b) (PCAF.ClockExists.continuous_pcafClock hg)
    (PCAF.ClockExists.pcafClock_ne_top hg)]
  simp only [PCAF.pathReal, Real.toNNReal_coe, Real.toNNReal_zero, PCAF.pcafClock_zero, ENNReal.toReal_zero, sub_zero]
  exact ENNReal.ofReal_toReal (PCAF.ClockExists.pcafClock_ne_top hg t)

/-- **Prop L1.14 (b) along a good path**: `E F_g(t) = ∫_0^t w_α(b_u) du`. -/
theorem IsGoodPath.lintegral_pcafClock (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    {b : BrownianPath d} (hb : IsGoodPath α b) (t : ℝ≥0) :
    ∫⁻ g, pcafClock (canonGMC α g) b t ∂(normLGFLaw d) =
      ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (gmcWeight d α (b u.toNNReal)) := by
  have h := hb.lintegral_clockInt_Ioc hd hin hfm le_rfl t.coe_nonneg
  simp only [clockInt, lintegral_indicator_one measurableSet_Ioc] at h
  rw [← lintegral_congr_ae (hb.clockExists.mono fun g hg => clockMeasure_Ioc_zero_eq hd hg t), h,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioc (0 : ℝ) t
  · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu.1), indicator_of_mem hu, indicator_of_mem hu, Pi.one_apply,
      one_mul]
  · by_cases hu0 : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu0, indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]
    · rw [indicator_of_notMem hu0, indicator_of_notMem hu]

/-- **`PathGMCInput d α`** (Props L1.13, L1.14), for every `d ≥ 2` and every `α`, from (N1), the first moment and the
Kato property of the canonical GMC. -/
theorem pathGMCInput (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (hK : CanonKatoInput d α) : PathGMCInput d α where
  rooted hF := lintegral_canonGMC_rooted hd hin hfm hF
  clockExists x := (ae_isGoodPath hd hin hfm hK x).mono fun _ hb => hb.clockExists
  firstMoment x := (ae_isGoodPath hd hin hfm hK x).mono fun _ hb t => hb.lintegral_pcafClock hd hin hfm t
  pathRooted x := (ae_isGoodPath hd hin hfm hK x).mono fun _ hb _ hΦ => hb.lintegral_clockMeasure hd hin hfm hΦ

/-- **`PathGMCInput d α` in the `L²` phase** `α² < d` (all GMC parameters of the targets for `d ≥ 3`): only the Kato
property remains as a hypothesis. -/
theorem pathGMCInput_of_sq_lt (hd : 2 ≤ d) (hα : α ^ 2 < d) (hK : CanonKatoInput d α) : PathGMCInput d α :=
  pathGMCInput hd (canonIsGMCOfInput hd hα) (canonFirstMoment_of_sq_lt hd hα) hK

/-- **`PathGMCInput d α` for every subcritical `α`**, given `CanonL1PhaseInput` in the `L¹` phase (packet GMC1). -/
theorem pathGMCInput_of_subcritical (hd : 2 ≤ d) (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α)
    (hfm : CanonFirstMoment d α) (hK : CanonKatoInput d α) : PathGMCInput d α :=
  pathGMCInput hd (canonIsGMCOfInput_of_subcritical hd hL1) hfm hK

end LBMHigherDim
