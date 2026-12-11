import LBMHigherDim.Params.Basic
import LBMHigherDim.GMC.Canon
import LBMHigherDim.GMC.GaussMart
import LBMHigherDim.Brownian.Basic
import LBMHigherDim.Brownian.BridgeDensity
import LBMHigherDim.PCAF.Clock
import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.TimeChange.Conditional
import LBMHigherDim.TimeChange.Canonical
import LBMHigherDim.Sphere.Linear
import LBMHigherDim.Field.Zoom

/-!
# The pending prototype lemmas, proved (packet LBM-TIDY)

The 15 non-anchor `sorry` lemmas that `planning/tools/gen_frozen.py` quarantined in `LBMHigherDim/Prototype/Pending.lean` at the
switch (ruling L64), with their approved statements verbatim and their full names, each proved by the library theorem that
already establishes it (mostly the primed copy written by the proof packets):

* `Subcritical.sqrt_lt_coupling`, `alpha_mem`, `alpha_mul_coupling`, `alpha_eq_of_two`, `alpha_surj` (Lemma L0.2):
  `Params/Basic.lean` (`Subcritical.sqrt_lt_coupling'`, …, `alpha_surj'`);
* `canonGMC_addConst` (Theorem L1.22(c)): `GMC/Canon.lean`; `isGaussMartApprox_gs` (R2-L1#01 (c)): `GMC/GaussMart.lean`;
* `bm_eq_map_pathFrom`: `Brownian/Basic.lean` (`rfl`); `bridge_eq_withDensity` ((Br1) of L3): `Brownian/BridgeDensity.lean`;
* `clock_eq_pcafClock` (ruling L7): `PCAF.coe_clock_eq_pcafClock` (`PCAF/Clock.lean`);
* `isStrictPCAF_pcafClock` (Theorem L2.10 (b)–(d)): `kato_isStrictPCAF` (`PCAF/Unconditional.lean`);
* `hasStrongMarkovTC_of_integrated`, `isStrongMarkovFamily_of_tc` (L22, L26; L2A): `TimeChange/Conditional.lean`,
  `TimeChange/Canonical.lean`;
* `measurable_xiFlat` (Lemma L4.10′(a),(c)): `Sphere/Linear.lean`; `sphereAvg_zoomField` (L5 (2.19)): `Field/Zoom.lean`.
-/

section Params

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LBMHigherDim

namespace Subcritical

variable {d : ℕ} {γ : ℝ}

/-- Lemma L0.2(a): `Q > √(2d)`. -/
theorem sqrt_lt_coupling (h : Subcritical d γ) : Real.sqrt (2 * d) < GMCTilings.coupling d γ :=
  h.sqrt_lt_coupling'

/-- Lemma L0.2(a): `0 < α < α_c`. -/
theorem alpha_mem (h : Subcritical d γ) : GMCTilings.alpha d γ ∈ Set.Ioo 0 (alphaC d) :=
  h.alpha_mem'

/-- Lemma L0.2(a), B–G (2.8): `αQ = 2 + α²/2`. -/
theorem alpha_mul_coupling (h : Subcritical d γ) :
    GMCTilings.alpha d γ * GMCTilings.coupling d γ = 2 + GMCTilings.alpha d γ ^ 2 / 2 :=
  h.alpha_mul_coupling'

/-- Lemma L0.2(a): for `d = 2`, `α = γ`. -/
theorem alpha_eq_of_two (h : Subcritical d γ) (hd : d = 2) : GMCTilings.alpha d γ = γ :=
  h.alpha_eq_of_two' hd

end Subcritical

/-- Lemma L0.2(c): `γ ↦ α(d, γ)` is a bijection of `(0, √(2d))` onto `(0, α_c(d))`, so "for all `γ`" = "for all `α`". -/
theorem alpha_surj {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioo 0 (alphaC d)) :
    ∃ γ, Subcritical d γ ∧ GMCTilings.alpha d γ = α :=
  alpha_surj' hd hα

end LBMHigherDim

end Params

section GMC

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Constants: `Ψ_α(g + c) = e^{αc} Ψ_α(g)` whenever `g_1(0)` is defined by a convergent limit. -/
theorem canonGMC_addConst (α : ℝ) (g : DistRd d) (hg : ∀ c, sphereAvg (addConst g c) 1 0 = sphereAvg g 1 0 + c)
    (c : ℝ) : canonGMC α (addConst g c) = ENNReal.ofReal (Real.exp (α * c)) • canonGMC α g :=
  canonGMC_addConst' α g hg c

/-- The Gram–Schmidt scheme is a Gaussian martingale approximation of every normalized LGF (R2-L1#01 (c)). -/
theorem isGaussMartApprox_gs (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGaussMartApprox P h
      (fun n => ⨆ i ∈ Finset.range n, MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance)
      (fun n ω => gsField n (h ω)) :=
  isGaussMartApprox_gs' hd hh

end LBMHigherDim

end GMC

section Brownian

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- Bridge to GMCTilings' `pathFrom` (definitional). -/
theorem bm_eq_map_pathFrom (x : Euc d) : bm x = (euclideanWienerLaw d).map (GMCTilings.pathFrom x) :=
  bm_eq_map_pathFrom' x

/-- (Br1) (L3): on `𝓕⁰_s`, `s < t`, the bridge law has density `p_{t−s}(B_s, y)/p_t(x,y)` w.r.t. `P_x`. -/
theorem bridge_eq_withDensity (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet[pathSigma d s] A) :
    bridge x y t A = ∫⁻ ω in A, ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) ∂(bm x) :=
  bridge_eq_withDensity' x y hst hA

end LBMHigherDim

end Brownian

section PCAF

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- Bridge to GMCTilings' `clock` (ruling L7; R3-d): on `Λ = ClockExists ν ω` they agree. -/
theorem clock_eq_pcafClock (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ω : BrownianPath d}
    (hω : GMCTilings.ClockExists ν ω) (t : ℝ≥0) : (GMCTilings.clock ν ω t : ℝ≥0∞) = pcafClock ν ω t :=
  PCAF.coe_clock_eq_pcafClock hω t

/-- Theorem L2.10 (b),(c),(d): for `ν ∈ 𝒦_pb` the clock is a strict PCAF with the Revuz formula, characterized by (5.6). -/
theorem isStrictPCAF_pcafClock (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) :
    IsStrictPCAF (pcafClock ν) ∧ HasRevuzFormula (pcafClock ν) ν ∧ HasGreenMartingale (pcafClock ν) ν :=
  kato_isStrictPCAF hd hν

end LBMHigherDim

end PCAF

section LBM

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- L22 (2), L26: the integrated form implies the conditional form, on the event where the LBM is defined from every start.
`X` is `𝒢`-adapted only up to `P_x`-null sets; `Y_t = B_{C_t}` (`B_0` where `C_t = ∞`) is right-continuous and `𝒢`-adapted for
every path, hence `𝒢`-progressive, `Y_S` is `𝒢_S`-measurable and `X_S = Y_S` `P_x`-a.s. (L2A Lemma L2A.1b). -/
theorem hasStrongMarkovTC_of_integrated (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤))
    (h : HasStrongMarkovTCIntegrated ν) : HasStrongMarkovTC ν :=
  hasStrongMarkovTC_of_integrated' hd hν hinc h

/-- The canonical-space form is a corollary of L0's form (S-1), on the event where the LBM is defined from every start: `X` is
`𝒢`-adapted up to `P_x`-null sets (`X = Y` on `Λ*`, `Y` `𝒢`-progressive, L2A Lemma L2A.1b), so optional times of `X`'s own
filtration give `𝒢`-stopping times up to null sets. -/
theorem isStrongMarkovFamily_of_tc (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤))
    (h : HasStrongMarkovTC ν) : IsStrongMarkovFamily (lbmLawFrom ν) :=
  isStrongMarkovFamily_of_tc' hd hν hinc h

end LBMHigherDim

end LBM

section Sphere

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Lemma L4.10′(a),(c): `(t, ω) ↦ Ξ♭(ω)_t` is Borel, and `Ξ♭(ω)_t` depends only on the past increments `β^t(ω)`. -/
theorem measurable_xiFlat (d : ℕ) :
    Measurable (fun p : ℝ × C(ℝ, ℝ) => xiFlat d p.2 p.1) ∧
    ∀ (ω ω' : C(ℝ, ℝ)) (t : ℝ), (∀ u, 0 ≤ u → ω (t - u) - ω t = ω' (t - u) - ω' t) → xiFlat d ω t = xiFlat d ω' t :=
  measurable_xiFlat' d

end LBMHigherDim

end Sphere

section Cone

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The identity behind `zoomPassage`: `h^{t,b}_1(0) = h_{e^{−t}}(z) − h_1(z) − κt + b` whenever the spherical averages of `h`
at `z` are given by convergent limits (Lemma 3.3 of L1, `(log|·|)_1(0) = 0`). -/
theorem sphereAvg_zoomField (hd : 2 ≤ d) (Q β : ℝ) (z : Rd d) (t b : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, sphereAvg (zoomField Q β z t b (h ω)) 1 0 =
      sphereAvg (h ω) (Real.exp (-t)) z - sphereAvg (h ω) 1 z - (Q - β) * t + b :=
  sphereAvg_zoomField' hd Q β z t b hh

end LBMHigherDim

end Cone
