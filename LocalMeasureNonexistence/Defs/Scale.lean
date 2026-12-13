import LocalMeasureNonexistence.Defs.Basic
import GMCTilings.GMC.Insert
import Mathlib.Probability.ProductMeasure

/-!
# DEF-B: the scale-system definitions (packet P-LM-DEFS)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, (5), (10) and l. 255–261 (the shift `θ`, the skew product
`T(ω,c) = (θω, c + Z(ω_0))`, the measure `ν = P ⊗ dc`; graph node `LM:eq10`, closed here as a definition), Appendix A
(l. 582–592, the future σ-algebra), (12) (l. 309, `Φ_{ω,c}`), l. 317–320 (`M(ω,c)`), and the translate of `Φ` used on
punctured balls (l. 335, 372, 381).

Copied verbatim from section DEF-B of the normative probe `planning/drafts/PLAN-LM/Probe.lean` (l. 131–159; namespace
`LocalMeasureNonexistence` instead of `LocalMeasureNonexistence.Plan`). Definitions only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace LocalMeasureNonexistence

variable {d : ℕ}

/-- The left shift `(θω)_n = ω_{n+1}` (LM (5), (10)). -/
def shiftZ {E : Type*} (ω : ℤ → E) : ℤ → E := fun n => ω (n + 1)

/-- `T(ω,c) = (θω, c + Z(ω_0))` (LM (10); `Z = F_0(0)` for the shells). -/
def skewT {E : Type*} (Z : E → ℝ) (x : (ℤ → E) × ℝ) : (ℤ → E) × ℝ := (shiftZ x.1, x.2 + Z (x.1 0))

/-- `T⁻¹(ω,c) = (θ⁻¹ω, c − Z(ω_{-1}))`. -/
def skewTinv {E : Type*} (Z : E → ℝ) (x : (ℤ → E) × ℝ) : (ℤ → E) × ℝ :=
  (fun n => x.1 (n - 1), x.2 - Z (x.1 (-1)))

/-- `ν = P ⊗ dc` on `(ℤ → E) × ℝ` with `P = μ^{⊗ℤ}` (LM l. 255–261). -/
def scaleNu {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] : Measure ((ℤ → E) × ℝ) :=
  (Measure.infinitePi fun _ : ℤ => μ).prod volume

/-- The σ-algebra of the future path `((ω_n)_{n ≥ 0}, c)` (Appendix A, l. 582–592). -/
def futureSigma (E : Type*) [MeasurableSpace E] : MeasurableSpace ((ℤ → E) × ℝ) :=
  MeasurableSpace.comap (fun x : (ℤ → E) × ℝ => ((fun n : ℕ => x.1 n), x.2)) inferInstance

/-- `Φ_{ω,c} = H_ω + c + Q log(1/|x|)` on `D*` (LM (12)); `logIns Q 0 x = -Q log|x|`. -/
def Phi (hd : 2 ≤ d) (Q : ℝ) {Ω : Type*} (H : Ω → DistRd d) (p : Ω × ℝ) : DistOn (dstar hd).1 :=
  restrictTo (dstar hd).1 (addConst (H p.1) p.2 + GMCTilings.distOfFun (GMCTilings.logIns Q 0))

/-- `M(ω,c) = m^{D*}_{Φ_{ω,c}}(A)` (LM l. 317–320). -/
def coneMass (hd : 2 ≤ d) (m : Assignment d) (Q : ℝ) {Ω : Type*} (H : Ω → DistRd d) (p : Ω × ℝ) : ℝ≥0∞ :=
  m (dstar hd) (Phi hd Q H p) (annulusSet hd 0)

/-- The translate `H(· − z) + c + Q log(1/|· − z|)` of `Φ` (whole-space; restricted to punctured balls at `z`). -/
def psiField (Q : ℝ) (z : Rd d) {Ω : Type*} (H : Ω → DistRd d) (p : Ω × ℝ) : DistRd d :=
  addConst (affineComp 1 (-z) (H p.1)) p.2 + GMCTilings.distOfFun (GMCTilings.logIns Q z)

end LocalMeasureNonexistence
