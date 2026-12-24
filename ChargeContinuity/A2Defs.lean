import ChargeContinuity.StatementCheckAssignment
import ChargeContinuity.StatementModification
import StrongConfluence.GbdMain
import StrongConfluence.NoiMain

/-!
# The words (noise, stripped fields, pins)

| paper | Lean |
|---|---|
| `X`, `H_k`, (1.5) | `S.Hfine ω`, `S.H 0 k x ω` (as a continuous function `S.sharp k ω`) |
| `h = X + G`, the field pinned on the unit sphere | `S.h ω`, `S.G ω` (library; `h_eq`) |
| `X_k = X - H_k` | `Xk S k ω`; it is `Noi.X S 2^{-k} ω` for every `ω` (`Xk_eq`) |
| `m_{z,r}` for the density `φ` | `mean φ hr z g = (g(z + r·), φ)` |
| `g(z + rO·) - m` | `pinO φ hr O z g`, pinned by `φ` |
| `h_k(x)` for the density `φ` | `smoothAvg φ g k x = mean φ _ x g`, `r = 2^{-k}` (definitional) |
| scales below `r` within `c·scale` of `F` | `Noi.region c F r` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (affineComp ofCont affinePt testAffinePull)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A2

variable {d : ℕ}

/-- **`m_{z,r}`**: the average `(g(z + r·), φ)` of the distribution `g`, for the density `φ`. -/
def mean (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) (g : Distr d) : ℝ := similar hr z g φ.toFun

/-- **The field pinned at `(z,r)`** in the frame `O`: `g(z + rO·)` minus its average for the density `φ`. -/
def pinO (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : Distr d) : Distr d :=
  addF (similarO hr O z g) fun _ => -(similarO hr O z g φ.toFun)

theorem smoothAvg_eq_mean (φ : PinDensity (Space d)) (g : Distr d) (k : ℕ) (x : Space d) : smoothAvg φ g k x = mean φ (r := (2 : ℝ)⁻¹ ^ k) (by positivity) x g := rfl

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`X_k = X - H_k`**, the scales below `2^{-k}`. -/
def Xk (S : Setup K P) (k : ℕ) (ω : Ω) : Distr d := S.Hfine ω - ofCont (S.sharp k ω)

end ChargeContinuity.A2
