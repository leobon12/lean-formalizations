import PositiveQMetric.Field.KernelVectors
import PositiveQMetric.Field.LFPP

/-! # Stationary convolution and sharp LFPP families

The stochastic integrand uses the arbitrary kernel and compact mollifier of the source.
All physical scales in the public API are positive. Continuous realizations are obtained by
pairing the fine random distribution with `mollifierTest`; no arbitrary version is chosen here.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal NNReal
namespace PositiveQMetric
open HigherDimLFPP (WN Rd bandVecM)
open HigherDimLQGMetric (posM)
variable {d : ℕ} [NeZero d]

/-- The fine-scale convolution integrand, as a genuine element of the white-noise Hilbert space. -/
def convolutionVector (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d) (ε : Scale)
    (x : Space d) : WhiteNoiseIndex d :=
  (KernelBand.memLp_wnsFn_fine K b.2 (mollifierTest ρ ε x)).toLp _

/-- Exact compatibility with the measure-level library integrand; pairability is proved. -/
theorem convolutionVector_eq_wnsFine (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d)
    (ε : Scale) (x : Space d) :
    convolutionVector K b ρ ε x = KernelBand.wnsFine K b.1 (mollifierTest ρ ε x) := by
  apply Lp.ext
  exact (KernelBand.memLp_wnsFn_fine K b.2 (mollifierTest ρ ε x)).coeFn_toLp.trans
    (KernelBand.coeFn_wnsFine K b.2 (mollifierTest ρ ε x)).symm

/-- The literal stationary convolution white-noise integral with fine cutoff `b`. -/
def convolutionIntegral {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d) (ε : Scale)
    (x : Space d) : Ω → ℝ := W (convolutionVector K b ρ ε x)

/-- The field `X_t = H_{0,∞} * ρ_{2⁻ᵗ}` in §2. -/
def stationaryIntegral {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (ρ : Mollifier d) (t : ℝ≥0) (x : Space d) : Ω → ℝ :=
  convolutionIntegral W K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x

/-- The continuous stationary field paired from an actual fine distribution. -/
def stationaryField (ρ : Mollifier d) (t : ℝ≥0) (Hfine : Distribution d) : Space d → ℝ :=
  mollify ρ (dyadicScale t) Hfine

/-- The internal path metric `D_t(x,y;U)` of the stationary convolution field. -/
def stationaryDistanceIn (ξ : ℝ) (ρ : Mollifier d) (t : ℝ≥0) (Hfine : Distribution d)
    (U : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  weightedDistanceIn ξ (stationaryField ρ t Hfine) U x y

/-- The sharp LFPP family uses the same path infimum with the continuous version of `H_t`. -/
def sharpDistanceIn (ξ : ℝ) (H : Space d → ℝ) (U : Set (Space d))
    (x y : Space d) : ℝ≥0∞ := weightedDistanceIn ξ H U x y

omit [NeZero d] in
theorem continuous_stationaryField (ρ : Mollifier d) (t : ℝ≥0) (Hfine : Distribution d) :
    Continuous (stationaryField ρ t Hfine) := continuous_mollify ρ (dyadicScale t) Hfine

omit [NeZero d] in
theorem measurable_stationaryField (ρ : Mollifier d) (t : ℝ≥0) :
    Measurable fun p : Distribution d × Space d => stationaryField ρ t p.1 p.2 :=
  measurable_mollify ρ (dyadicScale t)

omit [NeZero d] in
theorem stationaryDistanceIn_eq_lfppDistanceIn (ξ : ℝ) (ρ : Mollifier d) (t : ℝ≥0)
    (Hfine : Distribution d) (U : Set (Space d)) (x y : Space d) :
    stationaryDistanceIn ξ ρ t Hfine U x y = lfppDistanceIn ξ ρ (dyadicScale t) Hfine U x y := rfl

omit [NeZero d] in
/-- Spatial endpoint continuity of the constrained stationary approximants. -/
theorem continuousOn_stationaryDistanceIn (ξ : ℝ) (ρ : Mollifier d) (t : ℝ≥0)
    (F : Distribution d) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U) :
    ContinuousOn (fun p : Space d × Space d => stationaryDistanceIn ξ ρ t F U p.1 p.2)
      (U ×ˢ U) := continuousOn_lfppDistanceIn ξ ρ (dyadicScale t) F hU hUc

omit [NeZero d] in
/-- Finiteness of the constrained stationary approximants in an open connected set. -/
theorem stationaryDistanceIn_ne_top (ξ : ℝ) (ρ : Mollifier d) (t : ℝ≥0)
    (F : Distribution d) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) : stationaryDistanceIn ξ ρ t F U x y ≠ ∞ :=
  lfppDistanceIn_ne_top ξ ρ (dyadicScale t) F hU hUc hx hy

omit [NeZero d] in
/-- Borel measurability of every constrained stationary distance. -/
theorem measurable_stationaryDistanceIn (ξ : ℝ) (ρ : Mollifier d) (t : ℝ≥0)
    {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    Measurable fun F : Distribution d => stationaryDistanceIn ξ ρ t F U x y :=
  measurable_lfppDistanceIn ξ ρ (dyadicScale t) hU x y

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

theorem measurable_convolutionIntegral (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (b : Scale) (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    Measurable (convolutionIntegral W K b ρ ε x) := hW.measurable _

/-- Pairing the fine random distribution realizes the literal stochastic integral. -/
theorem stationaryField_ae_eq_integral (K : NoiseKernel d) (ρ : Mollifier d) (t : ℝ≥0)
    {Hfine : Ω → Distribution d}
    (hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P]
      W (KernelBand.wnsFine K 1 φ)) (x : Space d) :
    (fun ω => stationaryField ρ t (Hfine ω) x) =ᵐ[P] stationaryIntegral W K ρ t x := by
  simpa only [stationaryField, mollify, stationaryIntegral, convolutionIntegral,
    convolutionVector_eq_wnsFine] using hp (mollifierTest ρ (dyadicScale t) x)

end PositiveQMetric
