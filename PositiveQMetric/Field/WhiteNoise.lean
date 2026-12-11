import HigherDimLFPP.Field.FiniteRange
import HigherDimLFPP.Field.SymmetryLaw
import HigherDimLFPP.Field.Transport
import HigherDimLQGMetric.WNSplit.Sigma

/-!
# White noise and the sharp scale fields of §2

The kernel and isonormal white noise are reused verbatim. The scale coordinate is first in
`WhiteNoiseIndex`; the kernels vanish at nonpositive scales. Public scale arguments are positive
and public kernels satisfy precisely the paper's assumptions, so `bandVector` has no junk branch.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric

/-- Euclidean `ℝ^d`, including its Euclidean norm and Lebesgue measure. -/
abbrev Space (d : ℕ) := HigherDimLFPP.Rd d

/-- The isonormal index space, with the scale coordinate first. All our vectors are supported
in positive scales, realizing the paper's noise on `ℝ^d × (0,∞)`. -/
abbrev WhiteNoiseIndex (d : ℕ) := HigherDimLFPP.WN d

/-- White noise with Lebesgue control measure, in the library's isonormal formulation. -/
abbrev IsWhiteNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) := HigherDimLFPP.IsWhiteNoise P W

/-- The paper's nonnegative radial smooth compactly supported `L²`-normalized kernel. -/
abbrev NoiseKernel (d : ℕ) := {K : Space d → ℝ // HigherDimLFPP.IsLFPPKernel K}

/-- A positive physical scale; zero and negative cutoffs are outside the source domain. -/
abbrev Scale := {r : ℝ // 0 < r}

/-- The cutoff `2⁻ᵗ` for the nonnegative logarithmic time in (2.1). -/
def dyadicScale (t : ℝ≥0) : Scale := ⟨(2 : ℝ) ^ (-(t : ℝ)), Real.rpow_pos_of_pos (by norm_num) _⟩

/-- The white-noise integrand of a scale band, as a genuine `L²` vector. -/
def bandVector {d : ℕ} (K : NoiseKernel d) (a b : Scale) (x : Space d) : WhiteNoiseIndex d :=
  (HigherDimLFPP.memLp_bandKernel K.2 a.2 b.1 x).toLp _

/-- Exact bridge to the pinned library; its fallback branch is unreachable on our carrier. -/
theorem bandVector_eq_bandVec {d : ℕ} (K : NoiseKernel d) (a b : Scale) (x : Space d) :
    bandVector K a b x = HigherDimLFPP.bandVec K.1 a.1 b.1 x :=
  (HigherDimLFPP.bandVec_eq_toLp K.2 a.2 b.1 x).symm

/-- A scale-band stochastic integral, before choosing a continuous modification. -/
def bandIntegral {d : ℕ} {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (a b : Scale) (x : Space d) : Ω → ℝ := W (bandVector K a b x)

/-- The stochastic integral in (2.1). Continuous modifications are characterized separately. -/
def sharpIntegral {d : ℕ} {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (t : ℝ≥0) (x : Space d) : Ω → ℝ :=
  bandIntegral W K (dyadicScale t) ⟨1, zero_lt_one⟩ x

/-- Being a continuous version is a source-defined relation, not a choice of a version. -/
abbrev IsSharpVersion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex d → Ω → ℝ) (K : NoiseKernel d) (t : ℝ≥0)
    (H : Space d → Ω → ℝ) :=
  HigherDimLFPP.IsBandVersion P W K.1 (dyadicScale t).1 1 H

theorem dyadicScale_le_one (t : ℝ≥0) : (dyadicScale t).1 ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr t.2)

theorem log_inv_dyadicScale (t : ℝ≥0) : Real.log (1 / (dyadicScale t).1) = t * Real.log 2 := by
  rw [one_div, Real.log_inv, dyadicScale, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The variance normalization of (2.1), including `t = 0`. -/
theorem variance_sharpIntegral (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (t : ℝ≥0) (x : Space d) : Var[sharpIntegral W K t x; P] = t * Real.log 2 := by
  rw [sharpIntegral, bandIntegral, hW.variance_eq, bandVector_eq_bandVec,
    HigherDimLFPP.norm_bandVec_sq K.2 (dyadicScale t).2 (dyadicScale_le_one t),
    log_inv_dyadicScale]

theorem measurable_sharpIntegral (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (t : ℝ≥0) (x : Space d) : Measurable (sharpIntegral W K t x) := hW.measurable _

/-- Continuous, pointwise measurable versions of (2.1) exist. -/
theorem exists_sharpVersion (hW : IsWhiteNoise P W) (K : NoiseKernel d) (t : ℝ≥0) :
    ∃ H : Space d → Ω → ℝ, IsSharpVersion P W K t H :=
  HigherDimLFPP.exists_isBandVersion K.2 hW (dyadicScale t).2 1

/-- The continuous version is unique up to simultaneous almost-sure equality. -/
theorem sharpVersion_unique (K : NoiseKernel d) (t : ℝ≥0) {H H' : Space d → Ω → ℝ}
    (hH : IsSharpVersion P W K t H) (hH' : IsSharpVersion P W K t H') :
    ∀ᵐ ω ∂P, ∀ x, H x ω = H' x ω := hH.ae_eq_forall hH'

theorem variance_sharpVersion (hW : IsWhiteNoise P W) (K : NoiseKernel d) (t : ℝ≥0)
    {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K t H) (x : Space d) :
    Var[H x; P] = t * Real.log 2 := by
  rw [variance_congr (hH.ae_eq x), hW.variance_eq,
    HigherDimLFPP.norm_bandVec_sq K.2 (dyadicScale t).2 (dyadicScale_le_one t),
    log_inv_dyadicScale]

theorem measurable_sharpVersion_uncurry (K : NoiseKernel d) (t : ℝ≥0)
    {H : Space d → Ω → ℝ} (hH : IsSharpVersion P W K t H) :
    Measurable (Function.uncurry H) := hH.measurable_uncurry

/-- Additivity of stochastic integration at any intermediate physical scale. -/
theorem bandIntegral_add (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (a b c : Scale) (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) (x : Space d) :
    bandIntegral W K a c x =ᵐ[P]
      fun ω => bandIntegral W K a b x ω + bandIntegral W K b c x ω := by
  simpa only [bandIntegral, bandVector_eq_bandVec] using
    hW.bandVec_add_ae K.2 a.2 hab hbc x

/-- The sharp counterpart of the exact coarse/fine decomposition (2.10). -/
theorem sharpIntegral_split (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (k t : ℝ≥0) (hkt : k ≤ t) (x : Space d) :
    sharpIntegral W K t x =ᵐ[P] fun ω => sharpIntegral W K k x ω +
      bandIntegral W K (dyadicScale t) (dyadicScale k) x ω := by
  have hscale : (dyadicScale t).1 ≤ (dyadicScale k).1 :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hkt)
  simpa only [sharpIntegral, add_comm] using
    bandIntegral_add hW K (dyadicScale t) (dyadicScale k) ⟨1, zero_lt_one⟩
      hscale (dyadicScale_le_one k) x

/-- Disjoint scale bands give independent entire fields, not just independent point values. -/
theorem independent_bandIntegrals (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (a b a' b' : Scale) (h : b.1 ≤ a'.1) :
    IndepFun (fun ω x => bandIntegral W K a b x ω)
      (fun ω x => bandIntegral W K a' b' x ω) P := by
  simpa only [bandIntegral, bandVector_eq_bandVec] using
    hW.indepFun_bands K.2 a.2 a'.2 h

/-- Finite-range independence for arbitrary families of band integrals. -/
theorem independent_bandIntegrals_of_far (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    {S T : Type*} (a b : S → Scale) (a' b' : T → Scale)
    (x : S → Space d) (y : T → Space d)
    (hfar : ∀ s t, 2 * R * min (b s).1 (b' t).1 ≤ ‖x s - y t‖) :
    IndepFun (fun ω s => bandIntegral W K (a s) (b s) (x s) ω)
      (fun ω t => bandIntegral W K (a' t) (b' t) (y t) ω) P := by
  simpa only [bandIntegral, bandVector_eq_bandVec] using
    hW.indepFun_bandVec_of_far K.2 hR (fun s => (a s).2) (fun t => (a' t).2) hfar

/-- Scale/translation covariance of arbitrary band families, as equality of entire joint laws. -/
theorem bandIntegral_scaling (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (r : Scale) (z : Space d) {I : Type*} (a b : I → Scale) (x : I → Space d) :
    P.map (fun ω i => bandIntegral W K
      ⟨r.1 * (a i).1, mul_pos r.2 (a i).2⟩
      ⟨r.1 * (b i).1, mul_pos r.2 (b i).2⟩ (z + r.1 • x i) ω) =
        P.map (fun ω i => bandIntegral W K (a i) (b i) (x i) ω) := by
  simpa only [bandIntegral, bandVector_eq_bandVec, LinearIsometryEquiv.coe_refl, id_eq] using
    hW.map_bandVec_sim_mul_eq hW K.2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2
      (a := fun i => (a i).1) (b := fun i => (b i).1) (fun i => (a i).2) x

/-- The paper's `U + B_{Rr}^{Eucl}`, written as a union of Euclidean balls. -/
def noiseNeighborhood (U : Set (Space d)) (Rr : ℝ) : Set (Space d) :=
  {y | ∃ x ∈ U, ‖x - y‖ < Rr}

/-- Exact support localization of the band vector, before any probability argument. -/
theorem bandVector_localized (K : NoiseKernel d) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0) (a b : Scale) {U : Set (Space d)}
    {x : Space d} (hx : x ∈ U) :
    bandVector K a b x ∈ HigherDimLQGMetric.wnsNoiseSpace (noiseNeighborhood U (R * b.1)) b.1 := by
  have hR0 := K.2.radius_pos hR
  have hcoe := HigherDimLFPP.coeFn_bandVec K.2 a.2 b.1 x
  rw [bandVector_eq_bandVec]
  filter_upwards [hcoe] with p hp hpn
  rw [hp, HigherDimLFPP.bandKernel]
  by_cases ht : p.1 ∈ Ioo a.1 b.1
  · rw [indicator_of_mem ht]
    have ht0 : 0 < p.1 := a.2.trans ht.1
    have hfar : R * b.1 ≤ ‖x - p.2‖ := by
      by_contra h
      exact hpn ⟨⟨ht0, ht.2⟩, x, hx, lt_of_not_ge h⟩
    exact HigherDimLFPP.scaleKernel_eq_zero_of_le hR ht0
      ((mul_le_mul_of_nonneg_left ht.2.le hR0.le).trans hfar)
  · exact indicator_of_notMem ht _

omit [MeasurableSpace Ω] in
/-- Noise below scale `b` determines the field on `U` using only the indicated neighborhood.
The library sigma algebra uses `(0,b)`; adjoining the endpoint does not change white noise. -/
theorem measurable_bandIntegral_local (K : NoiseKernel d) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0) (a b : Scale) {U : Set (Space d)}
    {x : Space d} (hx : x ∈ U) :
    Measurable[HigherDimLQGMetric.wnsSigma0 W (noiseNeighborhood U (R * b.1)) b.1]
      (bandIntegral W K a b x) :=
  HigherDimLQGMetric.measurable_wnsSigma0 W (bandVector_localized K hR a b hx)

end PositiveQMetric
