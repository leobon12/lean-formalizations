import PositiveQMetric.S03.Inputs
import PositiveQMetric.S04.PointEnvelope
import Mathlib.Topology.Order.LiminfLimsup
import HigherDimLQGMetric.Metric.Lemma21
import HigherDimLQGMetric.WNSplit.Sigma
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Predecessor inputs for §5

Only inputs from §§2–4 are declared here. In particular no assertion of
SV-05.1–SV-05.8 is made into an input. Scalar sequence parameters below
are to be instantiated with the shared point/crossing quantiles and moment
maxima. These inputs record the outstanding producing results, not literature
assumptions.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- Producing step SV-02, stationarity in (2.1)/(2.10), used in (4.1):
the full continuous field at each cutoff has translation-invariant law.
`X` is the chosen sharp or stationary convolution field, throughout. -/
def FieldTranslationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ n : ℕ, ∀ z : Space d, IdentDistrib
    (fun ω => (X n ω).comp ⟨fun x => z + x, continuous_const.add continuous_id⟩)
    (X n) P P

/-- Producing step SV-04, Lemma 4.2, equation (4.6), text lines 946–950:
for either cutoff convention and all integers `0 ≤ j < n`, the point
quantiles change by at most `C sqrt((n-j)(n+1))`. -/
def PointQuantileSlowChangeInput (b : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j n : ℕ, j < n →
    |Real.log (b n) - Real.log (b j)| ≤
      C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1))

/-- Producing step SV-04, Lemma 4.1 and definition (4.3), text lines
883–885, 892–918: the normalized point logarithms are bounded and their
upper limit is `-chiP`. No full point limit is assumed. -/
def UpperPointRateInput (b : ℕ → ℝ) (chiP : ℝ) : Prop :=
  (∃ C : ℝ, ∀ n : ℕ,
    |Real.log (b n) / ((n : ℝ) * Real.log 2)| ≤ C) ∧
  limsup (fun n : ℕ => Real.log (b n) / ((n : ℝ) * Real.log 2)) atTop = -chiP

/-- Producing step SV-04.15, Lemma 4.5, equations (4.10)–(4.11), text
lines 1109–1130: the finite maximum of point moment roots contains the
reference geometry and has the global upper growth bound for every slack.
The exact source quantile factor is retained. -/
def PointMomentGrowthInput (b A : ℕ → ℝ) (chiP p q : ℝ) : Prop :=
  (∀ n : ℕ, (1 - q) ^ (1 / p) * b n ≤ A n) ∧
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    A n ≤ C * (2 : ℝ) ^ ((-chiP + δ) * n)

/-- Producing step SV-04.1, first assertion, text lines 864–868: for a
positive continuous density, the actual weighted length distance in an
open connected domain is the infimum over piecewise `C¹` weighted integrals.
This is the outstanding bridge between the shared integral LFPP API and
the generic arclength API, not a shell estimate. -/
def FiniteCutoffDistanceInput (d : ℕ) : Prop :=
  ∀ (xi : ℝ) (φ : C(Space d, ℝ)) (U : Set (Space d)),
    IsOpen U → IsPreconnected U → ∀ x ∈ U, ∀ y ∈ U,
      weightedDistanceIn xi φ U x y =
        HigherDimLQGMetric.weylDistOn (fun z => Real.exp (xi * φ z)) U x y

/-- Producing step SV-04.11, Proposition 4.4, the fixed-annulus fixed-quantile
conclusion used here. `chiA = 1 - xi*Qa`; no sign is imposed on `Qa`. -/
def AnnularQuantileRateInput (c : ℕ → ℝ) (chiA : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (c n) / ((n : ℝ) * Real.log 2)) atTop (𝓝 (-chiA))

/-- Producing step SV-01.5 / F-0, equation (2.1) (text lines 470–478):
`Var H_t(x) = t log 2`. For every deterministic center `z` and cutoff `m`,
the sharp field value `H_m(z)` is a centred Gaussian of variance `m log 2`.
`H k x ω` is the sharp field `H_k(x)` at the sample `ω`. -/
def CenterPointLawInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Space d → Ω → ℝ) : Prop :=
  ∀ (z : Space d) (m : ℕ),
    HasLaw (H m z) (gaussianReal 0 (Real.toNNReal ((m : ℝ) * Real.log 2))) P

/-- Producing step SV-01.5 / F-0, equation (2.1) and the independent
disjoint scale bands (text lines 470–490): for every deterministic center
`z` and integers `m, j`, the band increment `H_(m+j)(z) - H_m(z)` is a
centred Gaussian of variance `j log 2`. -/
def CenterBandLawInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Space d → Ω → ℝ) : Prop :=
  ∀ (z : Space d) (m j : ℕ),
    HasLaw (fun ω => H (m + j) z ω - H m z ω)
      (gaussianReal 0 (Real.toNNReal ((j : ℝ) * Real.log 2))) P

/-- Producing step SV-02 / SV-01.19, the exact split (4.1) (text lines
856–862), for one fixed cutoff convention `X`. For `ℓ ≤ n`:
`X_n = G_(ℓ,n) + F_(ℓ,n)` almost surely; the fine field is measurable; its
translate and `2^-ℓ`-rescaling about every point `y` has the law of `X_(n-ℓ)`
(`F_(ℓ,n)(y + 2^-ℓ ·) =_law X_(n-ℓ)`); and its value at `x ∈ cbox z ρ` is measurable for the white
noise at scales `< 2^-ℓ` in the coordinate cube `cbox z (ρ + B 2^-ℓ)`
(finite range `B`, including the mollifier support in the convolution case). -/
def FineSplitInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : HigherDimLFPP.WN d → Ω → ℝ) (X : ℕ → Ω → C(Space d, ℝ))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) (B : ℝ) : Prop :=
  ∀ ℓ n : ℕ, ℓ ≤ n →
    (∀ᵐ ω ∂P, X n ω = G ℓ n ω + F ℓ n ω) ∧ Measurable (F ℓ n) ∧
    (∀ y : Space d,
      IdentDistrib (fun ω => fieldPullback (rscale ℓ) y (F ℓ n ω)) (X (n - ℓ)) P P) ∧
    ∀ (z : Space d) (ρ : ℝ), 0 ≤ ρ → ∀ x ∈ HigherDimLFPP.DGZ.cbox z ρ,
      Measurable[HigherDimLQGMetric.wnsSigma P W
        (HigherDimLFPP.DGZ.cbox z (ρ + B * rscale ℓ)) (rscale ℓ)] (fun ω => F ℓ n ω x)

/-- Producing steps SV-02.1–.6 (Lemma 2.4 applied to the Cameron–Martin
Lipschitz infimum, with the mean bound of Lemma 2.5), as used at text lines
1245–1250: on the fixed set `V` the infimum of the coarse field `G_(ℓ,n)` has
mean at least `-K(ℓ+1)` and Gaussian lower tail with variance parameter
`K(ℓ+1)`, uniformly in `n ≥ ℓ`; the same for the full cutoff field `X_n`,
with `n` in place of `ℓ` (this includes `n = 0`). -/
def CoarseInfimumTailInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (G : ℕ → ℕ → Ω → C(Space d, ℝ))
    (V : Set (Space d)) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    (∀ ℓ n : ℕ, ℓ ≤ n → ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, G ℓ n ω x < -K * ((ℓ : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * K * ((ℓ : ℝ) + 1)))) ∧
    (∀ n : ℕ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, X n ω x < -K * ((n : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * K * ((n : ℝ) + 1))))

/-- Producing steps SV-02.3–.6 (Lemma 2.5: fixed-enlargement oscillation and
the fixed-width band compact supremum, after rescaling), as used in Lemma 5.4,
text lines 1327–1331: on each target cell `T m z` of the predetermined mesh and
for each of the finitely many relative depths `j < C₀`, the supremum of
`|H_(m+j)(x) - H_m(z)|` has a Gaussian tail with mean bound `A` and variance
parameter `σ²` depending only on fixed data (not on `m`, `z`). -/
def CellOscillationTailInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Space d → Ω → ℝ) (mesh : ℕ → Finset (Space d))
    (T : ℕ → Space d → Set (Space d)) (C0 : ℕ) : Prop :=
  ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ m : ℕ, ∀ z ∈ mesh m, ∀ j < C0, ∀ u : ℝ, 0 ≤ u →
    P.real {ω | ∃ x ∈ T m z, A + u < |H (m + j) x ω - H m z ω|} ≤
      2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))

/-- Producing step SV-04.17, equation (4.12), text lines 1131–1146: for every
loss `θ > 0` and every sufficiently small slack `η_p` of the point envelope
`B_n = Bn η_p n` there is `C_θ` such that, with probability tending to one as
`m → ∞` uniformly in `n ≥ m`, simultaneously for all nearby pairs,
`D_n(x,y;U) ≤ B_n C_θ Σ_{k=m}^n 2^{-(ξQ_p-θ)k} exp(ξ S_k(x,y))`, where
`S_k(x,y)` is the supremum of `H_k` over the tubes `T_k(x) ∪ T_k(y)` (with the
bounded-variance terminal residual included at `k = n` in the convolution
case). -/
def RawChainInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Dn : ℕ → Ω → Space d → Space d → ℝ) (Bn : ℝ → ℕ → ℝ)
    (S : ℕ → Ω → Space d → Space d → ℝ) (near : ℕ → Space d → Space d → Prop)
    (xi Qp : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP : ℝ, 0 < etaP → etaP ≤ etaP0 →
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m,
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - ε ≤ P.real E ∧ ∀ ω ∈ E, ∀ x y, near m x y →
        Dn n ω x y ≤ Bn etaP n * Cθ * ∑ k ∈ Finset.Icc m n,
          Real.exp (-(xi * Qp - θ) * k * Real.log 2) * Real.exp (xi * S k ω x y)

/-- Producing step SV-02.6, equation (2.14) (polynomial-neighborhood
oscillation, including the terminal convolution residual), as used in
Lemma 5.5, text lines 1344–1347: for every `γ > 0`, with probability tending
to one as `m → ∞` uniformly in `n ≥ m`, for all nearby pairs and all
`m ≤ k ≤ n`, `S_k(x,y) ≤ max(H_k(x), H_k(y)) + γ k`. -/
def TubeOscillationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Space d → Ω → ℝ) (S : ℕ → Ω → Space d → Space d → ℝ)
    (near : ℕ → Space d → Space d → Prop) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m,
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ε ≤ P.real E ∧ ∀ ω ∈ E, ∀ x y, near m x y →
      ∀ k : ℕ, m ≤ k → k ≤ n → S k ω x y ≤ max (H k x ω) (H k y ω) + γ * k

/-- Producing step SV-02.6, equations (2.13)–(2.14) with the convolution
comparison of text lines 1256–1258 (nonnegative unit-mass smoothing supported
at scale `≤ 2^-k`): for every tolerance `γ > 0` there are `C, c > 0` such
that for all `k ≤ n` a measurable event of probability at least
`1 - C exp(-c k²/log(k+2))` carries, for every center `x` of the compact set
`Kc`, the coarse comparison `G_(k,n)(y) ≥ H_k(x) - γk` on the cube
`cbox x (a 2^-k)` and the polynomial-neighborhood oscillation bound
`|H_k(y) - H_k(x)| ≤ γk` for `y ∈ Tpoly k x`. -/
def CoarseShellOscillationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Space d → Ω → ℝ) (G : ℕ → ℕ → Ω → C(Space d, ℝ)) (Kc : Set (Space d))
    (a : ℝ) (Tpoly : ℕ → Space d → Set (Space d)) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k n : ℕ, k ≤ n →
    ∃ E : Set Ω, MeasurableSet E ∧
      P.real Eᶜ ≤ C * Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) ∧
      ∀ ω ∈ E, ∀ x ∈ Kc,
        (∀ y ∈ HigherDimLFPP.DGZ.cbox x (a * rscale k), H k x ω - γ * k ≤ G k n ω y) ∧
        (∀ y ∈ Tpoly k x, |H k y ω - H k x ω| ≤ γ * k)

/-- Producing steps SV-02.3–.6 (Lemma 2.5, fixed enlargement), the same estimate
as `CellOscillationTailInput` stated for every center `z` of a compact region
`Kz` and the cell `ball z (Crad 2^-m)`; it implies `CellOscillationTailInput`
for every predetermined mesh inside `Kz` (`cellOscillationTail_of_all`). -/
def CellOscillationTailAllInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Space d → Ω → ℝ) (Kz : Set (Space d)) (Crad : ℝ) (C0 : ℕ) : Prop :=
  ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ m : ℕ, ∀ z ∈ Kz, ∀ j < C0, ∀ u : ℝ, 0 ≤ u →
    P.real {ω | ∃ x ∈ Metric.ball z (Crad * rscale m), A + u < |H (m + j) x ω - H m z ω|} ≤
      2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))

theorem cellOscillationTail_of_all {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℕ → Space d → Ω → ℝ} {Kz : Set (Space d)} {Crad : ℝ} {C0 : ℕ}
    (h : CellOscillationTailAllInput P H Kz Crad C0) (mesh : ℕ → Finset (Space d))
    (hmesh : ∀ m, ∀ z ∈ mesh m, z ∈ Kz) :
    CellOscillationTailInput P H mesh (fun m z => Metric.ball z (Crad * rscale m)) C0 := by
  obtain ⟨A, σ, hA, hσ, ht⟩ := h
  exact ⟨A, σ, hA, hσ, fun m z hz j hj u hu => ht m z (hmesh m z hz) j hj u hu⟩

/-- The law part of `FineSplitInput`: the exact split, measurability of the
fine field, and the fine scaling law `F_(ℓ,n)(y + 2^-ℓ ·) =_law X_(n-ℓ)`
(SV-02 / SV-01.19, (4.1)). -/
def FineSplitLawInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ ℓ n : ℕ, ℓ ≤ n →
    (∀ᵐ ω ∂P, X n ω = G ℓ n ω + F ℓ n ω) ∧ Measurable (F ℓ n) ∧
    ∀ y : Space d,
      IdentDistrib (fun ω => fieldPullback (rscale ℓ) y (F ℓ n ω)) (X (n - ℓ)) P P

/-- The locality part of `FineSplitInput` (finite range of the fine field in
white noise, SV-02 / SV-01.19): `F_(ℓ,n)(x)` for `x ∈ cbox z ρ` is measurable for
the noise at scales `< 2^-ℓ` in `cbox z (ρ + B 2^-ℓ)`. -/
def FineLocalityInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : HigherDimLFPP.WN d → Ω → ℝ) (F : ℕ → ℕ → Ω → C(Space d, ℝ)) (B : ℝ) : Prop :=
  ∀ ℓ n : ℕ, ℓ ≤ n → ∀ (z : Space d) (ρ : ℝ), 0 ≤ ρ → ∀ x ∈ HigherDimLFPP.DGZ.cbox z ρ,
    Measurable[HigherDimLQGMetric.wnsSigma P W
      (HigherDimLFPP.DGZ.cbox z (ρ + B * rscale ℓ)) (rscale ℓ)] (fun ω => F ℓ n ω x)

theorem fineSplitInput_of_parts {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} {X : ℕ → Ω → C(Space d, ℝ)}
    {G F : ℕ → ℕ → Ω → C(Space d, ℝ)} {B : ℝ} (hlaw : FineSplitLawInput P X G F)
    (hloc : FineLocalityInput P W F B) : FineSplitInput P W X G F B := fun ℓ n hℓn =>
  ⟨(hlaw ℓ n hℓn).1, (hlaw ℓ n hℓn).2.1, (hlaw ℓ n hℓn).2.2, hloc ℓ n hℓn⟩

end PositiveQMetric
