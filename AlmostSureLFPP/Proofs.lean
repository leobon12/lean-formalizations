import AlmostSureLFPP.JoinRest
import AlmostSureLFPP.BorFull
import AlmostSureLFPP.JshJoint
import AlmostSureLFPP.NzrHeat
import AlmostSureLFPP.StatementCutoffs
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent

/-!
# The main results

The theorems of the paper "Almost sure convergence of Liouville first passage percolation to the LQG metric", with their proofs.

* `lfpp_tendsto_ae`: the Theorem of page 1, for every `d ≥ 2`, `ψ > 0`, `ϱ` and `a`.
* The charge: `lfppCharge_eq` (it does not depend on `ϱ` and `a`), `lfppCharge_eq_setCharge` (`d ≥ 3`), `lfppCharge_plane` (`d = 2`; it is positive).
* Corollary 1.1: `isLQGMetric_unique` (one limit up to a factor), `exists_normalizedBy`, `normalizedBy_unique` (the limits), `convolution_converges` (compact convolution, `d ≥ 2`, all normalizers), `heat_converges` (heat kernel, `d = 2`, all normalizers), `sharp_converges` (sharp cutoff, `d ≥ 3`, `q ≤ 0`, annular normalizer).
* `exists_isHeatConvolution`, `exists_hasJointSharpField`: the versions required in the last two theorems exist.

The only hypothesis which is not on pages 1 and 3 is the joint continuity in cutoff and position of the versions in `heat_converges` (`IsHeatConvolution.joint`) and `sharp_converges` (`HasJointSharpField`). It is the paper's convention on page 5, and without it the assertions are false for bad versions (`StatementCutoffs.lean`). `h` lives on an arbitrary probability space (in `Type`): "on the original field probability space". `∀ᵐ ω ∂P` is "almost surely"; everything quantified after it holds on one event.
The parameters `d, ψ, ϱ, a` are fixed before the event: "There is no intersection here over an uncountable set of couplings or mollifiers" (page 3).
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Proofs

variable {d : ℕ}

/-- **The Theorem of page 1.** Let `d ≥ 2`, `ψ > 0`, `ϱ` a nonnegative radial probability density in `C_c^∞(ℝ^d)`, `0 < a < 1/(100√d)`, and `q` the charge.
1. "The limsup defining `q` is a limit": `log a_ε / log(1/ε) → ψq - 1`.
2. There is an LQG metric of charge `q` normalized by `Med T(D_h) = 1`.
3. It is unique: any two agree almost surely, at all pairs of points at once.
4. For every such metric `D` and every pinned field `h`, almost surely `a_ε^{-1} D_h^ε → D_h` in the lsc topology as `ε ↓ 0` through all positive reals: on one event, for every sequence `ε_i → 0` and all `x, y`, (i) and (ii) hold. -/
theorem lfpp_tendsto_ae (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) :
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) ∧
    (∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D ∧ IsNormalized a D) ∧
    (∀ D D' : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D → IsLQGMetric ψ (lfppCharge ψ ϱ a) D' → IsNormalized a D' →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a) D → IsNormalized a D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (aEps ψ ϱ a ε)⁻¹ * lfppDist ψ (mollify ϱ ε (h ω)) p) (D (h ω)) :=
  Skel.last_lfpp Bor.main hd hψ ϱ ha ha'

/-! ### The charge -/

/-- The charge depends on `d` and `ψ` only, not on the mollifier `ϱ` and the size `a` of the shell. -/
theorem lfppCharge_eq (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ ϱ' : Mollifier d) {a a' : ℝ} (ha : 0 < a) (ha₁ : a < 1 / (100 * √d)) (ha' : 0 < a') (ha₁' : a' < 1 / (100 * √d)) :
    lfppCharge ψ ϱ a = lfppCharge ψ ϱ' a' :=
  Nzr.lfppCharge_eq (Chg.chargeEq d) (@Chg.chargePlane) hd hψ ϱ ϱ' ha ha₁ ha' ha₁'

/-- For `d ≥ 3` it is the set-to-set charge of the libraries on positive and nonpositive charge, "also denoted by `Q̃`". -/
theorem lfppCharge_eq_setCharge (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) (K : NoiseKernel d) : lfppCharge ψ ϱ a = setCharge K ψ :=
  Chg.lfppCharge_eq_setCharge hd hψ ϱ ha ha' K

/-- For `d = 2` it is the exponent `Q(ψ)` of [DG, DGT], defined by the left-right crossings for the heat kernel, and "in the plane the charge is positive for every finite `ψ > 0`" (page 3). -/
theorem lfppCharge_plane {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (ϱ : Mollifier 2) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √(2 : ℕ))) :
    SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ (lfppCharge ψ ϱ a) ∧ 0 < lfppCharge ψ ϱ a :=
  Chg.lfppCharge_plane hψ ϱ ha ha'

/-! ### Corollary 1.1

`q = lfppCharge ψ ϱ₀ a₀` is the charge of page 1. The mollifier `ϱ₀` and the number `a₀` only serve to name it (`lfppCharge_eq`). -/

/-- "The same limit up to a deterministic normalization" (pages 1 and 3): two LQG metrics of the charge of page 1 differ by one deterministic factor, almost surely at all pairs of points. -/
theorem isLQGMetric_unique (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d))
    {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ a) D) (hD' : IsLQGMetric ψ (lfppCharge ψ ϱ a) D') :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D' (h ω) (x, y) = ENNReal.ofReal c * D (h ω) (x, y) :=
  Nzr.isLQGMetric_unique (Chg.chargeEq d) (@Chg.chargePlane) hd hψ ϱ ha ha' hD hD'

/-- For each normalizer `N` of the Corollary there is an LQG metric of charge `q` with `Med N(D_h) = 1`. -/
theorem exists_normalizedBy (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N) :
    ∃ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D ∧ IsNormalizedBy N D :=
  Nzr.exists_normalizedBy (Chg.chargeEq d) (@Chg.chargePlane) hd hψ ϱ₀ ha₀ ha₀' hN

/-- It is unique up to a null set. -/
theorem normalizedBy_unique (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
    {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D) (hDN : IsNormalizedBy N D) (hD' : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D') (hDN' : IsNormalizedBy N D')
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y) :=
  Nzr.normalizedBy_unique (Chg.chargeEq d) (@Chg.chargePlane) hd hψ ϱ₀ ha₀ ha₀' hN hD hDN hD' hDN' P h hh

/-- **Corollary 1.1, compact convolution, `d ≥ 2`** ((a) first sentence, (b) second sentence, and the last two assertions). The normalizer is `m_ε = Med N(D_h^ε)`, where `N` is the crossing of a shell as in the theorem, the point distance `D_h^ε(0, e₁ | B₂)` if `q > 0` ("including in the plane"), or, for
`d = 2`, the left-to-right crossing of the unit square. Then `m_{λε}/m_ε → λ^{1-ψq}`, and `m_ε^{-1} D_h^ε → D_h` almost surely, also after adding `f` to `h`, for all bounded continuous `f` on one event. -/
theorem convolution_converges (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ a₀) N) :
    HasScalingRatio ψ (lfppCharge ψ ϱ a₀) (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ a₀) D → IsNormalizedBy N D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
        ConvergesAlmostSurely P ψ (fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) (fun ε ω => mollify ϱ ε (h ω)) (fun ε ω f => mollify ϱ ε (addFun (h ω) f)) fun ω => D (h ω) :=
  Skel.last_convolution Bor.main hd hψ ϱ ha₀ ha₀' hN

/-- **Corollary 1.1, heat kernel, `d = 2`** ((b)): the same for `h ∗ p_{ε²/2}`, for every jointly continuous family `X` of versions. The normalizer is the median of `N` for the field `X ε`; its value does not depend on the space, `h` or `X`. The cutoff field of `h + f` is `h ∗ p_{ε²/2} + f ∗ p_{ε²/2}`. -/
theorem heat_converges {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier 2) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √(2 : ℕ))) {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) (X : Scale → Ω → C(Space 2, ℝ)) (hX : IsHeatConvolution P h X) :
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ N fun ω => X ε ω) ∧
    ∀ D : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalizedBy N D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ N fun ω => X ε ω) (fun ε ω => X ε ω) (fun ε ω f x => X ε ω x + heatConv ε f x) fun ω => D (h ω) :=
  Skel.last_heat Bor.main hψ ϱ₀ ha₀ ha₀' hN P h hh X hX

/-- **Corollary 1.1, the sharp white-noise cutoff, `d ≥ 3`, `q ≤ 0`** ((a), second sentence), "with the annular normalization": `m_ε = Med T(D_h^ε)`, `T(F) = F(C_a, ∂C_{2a})`, for the cutoff field `h_t = H_t + G`, `ε = 2^{-t}`, of [N]. Here `h = S.hp .sphere` is the pinned field made from the
white noise. "For the sharp cutoff add `f` directly to the cutoff field." -/
theorem sharp_converges [NeZero d] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) (hq : lfppCharge ψ ϱ₀ a₀ ≤ 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d))
    {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S) :
    HasScalingRatio ψ (lfppCharge ψ ϱ₀ a₀) (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) ∧
    ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D → IsNormalized a D →
      ConvergesAlmostSurely P ψ (fun ε => medianNormalizer P ψ (shell a) fun ω => S.hcut .sphere ε.1 ω) (fun ε ω => S.hcut .sphere ε.1 ω) (fun ε ω f x => S.hcut .sphere ε.1 ω x + f x) fun ω => D (S.hp .sphere ω) :=
  Skel.last_sharp hd hψ ϱ₀ ha₀ ha₀' hq ha ha' P S hS

/-! ### Existence of the versions -/

/-- Every pinned field in the plane has a jointly continuous family of heat kernel convolutions, on its own probability space. -/
theorem exists_isHeatConvolution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) : ∃ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X :=
  Nzr.exists_isHeatConvolution P h hh

/-- Every white noise has jointly continuous sharp cutoff fields. -/
theorem exists_hasJointSharpField [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) : ∃ S : Setup K P, S.W = W ∧ HasJointSharpField S :=
  Jsh.exists_hasJointSharpField K hW

end AlmostSureLFPP.Proofs
