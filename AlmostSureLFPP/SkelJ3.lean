import AlmostSureLFPP.SkelVocC

/-!
# Exact statements of the steps J19, J20 (weights, directions)

**Setting of J19** (one realization). `T_n` is the path metric of a continuous function `φ_n`, `D` a separating lsc length metric whose finite curves are Euclidean continuous, `f_0, f_1, …` a dense family (`IsDir`; it has to contain functions which are close to `0` on one compact set and huge on another), and for each `i` the metrics `e^{ψ f_i} T_n` converge to `E_i` in the lsc topology, with `C⁻¹e^{ψ f_i}·D ≤ E_i ≤ Ce^{ψ f_i}·D`.

**Use.** J19a, J19b ⇒ B2, B7, B9. J19 with `C = 1` ⇒ B13. J20 ⇒ hypothesis `Near` of B2 with `C = 1` (`StNear` in `SkelB2`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open scoped ENNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### J19 -/

/-- the setting of J19 -/
structure Lim (ψ C : ℝ) (f : ℕ → C(Space d, ℝ)) (D : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)) : Prop where
  pos : 0 < ψ
  one_le : 1 ≤ C
  dir : IsDir f
  length : D.toExtMetric.IsLength
  cont : EucCont D.toExtMetric
  lim : ∃ E : ℕ → LSC d, (∀ i, Tendsto (fun n => pLSC ψ (φ n + f i)) atTop (𝓝 (E i))) ∧ CompAll ψ C f D E

/-- **J19 (a0), recovery near a curve**: a finite `D`-curve `P` has `T_n`-partners with any error `ρ > 0` and length `≤ C len_D P + η`, for `n` large. -/
def StJ19a (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ C : ℝ) (f : ℕ → C(Space d, ℝ)) (D : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)), Lim ψ C f D φ → ∀ (P : ℝ → Space d) (a b ρ η : ℝ), 0 < ρ → 0 < η → FinCurve D.toExtMetric univ P a b →
  ∀ᶠ n in atTop, Partner (pathMet ψ (φ n)) P a b ρ (ENNReal.ofReal C * D.toExtMetric.len P a b + ENNReal.ofReal η)

/-- **J19 (a0), limits of curves**: `T_n`-curves `P_n` in a compact set `S` of length `≤ ℓ_n → ℓ < ∞` have a subsequence which converges to a `D`-curve `P` in `S` of length `≤ Cℓ`: the ends converge, and the traces converge in the Hausdorff distance. -/
def StJ19b (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ C : ℝ) (f : ℕ → C(Space d, ℝ)) (D : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)), Lim ψ C f D φ → ∀ (S : Set (Space d)), IsCompact S →
  ∀ (P : ℕ → ℝ → Space d) (a b l : ℕ → ℝ) (ℓ : ℝ), Tendsto l atTop (𝓝 ℓ) → (∀ n, FinCurve (pathMet ψ (φ n)) S (P n) (a n) (b n) ∧ (pathMet ψ (φ n)).len (P n) (a n) (b n) ≤ ENNReal.ofReal (l n)) →
  ∃ (s : ℕ → ℕ) (Q : ℝ → Space d) (a' b' : ℝ), StrictMono s ∧ FinCurve D.toExtMetric S Q a' b' ∧ D.toExtMetric.len Q a' b' ≤ ENNReal.ofReal (C * ℓ) ∧
    Tendsto (fun k => P (s k) (a (s k))) atTop (𝓝 (Q a')) ∧ Tendsto (fun k => P (s k) (b (s k))) atTop (𝓝 (Q b')) ∧
    ∀ ρ > 0, ∀ᶠ k in atTop, tr Q a' b' ⊆ nb ρ (tr (P (s k)) (a (s k)) (b (s k))) ∧ tr (P (s k)) (a (s k)) (b (s k)) ⊆ nb ρ (tr Q a' b')

/-- **`S_∞`**: contact with one constant in infinitely many shells `A_{4^j}(0)` -/
def SInf (D : ExtMetric (Space d)) : Prop := ∃ C : ℝ, ∃ᶠ j : ℕ in atTop, Contact D 0 (4 ^ j) C

/-- **J19 (c), all bounded weights**: `C = 1` and `S_∞` for `D`. Then `e^{ψ g_n}T_n → e^{ψ g}·D` in the lsc topology whenever `g_n → g` locally uniformly and `sup |g_n| < ∞`. -/
def StJ19c (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (D : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)), Lim ψ 1 f D φ → SInf D.toExtMetric →
  ∀ (g : ℕ → C(Space d, ℝ)) (g₀ : C(Space d, ℝ)) (B : ℝ), (∀ n x, |g n x| ≤ B) → Tendsto g atTop (𝓝 g₀) →
    Assembly.EpiConverges (fun n p => lfppDist ψ (φ n + g n) p) (expWeight ψ g₀ D)

/-! ### J20 -/

/-- **J20, one direction**: for `f ∈ C_c^∞` there is a constant `c = c_f` such that the laws of `h` and of `h + f - c` have the same null sets (`c` is the mean of `f` over the unit sphere). -/
def StJ20a (d : ℕ) : Prop := 2 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ f : C(Space d, ℝ), ContDiff ℝ ⊤ f → HasCompactSupport f →
  ∃ c : ℝ, P.map (fun ω => addFun (h ω) (f - ContinuousMap.const _ c)) ≪ P.map h ∧ P.map h ≪ P.map (fun ω => addFun (h ω) (f - ContinuousMap.const _ c))

/-- **directions with a change of measure**: for every world `W` on `(Ω,P)` with kernel `k` and every `i` there are a probability measure `P'` with the same null sets as `P`, and a world `W'` on `(Ω,P')` with the same kernel, whose field is `h + f_i - c` and whose cutoff fields are `W.cut + f_{i,ε} - c`, where `f_{i,ε} → f_i` uniformly on ℝ^d, at a rate which
depends only on `ε(1+ρ₀)`, `ρ₀` the radius of the mollifier. (Uniformly on cubes would not be enough: paths may leave every cube.) So every statement "for all worlds, with probability `→ 1`" or "almost surely" holds for the weighted metrics too. -/
structure GirsDir (d : ℕ) [NeZero d] (k : Option (NoiseKernel d)) (f : ℕ → C(Space d, ℝ)) : Prop where
  dir : IsDir f
  bdd : ∀ i, ∃ B, ∀ x, |f i x| ≤ B
  girs : ∀ i, ∃ (c : ℝ) (fc : Option (Mollifier d) → Scale → C(Space d, ℝ)), (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), 0 ≤ ρ₀ → (∀ κ ∈ o, tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) → ∀ ε : Scale, ε.1 * (1 + ρ₀) ≤ δ → ∀ x, |fc o ε x - f i x| ≤ η) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∃ (P' : Measure Ω) (_ : IsProbabilityMeasure P') (W' : World (d := d) P'), P' ≪ P ∧ P ≪ P' ∧ W'.ker = k ∧
      ∀ᵐ ω ∂P, W'.h ω = addFun (W.h ω) (f i - ContinuousMap.const _ c) ∧ ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ ε : Scale, ε.1 ≤ 1 → W'.cut o ε ω = W.cut o ε ω + (fc o ε - ContinuousMap.const _ c)

/-- **J20, change of measure**: a dense family of such directions exists for every kernel, `d ≥ 2`. (Field model: Cameron-Martin for `f_i ∈ C_c^∞`, `f_{i,ε} = f_i ∗ κ_ε`. Noise model: shift of the noise by `v = g·1{u₀ ≤ u ≤ 2u₀}`; the cutoffs of its image do not depend on `ε < u₀`.) -/
def StJ20g (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ f : ℕ → C(Space d, ℝ), GirsDir d k f

/-- `T_ε/a_ε → D` almost surely in the lsc topology through all real `ε ↓ 0`; `φ ε ω` the normalized field -/
def ConvAS {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : ℝ) (φ : Scale → Ω → C(Space d, ℝ)) (D : Ω → LSCMetric (Space d)) : Prop :=
  ∀ᵐ ω ∂P, LscConverges (fun ε p => lfppDist ψ (φ ε ω) p) (D ω)

/-- **J20 (countably many directions)** for the models of Part B: for every family as in `J20g` convergence of `T_ε/a_ε` to `D(h)` in probability implies the convergence in probability of `e^{ψ f_i}T_ε/a_ε` to `e^{ψ f_i}·D(h)` for every `i`; and the same for almost sure convergence.
(From `J20g`, the equality of laws `B0L`, and the Weyl axiom.) The limits are written as functions, `e^{ψf}·D` being lsc almost surely by the Weyl axiom. -/
def StJ20 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (f : ℕ → C(Space d, ℝ)), GirsDir d k f →
  ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  (ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) → ∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ᵐ ω ∂P, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (a (ε (s n))) (W.cut o (ε (s n)) ω) + f i) p) (expWeight ψ (f i) (D (W.h ω)))) ∧
  (ConvAS P ψ (fun ε ω => nfld ψ (a ε) (W.cut o ε ω)) (fun ω => D (W.h ω)) →
    ∀ᵐ ω ∂P, ∀ i, LscConverges (fun ε p => lfppDist ψ (nfld ψ (a ε) (W.cut o ε ω) + f i) p) (expWeight ψ (f i) (D (W.h ω))))

/-- **J20 for the heat kernel** (`d = 2`), almost sure form: the same with the jointly continuous versions of `h ∗ p_{ε²/2}`. Used by A5 with the finished theorem `lfpp_ae_lscTendsto_allXi`. -/
def StJ20h : Prop := ∃ f : ℕ → C(Space 2, ℝ), IsDir f ∧ ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvAS P ψ (fun ε ω => nfld ψ (a ε) (X ε ω)) (fun ω => D (h ω)) →
    ∀ᵐ ω ∂P, ∀ i, LscConverges (fun ε p => lfppDist ψ (nfld ψ (a ε) (X ε ω) + f i) p) (expWeight ψ (f i) (D (h ω)))

end AlmostSureLFPP.Skel
