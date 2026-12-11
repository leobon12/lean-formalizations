import PositiveQMetric.S21.T131MBridge
import PositiveQMetric.S21.T131MQ

/-!
# P1's source-form input with cubical buffers, per clip (ruling Q38)

`T131MSrcDilatedCoreOn` (`S21/T131MBridge.lean`) asks for ONE random variable `Y_{N,L,λ}` serving every clip in its family.
Q37's per-clip order is what (13.1) gives (one variable per template, moments bounded uniformly) and all that field 2 uses,
so the bridge's input is restated per clip: the constants `L₀ C c` and the moment exponents `C_q` are uniform, the dominating
variable may depend on the clip `K_{z,R}` and the buffer level `j`. The buffers are cubical (`cubThick`, QAUDIT-9 §F1.4).

Definitions only; the bridge `T131MSrcDilatedCoreInputQPC p → T131MPrelimitCoreMomentsQ p` is task R4b-CubBridge, and the
§8 producers target `T131MSrcDilatedCoreOnPC p s08NearFaceClip` (P2a, P2b) and its off-face complement (P1-OffFace).
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

variable (p : Parameters)

/-- **The fine-model dilated buffered core, cubical buffers.** `t131mSrcDilCore` with `cubThick` in place of
`cthickening`: the intrinsic core excess, for the fine-field prelimit metric `D_N(ω)`, of the cubically buffered clipped
region, hole and outer set, all scaled by `λ⁻¹ ∈ [1, 2]`. -/
def t131mSrcDilCoreQ (z : Space p.d) (R ε : ℝ) (j N : ℕ) (lam : ℝ) (ω : SrcΩ) : ℝ≥0∞ :=
  localCoreExcess
    (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
      (lam⁻¹ • cubThick (t131mBuf j) (t21r4UnitRegion z R)))
    (lam⁻¹ • cubThick (t131mBuf j) (t21r4UnitRegion z R))
    (lam⁻¹ • cubThick (t131mBuf j) (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1))
    (lam⁻¹ • (cubThick (t131mBuf j) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64)ᶜ)ᶜ) ε 1

/-- **The source-form input on the clips `S`, per clip, cubical buffers.** One `L₀ C c` and one exponent function `C_q`
for the whole family; for every clip with `8R ≥ 63` in `S`, eventually in the buffer level `j`, a measurable family
`Y_{N,L,λ}` (depending on the clip and on `j`) with `q`-th moments at most `e^{C_q L}` uniformly in `N` and `λ ∈ [1/2, 1]`
such that, eventually in `N`, the fine-model dilated core at every relative coefficient `ε ≥ C 2^{-cL}` is at most
`a_{2^{-N}} Y_{N,L,λ}`. -/
def T131MSrcDilatedCoreOnPC (S : Space p.d → ℝ → Prop) : Prop :=
  ∃ (L₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∃ Cq : ℝ → ℝ,
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → S z R → ∀ᶠ j in atTop,
      ∃ Y : ℕ → ℕ → ℝ → SrcΩ → ℝ≥0∞, (∀ N L lam, Measurable (Y N L lam)) ∧
        (∀ q : ℝ, 0 < q → ∀ (N L : ℕ) (lam : ℝ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
          ∫⁻ ω, Y N L lam ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
        ∀ᶠ N in atTop, ∀ (L : ℕ) (lam ε : ℝ) (ω : SrcΩ), lam ∈ Icc (1 / 2 : ℝ) 1 → L₀ ≤ L →
          C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
          t131mSrcDilCoreQ p z R ε j N lam ω ≤ ENNReal.ofReal (i07cNormalizer p N) * Y N L lam ω

/-- The per-clip source-form input for every clip. -/
def T131MSrcDilatedCoreInputQPC : Prop :=
  T131MSrcDilatedCoreOnPC p fun _ _ => True

end PositiveQMetric
