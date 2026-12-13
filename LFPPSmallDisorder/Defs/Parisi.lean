import LFPPSmallDisorder.Defs.Cycle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interface definitions: `Defs/Parisi` (packet P-LS-W0)

Route U (BAK normalization, inverse temperature one): `k`-level parameters, `ξ̄`, `c`, `θ`, `d_l`, `δ_l`, the Guerra functional `2 A^full_r` and the Parisi functionals `2 P_r`.

Definitions only, copied character for character from the "Wave 0" section of the plan probe
`planning/drafts/PLAN-LS/Probe.lean` (plan `planning/PACKETS-LS.md` §1; rulings LS1–LS12).
Every other packet imports this module and never redefines these names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace LFPPSmallDisorder

/-- `0 = q₀ < q₁ < … < q_k < r`, `0 = m₀ < m₁ ≤ … ≤ m_k ≤ m_{k+1} = 1`. -/
def IsKLevel (k : ℕ) (r : ℝ) (q mm : ℕ → ℝ) : Prop :=
  q 0 = 0 ∧ (∀ l, l < k → q l < q (l + 1)) ∧ q k < r ∧ mm 0 = 0 ∧ (∀ l, 1 ≤ l → 0 < mm l) ∧
    (∀ l, l ≤ k → mm l ≤ mm (l + 1)) ∧ mm (k + 1) = 1

/-- `ξ̄(R) = B̃(2r − 2R)`. -/
def xiBar (Bt : ℝ → ℝ) (r R : ℝ) : ℝ := Bt (2 * r - 2 * R)

/-- `c(Q) = ξ̄'(Q) = −2 B̃'(2r − 2Q)`. -/
def cLev (Bt : ℝ → ℝ) (r Q : ℝ) : ℝ := -2 * deriv Bt (2 * r - 2 * Q)

/-- `θ(Q) = Q ξ̄'(Q) − ξ̄(Q) + ξ̄(0)`. -/
def thetaLev (Bt : ℝ → ℝ) (r Q : ℝ) : ℝ := Q * cLev Bt r Q - xiBar Bt r Q + xiBar Bt r 0

/-- `d_l = Σ_{j=l}^k m_j (c_j − c_{j−1})`. -/
def dLev (k : ℕ) (c mm : ℕ → ℝ) (l : ℕ) : ℝ := ∑ j ∈ Finset.Icc l k, mm j * (c j - c (j - 1))

/-- `δ_l = δ(q_l) = r − q_k + Σ_{j=l+1}^k m_j (q_j − q_{j−1})`. -/
def deltaLev (k : ℕ) (r : ℝ) (q mm : ℕ → ℝ) (l : ℕ) : ℝ :=
  r - q k + ∑ j ∈ Finset.Icc (l + 1) k, mm j * (q j - q (j - 1))

/-- `2 A^full_r(ζ, λ)`: the Guerra bound with cavity field and Lagrange multiplier evaluated. -/
def Afull2 (M : ℕ) (t μ' : ℝ) (Bt : ℝ → ℝ) (r : ℝ) (k : ℕ) (q mm : ℕ → ℝ) (lam : ℝ) : ℝ :=
  Real.log (2 * Real.pi) + lam * r - GamFn M t (μ' + lam)
    + ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
        (GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1))
          - GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm l))
    + cLev Bt r (q 0) * Rres M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1)
    + (Bt 0 - Bt (2 * r) - cLev Bt r (q k) * r)
    + ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) * thetaLev Bt r (q l)

/-- `2 P_r(ζ)` for a `k`-level `ζ` (SD (2.8) in BAK normalization, cut `q* = q_k`). -/
def parisiP2 (M : ℕ) (t μ' : ℝ) (Bt : ℝ → ℝ) (r : ℝ) (k : ℕ) (q mm : ℕ → ℝ) : ℝ :=
  Real.log (2 * Real.pi) - μ' * r + LamFn M t (deltaLev k r q mm k)
    + ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ * (LamFn M t (deltaLev k r q mm (l - 1)) - LamFn M t (deltaLev k r q mm l))
    + ∑ l ∈ Finset.Icc 1 k, mm l * (xiBar Bt r (q l) - xiBar Bt r (q (l - 1)))
    + (xiBar Bt r r - xiBar Bt r (q k))

/-- `2 P_r(x)` for a distribution function `x` on `[0, r]` with `x = 1` on `[qs, r]` (SD (2.8)). -/
def parisiPfun (M : ℕ) (t μ' : ℝ) (Bt : ℝ → ℝ) (r : ℝ) (x : ℝ → ℝ) (qs : ℝ) : ℝ :=
  Real.log (2 * Real.pi) - μ' * r + LamFn M t (r - qs)
    + (∫ u in (0 : ℝ)..qs, Kres M t (∫ v in u..r, x v))
    + ∫ u in (0 : ℝ)..r, x u * cLev Bt r u

end LFPPSmallDisorder
