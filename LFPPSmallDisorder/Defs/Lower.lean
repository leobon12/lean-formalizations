import LFPPSmallDisorder.Defs.Hess
import HigherDimLFPP.Frozen.Vg
import HigherDimLFPP.Frozen.GCov
import HigherDimLFPP.Frozen.Energy
import LQGDimension.Statement.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Interface definitions: `Defs/Lower` (packet P-LS-W0)

SD §3 (the lower half): `L¹` distance, `w_F`, `Γ_F`, the multiscale block path, block separation (3.3), `J₂`, and the atom `ϕ` with its geometric factor.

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

open HigherDimLFPP (Vg gCov energy)
open LQGDimension (gaussianExpectedMax)

def l1 {E : Type} [NormedAddCommGroup E] (f g : ℝ → E) : ℝ := ∫ x in (0 : ℝ)..1, ‖f x - g x‖

/-- `w_F = E max_F G` (no drift). -/
def wF {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (F : Finset (Vg E n)) : ℝ :=
  gaussianExpectedMax F (fun f g => gCov (f : ℝ → E) g) (fun _ => 0)

/-- SD (3.2): the multiscale block path. -/
def blockPath {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (b p : ℕ) (v : ℝ)
    (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) : ℝ → E :=
  fun t => ∑ j : Fin p, ∑ k : Fin (2 ^ (b * (j : ℕ))),
    (v * (2 : ℝ)⁻¹ ^ (b * (j : ℕ))) • σ j k ((2 : ℝ) ^ (b * (j : ℕ)) * t - (k : ℕ))

/-- `Γ_F = E max_F {G − E}` (SD l. 541). -/
def gammaF {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (F : Finset (Vg E n)) : ℝ :=
  gaussianExpectedMax F (fun f g => gCov (f : ℝ → E) g) (fun f => -energy (f : ℝ → E))

/-- SD (3.3): the metric comparison, the only property of `F` that Proposition 3.1 uses. -/
def BlockSeparated {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (F : Finset (Vg E n))
    (b : ℕ) (c : ℝ) : Prop :=
  ∀ (p : ℕ) (σ τ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → F),
    c * ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 * l1 (σ j k : ℝ → E) (τ j k)
      ≤ l1 (blockPath b p 1 fun j k => (σ j k : ℝ → E)) (blockPath b p 1 fun j k => (τ j k : ℝ → E))

/-- SD l. 670: `J₂(z) = E max{0, S₁⁺ − z, S₂⁺ − 4z, S₁⁻ − z, S₂⁻ − 4z}`. -/
def J2 (z : ℝ) : ℝ :=
  ∫ x : Fin 4 → ℝ, max 0 (max (max (x 0 - z) (x 0 + x 1 - 4 * z)) (max (x 2 - z) (x 2 + x 3 - 4 * z)))
    ∂(stdCoord (Fin 4))

/-- The atom `ϕ(t) = t(1 − t)` and SD (3.4)'s geometric factor at `(R, B) = (4, 16)`. -/
def phiAtom (t : ℝ) : ℝ := t * (1 - t)

def SphiAtom (t : ℝ) : ℝ := ∑' h : ℕ, (16 : ℝ)⁻¹ ^ (h + 1) * phiAtom (Int.fract ((16 : ℝ) ^ (h + 1) * t))

def cGeoPhi : ℝ := (∫ t in (0 : ℝ)..1, max 0 (phiAtom t - 4 * SphiAtom t)) / ((1 / 6 : ℝ) * (1 + 4 / 15))

end LFPPSmallDisorder
