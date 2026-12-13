import MinkowskiContent.Scale.Shrink
import MinkowskiContent.Filtration.Defs
import ConformalDimension.Chaos.BandField

/-! # Shared definitions of MK-B (D-5; owner PAR)

The tree and oscillation definitions shared by the OT, GS, KTH-1, KTH-2, TT-1 and TT-2 packets of
`planning/PACKETS-MK.md` (D-5, settling MK-B's open decision D-B1). The definition texts are copied verbatim from the
compiled `planning/drafts/PLAN-MK/SigsB.lean` (section "Shared definitions"); only the import and `open` lists are trimmed
to what these definitions use. No later packet redefines them.

* `oscExp`: `sup_{v ∈ V₀} e^{l |X_t(x + e^{-t} v) − X_t(x)|}` (MK §6).
* `good`, `skelLen`, `treeHt`, `treeHtInf`, `chainHt`, `chainHtInf`: the dyadic killed/unkilled tree heights (MK §§6–7).
* `goodM`, `skelLenM`, `treeHtM`, `treeHtInfM`: their m-adic versions (decision A8).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Filtration (height)
open MinkowskiContent.Field (fieldX)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-- `sup_{v ∈ V₀} e^{l |X_t(x + e^{-t} v) − X_t(x)|}` (the paper's `e^{λ O}`, Y-units). -/
def oscExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (l : ℝ) (V₀ : Set (Rd d)) (t : ℝ)
    (x : Rd d) (ω : Ω) : ℝ≥0∞ :=
  ⨆ v ∈ V₀, ENNReal.ofReal (Real.exp (l * |bandField P W t (x + Real.exp (-t) • v) ω - bandField P W t x ω|))

/-- Goodness of the dyadic vertex `(n, k)` of `cube a 1` at barrier `b` (MK l. 721–724, Y-units, strict). -/
def good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ) (a : Fin d → ℝ) (n : ℕ)
    (k : Fin d → ℕ) : Set Ω :=
  {ω | ∀ j : ℕ, 1 ≤ j → j ≤ n →
    ∀ z ∈ cube (Scale.subCorner a 1 2 j (fun i => k i / 2 ^ (n - j))) (1 / (2 : ℝ) ^ j),
      ∀ t ∈ Icc (((j : ℝ) - 1) * Real.log 2) ((j : ℝ) * Real.log 2), 0 < height P W γ b t z ω}

/-- `L_v = diam(S_v; D^{3C_v})` for the dyadic vertex `(n, k)` of `cube a 1`. -/
def skelLen (D : ContMetric d) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : ℝ≥0∞ :=
  diamIn D (tripleCube (Scale.subCorner a 1 2 n k) (1 / (2 : ℝ) ^ n))
    (Scale.skeleton 2 (Scale.subCorner a 1 2 n k) (1 / (2 : ℝ) ^ n))

/-- The killed tree height below `(n, k)` with remaining depth `N` (unnormalized; `T_N(a) = e^{−ξb} · treeHt N 0 0`). -/
def treeHt [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ)
    (D : DistRd d → ContMetric d) (a : Fin d → ℝ) : ℕ → ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞
  | 0, n, k, ω => (good P W γ b a n k).indicator (fun ω => skelLen (D (fieldX P W ω)) a n k) ω
  | N + 1, n, k, ω => (good P W γ b a n k).indicator (fun ω => skelLen (D (fieldX P W ω)) a n k +
      ⨆ e : Fin d → Fin 2, treeHt P W γ b D a N (n + 1) (fun i => 2 * k i + e i) ω) ω

def treeHtInf [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ)
    (D : DistRd d → ContMetric d) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ N : ℕ, treeHt P W γ b D a N n k ω

/-- The unrestricted (unkilled) chain height `H_v` (deterministic). -/
def chainHt (D : ContMetric d) (a : Fin d → ℝ) : ℕ → ℕ → (Fin d → ℕ) → ℝ≥0∞
  | 0, n, k => skelLen D a n k
  | N + 1, n, k => skelLen D a n k + ⨆ e : Fin d → Fin 2, chainHt D a N (n + 1) (fun i => 2 * k i + e i)

def chainHtInf (D : ContMetric d) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : ℝ≥0∞ := ⨆ N : ℕ, chainHt D a N n k


/-- KTH-1 (m-adic, decision A8): goodness of the m-adic vertex `(n, k)` of `cube a 1` at barrier `b`. -/
def goodM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ) (m : ℕ) (a : Fin d → ℝ)
    (n : ℕ) (k : Fin d → ℕ) : Set Ω :=
  {ω | ∀ j : ℕ, 1 ≤ j → j ≤ n →
    ∀ z ∈ cube (Scale.subCorner a 1 m j (fun i => k i / m ^ (n - j))) (1 / (m : ℝ) ^ j),
      ∀ t ∈ Icc (((j : ℝ) - 1) * Real.log m) ((j : ℝ) * Real.log m), 0 < height P W γ b t z ω}

def skelLenM (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : ℝ≥0∞ :=
  diamIn D (tripleCube (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n))
    (Scale.skeleton m (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n))

def treeHtM [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ)
    (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ) : ℕ → ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞
  | 0, n, k, ω => (goodM P W γ b m a n k).indicator (fun ω => skelLenM (D (fieldX P W ω)) m a n k) ω
  | N + 1, n, k, ω => (goodM P W γ b m a n k).indicator (fun ω => skelLenM (D (fieldX P W ω)) m a n k +
      ⨆ e : Fin d → Fin m, treeHtM P W γ b D m a N (n + 1) (fun i => m * k i + e i) ω) ω

def treeHtInfM [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ)
    (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ N : ℕ, treeHtM P W γ b D m a N n k ω

end CriticalCase.MK.Crit
