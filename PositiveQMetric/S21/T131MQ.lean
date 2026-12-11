import PositiveQMetric.S21.T131M
import PositiveQMetric.S18.Constrained

/-!
# Field 2 with cubical buffers (QAUDIT-9 §F1.4, ruling Q38)

The definitions of field 2 (`prelimitCoreMoments`, recount 9) restated with cubical (sup-norm) buffers in place of the
Euclidean `cthickening` of `t131mBufCore`, exactly as decided in `planning/audits/QAUDIT-9.md` §F1.3–F1.4: rounded
codimension-two edges defeat every axis-parallel template where two near faces meet (P2-NearFace §3(b)); the limit lemma
uses only that the buffer is open-or-closed as needed, contains `K` and shrinks to `K`, which the cubical neighbourhood
also satisfies, and `cubThick δ (cbox c r) = cbox c (r + δ)` keeps hole, outer box and clip faces axis-parallel.

Definitions only. The consumer chain (`t131m_localCoreExcess_le_liminf` for `cubThick`, the limit-passage input, the
unit clipped core moments, the chain core moments and Theorem 1.2 from the restated inputs) and P1's bridge with these
buffers are separate tasks (R4a-CubField, R4b-CubBridge).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

/-- Closed cubical (sup-norm) `δ`-neighbourhood: `{x | ∃ y ∈ K, ‖x − y‖_∞ ≤ δ}`. -/
def cubThick {d : ℕ} (δ : ℝ) (K : Set (Space d)) : Set (Space d) :=
  {x | ∃ y ∈ K, cubicalRadius (x - y) ≤ δ}

/-- Open cubical (sup-norm) `δ`-neighbourhood: `{x | ∃ y ∈ K, ‖x − y‖_∞ < δ}` (for the limit lemma). -/
def cubThickOpen {d : ℕ} (δ : ℝ) (K : Set (Space d)) : Set (Space d) :=
  {x | ∃ y ∈ K, cubicalRadius (x - y) < δ}

/-- The buffered clipped core with cubical buffers (field 2's core). Arms run from the buffered hole
`cubThick δ hole` to the complement of the buffered outer complement; codes and connections live in the
buffered working set `cubThick δ K`; unit `1`. -/
def t131mBufCoreQ {d : ℕ} (E : ExtMetric (Space d)) (K hole outer : Set (Space d)) (ε : ℝ) (j : ℕ) : ℝ≥0∞ :=
  localCoreExcess (localRho E (cubThick (t131mBuf j) K)) (cubThick (t131mBuf j) K)
    (cubThick (t131mBuf j) hole) (cubThick (t131mBuf j) outerᶜ)ᶜ ε 1

/-- The prelimit clipped unit core of field 2 with cubical buffers. -/
def t131mPrelimitCoreQ (p : Parameters) (z : Space p.d) (R ε : ℝ) (j : ℕ) (s : Scale)
    (h : Distribution p.d) : ℝ≥0∞ :=
  t131mBufCoreQ (contExtMetric (prelimitMetric p s h)) (t21r4UnitRegion z R)
    (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε j

/-- **Field 2 (recount 9), cubical buffers.** (13.1)'s moment clause for the prelimit clipped unit cores:
for every relative coefficient and moment order one bound, for every clip `K_{z,R}` with `8R ≥ 63`,
eventually in the buffer level and in the cutoff, under the pinned law. -/
def T131MPrelimitCoreMomentsQ (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ (z : Space p.d) (R : ℝ), 63 ≤ 8 * R → ∀ᶠ j in atTop, ∀ᶠ s in smallScales,
      ∫⁻ h, t131mPrelimitCoreQ p z R ε j s h ^ (m : ℝ) ∂normLGFLaw p.d ≤ M

end PositiveQMetric
