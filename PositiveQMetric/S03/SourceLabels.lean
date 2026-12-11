import PositiveQMetric.S03.MeshEvent
import PositiveQMetric.S03.MeshProbability

/-!
# The source good and nice configurations at a fixed terminal cutoff

SV-03.6–8, paper (3.3)–(3.4), text lines 770–827. The fine-field
parameter is evaluated only on its ordered source domain `m≤n`.
The auxiliary configuration array is extended by good labels beyond `n`
solely to apply the finite deterministic routing API; no field is extended.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal
namespace PositiveQMetric

/-- The actual fine-edge label of (3.3), on its exact source cutoff domain. -/
def fineGoodLabel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    (m n : ℕ) (hmn : m ≤ n) (v : Zd d) : Set Ω :=
  meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
    (pointQuantile P (fun k => X k) ξ q (n - m)) Wplus v

/-- The source's two-level nice label, formed after exterior modification. -/
def fineNiceLabel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    (m n : ℕ) (hmn : m < n) : Zd d → Set Ω :=
  meshNice (fineGoodLabel P X F ξ q Wplus m n hmn.le)
    (fineGoodLabel P X F ξ q Wplus (m + 1) n hmn)

/-- Configuration array for finite routing: above the terminal cutoff it
has no inspection obligations and hence consists of good labels. -/
def cutoffGoodLabels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    (n m : ℕ) (v : Zd d) : Set Ω :=
  ⋂ hmn : m ≤ n, fineGoodLabel P X F ξ q Wplus m n hmn v

theorem cutoffGoodLabels_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    {m n : ℕ} (hmn : m ≤ n) :
    cutoffGoodLabels P X F ξ q Wplus n m = fineGoodLabel P X F ξ q Wplus m n hmn := by
  funext v
  ext ω
  simp only [cutoffGoodLabels, mem_iInter]
  exact ⟨fun h => h hmn, fun h _ => h⟩

theorem cutoffGoodLabels_eq_univ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    {m n : ℕ} (hmn : n < m) (v : Zd d) :
    cutoffGoodLabels P X F ξ q Wplus n m v = univ := by
  simp only [cutoffGoodLabels, eq_univ_iff_forall, mem_iInter]
  intro ω h
  omega

/-- The nice array used by the same finite event. -/
def cutoffNiceLabels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    (n m : ℕ) : Zd d → Set Ω :=
  meshNice (cutoffGoodLabels P X F ξ q Wplus n m)
    (cutoffGoodLabels P X F ξ q Wplus n (m + 1))

/-- The single measurable event of (3.4), fixed in `n`, simultaneous in endpoints. -/
def sourceGoodMeshEvent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    (M n : ℕ) : Set Ω :=
  goodMeshEvent (regularSplitEvent P ρ H X F)
    (cutoffGoodLabels P X F ξ q Wplus n) (cutoffNiceLabels P X F ξ q Wplus n) M n

/-- Every auxiliary level is cofinite; on valid cutoffs this is exactly
the deterministic exterior modification in the inspected cube. -/
theorem cutoffGoodLabels_bad_finite {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ)
    {Wplus : Set (Space d)} {z : Space d} {R : ℝ}
    (hW : Wplus ⊆ HigherDimLFPP.DGZ.cbox z R) (n m : ℕ) (ω : Ω) :
    ({v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v}ᶜ).Finite := by
  by_cases hmn : m ≤ n
  · rw [cutoffGoodLabels_eq P X F ξ q Wplus hmn]
    exact meshGood_bad_finite ξ _ (rscale_pos m) _ hW ω
  · have he : {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v} = univ := by
      ext v
      simp only [cutoffGoodLabels_eq_univ P X F ξ q Wplus (by omega : n < m),
        mem_univ, mem_setOf_eq]
    rw [he, compl_univ]
    exact finite_empty

end PositiveQMetric
