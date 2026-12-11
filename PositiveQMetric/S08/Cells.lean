import PositiveQMetric.S03.Inputs
import HigherDimLFPP.Perc.Clusters
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!+# Half-open cells for coordinate averaging

SV-08.1 and the fiber estimate in SV-08.2; Lemma 8.1, paper (8.1),
text lines 1652–1672. Coordinates are those of the shared Euclidean `Space`.
The cells are half open, so even points on mesh faces have exactly one index.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The cells of SV-08.1, with the paper's half-open convention. -/
def armDyadicCell {d : ℕ} (ℓ : ℕ) (z : Fin d → ℤ) : Set (Space d) :=
  {x | ∀ i, rscale ℓ * (z i : ℝ) ≤ x.ofLp i ∧
    x.ofLp i < rscale ℓ * ((z i : ℝ) + 1)}

/-- The unique cell index, coordinate by coordinate. -/
def armCellIndex {d : ℕ} (ℓ : ℕ) (x : Space d) : Fin d → ℤ :=
  fun i => ⌊x.ofLp i / rscale ℓ⌋

theorem measurableSet_armDyadicCell {d : ℕ} (ℓ : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (armDyadicCell ℓ z) := by
  have heq : armDyadicCell ℓ z = ⋂ i : Fin d,
      (fun x : Space d => x.ofLp i) ⁻¹'
        Ico (rscale ℓ * (z i : ℝ)) (rscale ℓ * ((z i : ℝ) + 1)) := by
    ext x
    simp [armDyadicCell]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_Ico.preimage (by fun_prop)

theorem mem_armDyadicCell_index {d : ℕ} (ℓ : ℕ) (x : Space d) :
    x ∈ armDyadicCell ℓ (armCellIndex ℓ x) := by
  intro i
  dsimp [armCellIndex]
  constructor
  · simpa only [mul_comm] using
      (le_div_iff₀ (rscale_pos ℓ)).mp
        (Int.floor_le (x.ofLp i / rscale ℓ))
  · have h := (div_lt_iff₀ (rscale_pos ℓ)).mp
      (Int.lt_floor_add_one (x.ofLp i / rscale ℓ))
    nlinarith

theorem mem_armDyadicCell_iff {d : ℕ} (ℓ : ℕ) (x : Space d) (z : Fin d → ℤ) :
    x ∈ armDyadicCell ℓ z ↔ armCellIndex ℓ x = z := by
  constructor
  · intro hx
    funext i
    apply Int.floor_eq_iff.mpr
    constructor
    · exact (le_div_iff₀ (rscale_pos ℓ)).mpr (by nlinarith [(hx i).1])
    · exact (div_lt_iff₀ (rscale_pos ℓ)).mpr (by nlinarith [(hx i).2])
  · intro h
    rw [← h]
    exact mem_armDyadicCell_index ℓ x

theorem armDyadicCell_pairwise_disjoint {d : ℕ} (ℓ : ℕ) :
    Pairwise (fun z z' : Fin d → ℤ => Disjoint (armDyadicCell ℓ z) (armDyadicCell ℓ z')) := by
  intro z z' hne
  apply disjoint_left.mpr
  intro x hx hx'
  exact hne ((mem_armDyadicCell_iff ℓ x z).mp hx |>.symm.trans
    ((mem_armDyadicCell_iff ℓ x z').mp hx'))

/-- A coordinate section can spend at most one cell-width of levels in a cell.
This is an outer-measure estimate and does not need measurability of the section. -/
theorem armDyadicCell_levelFiber_measure_le {d : ℕ} (i : Fin d) (ℓ : ℕ)
    (z : Fin d → ℤ) (I : Set ℝ) (x : ℝ → Space d)
    (hcoord : ∀ t ∈ I, (x t).ofLp i = t) :
    volume {t ∈ I | x t ∈ armDyadicCell ℓ z} ≤ ENNReal.ofReal (rscale ℓ) := by
  calc
    volume {t ∈ I | x t ∈ armDyadicCell ℓ z} ≤
        volume (Ico (rscale ℓ * (z i : ℝ))
          (rscale ℓ * ((z i : ℝ) + 1))) := by
      apply measure_mono
      rintro t ⟨ht, hx⟩
      simpa [hcoord t ht] using hx i
    _ = ENNReal.ofReal (rscale ℓ) := by
      rw [Real.volume_Ico]
      congr 1
      ring

/-- Mesh indices meeting a coordinate-bounded set lie in an explicit finite box. -/
theorem armCellIndex_mem_box {d : ℕ} (ℓ R : ℕ) (x : Space d)
    (hx : ∀ i, |x.ofLp i| ≤ (R : ℝ) * rscale ℓ) :
    armCellIndex ℓ x ∈ HigherDimLFPP.Perc.boxF 0 (R + 1) := by
  rw [HigherDimLFPP.Perc.mem_boxF]
  intro i
  simp only [Pi.zero_apply, sub_zero]
  rw [abs_le]
  have h := abs_le.mp (hx i)
  have hlo : -(R : ℝ) ≤ x.ofLp i / rscale ℓ :=
    (le_div_iff₀ (rscale_pos ℓ)).mpr (by nlinarith [h.1])
  have hhi : x.ofLp i / rscale ℓ ≤ (R : ℝ) :=
    (div_le_iff₀ (rscale_pos ℓ)).mpr h.2
  dsimp [armCellIndex]
  constructor
  · have hf := Int.lt_floor_add_one (x.ofLp i / rscale ℓ)
    have hc : -(R : ℝ) - 1 < (⌊x.ofLp i / rscale ℓ⌋ : ℝ) := by linarith
    have hc' : -(R : ℤ) - 1 ≤ ⌊x.ofLp i / rscale ℓ⌋ := by exact_mod_cast hc.le
    omega
  · have hc := (Int.floor_le (x.ofLp i / rscale ℓ)).trans hhi
    exact_mod_cast (show (⌊x.ofLp i / rscale ℓ⌋ : ℝ) ≤ (R : ℝ) + 1 by linarith)

/-- The finite-box cardinality used to count cells and good lattice edges. -/
theorem armCell_box_card (d R : ℕ) :
    (HigherDimLFPP.Perc.boxF (0 : Fin d → ℤ) (R + 1)).card = (2 * (R + 1) + 1) ^ d :=
  HigherDimLFPP.Perc.card_boxF _ _

/-- A physical cube of radius `R` meets at most a fixed constant times
`2^(dℓ)` cells. This bound includes cells meeting a mesh face only. -/
theorem cells_meeting_bounded_region {d : ℕ} (ℓ R : ℕ) (U : Set (Space d))
    (hU : ∀ x ∈ U, ∀ i, |x.ofLp i| ≤ R) :
    ∃ S : Finset (Fin d → ℤ),
      (∀ z, z ∈ S ↔ ∃ x ∈ U, x ∈ armDyadicCell ℓ z) ∧
      S.card ≤ (2 * R + 3) ^ d * 2 ^ (d * ℓ) := by
  classical
  let B := HigherDimLFPP.Perc.boxF (0 : Fin d → ℤ) (R * 2 ^ ℓ + 1)
  have hscale : ((R * 2 ^ ℓ : ℕ) : ℝ) * rscale ℓ = R := by
    unfold rscale
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hmem {z : Fin d → ℤ} (hz : ∃ x ∈ U, x ∈ armDyadicCell ℓ z) : z ∈ B := by
    obtain ⟨x, hx, hxz⟩ := hz
    have hidx : armCellIndex ℓ x = z := (mem_armDyadicCell_iff ℓ x z).mp hxz
    rw [← hidx]
    apply armCellIndex_mem_box
    intro i
    rw [hscale]
    exact hU x hx i
  let S := B.filter (fun z => ∃ x ∈ U, x ∈ armDyadicCell ℓ z)
  refine ⟨S, fun z => ?_, ?_⟩
  · simp only [S, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hmem h, h⟩⟩
  · calc
      S.card ≤ B.card := Finset.card_filter_le _ _
      _ = (2 * (R * 2 ^ ℓ + 1) + 1) ^ d := HigherDimLFPP.Perc.card_boxF _ _
      _ ≤ ((2 * R + 3) * 2 ^ ℓ) ^ d := by
        have hp : 1 ≤ (2 : ℕ) ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
        gcongr
        nlinarith
      _ = (2 * R + 3) ^ d * 2 ^ (d * ℓ) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm ℓ d]

end PositiveQMetric

#print axioms PositiveQMetric.cells_meeting_bounded_region
#print axioms PositiveQMetric.armDyadicCell_levelFiber_measure_le
