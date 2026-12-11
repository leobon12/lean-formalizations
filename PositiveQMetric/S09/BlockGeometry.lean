import PositiveQMetric.S08.Cells
import HigherDimLFPP.Field.OscBlock
import Mathlib.Tactic

/-!
# Finite spatial block count for SV-09.1

Paper Proposition 9.3, text lines 1880–1889. We reuse the half-open
dyadic cells and lattice boxes, rather than introduce another mesh.
The fixed integer `M` bounds the deterministic enlargement of the ambient
cube containing all relevant noise footprints, including exterior crossings.
-/

noncomputable section

open Set MeasureTheory
open scoped Classical
open HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt latPt_apply)

namespace PositiveQMetric

/-- A finite deterministic box containing all relevant depth-`K` noise blocks. -/
def fineBlockBox (d K M : ℕ) : Finset (Fin d → ℤ) :=
  boxF 0 ((M + 1) * 2 ^ K)

/-- The block count has the exact required dimensional exponential growth. -/
theorem fineBlockBox_card_le (d K M : ℕ) :
    (fineBlockBox d K M).card ≤ (2 * M + 3) ^ d * 2 ^ (d * K) := by
  rw [fineBlockBox, card_boxF]
  have hp : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
  have hbase : 2 * ((M + 1) * 2 ^ K) + 1 ≤ (2 * M + 3) * 2 ^ K := by
    nlinarith
  calc
    _ ≤ ((2 * M + 3) * 2 ^ K) ^ d := Nat.pow_le_pow_left hbase d
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm K d]

theorem rscale_mul_pow_two (K : ℕ) : rscale K * (2 : ℝ) ^ K = 1 := by
  rw [rscale, ← mul_pow]
  norm_num

/-- Any mesh cell meeting the enlarged ambient coordinate cube is indexed
by the finite box above, including cells meeting its boundary. -/
theorem armDyadicCell_index_mem_fineBlockBox {d : ℕ} (K M : ℕ)
    {z : Fin d → ℤ} {x : Space d} (hxz : x ∈ armDyadicCell K z)
    (hx : ∀ i, |x i| ≤ (M : ℝ)) : z ∈ fineBlockBox d K M := by
  have hscale := rscale_mul_pow_two K
  have hscaled : ∀ i, |x i| ≤ ((M * 2 ^ K : ℕ) : ℝ) * rscale K := by
    intro i
    convert hx i using 1
    push_cast
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ K) (rscale K), hscale, mul_one]
  have hmem := armCellIndex_mem_box K (M * 2 ^ K) x hscaled
  have hz : armCellIndex K x = z := (mem_armDyadicCell_iff K x z).mp hxz
  rw [hz] at hmem
  apply mem_boxF.mpr
  have hB := mem_boxF.mp hmem
  intro i
  have hrad : M * 2 ^ K + 1 ≤ (M + 1) * 2 ^ K := by
    have hp : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
    nlinarith
  exact (hB i).trans (by exact_mod_cast hrad)

/-- Fixed-factor closed coordinate buffers around deterministic mesh centers. -/
def fineBlockBuffer {d : ℕ} (K : ℕ) (z : Fin d → ℤ) (A : ℝ) : Set (Space d) :=
  HigherDimLFPP.Osc.box (latPt (rscale K) z) (A * rscale K)

theorem measurableSet_fineBlockBuffer {d : ℕ} (K : ℕ) (z : Fin d → ℤ) (A : ℝ) :
    MeasurableSet (fineBlockBuffer K z A) :=
  (HigherDimLFPP.Osc.isCompact_box _ _).isClosed.measurableSet

theorem fineBlockBuffer_mono {d : ℕ} (K : ℕ) (z : Fin d → ℤ)
    {A B : ℝ} (hAB : A ≤ B) : fineBlockBuffer K z A ⊆ fineBlockBuffer K z B := by
  intro x hx i
  exact (hx i).trans (mul_le_mul_of_nonneg_right hAB (rscale_pos K).le)

/-- Positive increase of the fixed factor gives an explicit annular clearance. -/
theorem fineBlockBuffer_clearance {d : ℕ} (K : ℕ) (z : Fin d → ℤ)
    {A B : ℝ} (hAB : A < B) {x : Space d} (hx : x ∈ fineBlockBuffer K z A) :
    ∀ i, |x i - latPt (rscale K) z i| < B * rscale K := by
  intro i
  exact (hx i).trans_lt (mul_lt_mul_of_pos_right hAB (rscale_pos K))

/-- A point in a block buffer lies in a uniformly bounded lattice box
around its own half-open mesh index. -/
theorem fineBlockBuffer_index_near {d : ℕ} (K : ℕ) {A : ℝ} (hA : 0 ≤ A)
    {z : Fin d → ℤ} {x : Space d} (hx : x ∈ fineBlockBuffer K z A) :
    z ∈ boxF (armCellIndex K x) (⌈A⌉₊ + 2) := by
  apply mem_boxF.mpr
  intro i
  have hr := rscale_pos K
  have hbuf := hx i
  simp only [latPt_apply] at hbuf
  have hratio : |x i / rscale K - (z i : ℝ)| ≤ A := by
    calc
      _ = |x i - rscale K * (z i : ℝ)| / rscale K := by
        have hid : x i / rscale K - (z i : ℝ) =
            (x i - rscale K * (z i : ℝ)) / rscale K := by
          field_simp
        rw [hid, abs_div, abs_of_pos hr]
      _ ≤ (A * rscale K) / rscale K :=
        div_le_div_of_nonneg_right hbuf hr.le
      _ = A := mul_div_cancel_right₀ A hr.ne'
  have hflo := Int.floor_le (x i / rscale K)
  have hfhi := Int.lt_floor_add_one (x i / rscale K)
  have hceil : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have hdiff : |(z i : ℝ) - (⌊x i / rscale K⌋ : ℝ)| ≤ (⌈A⌉₊ : ℝ) + 2 := by
    rw [abs_le] at hratio ⊢
    constructor <;> linarith
  dsimp only [armCellIndex]
  exact_mod_cast hdiff

/-- A dimension/factor-dependent overlap count, independent of the depth
and the finite box used to retain relevant blocks. -/
theorem fineBlockBuffer_overlap_card_le {d : ℕ} (K : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (s : Finset (Fin d → ℤ)) (x : Space d) :
    (s.filter (fun z => x ∈ fineBlockBuffer K z A)).card ≤ (2 * (⌈A⌉₊ + 2) + 1) ^ d := by
  classical
  rw [← card_boxF (armCellIndex K x) (⌈A⌉₊ + 2)]
  apply Finset.card_le_card
  intro z hz
  exact fineBlockBuffer_index_near K hA (Finset.mem_filter.mp hz).2

/-- Every relevant buffer diameter is at most a fixed constant times `2⁻ᴷ`.
The harmless dimension factor avoids a special zero-dimensional case. -/
theorem fineBlockBuffer_dist_le {d : ℕ} (K : ℕ) (z : Fin d → ℤ)
    {A : ℝ} (hA : 0 ≤ A) {x y : Space d}
    (hx : x ∈ fineBlockBuffer K z A) (hy : y ∈ fineBlockBuffer K z A) :
    dist x y ≤ (2 * ((d : ℝ) + 1) * A) * rscale K := by
  let B : ℝ := 2 * A * rscale K
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hA) (rscale_pos K).le
  have hcoord : ∀ i, |(x - y) i| ≤ B := by
    intro i
    have htri := abs_sub_le (x i) (latPt (rscale K) z i) (y i)
    have hy' := hy i
    rw [abs_sub_comm (latPt (rscale K) z i) (y i)] at htri
    change |x i - y i| ≤ B
    dsimp [B]
    linarith [hx i]
  have hsq : ‖x - y‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := (sq_le_sq₀ (abs_nonneg _) hB).mpr (hcoord i)
        simpa only [sq_abs] using h
      _ = _ := by simp
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
    have := Nat.cast_nonneg (α := ℝ) d
    nlinarith
  have hbig : ‖x - y‖ ^ 2 ≤ (((d : ℝ) + 1) * B) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg B)]
  have hn := (sq_le_sq₀ (norm_nonneg (x - y)) (by positivity :
    0 ≤ ((d : ℝ) + 1) * B)).mp hbig
  rw [dist_eq_norm]
  calc
    _ ≤ ((d : ℝ) + 1) * B := hn
    _ = _ := by dsimp [B]; ring

end PositiveQMetric

#print axioms PositiveQMetric.fineBlockBox_card_le
#print axioms PositiveQMetric.armDyadicCell_index_mem_fineBlockBox
#print axioms PositiveQMetric.fineBlockBuffer_overlap_card_le
#print axioms PositiveQMetric.fineBlockBuffer_dist_le
