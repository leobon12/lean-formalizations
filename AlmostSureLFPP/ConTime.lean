import AlmostSureLFPP.ConGeo
import AlmostSureLFPP.SkelB3

/-!
# Step B8, part 2: the time spent in cubes

* `time_ge`: a length-parametrized curve which goes far away spends at least the time `ℓ` in a cube around one of its points, if all curves of diameter `≥ r` have length `≥ ℓ`.
* `card_log`: for a decreasing sequence `ℓ ≤ g j ≤ M` fewer than `3 log(M/ℓ)/log A` indices have `g j > A g (j+3)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (intDist_triangle isCurve_sub len_mono)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Con
variable {d : ℕ}

/-- the time which `P : [0,L] → ℝ^d` spends in the cube `Q_t(z)` -/
def tm (P : ℝ → Space d) (L : ℝ) (z : Space d) (t : ℝ) : ℝ≥0∞ := volume {s ∈ Icc 0 L | P s ∈ cbox z t}

theorem tm_mono (P : ℝ → Space d) (L : ℝ) (z : Space d) {t t' : ℝ} (h : t ≤ t') : tm P L z t ≤ tm P L z t' :=
  measure_mono fun _ hs => ⟨hs.1, fun i => (hs.2 i).trans h⟩

theorem tm_le (P : ℝ → Space d) (L : ℝ) (z : Space d) (t : ℝ) : tm P L z t ≤ ENNReal.ofReal L := by
  refine (measure_mono fun _ hs => hs.1).trans ?_
  rw [Real.volume_Icc, sub_zero]

theorem time_ge {F : ExtMetric (Space d)} {P : ℝ → Space d} {L R r ℓ t : ℝ} {z : Space d} (hr : 0 < r) (hc : ContinuousOn P (Icc 0 L)) (hP : FinCurve F (cbox 0 R) P 0 L) (hl : LenPar F P L)
    (hw : LongGE F R r ℓ) (ht : t ∈ Icc 0 L) (hz : z ∈ cbox (P t) (r / 20)) (hfar : P t ∉ obox (P L) (2 * r)) : ENNReal.ofReal ℓ ≤ tm P L z (12 * r) := by
  set A : Set ℝ := {s ∈ Icc t L | P s ∉ obox (P t) (2 * r)} with hA
  have hcl : IsClosed A := by
    have h1 := (hc.mono (Icc_subset_Icc ht.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox (P t) (2 * r)).isClosed_compl
    exact h1
  have hL : L ∈ A := ⟨⟨ht.2, le_rfl⟩, fun h => hfar fun i => by rw [abs_sub_comm]; exact h i⟩
  have hb : BddBelow A := ⟨t, fun s hs => hs.1.1⟩
  have h2 : sInf A ∈ A := hcl.csInf_mem ⟨L, hL⟩ hb
  set u := sInf A
  have h3 : Ico t u ⊆ {s ∈ Icc 0 L | P s ∈ cbox z (12 * r)} := fun s hs => by
    refine ⟨⟨ht.1.trans hs.1, hs.2.le.trans h2.1.2⟩, fun i => ?_⟩
    have h4 : P s ∈ obox (P t) (2 * r) := by
      by_contra h
      exact absurd (csInf_le hb (show s ∈ A from ⟨⟨hs.1, hs.2.le.trans h2.1.2⟩, h⟩)) (not_le.2 hs.2)
    have h5 := h4 i
    have h6 := hz i
    have h7 := abs_sub_le (P s i) (P t i) (z i)
    rw [abs_sub_comm (P t i)] at h7
    linarith
  have h4 : ENNReal.ofReal ℓ ≤ F.len P t u := hw P t u ⟨isCurve_sub hP.curve ht.1 h2.1.1 h2.1.2, ne_top_of_le_ne_top hP.finite (len_mono F P ht.1 h2.1.2), hP.mapsTo.mono_left (Icc_subset_Icc ht.1 h2.1.2)⟩
    ⟨t, left_mem_Icc.2 h2.1.1, u, right_mem_Icc.2 h2.1.1, fun h => h2.2 fun i => (h i).trans (by linarith)⟩
  rw [hl t u ht.1 h2.1.1 h2.1.2] at h4
  refine h4.trans ?_
  rw [← Real.volume_Ico]
  exact measure_mono h3

theorem telescope (x : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Finset.range n, (x j - x (j + 3)) = (x 0 + x 1 + x 2) - (x n + x (n + 1) + x (n + 2)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem card_log {g : ℕ → ℝ} {ℓ M A : ℝ} {m : ℕ} (hℓ : 0 < ℓ) (hA : 1 < A) (hg : Antitone g) (h1 : ∀ j ≤ m + 3, ℓ ≤ g j) (h2 : ∀ j, g j ≤ M) (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ m ∧ A * g (j + 3) < g j) :
    (S.card : ℝ) * Real.log A ≤ 3 * (Real.log M - Real.log ℓ) := by
  have hp : ∀ j ≤ m + 3, 0 < g j := fun j hj => hℓ.trans_le (h1 j hj)
  have h3 : (S.card : ℝ) * Real.log A ≤ ∑ j ∈ S, (Real.log (g j) - Real.log (g (j + 3))) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    have h4 := hp (j + 3) (by have := (hS j hj).1; omega)
    have h5 := Real.log_le_log (mul_pos (by linarith) h4) (hS j hj).2.le
    rw [Real.log_mul (by linarith) h4.ne'] at h5
    linarith
  have h4 : ∑ j ∈ S, (Real.log (g j) - Real.log (g (j + 3))) ≤ ∑ j ∈ Finset.range (m + 1), (Real.log (g j) - Real.log (g (j + 3))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (hS j hj).1)) fun j hj _ => ?_
    have h5 := Real.log_le_log (hp (j + 3) (by have := Finset.mem_range.1 hj; omega)) (hg (show j ≤ j + 3 by omega))
    linarith
  rw [telescope fun j => Real.log (g j)] at h4
  have up : ∀ j ≤ m + 3, Real.log (g j) ≤ Real.log M := fun j hj => Real.log_le_log (hp j hj) (h2 j)
  have lo : ∀ j ≤ m + 3, Real.log ℓ ≤ Real.log (g j) := fun j hj => Real.log_le_log hℓ (h1 j hj)
  have := up 0 (by omega)
  have := up 1 (by omega)
  have := up 2 (by omega)
  have := lo (m + 1) (by omega)
  have := lo (m + 1 + 1) (by omega)
  have := lo (m + 1 + 2) (by omega)
  linarith

end AlmostSureLFPP.Con
