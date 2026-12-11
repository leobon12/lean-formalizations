import PositiveQMetric.S14.Transport
import PositiveQMetric.S14.AllArmConnectors
import LQGMetric.Metric.InternalLimit
import PositiveQMetric.S03.Inputs

/-!
# Helpers for assembling SV-14.11–13 into one mesh realization

Lemma 13.7 is proved in two carriers: the cubical geometry of SV-14.1/11/14 on
`Fin d → ℝ` and the Gaussian/shell estimates of SV-14.12 on `Space d`. This
file supplies the transport of actual lengths and curves along the coordinate
equivalence (`toSpace`), the Euclidean/sup norm comparison, the literal shell
buffers of the cell-centred cubes of `MeshRealization.lowerD`, and the finite
set of relevant cells (those meeting the working region), with its
`O(2^{dℓ})` count.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- The metric on `Space d` with the same values. -/
abbrev toSpace {d : ℕ} (D : ExtMetric (Fin d → ℝ)) : ExtMetric (Space d) :=
  D.comapEquiv (coordEquiv d).symm

/-- Actual lengths are unchanged by the coordinate transport. -/
theorem toSpace_len {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (P : ℝ → Fin d → ℝ) (a b : ℝ) :
    (toSpace D).len (coordEquiv d ∘ P) a b = D.len P a b := by
  unfold ExtMetric.len curveLength
  exact eVariationOn_comp_eq_of_edist_eq
    (f := fun x : D.Space => (toSpace D).pt (coordEquiv d (D.val x))) (P := D.pt ∘ P)
    (fun _ _ _ _ => rfl)

/-- Metric curves are transported. -/
theorem toSpace_isCurve {d : ℕ} (D : ExtMetric (Fin d → ℝ)) {P : ℝ → Fin d → ℝ} {a b : ℝ}
    (hP : D.IsCurve P a b) : (toSpace D).IsCurve (coordEquiv d ∘ P) a b := by
  refine ⟨hP.1, ?_⟩
  have hiso : Isometry (fun x : D.Space => (toSpace D).pt (coordEquiv d (D.val x))) :=
    fun _ _ => rfl
  exact hiso.continuous.comp_continuousOn hP.2

/-- The Euclidean norm is at most `√d` times the sup norm. -/
theorem norm_coordEquiv_le {d : ℕ} (w : Fin d → ℝ) :
    ‖coordEquiv d w‖ ≤ Real.sqrt d * ‖w‖ := by
  have h := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
    (x := coordEquiv d w) (y := 0) (s := ‖w‖) (fun i => by
      change |w i - 0| ≤ ‖w‖
      simpa [Real.norm_eq_abs] using norm_le_pi_norm w i)
  simpa using h

/-- The closed cubical shell `{ρ ≤ ‖·-c‖ ≤ 2ρ}` as a subset of `Space d`. -/
def shellSet {d : ℕ} (ρ : ℝ) (c : Fin d → ℝ) : Set (Space d) :=
  coordEquiv d '' testBand c ρ

/-- Its inner boundary. -/
def shellIn {d : ℕ} (ρ : ℝ) (c : Fin d → ℝ) : Set (shellSet ρ c) :=
  {u | ‖(coordEquiv d).symm u.1 - c‖ = ρ}

/-- Its outer boundary. -/
def shellOut {d : ℕ} (ρ : ℝ) (c : Fin d → ℝ) : Set (shellSet ρ c) :=
  {u | ‖(coordEquiv d).symm u.1 - c‖ = 2 * ρ}

/-- The shell lies in the Euclidean ball of radius `2√d ρ`. -/
theorem shellSet_subset_ball {d : ℕ} {ρ : ℝ} (c : Fin d → ℝ) :
    shellSet ρ c ⊆ Metric.closedBall (coordEquiv d c) (2 * Real.sqrt d * ρ) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h := norm_coordEquiv_le (x - c)
  have hx2 : ‖x - c‖ ≤ 2 * ρ := hx.2
  calc ‖coordEquiv d x - coordEquiv d c‖ = ‖coordEquiv d (x - c)‖ := rfl
    _ ≤ Real.sqrt d * ‖x - c‖ := h
    _ ≤ Real.sqrt d * (2 * ρ) := mul_le_mul_of_nonneg_left hx2 (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt d * ρ := by ring

/-- Indices of the level-`ℓ` cells whose centres lie within `3r` of `z`. -/
def relevantIdx {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (ℓ : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d =>
    Finset.Icc (-((3 * 2 ^ ℓ + 1 : ℕ) : ℤ)) ((3 * 2 ^ ℓ + 1 : ℕ) : ℤ)).filter
      (fun i => ‖meshCenter z (r * rscale ℓ) i - z‖ ≤ 3 * r)

/-- The relevant cell centres. -/
def relevantCenters {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (ℓ : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact (relevantIdx z r ℓ).image (meshCenter z (r * rscale ℓ))

theorem card_relevantCenters_le {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (ℓ : ℕ) :
    ((relevantCenters z r ℓ).card : ℝ≥0∞) ≤
      ((9 : ℝ≥0∞) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * ℓ)) := by
  classical
  have h1 : (relevantCenters z r ℓ).card ≤ (relevantIdx z r ℓ).card := Finset.card_image_le
  have h2 : (relevantIdx z r ℓ).card ≤ (9 * 2 ^ ℓ) ^ d := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    have : ((3 * 2 ^ ℓ + 1 : ℕ) : ℤ) + 1 - -((3 * 2 ^ ℓ + 1 : ℕ) : ℤ) =
        ((6 * 2 ^ ℓ + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
    have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  have h3 : ((9 * 2 ^ ℓ) ^ d : ℕ) = (9 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * ℓ)) := by
    rw [← Nat.cast_mul, Real.rpow_natCast,
      show ((2 : ℝ) ^ (d * ℓ)) = ((2 ^ (d * ℓ) : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    push_cast
    ring
  calc ((relevantCenters z r ℓ).card : ℝ≥0∞) ≤ ((9 * 2 ^ ℓ) ^ d : ℕ) := by
        exact_mod_cast h1.trans h2
    _ = _ := h3

/-- The cell of a point of the working region is relevant. -/
theorem cellCenter_mem_relevantCenters {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (ℓ : ℕ) {x : Fin d → ℝ} (hx : ‖x - z‖ ≤ 2 * r) :
    cellCenter z (r * rscale ℓ) x ∈ relevantCenters z r ℓ := by
  classical
  have hρ : 0 < r * rscale ℓ := mul_pos hr (rscale_pos ℓ)
  have hρr : r * rscale ℓ ≤ r := by
    have : rscale ℓ ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hdist := cellCenter_dist_le z hρ x
  have hcz : ‖cellCenter z (r * rscale ℓ) x - z‖ ≤ 3 * r := by
    have htri : ‖cellCenter z (r * rscale ℓ) x - z‖ ≤
        ‖cellCenter z (r * rscale ℓ) x - x‖ + ‖x - z‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (cellCenter z (r * rscale ℓ) x - x) (x - z)
    rw [norm_sub_rev (cellCenter z (r * rscale ℓ) x) x] at htri
    linarith
  refine Finset.mem_image.mpr ⟨cellIndex z (r * rscale ℓ) x, ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨?_, hcz⟩
  refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  have hj := (norm_le_pi_norm (cellCenter z (r * rscale ℓ) x - z) j).trans hcz
  simp only [cellCenter, meshCenter, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs,
    abs_mul, abs_of_pos hρ] at hj
  have h2 : r * rscale ℓ * (2 : ℝ) ^ ℓ = r := by
    unfold rscale; rw [mul_assoc, ← mul_pow]; norm_num
  have hb : |((cellIndex z (r * rscale ℓ) x j : ℤ) : ℝ) + 1 / 2| ≤ 3 * (2 : ℝ) ^ ℓ := by
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hρ
    nlinarith
  have hb' := abs_le.mp hb
  constructor
  · have : -((3 * (2 : ℝ) ^ ℓ + 1)) ≤ ((cellIndex z (r * rscale ℓ) x j : ℤ) : ℝ) := by linarith
    have h' : -((3 * 2 ^ ℓ + 1 : ℕ) : ℤ) ≤ cellIndex z (r * rscale ℓ) x j := by
      have : (-((3 * 2 ^ ℓ + 1 : ℕ) : ℤ) : ℝ) ≤ ((cellIndex z (r * rscale ℓ) x j : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    exact h'
  · have : ((cellIndex z (r * rscale ℓ) x j : ℤ) : ℝ) ≤ 3 * (2 : ℝ) ^ ℓ + 1 := by linarith
    have : ((cellIndex z (r * rscale ℓ) x j : ℤ) : ℝ) ≤ (((3 * 2 ^ ℓ + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.toSpace_len
#print axioms PositiveQMetric.S14.toSpace_isCurve
#print axioms PositiveQMetric.S14.card_relevantCenters_le
#print axioms PositiveQMetric.S14.cellCenter_mem_relevantCenters
