import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Step M1: families of smooth maps whose derivatives of each order are bounded uniformly over the family. The class is closed under all operations of the corrugation. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace ThickPoints.Qa

variable {ι : Type*} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A family of smooth maps with all derivatives (order 0 included) bounded uniformly in the point and in the member of the family. -/
structure UB (f : ι → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  bdd : ∀ j : ℕ, ∃ C : ℝ, ∀ i x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C

theorem natLe (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

theorem UB.bdd_le {f : ι → E → F} (hf : UB f) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ n, ∀ i x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  choose C hC using hf.bdd
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |C j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun j hj i x => ?_⟩
  have h := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith [hC j i x, le_abs_self (C j)]

theorem UB.norm_le {f : ι → E → F} (hf : UB f) : ∃ C : ℝ, ∀ i x, ‖f i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bdd 0
  exact ⟨C, fun i x => by simpa using hC i x⟩

theorem UB.const (c : F) : UB (fun (_ : ι) (_ : E) => c) := by
  refine ⟨fun _ => contDiff_const, fun j => ⟨‖c‖, fun i x => ?_⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

theorem UB.add {f g : ι → E → F} (hf : UB f) (hg : UB g) : UB (fun i x => f i x + g i x) := by
  refine ⟨fun i => (hf.smooth i).add (hg.smooth i), fun j => ?_⟩
  obtain ⟨C, hC⟩ := hf.bdd j
  obtain ⟨D, hD⟩ := hg.bdd j
  refine ⟨C + D, fun i x => ?_⟩
  have : iteratedFDeriv ℝ j (fun x => f i x + g i x) x = _ :=
    iteratedFDeriv_add_apply ((hf.smooth i).of_le (natLe j)).contDiffAt ((hg.smooth i).of_le (natLe j)).contDiffAt
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (hC i x) (hD i x))

theorem UB.clm {f : ι → E → F} (hf : UB f) (L : F →L[ℝ] G) : UB (fun i x => L (f i x)) := by
  refine ⟨fun i => L.contDiff.comp (hf.smooth i), fun j => ?_⟩
  obtain ⟨C, hC⟩ := hf.bdd j
  exact ⟨‖L‖ * C, fun i x => (L.norm_iteratedFDeriv_comp_left (hf.smooth i).contDiffAt (natLe j)).trans (mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg _))⟩

theorem UB.bilin {f : ι → E → F} {g : ι → E → G} (hf : UB f) (hg : UB g) (B : F →L[ℝ] G →L[ℝ] H) : UB (fun i x => B (f i x) (g i x)) := by
  refine ⟨fun i => B.isBoundedBilinearMap.contDiff.comp ((hf.smooth i).prodMk (hg.smooth i)), fun j => ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.bdd_le j
  obtain ⟨D, hD1, hD⟩ := hg.bdd_le j
  refine ⟨‖B‖ * ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * C * D, fun i x => ?_⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear (hf.smooth i) (hg.smooth i) x (natLe j)).trans ?_
  gcongr with k hk
  · exact hC k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i x
  · exact hD _ (Nat.sub_le _ _) i x

theorem UB.smul {f : ι → E → ℝ} {g : ι → E → G} (hf : UB f) (hg : UB g) : UB (fun i x => f i x • g i x) :=
  hf.bilin hg (ContinuousLinearMap.lsmul ℝ ℝ)

theorem UB.mul {f g : ι → E → ℝ} (hf : UB f) (hg : UB g) : UB (fun i x => f i x * g i x) :=
  hf.smul hg

theorem UB.fderiv {f : ι → E → F} (hf : UB f) : UB (fun i x => fderiv ℝ (f i) x) := by
  refine ⟨fun i => (hf.smooth i).fderiv_right (by simp), fun j => ?_⟩
  obtain ⟨C, hC⟩ := hf.bdd (j + 1)
  exact ⟨C, fun i x => by simpa [norm_iteratedFDeriv_fderiv] using hC i x⟩

theorem UB.sin (L : E →L[ℝ] ℝ) : UB (fun (_ : ι) (x : E) => Real.sin (L x)) := by
  refine ⟨fun _ => Real.contDiff_sin.comp L.contDiff, fun j => ⟨‖L‖ ^ j, fun _ x => ?_⟩⟩
  have : iteratedFDeriv ℝ j (fun x => Real.sin (L x)) x = _ := L.iteratedFDeriv_comp_right (n := ∞) Real.contDiff_sin x (natLe j)
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := Real.abs_iteratedDeriv_sin_le_one j (L x)
  simpa using mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg L) j)

/-- The square root of a family with values in a compact interval of `(0,∞)`. -/
theorem UB.sqrt {f : ι → E → ℝ} (hf : UB f) {a b : ℝ} (ha : 0 < a) (hab : ∀ i x, f i x ∈ Icc a b) : UB (fun i x => √(f i x)) := by
  have hpos : ∀ i x, f i x ∈ Ioi (0 : ℝ) := fun i x => ha.trans_le (hab i x).1
  have hs : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  refine ⟨fun i => (hf.smooth i).sqrt fun x => (hpos i x).ne', fun n => ?_⟩
  have h1 : ∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ‖iteratedFDerivWithin ℝ j Real.sqrt (Ioi 0) t‖ ≤ C := fun j =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((hs.continuousOn_iteratedFDerivWithin (natLe j) isOpen_Ioi.uniqueDiffOn).mono fun t ht => ha.trans_le ht.1)
  choose C hC using h1
  obtain ⟨D, hD1, hD⟩ := hf.bdd_le n
  refine ⟨n.factorial * (∑ j ∈ Finset.range (n + 1), |C j|) * D ^ n, fun i x => ?_⟩
  have := norm_iteratedFDerivWithin_comp_le (g := Real.sqrt) (f := f i) (n := n) (s := univ) (t := Ioi 0) (x := x) hs (hf.smooth i).contDiffOn
    (natLe n) isOpen_Ioi.uniqueDiffOn uniqueDiffOn_univ (fun x _ => hpos i x) (mem_univ x) (C := ∑ j ∈ Finset.range (n + 1), |C j|) (D := D)
    (fun j hj => ((hC j _ (hab i x)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
    (fun j hj1 hj => by
      rw [iteratedFDerivWithin_univ]
      exact (hD j hj i x).trans (le_self_pow₀ hD1 (by omega)))
  rwa [iteratedFDerivWithin_univ] at this

end ThickPoints.Qa
