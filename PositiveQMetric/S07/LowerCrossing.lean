import PositiveQMetric.S07.Inputs
import PositiveQMetric.S07.LowerEvents
import PositiveQMetric.S04.Crossing
import HigherDimLQGMetric.DGZ.CompareDisc

/-!
# SV-07.3: annular adapter for deterministic weighted erasure

Paper Lemma 7.1, text lines 1525–1538 (PDF p. 29), using Lemma 4.3.
Erasure is applied in the convex closed outer cube. The sharp coarse shell
infimum is bounded by each erased coarse curve using the proved last-inner /
first-outer truncation in SV-04.1; the shell itself is never treated as convex.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal

namespace PositiveQMetric
namespace S07

variable {d : ℕ}

/-- The closed outer-cube set distance is exactly the source shell crossing.
Every endpoint pair is joined in the convex cube before the real infimum is used. -/
theorem closedCube_setDistance_eq_across (hd : 0 < d) (ξ : ℝ)
    {φ : Space d → ℝ} (hφ : Continuous φ) {R : ℝ} (hR : 0 < R) :
    lfppSetDist ξ φ (cbox 0 (2*R)) (cbox 0 R) (lsph 0 (2*R)) =
      acrossDist ξ φ 0 (2*R) R := by
  have hA : (cbox (0 : Space d) R).Nonempty := ⟨0, fun i => by
    simp only [PiLp.zero_apply, sub_self, abs_zero]; exact hR.le⟩
  have hB : (lsph (0 : Space d) (2*R)).Nonempty :=
    ⟨_, add_smul_e₁_mem_lsph hd 0 (by positivity)⟩
  have hj : ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ lsph 0 (2*R),
      PcwJoined (cbox 0 (2*R)) x y := fun x hx y hy =>
    PcwJoined.of_convex (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _)
      (fun i => (hx i).trans (by linarith)) hy.1
  have he := weightedSetDistanceIn_eq_ofReal ξ hφ hA hB hj
  rw [closed_crossing_eq_ofReal_acrossDist hd ξ hφ 0 hR.le (by linarith)] at he
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (lfppSetDist_nonneg ξ φ _ _ _),
    ENNReal.toReal_ofReal (acrossDist_nonneg ξ φ _ _ _)] using ht.symm

/-- Shell separation has the required coordinate size even though the
endpoints can vary over the entire inner cube and outer boundary. -/
lemma exists_shell_separating_coordinate {R h : ℝ} (hR : 0 < R) (hh : h < R)
    {x y : Space d} (hx : x ∈ cbox 0 R) (hy : y ∈ lsph 0 (2*R)) :
    ∃ i, h < |x i - y i| := by
  have hnot := hy.2
  change ¬ ∀ i, |y i - 0| < 2*R at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, ?_⟩
  have hxi := hx i
  simp only [PiLp.zero_apply, sub_zero] at hi hxi
  have ht := abs_sub_le (y i) (x i) 0
  rw [abs_sub_comm (y i) (x i), sub_zero, sub_zero] at ht
  linarith

/-- SV-07.3, with the three good-outcome clauses written explicitly.
The field `θ` is the actual total sharp or convolution field and `φ+ψ`
is the sharp-coarse plus fine split; their discrepancy pays one extra
exponential factor. All constants are independent of the cutoffs. -/
theorem crossing_lower_of_good_shells (hErase : S04WeightedErasureInput d)
    (hd : 0 < d) {ξ R r a osc : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hr : 0 < r) (ha : 0 < a) (hosc0 : 0 ≤ osc)
    {φ ψ θ : Space d → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hθ : Continuous θ) {L : ℕ} {bad : Zd d → Prop}
    (hsmall : S04.BadComponentsSmall bad L)
    (hFine : ∀ z, (∃ x ∈ cbox (0 : Space d) (2*R),
      ∀ i, |x i - latPt r z i| ≤ r) → ¬ bad z →
        r*a ≤ acrossDist ξ ψ (latPt r z) (2*r) r)
    (hOsc : ∀ x ∈ cbox (0 : Space d) (2*R), ∀ y ∈ cbox 0 (2*R),
      ‖x-y‖ ≤ 8*Real.sqrt d*(L+1)*r → |φ x-φ y| ≤ osc)
    (hDiscrep : ∀ x ∈ cbox (0 : Space d) (2*R), |(φ x+ψ x)-θ x| ≤ osc)
    (hMesh : 6*((L : ℝ)+1)*r < R) :
    a * Real.exp (-3*ξ*osc) / (12*Real.sqrt d*(L+1)) *
      acrossDist ξ φ 0 (2*R) R ≤ acrossDist ξ θ 0 (2*R) R := by
  let K := a * Real.exp (-2*ξ*osc) / (12*Real.sqrt d*(L+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint : ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ lsph 0 (2*R),
      K * acrossDist ξ φ 0 (2*R) R ≤
        Real.exp (ξ*osc) * lfppDistOn ξ θ (cbox 0 (2*R)) x y := by
    intro x hx y hy
    have hx' : x ∈ cbox (0 : Space d) (2*R) := fun i => (hx i).trans (by linarith)
    have hj := PcwJoined.of_convex (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) hx' hy.1
    have herase := hErase ξ hξ φ ψ hφ hψ (cbox 0 (2*R))
      (isCompact_cbox _ _) (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) r a osc L hr ha hosc0
      bad hsmall hFine hOsc x hx' y hy.1
      (exists_shell_separating_coordinate hR hMesh hx hy)
    have hsharp := acrossDist_le_lfppDistOn (ξ := ξ) hφ (by linarith : R < 2*R) hx hy.2 hj
    have hcomp := lfppDistOn_le_exp_mul (ζ := ξ) (hφ.add hψ) hθ
      (V := cbox 0 (2*R)) (x := x) (y := y) hDiscrep
    rw [abs_of_pos hξ] at hcomp
    exact (mul_le_mul_of_nonneg_left hsharp hK).trans (herase.trans hcomp)
  have hA : (cbox (0 : Space d) R).Nonempty := ⟨0, fun i => by
    simp only [PiLp.zero_apply, sub_self, abs_zero]; exact hR.le⟩
  have hB : (lsph (0 : Space d) (2*R)).Nonempty :=
    ⟨_, add_smul_e₁_mem_lsph hd 0 (by positivity)⟩
  have hset := le_mul_lfppSetDist_of_forall hA hB (Real.exp_pos (ξ*osc)).le hpoint
  rw [closedCube_setDistance_eq_across hd ξ hθ hR] at hset
  have hden : 0 < 12*Real.sqrt d*(L+1) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have he : a * Real.exp (-3*ξ*osc) / (12*Real.sqrt d*(L+1)) =
      K / Real.exp (ξ*osc) := by
    have he' : Real.exp (-3*ξ*osc)*Real.exp (ξ*osc) = Real.exp (-2*ξ*osc) := by
      rw [← Real.exp_add]
      congr 1
      ring
    apply (eq_div_iff (Real.exp_pos (ξ*osc)).ne').mpr
    dsimp [K]
    rw [div_mul_eq_mul_div, mul_assoc a, he']
  rw [he, div_mul_eq_mul_div]
  exact (div_le_iff₀ (Real.exp_pos (ξ*osc))).mpr (by simpa [mul_comm] using hset)

/-- The finite padding contains every mesh center that can occur in erasure
inside the closed outer cube. The shell radius remains the wide radius `R`. -/
lemma relevant_center_mem_padding {R : ℝ} (hR : 0 < R) (m : ℕ) {z : Zd d}
    (hz : ∃ x ∈ cbox (0 : Space d) (2*R),
      ∀ i, |x i-latPt (R*rscale m) z i| ≤ R*rscale m) : z ∈ boxF 0 (4*2^m) := by
  obtain ⟨x, hx, hnear⟩ := hz
  apply mem_boxF.mpr
  intro i
  have hxi := hx i
  simp only [PiLp.zero_apply, sub_zero] at hxi
  have hni := hnear i
  have htri := abs_sub_le (latPt (R*rscale m) z i) (x i) 0
  have he : |latPt (R*rscale m) z i| = R*rscale m*|(z i : ℝ)| := by
    simp only [HigherDimLFPP.DGZ.latPt_apply, abs_mul,
      abs_of_pos (mul_pos hR (rscale_pos m))]
  have hni' : |latPt (R*rscale m) z i-x i| ≤ R*rscale m := by
    simpa only [abs_sub_comm] using hni
  simp only [sub_zero] at htri
  rw [he] at htri
  have hscale : rscale m*(2 : ℝ)^m = 1 := by
    rw [rscale, inv_pow, inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0))]
  have hscale1 : rscale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hprod : R*rscale m*(4*(2 : ℝ)^m) = 4*R := by nlinarith [hscale]
  have hzi : |(z i : ℝ)| ≤ ((4*2^m : ℕ) : ℝ) := by
    push_cast
    have hrr : 0 < R*rscale m := mul_pos hR (rscale_pos m)
    nlinarith
  simpa only [Pi.zero_apply, sub_zero] using (show |z i| ≤ ((4*2^m : ℕ) : ℤ) by exact_mod_cast hzi)

/-- SV-07.3 specialized to the genuine event built in SV-07.2.
Its geometry factor is `12 sqrt(d) R`; choosing mesh radius `R 2^-m`
preserves the source wide-shell quantile rather than substituting a unit shell. -/
theorem crossing_lower_of_shellLabels {Ω : Type} (hErase : S04WeightedErasureInput d)
    (hd : 0 < d) {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    {s m : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : Ω}
    (hgood : ShellLabelsAndCoarseBounds ξ R c H X F s m t ω)
    (hMesh : 6*((largeGapClusterSize d m : ℝ)+1)*(R*rscale m) < R) :
    c s / (12*Real.sqrt d*R*(largeGapClusterSize d m+1)) *
      Real.exp (-3*ξ*t*m) * shellCrossing ξ R (H m ω) ≤
        shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω) := by
  have hFine : ∀ z, (∃ x ∈ cbox (0 : Space d) (2*R),
      ∀ i, |x i-latPt (R*rscale m) z i| ≤ R*rscale m) →
      ¬ (ω ∈ fineShellBad ξ R c (convolutionFine F) (fun m => 4*2^m) s m z) →
      (R*rscale m)*(c s/R) ≤ acrossDist ξ
        (F (natCutoffs m (s+m) (Nat.le_add_left m s)) ω)
        (latPt (R*rscale m) z) (2*(R*rscale m)) (R*rscale m) := by
    intro z hz hgoodz
    have hzpad := relevant_center_mem_padding hR m hz
    change ¬ (z ∈ boxF 0 (4*2^m) ∧ acrossDist ξ (convolutionFine F s m · ω)
      (latPt (R*rscale m) z) (2*(R*rscale m)) (R*rscale m) < rscale m*c s) at hgoodz
    have hfine : rscale m*c s ≤ acrossDist ξ (convolutionFine F s m · ω)
      (latPt (R*rscale m) z) (2*(R*rscale m)) (R*rscale m) :=
        le_of_not_gt (fun hlt => hgoodz ⟨hzpad, hlt⟩)
    rw [show (R*rscale m)*(c s/R) = rscale m*c s by
      rw [mul_comm R, mul_assoc, mul_div_cancel₀ _ hR.ne']]
    exact hfine
  have h := crossing_lower_of_good_shells hErase hd hξ hR (mul_pos hR (rscale_pos m))
    (div_pos (hc s) hR) (mul_nonneg ht (Nat.cast_nonneg m)) (H m ω).continuous
    (F (natCutoffs m (s+m) (Nat.le_add_left m s)) ω).continuous
    (X ((s+m : ℕ) : ℝ≥0) ω).continuous hgood.components
    hFine hgood.oscillation hgood.discrepancy hMesh
  change _ * acrossDist ξ (H m ω) 0 (2*R) R ≤ acrossDist ξ (X ((s+m : ℕ) : ℝ≥0) ω) 0 (2*R) R
  rw [show -3*ξ*(t*(m : ℝ)) = -3*ξ*t*m by ring] at h
  have hec : c s/R*Real.exp (-3*ξ*t*m) /
      (12*Real.sqrt d*((largeGapClusterSize d m : ℝ)+1)) =
      c s/(12*Real.sqrt d*R*((largeGapClusterSize d m : ℝ)+1))*Real.exp (-3*ξ*t*m) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hec] at h
  exact h

/-- SV-07.3 for the sharp model. The total field is the literal sum of its
coarse field and actual sharp band, so the discrepancy bound is proved by
algebra, not supplied by a convolution hypothesis. -/
theorem sharp_crossing_lower_of_shellLabels {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    (hErase : S04WeightedErasureInput d) (hd : 0 < d)
    {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {s m : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : Ω}
    (hgood : SharpShellLabelsAndCoarseBounds ξ R c H s m t ω)
    (hMesh : 6*((largeGapClusterSize d m : ℝ)+1)*(R*rscale m) < R) :
    c s/(12*Real.sqrt d*R*(largeGapClusterSize d m+1))*Real.exp (-3*ξ*t*m)*
      shellCrossing ξ R (H m · ω) ≤ shellCrossing ξ R (H (s+m) · ω) := by
  have hFine : ∀ z, (∃ x ∈ cbox (0 : Space d) (2*R),
      ∀ i, |x i-latPt (R*rscale m) z i| ≤ R*rscale m) →
      ¬ (ω ∈ fineShellBad ξ R c (sharpFine H) (fun m => 4*2^m) s m z) →
      (R*rscale m)*(c s/R) ≤ acrossDist ξ (sharpFine H s m · ω)
        (latPt (R*rscale m) z) (2*(R*rscale m)) (R*rscale m) := by
    intro z hz hgoodz
    have hzpad := relevant_center_mem_padding hR m hz
    change ¬ (z ∈ boxF 0 (4*2^m) ∧ acrossDist ξ (sharpFine H s m · ω)
      (latPt (R*rscale m) z) (2*(R*rscale m)) (R*rscale m) < rscale m*c s) at hgoodz
    rw [show (R*rscale m)*(c s/R) = rscale m*c s by
      rw [mul_comm R, mul_assoc, mul_div_cancel₀ _ hR.ne']]
    exact le_of_not_gt (fun hlt => hgoodz ⟨hzpad, hlt⟩)
  have hDiscrep : ∀ x ∈ cbox (0 : Space d) (2*R),
      |H m x ω+sharpFine H s m x ω-H (s+m) x ω| ≤ t*m := by
    intro x hx
    simp only [sharpFine, add_sub_cancel, sub_self, abs_zero]
    exact mul_nonneg ht (Nat.cast_nonneg m)
  have h := crossing_lower_of_good_shells hErase hd hξ hR (mul_pos hR (rscale_pos m))
    (div_pos (hc s) hR) (mul_nonneg ht (Nat.cast_nonneg m)) ((hH.band m).continuous ω)
    ((sharpFine_isBandVersion K hH s m).continuous ω) ((hH.band (s+m)).continuous ω)
    hgood.components hFine hgood.oscillation hDiscrep hMesh
  change _ * acrossDist ξ (H m · ω) 0 (2*R) R ≤ acrossDist ξ (H (s+m) · ω) 0 (2*R) R
  rw [show -3*ξ*(t*(m : ℝ)) = -3*ξ*t*m by ring] at h
  have hec : c s/R*Real.exp (-3*ξ*t*m) /
      (12*Real.sqrt d*((largeGapClusterSize d m : ℝ)+1)) =
      c s/(12*Real.sqrt d*R*((largeGapClusterSize d m : ℝ)+1))*Real.exp (-3*ξ*t*m) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hec] at h
  exact h

end S07
end PositiveQMetric

#print axioms PositiveQMetric.S07.crossing_lower_of_good_shells

#print axioms PositiveQMetric.S07.crossing_lower_of_shellLabels

#print axioms PositiveQMetric.S07.sharp_crossing_lower_of_shellLabels
