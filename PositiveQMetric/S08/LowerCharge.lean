import PositiveQMetric.S03.CoarseCost
import PositiveQMetric.Metric.Length

/-!
# SV-08.5: lower charges of completed old shell crossings

Proposition 8.2, proof, paper text lines 1706–1708 (PDF p. 31): "The lower charge from the same mesh
is `2^{-ℓ} C_{N-ℓ} e^{ξ H_ℓ(z) - ξ O_ℓ}`, up to the small exponential loss allowed by the simultaneous
shell estimate."

For a prelimit metric `D` dominating the whole-space LFPP distance of the terminal field `φ`, every
sub-arc of an arm running from the inner cube `cbox c r₂` to the outside of the open outer cube
`obox c r₁` has `D`-length at least the across distance of `φ`; the crossing distance only sees the
field on the closed shell, so writing `φ = (coarse) + F` with `coarse ≥ κ` on the shell gives
`len ≥ e^{ξ κ} · across(F)` (nonterminal scales, fine field `F`), and `len ≥ e^{inf ξφ} (r₁ - r₂)`
(terminal scale, deterministic Euclidean width). `coarse_convolution_ge` is the lower companion of
S03's `coarse_convolution_le` (positive unit-mass mollifier). Arms are arbitrary continuous curves; no
derivative is used.
-/

noncomputable section
open Set MeasureTheory HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Positive unit-mass convolution is bounded below by the infimum on its support buffer. -/
theorem coarse_convolution_ge (ρ : Mollifier d) (n : ℕ)
    (H : C(Space d, ℝ)) {E T : Set (Space d)} (hT : IsCompact T)
    (hbuffer : edgeMollifierBuffer ρ n E ⊆ T) {x : Space d} (hx : x ∈ E) :
    sInf (H '' T) ≤ mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x := by
  let g := mollifierTest ρ (dyadicScale n) x
  have hg : Integrable fun y => g y * H y :=
    (g.continuous.mul H.continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_right)
  have hgM : Integrable fun y => g y * sInf (H '' T) :=
    (g.continuous.mul continuous_const).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_right)
  have hle : ∀ y, g y * sInf (H '' T) ≤ g y * H y := by
    intro y
    by_cases hy : g y = 0
    · simp only [hy, zero_mul, le_refl]
    · have hymem : y ∈ T := hbuffer (mem_iUnion.mpr ⟨x, mem_iUnion.mpr
        ⟨hx, subset_tsupport _ hy⟩⟩)
      exact mul_le_mul_of_nonneg_left
        (csInf_le (hT.image H.continuous).bddBelow (mem_image_of_mem _ hymem))
        (mollifierTest_nonneg ρ (dyadicScale n) x y)
  calc sInf (H '' T) = ∫ y, g y * sInf (H '' T) := by
        rw [integral_mul_const, integral_mollifierTest, one_mul]
    _ ≤ ∫ y, g y * H y := integral_mono hgM hg hle
    _ = mollify ρ (dyadicScale n) (HigherDimLQGMetric.ofCont H) x :=
        (HigherDimLQGMetric.ofCont_apply H g).symm

/-- A sub-arc from the inner cube to the outside of the open outer cube is at least as long as the
across distance of the field. -/
theorem acrossDist_le_len_of_subarc (D : ExtMetric (Space d)) {ξ : ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ) (hDlow : ∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y))
    {c : Space d} {r₂ r₁ : ℝ} (hr : r₂ < r₁) {P : ℝ → Space d} {u t : ℝ} (hut : u ≤ t)
    (hu : P u ∈ cbox c r₂) (ht : P t ∉ obox c r₁) :
    ENNReal.ofReal (acrossDist ξ φ c r₁ r₂) ≤ D.len P u t :=
  (ENNReal.ofReal_le_ofReal (acrossDist_le_lfppMetric_of_mem hφ hr hu ht)).trans
    ((hDlow _ _).trans (D.le_len P hut))

/-- **Nonterminal lower charge.** If `κ + F ≤ φ` on the closed shell, every sub-arc crossing it has
`D`-length at least `e^{ξ κ} · across(F)`. -/
theorem s08_lower_charge (D : ExtMetric (Space d)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {φ F : Space d → ℝ} (hφ : Continuous φ) (hF : Continuous F)
    (hDlow : ∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y))
    {c : Space d} {r₂ r₁ κ : ℝ} (hr : r₂ < r₁)
    (hsplit : ∀ z ∈ cbox c r₁ \ obox c r₂, κ + F z ≤ φ z)
    {P : ℝ → Space d} {u t : ℝ} (hut : u ≤ t) (hu : P u ∈ cbox c r₂) (ht : P t ∉ obox c r₁) :
    ENNReal.ofReal (Real.exp (ξ * κ) * acrossDist ξ F c r₁ r₂) ≤ D.len P u t := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (acrossDist_le_len_of_subarc D hφ hDlow hr hut hu ht)
  have hcmp := acrossDist_le_mul_of_exp_le (ξ := ξ) hF hφ hr (Real.exp_pos (-(ξ * κ))).le
    (fun z hz => by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (hsplit z hz) hξ
      linarith)
  calc Real.exp (ξ * κ) * acrossDist ξ F c r₁ r₂
      ≤ Real.exp (ξ * κ) * (Real.exp (-(ξ * κ)) * acrossDist ξ φ c r₁ r₂) :=
        mul_le_mul_of_nonneg_left hcmp (Real.exp_pos _).le
    _ = acrossDist ξ φ c r₁ r₂ := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Terminal lower charge.** If `ξ φ ≥ m` on the closed shell, every sub-arc crossing it has
`D`-length at least `e^{m} (r₁ - r₂)`. -/
theorem s08_terminal_lower_charge (hd : 0 < d) (D : ExtMetric (Space d)) {ξ : ℝ}
    {φ : Space d → ℝ} (hφ : Continuous φ)
    (hDlow : ∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y))
    {c : Space d} {r₂ r₁ m : ℝ} (hr₂ : 0 ≤ r₂) (hr : r₂ < r₁)
    (hm : ∀ z ∈ cbox c r₁ \ obox c r₂, m ≤ ξ * φ z)
    {P : ℝ → Space d} {u t : ℝ} (hut : u ≤ t) (hu : P u ∈ cbox c r₂) (ht : P t ∉ obox c r₁) :
    ENNReal.ofReal (Real.exp m * (r₁ - r₂)) ≤ D.len P u t :=
  (ENNReal.ofReal_le_ofReal (exp_mul_le_acrossDist hd hφ hr₂ hr hm)).trans
    (acrossDist_le_len_of_subarc D hφ hDlow hr hut hu ht)

end PositiveQMetric

#print axioms PositiveQMetric.coarse_convolution_ge
#print axioms PositiveQMetric.s08_lower_charge
#print axioms PositiveQMetric.s08_terminal_lower_charge
