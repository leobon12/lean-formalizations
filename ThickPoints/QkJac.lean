import ThickPoints.QkEven
import ThickPoints.QkDet

/-!
# Step M13, finite dimension: the density `|det DΨ|^{1/2}`

`exists_jac`: for `Near Ψ β` with `β` small, `|det DΨ(v,t)|^{1/2} = 1 + O(β)`, and its part even in `t` is `1 + O(β√β)`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open PositiveQMetric
open scoped RealInnerProductSpace NNReal

namespace ThickPoints.Qk
open RT8

variable {m : ℕ}

/-- `|det DΨ(y)|^{1/2}`. -/
def jac (Ψ : Space (m + 1) → Space (m + 1)) (y : Space (m + 1)) : ℝ := √|(fderiv ℝ Ψ y).det|

variable {Ψ : Space (m + 1) → Space (m + 1)} {β : ℝ}

/-- `DΨ(v,0)⁻¹`, of norm at most `4/3`. -/
theorem exists_inv (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (v : Space m) :
    ∃ R : Space (m + 1) →L[ℝ] Space (m + 1), ‖R‖ ≤ 4 / 3 ∧ (fderiv ℝ Ψ (pt v 0)).comp R = 1 := by
  let e := (fderiv ℝ Ψ (pt v 0)).toContinuousLinearEquivOfDetNeZero (h.inv _)
  have he : ∀ x, fderiv ℝ Ψ (pt v 0) (e.symm x) = x := fun x => e.apply_symm_apply x
  refine ⟨e.symm, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_, ContinuousLinearMap.ext he⟩
  have := le_base h h0 h1 v (e.symm x)
  rwa [he] at this

theorem exists_jac (m : ℕ) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ (Ψ : Space (m + 1) → Space (m + 1)) (β : ℝ), 0 < β → β ≤ δ → Near Ψ β →
    (∀ y, |ver m y| ≤ 3 → |jac Ψ y - 1| ≤ C * β) ∧ ∀ (v : Space m) (t : ℝ), |t| ≤ 3 → |jac Ψ (pt v t) + jac Ψ (pt v (-t)) - 2| ≤ C * (β * √β) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, H1, H2⟩ := taylor_pack (contDiffAt_sqrtDet (E := Space (m + 1)))
  obtain ⟨C₂, δ₂, hC₂, hδ₂, H3, -⟩ := taylor_pack (contDiffAt_sqrtDet2 (E := Space (m + 1)))
  simp only [sqrtDet_zero, Real.sqrt_one] at H1 H2 H3
  refine ⟨200 * C₁ + 4 * C₂, min (1 / 100) (min (δ₁ / 4) (min δ₂ (1 / (C₂ + 1)))), by positivity, by positivity, min_le_left _ _, fun Ψ β h0 hle h => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h1, e1, e2, e3⟩ := hle
  rw [le_div_iff₀ (by positivity)] at e3
  have hb2 : β ^ 2 ≤ β := by nlinarith
  -- the determinant at `t = 0`
  have hl : ∀ v : Space m, |jac Ψ (pt v 0) - 1| ≤ C₂ * β ^ 2 := fun v => by
    have h2 := H3 (metric Ψ v - 1) ((h.met v).trans (hb2.trans e2))
    rw [add_sub_cancel, metric, ← absDet_sq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (h.met v) hC₂)
  have hl2 : ∀ v : Space m, 0 ≤ jac Ψ (pt v 0) ∧ jac Ψ (pt v 0) ≤ 2 := fun v => by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have := (abs_le.1 (hl v)).2
    have h3 : C₂ * β ^ 2 ≤ C₂ * β := mul_le_mul_of_nonneg_left hb2 hC₂
    nlinarith
  -- the other determinants
  have key : ∀ v : Space m, ∃ B : ℝ → Space (m + 1) →L[ℝ] Space (m + 1), (∀ t, |t| ≤ 3 → ‖B t‖ ≤ 4 * β ∧ jac Ψ (pt v t) = jac Ψ (pt v 0) * √|(1 + B t).det|) ∧
      ∀ t, |t| ≤ 3 → ‖B t + B (-t)‖ ≤ 60 * (β * √β) := fun v => by
    obtain ⟨R, hR, hLR⟩ := exists_inv h h0.le h1 v
    refine ⟨fun t => R.comp (fderiv ℝ Ψ (pt v t) - fderiv ℝ Ψ (pt v 0)), fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · have h2 := h.lip (pt v t) (pt v 0) (by rw [ver_pt]; linarith) (by simp)
      have h3 : ‖pt v t - pt v 0‖ = |t| := by have := norm_sub_base (pt v t); rwa [hor_pt, ver_pt] at this
      rw [h3] at h2
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hR h2 (norm_nonneg _) (by norm_num)).trans ?_)
      nlinarith
    · rw [jac, jac, ← det_mul_eq]
      congr 3
      have : (fderiv ℝ Ψ (pt v 0)).comp (1 + R.comp (fderiv ℝ Ψ (pt v t) - fderiv ℝ Ψ (pt v 0))) =
          fderiv ℝ Ψ (pt v 0) + ((fderiv ℝ Ψ (pt v 0)).comp R).comp (fderiv ℝ Ψ (pt v t) - fderiv ℝ Ψ (pt v 0)) := by
        ext1 x; simp
      rw [this, hLR]
      ext1 x; simp
    · have e : R.comp (fderiv ℝ Ψ (pt v t) - fderiv ℝ Ψ (pt v 0)) + R.comp (fderiv ℝ Ψ (pt v (-t)) - fderiv ℝ Ψ (pt v 0)) =
          R.comp (fderiv ℝ Ψ (pt v t) + fderiv ℝ Ψ (pt v (-t)) - (2 : ℝ) • fderiv ℝ Ψ (pt v 0)) := by
        rw [← ContinuousLinearMap.comp_add]; congr 1; module
      simp only [e]
      have hb : 0 ≤ β * √β := by positivity
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hR (fderiv_even h h0 h1 v ht) (norm_nonneg _) (by norm_num)).trans ?_)
      linarith
  have hbs : β ^ 2 ≤ β * √β := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) h0.le
  constructor
  · intro y hy
    obtain ⟨B, hB, -⟩ := key (hor m y)
    obtain ⟨b1, b2⟩ := hB (ver m y) hy
    rw [pt_hor_ver] at b2
    have g1 := (H1 _ (b1.trans (by linarith))).trans (mul_le_mul_of_nonneg_left b1 hC₁)
    have g2 := hl (hor m y)
    obtain ⟨g3, g4⟩ := hl2 (hor m y)
    rw [b2]
    set j := jac Ψ (pt (hor m y) 0)
    set g := √|(1 + B (ver m y)).det|
    have e : j * g - 1 = j * (g - 1) + (j - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg g3]
    have g5 : j * |g - 1| ≤ 2 * (C₁ * (4 * β)) := mul_le_mul g4 g1 (abs_nonneg _) zero_le_two
    have g6 : C₂ * β ^ 2 ≤ C₂ * β := mul_le_mul_of_nonneg_left hb2 hC₂
    have g7 : 0 ≤ C₁ * β := by positivity
    have g8 : 0 ≤ C₂ * β := by positivity
    linarith
  · intro v t ht
    obtain ⟨B, hB, hB'⟩ := key v
    obtain ⟨b1, b2⟩ := hB t ht
    obtain ⟨b3, b4⟩ := hB (-t) (by rwa [abs_neg])
    have b5 := hB' t ht
    have g1 := H2 _ _ (b1.trans (by linarith)) (b3.trans (by linarith))
    have g2 := hl v
    obtain ⟨g3, g4⟩ := hl2 v
    rw [b2, b4]
    set j := jac Ψ (pt v 0)
    set g := √|(1 + B t).det|
    set g' := √|(1 + B (-t)).det|
    have s1 : ‖B t‖ ^ 2 ≤ 16 * β ^ 2 := by have := pow_le_pow_left₀ (norm_nonneg _) b1 2; linarith
    have s2 : ‖B (-t)‖ ^ 2 ≤ 16 * β ^ 2 := by have := pow_le_pow_left₀ (norm_nonneg _) b3 2; linarith
    have g5 : |g + g' - 2 * 1| ≤ C₁ * (92 * (β * √β)) := g1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁)
    have e : j * g + j * g' - 2 = j * (g + g' - 2 * 1) + 2 * (j - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg g3, abs_mul, abs_two]
    have g6 : j * |g + g' - 2 * 1| ≤ 2 * (C₁ * (92 * (β * √β))) := mul_le_mul g4 g5 (abs_nonneg _) zero_le_two
    have g7 : C₂ * β ^ 2 ≤ C₂ * (β * √β) := mul_le_mul_of_nonneg_left hbs hC₂
    have g8 : 0 ≤ C₁ * (β * √β) := by positivity
    have g9 : 0 ≤ C₂ * (β * √β) := by positivity
    linarith

end ThickPoints.Qk
