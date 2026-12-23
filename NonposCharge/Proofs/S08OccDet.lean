import NonposCharge.Proofs.S08OccSur
import NonposCharge.Proofs.S07LipMark
import NonposCharge.Checks.S07
import NonposCharge.Defs.S08

/-!
# Proposition 8.2 (`prop:occupation`), part 4: Steps 4 and 5 for one graph and one good annulus
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

/-- **Step 4**: the marks of `G'`, if `G'` contains the points of `G` at distance at least `r` from `z`. -/
theorem mark_le_of_far {m : ℕ} (w : Target d m) {α κ : ℝ} (hκ : 0 ≤ κ) (f : ℕ → Space d → ℝ) (n : ℕ) {G G' : Set (Space d)} {z : Space d} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x ∈ G, r ≤ supD z x → x ∈ G') : w.mark α κ f n G' ≤ w.mark α κ f n G + 4 * (2 : ℝ) ^ (m : ℝ) * r * κ := by
  have hI := w.hi_sub_lo
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  refine Target.mark_le_add_of_lintegral w hκ (by positivity) ?_
  have e1 : 4 * (2 : ℝ) ^ (m : ℝ) * r * κ * (w.hi - w.lo) = κ * (2 * r) := by
    rw [hI, Real.rpow_neg two_pos.le]
    have : (2 : ℝ) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp; ring
  rw [e1]
  set D : Set ℝ := Icc (z w.dir - r) (z w.dir + r) with hD
  have hpt : ∀ τ, ENNReal.ofReal (Target.slice w α κ f n G' τ) ≤ ENNReal.ofReal (Target.slice w α κ f n G τ) + D.indicator (fun _ => ENNReal.ofReal κ) τ := fun τ => by
    by_cases hτ : τ ∈ D
    · rw [indicator_of_mem hτ]
      exact (ENNReal.ofReal_le_ofReal (Target.slice_le w hκ α f n G' τ)).trans le_add_self
    · rw [indicator_of_notMem hτ, add_zero]
      refine ENNReal.ofReal_le_ofReal (csInf_le_csInf ⟨0, Target.slice_lower w hκ α f n G' τ⟩ ⟨κ, mem_insert _ _⟩ (insert_subset_insert (image_mono ?_)))
      rintro x ⟨⟨hxG, hxw⟩, hxτ⟩
      refine ⟨⟨h x hxG ?_, hxw⟩, hxτ⟩
      by_contra hcon
      push Not at hcon
      have h1 := abs_le.1 ((supD_le_iff hr).1 hcon.le w.dir)
      rw [hxτ] at h1
      exact hτ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc)]
  refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hκ]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

/-- The numbers in **Step 5**. -/
theorem final_real {g g' u v p p' c J J' δ ρ ε x : ℝ} (hρ : 0 ≤ ρ) (hg' : 0 ≤ g') (hc : 0 < c) (hp : 0 ≤ p) (hg : 0 ≤ g) (hp' : 0 ≤ p')
    (hJ : J = g + c * p) (hJ' : J' = g' + c * p') (h1 : g' + u ≤ g + 16 * ρ * v) (h2 : v ≤ ε * J) (h3 : J ≤ (1 + δ) * J') (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h4 : p' ≤ Real.exp x * p) : u ≤ (16 * ρ * ε + 2 * x + δ) * J := by
  have e1 : Real.exp x ≤ 1 + 2 * x := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg hx0]))).2
    nlinarith
  have e2 : c * p' ≤ c * p + 2 * x * (c * p) := by nlinarith [mul_le_mul_of_nonneg_right e1 hp, mul_pos hc hc]
  have e3 : 16 * ρ * v ≤ 16 * ρ * (ε * J) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e4 : 2 * x * (c * p) ≤ 2 * x * J := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
  have hJ'0 : 0 ≤ J' := by rw [hJ']; positivity
  have e5 : (1 - δ) * J ≤ J' := by
    rcases le_or_gt δ 1 with hδ | hδ
    · nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hδ), mul_nonneg (sq_nonneg δ) hJ'0]
    · have : 0 ≤ J := by rw [hJ]; positivity
      nlinarith
  nlinarith

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem theta_le_one (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) (G E : Set (Space d)) : S.theta ξ η a M f G E ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, Setup.markJ, add_assoc]
  exact (lintegral_mono_set inter_subset_left).trans le_self_add

/-- **Step 5** for one graph. -/
theorem theta_le (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) {M : MarkData d} (hl : 0 ≤ M.lam) {f : ℕ → Space d → ℝ} (hf : Continuous (f M.n)) {δ : ℝ}
    (hδ : 0 ≤ δ) {G : Set (Space d)} (hG : G ∈ S.nearMin ξ η a M f δ) {z : Space d} {w ρ : ℝ} (hw : 0 < w) (hρ : 0 ≤ ρ) (h : AnnGood ξ (f M.n) z w ρ)
    (hz : ann z w ⊆ obox 0 8) {c : ℝ} (hc : 0 < c) (hΦ : ∀ x ∈ ann z w, c ≤ phiW a x ∧ phiW a x ≤ 4 * c)
    (hx : ∃ x ∈ G, supD z x < 2 * w) (hy : ∃ y ∈ G, 3 * w ≤ supD z y) {ε : ℝ} (hε : 0 ≤ ε)
    (hlight : graphLen ξ a (f M.n) (G ∩ ann z w) ≤ ENNReal.ofReal ε * S.markJ ξ η a M f G) {E : Set (Space d)} (hE : E ⊆ obox z (2 * w)) :
    S.theta ξ η a M f G E ≤ ENNReal.ofReal (16 * ρ * ε + 2 * (M.lam * (12 * (2 : ℝ) ^ (M.m : ℝ) * w * S.kHat ξ η M)) + δ) := by
  have hκ := kHat_nonneg S ξ η M
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (M.m : ℝ) := Real.rpow_pos_of_pos two_pos _
  set x : ℝ := M.lam * (12 * (2 : ℝ) ^ (M.m : ℝ) * w * S.kHat ξ η M) with hxd
  have hx0 : 0 ≤ x := by positivity
  rcases lt_or_ge 1 x with hx1 | hx1
  · refine (theta_le_one S ξ η a M f G E).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by have : 0 ≤ 16 * ρ * ε := by positivity
                                       linarith)
  obtain ⟨hGs, hJF, -⟩ := hG
  obtain ⟨G', hG', hfar, hlen⟩ := surgery a hf hGs hw hρ h hz hc hΦ hx hy
  have hcn := S.envC_pos hξ η M.n
  have fin : ∀ {A}, A ∈ segGraphs d → graphLen ξ a (f M.n) A ≠ ∞ := fun hA => (graphLen_lt_top ξ a hf hA).ne
  have finI : ∀ B, graphLen ξ a (f M.n) (G ∩ B) ≠ ∞ := fun B => ((lintegral_mono_set inter_subset_left).trans_lt (graphLen_lt_top ξ a hf hGs)).ne
  set U := fun (w' : Target d M.m) A => w'.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n A with hU
  have hJ : ∀ {A}, A ∈ segGraphs d → S.markJ ξ η a M f A = ENNReal.ofReal ((graphLen ξ a (f M.n) A).toReal +
      S.envC ξ η M.n * (Real.exp (M.lam * U M.w₀ A) + Real.exp (M.lam * U M.w₁ A))) := fun {A} hA => by
    rw [mul_add, ← add_assoc, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal (fin hA)]
    rfl
  have hmark : ∀ w' : Target d M.m, Real.exp (M.lam * U w' G') ≤ Real.exp x * Real.exp (M.lam * U w' G) := fun w' => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left (mark_le_of_far w' (α := alphaPar K ξ) hκ f M.n (by positivity : 0 ≤ 3 * w) hfar) hl
    simp only [hU]
    rw [hxd]
    nlinarith
  have hJJ : S.markJ ξ η a M f G ≤ ENNReal.ofReal (1 + δ) * S.markJ ξ η a M f G' := hJF.trans (mul_le_mul' le_rfl (iInf₂_le G' hG'))
  set J := (graphLen ξ a (f M.n) G).toReal + S.envC ξ η M.n * (Real.exp (M.lam * U M.w₀ G) + Real.exp (M.lam * U M.w₁ G)) with hJd
  have hJ0 : 0 < J := by positivity
  have hJ'0 : 0 ≤ (graphLen ξ a (f M.n) G').toReal + S.envC ξ η M.n * (Real.exp (M.lam * U M.w₀ G') + Real.exp (M.lam * U M.w₁ G')) := by positivity
  rw [hJ hGs] at hlight hJJ
  rw [hJ hG', ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hJJ
  rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_toReal (finI _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlight
  rw [← ENNReal.ofReal_toReal (fin hG'), ← ENNReal.ofReal_toReal (fin hGs), ← ENNReal.ofReal_toReal (finI (obox z (2 * w))), ← ENNReal.ofReal_toReal (finI (ann z w)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlen
  have hfin := final_real (x := x) hρ ENNReal.toReal_nonneg hcn (by positivity) ENNReal.toReal_nonneg (by positivity) hJd rfl hlen hlight hJJ hx0 hx1
    (by rw [mul_add]; exact add_le_add (hmark M.w₀) (hmark M.w₁))
  refine ENNReal.div_le_of_le_mul ?_
  rw [hJ hGs, ← ENNReal.ofReal_mul (by positivity)]
  refine (lintegral_mono_set (inter_subset_inter_right _ hE)).trans ?_
  change graphLen ξ a (f M.n) (G ∩ obox z (2 * w)) ≤ _
  rw [← ENNReal.ofReal_toReal (finI (obox z (2 * w)))]
  exact ENNReal.ofReal_le_ofReal hfin

end NonposCharge.Proofs.Occ
