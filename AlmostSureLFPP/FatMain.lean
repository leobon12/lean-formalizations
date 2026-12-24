import AlmostSureLFPP.FatConv
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Step J9 (`Fat`), part 2: a kernel with a fat Fourier tail

`w = ϱ ∗ ϱ`, `w_λ(x) = λ^d w(λx)` (`scl w λ`), `k = Σ_m β_m w_{2^m}` with `β_m` proportional to `sup {|ϱ̂(s)|^{1/2} : 2|s| ≥ c₀ 2^m}` (plus one for `m = 0`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set PositiveQMetric AlmostSureLFPP.Skel

namespace AlmostSureLFPP.Fat
variable {d : ℕ}

/-- `w_l(x) = l^d w(lx)` -/
def scl (w : Mollifier d) (l : ℝ) (x : Space d) : ℝ := l ^ d * w.1 (l • x)

theorem scl_nonneg (w : Mollifier d) {l : ℝ} (hl : 0 ≤ l) (x : Space d) : 0 ≤ scl w l x := mul_nonneg (pow_nonneg hl _) (w.2.1 _)

theorem contDiff_scl (w : Mollifier d) (l : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scl w l) := contDiff_const.mul (w.1.contDiff.comp (contDiff_const_smul l))

theorem cosT_scl (w : Mollifier d) {l : ℝ} (hl : 0 < l) (ζ : Space d) : cosT (scl w l) ζ = cosT w.1 (l⁻¹ • ζ) := by
  have h := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x => w.1 x * Real.cos (2 * Real.pi * inner ℝ x (l⁻¹ • ζ))) l
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h
  have h1 : ∀ x : Space d, inner ℝ (l • x) (l⁻¹ • ζ) = inner ℝ x ζ := fun x => by
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hl.ne']
  simp only [h1] at h
  unfold cosT scl
  simp only [mul_assoc (l ^ d)]
  rw [integral_const_mul, h, mul_inv_cancel_left₀ (by positivity)]

theorem integral_scl (w : Mollifier d) {l : ℝ} (hl : 0 < l) : ∫ x, scl w l x = 1 := by
  have h := cosT_scl w hl 0
  rw [smul_zero, cosT_zero] at h
  simpa [cosT] using h

/-- the supports of all `w_l`, `l ≥ 1`, are in one ball -/
theorem exists_radius (w : Mollifier d) : ∃ R : ℝ, ∀ l : ℝ, 1 ≤ l → ∀ x : Space d, R < ‖x‖ → scl w l x = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1 w.1.hasCompactSupport.isCompact.isBounded
  refine ⟨R, fun l hl x hx => ?_⟩
  have h : l • x ∉ tsupport w.1 := fun h => by
    have h2 := mem_closedBall_zero_iff.1 (hR h)
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h2
    nlinarith [norm_nonneg x]
  rw [scl, image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- the derivatives of order `j` of `w_l` are at most `B_j l^{d+j}` -/
theorem deriv_bound (w : Mollifier d) (j : ℕ) : ∃ B : ℝ, ∀ l : ℝ, 0 ≤ l → ∀ x : Space d, ‖iteratedFDeriv ℝ j (scl w l) x‖ ≤ B * l ^ (d + j) := by
  obtain ⟨B, hB⟩ := (w.1.contDiff.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).bounded_above_of_compact_support (w.1.hasCompactSupport.iteratedFDeriv j)
  refine ⟨B, fun l hl x => ?_⟩
  have hc : ContDiff ℝ j (w.1 : Space d → ℝ) := w.1.contDiff.of_le (by exact_mod_cast le_top)
  let T : Space d →L[ℝ] Space d := l • ContinuousLinearMap.id ℝ (Space d)
  have hT : ‖T‖ ≤ l := by
    change ‖l • ContinuousLinearMap.id ℝ (Space d)‖ ≤ l
    rw [norm_smul, Real.norm_of_nonneg hl]
    exact mul_le_of_le_one_right hl ContinuousLinearMap.norm_id_le
  have h1 : scl w l = l ^ d • ((w.1 : Space d → ℝ) ∘ T) := rfl
  rw [h1, iteratedFDeriv_const_smul_apply (hc.comp T.contDiff).contDiffAt, T.iteratedFDeriv_comp_right hc x le_rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 := (iteratedFDeriv ℝ j (w.1 : Space d → ℝ) (T x)).norm_compContinuousLinearMap_le fun _ => T
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  calc _ ≤ l ^ d * (B * l ^ j) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hT j) (by positivity) ((norm_nonneg _).trans (hB (T x)))
    _ = _ := by ring

/-- **A series of rescaled kernels** with weights which decrease faster than every power of `2^m` is a mollifier; the transform is the sum of the transforms. -/
theorem series (w : Mollifier d) (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (hs : ∀ p : ℕ, Summable fun m => b m * ((2 : ℝ) ^ m) ^ p) (h1 : ∑' m, b m = 1) :
    ∃ k : Mollifier d, ∀ ζ, HasSum (fun m => b m * cosT w.1 (((2 : ℝ) ^ m)⁻¹ • ζ)) (cosT k.1 ζ) := by
  have hl : ∀ m : ℕ, (1 : ℝ) ≤ 2 ^ m := fun m => one_le_pow₀ (by norm_num)
  have hl0 : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  have hb1 : Summable b := by simpa using hs 0
  choose B hB using deriv_bound w
  obtain ⟨R, hR⟩ := exists_radius w
  let k : Space d → ℝ := fun x => ∑' m, b m * scl w (2 ^ m) x
  have hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k := by
    refine contDiff_tsum (v := fun j m => B j * (b m * ((2 : ℝ) ^ m) ^ (d + j))) (fun m => contDiff_const.mul (contDiff_scl w _)) (fun j _ => (hs (d + j)).mul_left _) fun j m x _ => ?_
    have h : (fun x => b m * scl w (2 ^ m) x) = b m • scl w (2 ^ m) := rfl
    rw [h, iteratedFDeriv_const_smul_apply ((contDiff_scl w _).of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul, Real.norm_of_nonneg (hb m)]
    calc _ ≤ b m * (B j * ((2 : ℝ) ^ m) ^ (d + j)) := mul_le_mul_of_nonneg_left (hB j _ (hl0 m).le x) (hb m)
      _ = _ := by ring
  have hc : HasCompactSupport k := HasCompactSupport.intro (isCompact_closedBall (0 : Space d) R) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp [k, hR _ (hl _) x hx]
  have hi : ∀ m, Integrable (scl w (2 ^ m)) := fun m => Integrable.of_integral_ne_zero (by rw [integral_scl w (hl0 m)]; exact one_ne_zero)
  have hF : ∀ ζ, HasSum (fun m => b m * cosT w.1 (((2 : ℝ) ^ m)⁻¹ • ζ)) (cosT k ζ) := fun ζ => by
    have h := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure (Space d))) (F := fun m x => b m * (scl w (2 ^ m) x * Real.cos (2 * Real.pi * inner ℝ x ζ)))
      (fun m => (integrable_mul_cos (hi m) ζ).const_mul _) ?_
    · have e1 : (fun m => b m * cosT w.1 (((2 : ℝ) ^ m)⁻¹ • ζ)) = fun m => ∫ x, b m * (scl w (2 ^ m) x * Real.cos (2 * Real.pi * inner ℝ x ζ)) := by
        funext m; rw [integral_const_mul, ← cosT_scl w (hl0 m)]; rfl
      have e2 : cosT k ζ = ∫ x, ∑' m, b m * (scl w (2 ^ m) x * Real.cos (2 * Real.pi * inner ℝ x ζ)) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [k, ← tsum_mul_right, mul_assoc]
      rw [e1, e2]; exact h
    · refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _) (fun m => ?_) hb1
      calc _ ≤ ∫ x, b m * scl w (2 ^ m) x := by
            refine integral_mono ((integrable_mul_cos (hi m) ζ).const_mul _).norm ((hi m).const_mul _) fun x => ?_
            simp only [norm_mul, Real.norm_of_nonneg (hb m), Real.norm_of_nonneg (scl_nonneg w (hl0 m).le x)]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (scl_nonneg w (hl0 m).le x) (Real.abs_cos_le_one _)) (hb m)
        _ = b m := by rw [integral_const_mul, integral_scl w (hl0 m), mul_one]
  refine ⟨⟨⟨k, hk, hc, subset_univ _⟩, fun x => tsum_nonneg fun m => mul_nonneg (hb m) (scl_nonneg w (hl0 m).le x), fun x y h => ?_, ?_⟩, hF⟩
  · refine tsum_congr fun m => ?_
    rw [scl, scl, w.2.2.1 ((2 : ℝ) ^ m • x) ((2 : ℝ) ^ m • y) (by rw [norm_smul, norm_smul, h])]
  · have h := (hF 0).tsum_eq
    simp only [smul_zero, cosT_zero, mul_one, h1] at h
    simpa [cosT] using h.symm

/-- the weight: `sup {|ϱ̂(s)|^{1/2} : 2|s| ≥ c 2^m}` -/
def wt (ϱ : Mollifier d) (c : ℝ) (m : ℕ) : ℝ := sSup ((fun s : Space d => √|cosT ϱ.1 s|) '' {s | c * 2 ^ m ≤ 2 * ‖s‖})

theorem wt_nonneg (ϱ : Mollifier d) (c : ℝ) (m : ℕ) : 0 ≤ wt ϱ c m := Real.sSup_nonneg (by rintro _ ⟨s, -, rfl⟩; exact Real.sqrt_nonneg _)

theorem le_wt (ϱ : Mollifier d) {c : ℝ} {m : ℕ} {s : Space d} (h : c * 2 ^ m ≤ 2 * ‖s‖) : √|cosT ϱ.1 s| ≤ wt ϱ c m :=
  le_csSup ⟨1, by rintro _ ⟨s, -, rfl⟩; exact Real.sqrt_le_one.2 (abs_cosT_le ϱ s)⟩ ⟨s, h, rfl⟩

theorem summable_wt (ϱ : Mollifier d) {c : ℝ} (hc : 0 < c) (p : ℕ) : Summable fun m => wt ϱ c m * ((2 : ℝ) ^ m) ^ p := by
  obtain ⟨C, hC, h⟩ := decay ϱ ((p + 1) * 2)
  have hg : Summable fun m : ℕ => √C * (2 / c) ^ (p + 1) * (1 / 2 : ℝ) ^ m := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (wt_nonneg ϱ c m) (by positivity)) (fun m => ?_) hg
  have h1 : wt ϱ c m ≤ √C * (2 / c / 2 ^ m) ^ (p + 1) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨s, hs, rfl⟩
    have hs : c * 2 ^ m ≤ 2 * ‖s‖ := hs
    have h2 : ‖s‖ ^ (p + 1) * √|cosT ϱ.1 s| ≤ √C := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul]; exact h s
    have h3 : 1 ≤ 2 / c / 2 ^ m * ‖s‖ := by
      rw [div_div, div_mul_eq_mul_div, one_le_div (by positivity)]; exact hs
    calc √|cosT ϱ.1 s| ≤ (2 / c / 2 ^ m * ‖s‖) ^ (p + 1) * √|cosT ϱ.1 s| := le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ h3)
      _ = (2 / c / 2 ^ m) ^ (p + 1) * (‖s‖ ^ (p + 1) * √|cosT ϱ.1 s|) := by ring
      _ ≤ (2 / c / 2 ^ m) ^ (p + 1) * √C := by gcongr
      _ = _ := mul_comm _ _
  calc _ ≤ √C * (2 / c / 2 ^ m) ^ (p + 1) * ((2 : ℝ) ^ m) ^ p := by gcongr
    _ = _ := by rw [div_pow (2 / c), one_div, inv_pow]; field_simp; ring

/-- **J9**: for every `ϱ` there is a mollifier `k` with `k̂ ≥ 0` such that for every `a > 0`, `|ϱ̂(s)| ≤ a k̂(t)` for `|s| ≥ S(a)`, `|t| ≤ |s|`. -/
theorem main (d : ℕ) : Skel.StJ9 d := by
  intro _ ϱ
  obtain ⟨w, hw⟩ := exists_sq ϱ
  obtain ⟨c, hc, hc2⟩ := near_zero ϱ
  let b : ℕ → ℝ := fun m => wt ϱ c m + if m = 0 then 1 else 0
  have hb : ∀ m, 0 ≤ b m := fun m => add_nonneg (wt_nonneg ϱ c m) (by split_ifs <;> norm_num)
  have hs : ∀ p : ℕ, Summable fun m => b m * ((2 : ℝ) ^ m) ^ p := fun p => by
    have h : Summable fun m : ℕ => (if m = 0 then (1 : ℝ) else 0) * ((2 : ℝ) ^ m) ^ p := summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [Finset.notMem_singleton.1 hm]
    simpa only [b, add_mul] using (summable_wt ϱ hc p).add h
  have hb1 : Summable b := by simpa using hs 0
  let Z := ∑' m, b m
  have hZ : 0 < Z := hb1.tsum_pos hb 0 (by simpa [b] using add_pos_of_nonneg_of_pos (wt_nonneg ϱ c 0) one_pos)
  obtain ⟨k, hk⟩ := series w (fun m => Z⁻¹ * b m) (fun m => mul_nonneg (by positivity) (hb m)) (fun p => by simpa only [mul_assoc] using (hs p).mul_left Z⁻¹)
    (by rw [tsum_mul_left]; exact inv_mul_cancel₀ hZ.ne')
  have h0 : ∀ (t : Space d) (m : ℕ), 0 ≤ Z⁻¹ * b m * cosT w.1 (((2 : ℝ) ^ m)⁻¹ • t) := fun t m => by
    rw [hw]; exact mul_nonneg (mul_nonneg (by positivity) (hb m)) (sq_nonneg _)
  refine ⟨k, fun t => (hk t).nonneg (h0 t), fun a ha => ?_⟩
  obtain ⟨C, hC, hdec⟩ := decay ϱ 1
  let δ := a / (4 * Z)
  have hδ : 0 < δ := by positivity
  refine ⟨max c (C / δ ^ 2), fun s t hS hts => ?_⟩
  have hsc : c ≤ ‖s‖ := (le_max_left _ _).trans hS
  have hs0 : 0 < ‖s‖ := hc.trans_le hsc
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hc).2 hsc) (one_lt_two (α := ℝ))
  rw [le_div_iff₀ hc] at hn1
  rw [div_lt_iff₀ hc] at hn2
  have h1 : √|cosT ϱ.1 s| ≤ b (n + 1) := (le_wt ϱ (c := c) (m := n + 1) (by rw [pow_succ]; linarith)).trans (by simp [b])
  have h2 : √|cosT ϱ.1 s| ≤ δ := by
    refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
    have h3 : C ≤ ‖s‖ * δ ^ 2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hS)
    have h4 := hdec s
    rw [pow_one] at h4
    exact le_of_mul_le_mul_left (h4.trans h3) hs0
  have h3 : 1 / 2 ≤ cosT ϱ.1 (((2 : ℝ) ^ (n + 1))⁻¹ • t) := by
    refine hc2 _ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact hts.trans hn2.le
  have h4 : Z⁻¹ * b (n + 1) * (1 / 4) ≤ cosT k.1 t := by
    refine le_trans ?_ (le_hasSum (hk t) (n + 1) fun m _ => h0 t m)
    rw [hw]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (by positivity) (hb _))
  calc |cosT ϱ.1 s| = √|cosT ϱ.1 s| * √|cosT ϱ.1 s| := (Real.mul_self_sqrt (abs_nonneg _)).symm
    _ ≤ δ * b (n + 1) := mul_le_mul h2 h1 (Real.sqrt_nonneg _) hδ.le
    _ = a * (Z⁻¹ * b (n + 1) * (1 / 4)) := by simp only [δ]; field_simp
    _ ≤ a * cosT k.1 t := mul_le_mul_of_nonneg_left h4 ha.le

end AlmostSureLFPP.Fat
