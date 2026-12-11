import GMCTilings.Forgetting.Scale

/-!
# Decorrelation of far apart mean-zero test functions

`abs_logCovF_le`: if `f`, `g` have mass zero, `f` is supported in `B̄(0,ρ)` and `g` outside `B(0, ρ + 2L)`, then
`|∫∫ f(x) g(y) (-log|x-y|)| ≤ ‖f‖₁ (2 c ρ / L)^{1/2} (∫∫ g(x) g(y) (-log|x-y|))^{1/2}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace GMCTilings.Forgetting

variable {d : ℕ} {f g : Rd d → ℝ}

lemma ae_ne_diag (hd : 1 ≤ d) : ∀ᵐ p : Rd d × Rd d, p.1 - p.2 ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hm : MeasurableSet {p : Rd d × Rd d | p.1 - p.2 = 0} := measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  have h0 : (volume : Measure (Rd d × Rd d)) {p : Rd d × Rd d | p.1 - p.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine ae_of_all _ fun x => ?_
    have : Prod.mk x ⁻¹' {p : Rd d × Rd d | p.1 - p.2 = 0} = {x} := by
      ext y
      simp [sub_eq_zero, eq_comm]
    simp [this]
  exact measure_eq_zero_iff_ae_notMem.1 h0

lemma exists_isBddSupp (hc : Continuous f) (hK : HasCompactSupport f) : ∃ M D : ℝ, IsBddSupp f M D := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuous hc
  obtain ⟨D, hD⟩ := hK.isCompact.isBounded.subset_closedBall (0 : Rd d)
  refine ⟨M, D, hc.measurable, fun z => by simpa using hM z, fun z hz => ?_⟩
  by_contra hne
  have := hD (subset_tsupport _ hne)
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- The bound of `m` on bounded sets. -/
lemma abs_mm_le (hd : 1 ≤ d) (i : Fin d) {r : ℝ} (hr : 0 < r) : |mm i r| ≤ |mm i 1| + cL d * (r + 1) := by
  have h1 := abs_mm_sub_le hd i hr one_pos
  have h2 : |r - 1| ≤ r + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (cL_nonneg d)
  have h4 := abs_sub_abs_le_abs_sub (mm i r) (mm i 1)
  linarith

lemma integrable_formK_mm (hd : 1 ≤ d) (i : Fin d) (hf : Continuous f) (hfK : HasCompactSupport f) (hg : Continuous g) (hgK : HasCompactSupport g)
    {Λ : ℝ} (hΛ : 0 < Λ) : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgK
  obtain ⟨M, D, hfb⟩ := exists_isBddSupp hf hfK
  obtain ⟨M', D', hgb⟩ := exists_isBddSupp hg hgK
  set C := |mm i 1| + cL d * ((|D| + |D'|) / Λ + 1) with hC
  have hmeas : AEStronglyMeasurable (fun p : Rd d × Rd d => f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ)) (volume) :=
    (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
      ((measurable_mm i).comp ((measurable_fst.sub measurable_snd).norm.div_const Λ))).aestronglyMeasurable
  refine (((integrable_prod_mul hfi hgi).norm).mul_const C).mono' hmeas ?_
  filter_upwards [ae_ne_diag hd] with p hp
  rw [norm_mul]
  by_cases h0 : f p.1 * g p.2 = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : f p.1 ≠ 0 := fun h => h0 (by simp [h])
    have h2 : g p.2 ≠ 0 := fun h => h0 (by simp [h])
    have h3 : ‖p.1‖ ≤ D := by
      by_contra hcon
      exact h1 (hfb.eq_zero _ (not_le.1 hcon))
    have h4 : ‖p.2‖ ≤ D' := by
      by_contra hcon
      exact h2 (hgb.eq_zero _ (not_le.1 hcon))
    have hpos : 0 < ‖p.1 - p.2‖ / Λ := div_pos (norm_pos_iff.2 hp) hΛ
    rw [Real.norm_eq_abs]
    refine (abs_mm_le hd i hpos).trans ?_
    rw [hC]
    have h5 : ‖p.1 - p.2‖ ≤ |D| + |D'| := (norm_sub_le _ _).trans (add_le_add (h3.trans (le_abs_self _)) (h4.trans (le_abs_self _)))
    have h6 : ‖p.1 - p.2‖ / Λ ≤ (|D| + |D'|) / Λ := div_le_div_of_nonneg_right h5 hΛ.le
    have := mul_le_mul_of_nonneg_left (add_le_add_left h6 1) (cL_nonneg d)
    linarith

lemma ell_eq_mm_sub (i : Fin d) (r : ℝ) : ell i r = mm i r - Real.log r := by simp [mm]

lemma integrable_formK_ell (hd : 1 ≤ d) (i : Fin d) (hf : Continuous f) (hfK : HasCompactSupport f) (hg : Continuous g) (hgK : HasCompactSupport g)
    {L : ℝ} (hL : 0 < L) : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * ell i (‖p.1 - p.2‖ / L) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨M, D, hfb⟩ := exists_isBddSupp hf hfK
  obtain ⟨M', D', hgb⟩ := exists_isBddSupp hg hgK
  have h1 := integrable_formK_mm hd i hf hfK hg hgK hL
  have h2 := integrable_logKer hfb hgb
  have h3 : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.log L :=
    (integrable_prod_mul (hf.integrable_of_hasCompactSupport hfK) (hg.integrable_of_hasCompactSupport hgK)).mul_const _
  refine ((h1.add h2).add h3).congr ?_
  filter_upwards [ae_ne_diag hd] with p hp
  have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
  simp only [Pi.add_apply]
  rw [ell_eq_mm_sub, Real.log_div hn.ne' hL.ne']
  ring

/-- The pointwise identity. -/
lemma log_identity (i : Fin d) {L Λ : ℝ} (hL : 0 < L) (hΛ : L ≤ Λ) {a : Rd d} (ha : a ≠ 0) :
    -Real.log ‖a‖ = wK L Λ a + ell i (‖a‖ / L) - mm i (‖a‖ / Λ) - Real.log Λ := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hΛ0 : 0 < Λ := hL.trans_le hΛ
  rw [wK_eq i hL hΛ ha, mm, Real.log_div hn.ne' hΛ0.ne']
  ring

/-- The form identity, for one function of mass zero. -/
theorem logCovF_identity (hd : 1 ≤ d) (i : Fin d) (hf : Continuous f) (hfK : HasCompactSupport f) (hg : Continuous g) (hgK : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) {L Λ : ℝ} (hL : 0 < L) (hΛ : L ≤ Λ) :
    logCovF f g = formK (wK L Λ) f g + (∫ p : Rd d × Rd d, f p.1 * g p.2 * ell i (‖p.1 - p.2‖ / L)) -
      ∫ p : Rd d × Rd d, f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ) := by
  have hΛ0 : 0 < Λ := hL.trans_le hΛ
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgK
  have h1 := integrable_formK_wK hfi hgi hL hΛ
  have h2 := integrable_formK_ell hd i hf hfK hg hgK hL
  have h3 := integrable_formK_mm hd i hf hfK hg hgK hΛ0
  have h4 : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.log Λ := (integrable_prod_mul hfi hgi).mul_const _
  have hzero : ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.log Λ = 0 := by
    rw [integral_mul_const]
    have : ∫ p : Rd d × Rd d, f p.1 * g p.2 = (∫ x, f x) * ∫ y, g y :=
      integral_prod_mul (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d))) f g
    rw [this, hf0]
    simp
  have e : logCovF f g = ∫ p : Rd d × Rd d, (f p.1 * g p.2 * wK L Λ (p.1 - p.2) + f p.1 * g p.2 * ell i (‖p.1 - p.2‖ / L) -
      f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ)) - f p.1 * g p.2 * Real.log Λ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_diag hd] with p hp
    rw [log_identity i hL hΛ hp]
    ring
  have h12 : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * wK L Λ (p.1 - p.2) + f p.1 * g p.2 * ell i (‖p.1 - p.2‖ / L) := h1.add h2
  have h123 : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * wK L Λ (p.1 - p.2) + f p.1 * g p.2 * ell i (‖p.1 - p.2‖ / L) -
      f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ) := h12.sub h3
  rw [e, integral_sub h123 h4, hzero, sub_zero, integral_sub h12 h3, integral_add h1 h2]
  rfl

lemma integral_abs_prod (f g : Rd d → ℝ) : ∫ p : Rd d × Rd d, |f p.1 * g p.2| = (∫ x, |f x|) * ∫ y, |g y| := by
  simp_rw [abs_mul]
  exact integral_prod_mul (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d))) (fun x => |f x|) (fun y => |g y|)

/-- The remainder at large scales. -/
theorem abs_form_mm_le (hd : 1 ≤ d) (i : Fin d) (hf : Continuous f) (hfK : HasCompactSupport f) (hg : Continuous g) (hgK : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) (hsupp : ∀ x y, f x ≠ 0 → g y ≠ 0 → ‖x - y‖ ≤ ρ) :
    |∫ p : Rd d × Rd d, f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ)| ≤ (∫ x, |f x|) * (∫ y, |g y|) * (cL d * (ρ / Λ)) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgK
  have h1 := integrable_formK_mm hd i hf hfK hg hgK hΛ
  have hprod : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 := integrable_prod_mul hfi hgi
  have hz : ∫ p : Rd d × Rd d, f p.1 * g p.2 = 0 := by
    have : ∫ p : Rd d × Rd d, f p.1 * g p.2 = (∫ x, f x) * ∫ y, g y :=
      integral_prod_mul (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d))) f g
    rw [this, hf0, zero_mul]
  set c := mm i (ρ / Λ) with hc
  have e : ∫ p : Rd d × Rd d, f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ) = ∫ p : Rd d × Rd d, f p.1 * g p.2 * (mm i (‖p.1 - p.2‖ / Λ) - c) := by
    have h2 : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * c := hprod.mul_const c
    have e3 : (fun p : Rd d × Rd d => f p.1 * g p.2 * (mm i (‖p.1 - p.2‖ / Λ) - c)) =
        fun p => f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ) - f p.1 * g p.2 * c := by
      funext p; ring
    rw [e3, integral_sub h1 h2, integral_mul_const, hz, zero_mul, sub_zero]
  rw [e, ← Real.norm_eq_abs, ← integral_abs_prod, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hprod.abs).mul_const _) ?_
  filter_upwards [ae_ne_diag hd] with p hp
  rw [norm_mul, Real.norm_eq_abs]
  by_cases h0 : f p.1 * g p.2 = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 : f p.1 ≠ 0 := fun h => h0 (by simp [h])
    have h4 : g p.2 ≠ 0 := fun h => h0 (by simp [h])
    have hle := hsupp _ _ h3 h4
    have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
    rw [Real.norm_eq_abs]
    refine (abs_mm_sub_le hd i (div_pos hn hΛ) (div_pos hρ hΛ)).trans (mul_le_mul_of_nonneg_left ?_ (cL_nonneg d))
    rw [← sub_div, abs_div, abs_of_pos hΛ, abs_of_nonpos (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) hΛ.le

/-- **The form of `ℓ` is positive semidefinite.** -/
theorem form_ell_self_nonneg (hd : 1 ≤ d) (i : Fin d) (hf : Continuous f) (hfK : HasCompactSupport f) {L : ℝ} (hL : 0 < L) :
    0 ≤ ∫ p : Rd d × Rd d, f p.1 * f p.2 * ell i (‖p.1 - p.2‖ / L) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  let δ : ℕ → ℝ := fun n => L / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => div_pos hL (by positivity)
  have hδL : ∀ n, δ n ≤ L := fun n => by
    refine div_le_self hL.le ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop h1)
  have habs : Integrable fun p : Rd d × Rd d => |f p.1| * |f p.2| * ell i (‖p.1 - p.2‖ / L) :=
    integrable_formK_ell hd i hf.abs (hfK.comp_left (g := fun x => |x|) (by simp)) hf.abs (hfK.comp_left (g := fun x => |x|) (by simp)) hL
  have hlim := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Rd d × Rd d)))
    (F := fun (n : ℕ) (p : Rd d × Rd d) => f p.1 * f p.2 * wK (δ n) L (p.1 - p.2))
    (f := fun p => f p.1 * f p.2 * ell i (‖p.1 - p.2‖ / L))
    (fun p => |f p.1| * |f p.2| * ell i (‖p.1 - p.2‖ / L))
    (fun n => (integrable_formK_wK hfi hfi (hδ n) (hδL n)).aestronglyMeasurable) habs
    (fun n => by
      filter_upwards [ae_ne_diag hd] with p hp
      have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
      have h0 : 0 ≤ wK (δ n) L (p.1 - p.2) := intervalIntegral.integral_nonneg (hδL n) fun s hs =>
        div_nonneg (kapa_nonneg _) ((hδ n).le.trans hs.1)
      have h1 : wK (δ n) L (p.1 - p.2) ≤ ell i (‖p.1 - p.2‖ / L) := by
        rw [wK_eq i (hδ n) (hδL n) hp]
        linarith [ell_nonneg i (div_pos hn (hδ n))]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h1 (by positivity))
    (by
      filter_upwards [ae_ne_diag hd] with p hp
      have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ n in atTop, δ n < ‖p.1 - p.2‖ / 2 := hδ0.eventually (gt_mem_nhds (by positivity))
      filter_upwards [hev] with n hn2
      rw [wK_eq i (hδ n) (hδL n) hp, ell_of_two_le i (r := ‖p.1 - p.2‖ / δ n) (by
        rw [le_div_iff₀ (hδ n)]
        linarith), sub_zero])
  exact ge_of_tendsto' hlim fun n => formK_wK_self_nonneg hd hf hfK (hδ n) (hδL n)

/-- The self-energy of a mass-zero function of bounded support, at large scales. -/
theorem formK_wK_self_le (hd : 1 ≤ d) (i : Fin d) (hf : Continuous f) (hfK : HasCompactSupport f) (hf0 : ∫ x, f x = 0) {L Λ ρ : ℝ} (hL : 0 < L) (hΛ : L ≤ Λ)
    (hρ : 0 < ρ) (hsupp : ∀ x y, f x ≠ 0 → f y ≠ 0 → ‖x - y‖ ≤ ρ) :
    formK (wK L Λ) f f ≤ (∫ x, |f x|) * (∫ y, |f y|) * (cL d * (ρ / L)) := by
  have hΛ0 : 0 < Λ := hL.trans_le hΛ
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  have hprod : Integrable fun p : Rd d × Rd d => f p.1 * f p.2 := integrable_prod_mul hfi hfi
  have hz : ∫ p : Rd d × Rd d, f p.1 * f p.2 = 0 := by
    have : ∫ p : Rd d × Rd d, f p.1 * f p.2 = (∫ x, f x) * ∫ y, f y :=
      integral_prod_mul (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d))) f f
    rw [this, hf0, zero_mul]
  set c := Real.log Λ - Real.log L with hc
  have h1 := integrable_formK_wK hfi hfi hL hΛ
  have e : formK (wK L Λ) f f = ∫ p : Rd d × Rd d, f p.1 * f p.2 * (wK L Λ (p.1 - p.2) - c) := by
    have e3 : (fun p : Rd d × Rd d => f p.1 * f p.2 * (wK L Λ (p.1 - p.2) - c)) =
        fun p => f p.1 * f p.2 * wK L Λ (p.1 - p.2) - f p.1 * f p.2 * c := by
      funext p; ring
    rw [e3, integral_sub h1 (hprod.mul_const c), integral_mul_const, hz, zero_mul, sub_zero]
    rfl
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← integral_abs_prod, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hprod.abs).mul_const _) ?_
  filter_upwards [ae_ne_diag hd] with p hp
  rw [norm_mul, Real.norm_eq_abs]
  by_cases h0 : f p.1 * f p.2 = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 : f p.1 ≠ 0 := fun h => h0 (by simp [h])
    have h4 : f p.2 ≠ 0 := fun h => h0 (by simp [h])
    have hle := hsupp _ _ h3 h4
    have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
    have e4 : wK L Λ (p.1 - p.2) - c = mm i (‖p.1 - p.2‖ / Λ) - mm i (‖p.1 - p.2‖ / L) := by
      rw [wK_eq i hL hΛ hp, mm, mm, Real.log_div hn.ne' hΛ0.ne', Real.log_div hn.ne' hL.ne', hc]
      ring
    rw [e4, Real.norm_eq_abs]
    refine (abs_mm_sub_le hd i (div_pos hn hΛ0) (div_pos hn hL)).trans (mul_le_mul_of_nonneg_left ?_ (cL_nonneg d))
    have e5 : ‖p.1 - p.2‖ / Λ - ‖p.1 - p.2‖ / L = -(‖p.1 - p.2‖ * (1 / L - 1 / Λ)) := by ring
    have h6 : 1 / Λ ≤ 1 / L := one_div_le_one_div_of_le hL hΛ
    have h7 : 0 ≤ 1 / Λ := by positivity
    rw [e5, abs_neg, abs_of_nonneg (mul_nonneg hn.le (by linarith))]
    calc ‖p.1 - p.2‖ * (1 / L - 1 / Λ) ≤ ρ * (1 / L) :=
          mul_le_mul hle (by linarith) (by linarith) hρ.le
      _ = _ := by ring

/-- **Decorrelation.** -/
theorem abs_logCovF_le (hd : 1 ≤ d) (hf : Continuous f) (hfK : HasCompactSupport f) (hg : Continuous g) (hgK : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) (hg0 : ∫ x, g x = 0) {L ρ R : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hfs : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ) (hgs : ∀ y, g y ≠ 0 → R ≤ ‖y‖)
    (hR : ρ + 2 * L ≤ R) :
    |logCovF f g| ≤ Real.sqrt ((∫ x, |f x|) * (∫ y, |f y|) * (cL d * (2 * ρ / L))) * Real.sqrt (logCovF g g) := by
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨M', D', hgb⟩ := exists_isBddSupp hg hgK
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfK
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgK
  have hA0 : 0 ≤ ∫ x, |f x| := integral_nonneg fun x => abs_nonneg _
  have hB0 : 0 ≤ ∫ x, |g x| := integral_nonneg fun x => abs_nonneg _
  set ρ' := ρ + |D'| + 1 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hsG : ∀ x y, g x ≠ 0 → g y ≠ 0 → ‖x - y‖ ≤ 2 * |D'| := fun x y h1 h2 => by
    have h3 : ‖x‖ ≤ D' := by
      by_contra hcon
      exact h1 (hgb.eq_zero _ (not_le.1 hcon))
    have h4 : ‖y‖ ≤ D' := by
      by_contra hcon
      exact h2 (hgb.eq_zero _ (not_le.1 hcon))
    have := norm_sub_le x y
    linarith [le_abs_self D']
  have hsFG : ∀ x y, f x ≠ 0 → g y ≠ 0 → ‖x - y‖ ≤ ρ' := fun x y h1 h2 => by
    have h3 := hfs x h1
    have h4 : ‖y‖ ≤ D' := by
      by_contra hcon
      exact h2 (hgb.eq_zero _ (not_le.1 hcon))
    have := norm_sub_le x y
    linarith [le_abs_self D']
  have hsF : ∀ x y, f x ≠ 0 → f y ≠ 0 → ‖x - y‖ ≤ 2 * ρ := fun x y h1 h2 => by
    have := norm_sub_le x y
    linarith [hfs x h1, hfs y h2]
  set B := (∫ x, |f x|) * (∫ y, |f y|) * (cL d * (2 * ρ / L)) with hB
  have hB00 : 0 ≤ B := by
    have := cL_nonneg d
    positivity
  set ρG := 2 * |D'| + 1 with hρG
  have hρG0 : 0 < ρG := by positivity
  -- the bound at scale `Λ`
  have hΛb : ∀ Λ : ℝ, L ≤ Λ → |logCovF f g| ≤ Real.sqrt (B * (logCovF g g + (∫ x, |g x|) * (∫ y, |g y|) * (cL d * (ρG / Λ)))) +
      (∫ x, |f x|) * (∫ y, |g y|) * (cL d * (ρ' / Λ)) := fun Λ hΛ => by
    have hΛ0 : 0 < Λ := hL.trans_le hΛ
    have h1 := logCovF_identity hd i hf hfK hg hgK hf0 hL hΛ
    have h2 : ∫ p : Rd d × Rd d, f p.1 * g p.2 * ell i (‖p.1 - p.2‖ / L) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards with p
      by_cases h0 : f p.1 * g p.2 = 0
      · simp [h0]
      · have h3 : f p.1 ≠ 0 := fun h => h0 (by simp [h])
        have h4 : g p.2 ≠ 0 := fun h => h0 (by simp [h])
        have h5 : 2 * L ≤ ‖p.1 - p.2‖ := by
          have h6 := hfs _ h3
          have h7 := hgs _ h4
          have h8 := norm_sub_norm_le p.2 p.1
          rw [norm_sub_rev] at h8
          linarith
        have h9 : ell i (‖p.1 - p.2‖ / L) = 0 := ell_of_two_le i (by
          rw [le_div_iff₀ hL]
          linarith)
        simp [h9]
    rw [h2, add_zero] at h1
    have hE1 := abs_form_mm_le hd i hf hfK hg hgK hf0 hΛ0 hρ'0 hsFG
    have hg1 := logCovF_identity hd i hg hgK hg hgK hg0 hL hΛ
    have hP := form_ell_self_nonneg hd i hg hgK hL
    have hE2 := abs_form_mm_le hd i hg hgK hg hgK hg0 hΛ0 hρG0 (fun x y h1 h2 => (hsG x y h1 h2).trans (by rw [hρG]; linarith))
    have hgself : formK (wK L Λ) g g ≤ logCovF g g + (∫ x, |g x|) * (∫ y, |g y|) * (cL d * (ρG / Λ)) := by
      have := le_abs_self (∫ p : Rd d × Rd d, g p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ))
      linarith
    have hfself := formK_wK_self_le hd i hf hfK hf0 hL hΛ (by positivity : 0 < 2 * ρ) hsF
    have hCS := sq_formK_wK_le hd hf hfK hg hgK hL hΛ
    have hgg0 : 0 ≤ formK (wK L Λ) g g := formK_wK_self_nonneg hd hg hgK hL hΛ
    have hff0 : 0 ≤ formK (wK L Λ) f f := formK_wK_self_nonneg hd hf hfK hL hΛ
    have hA : |formK (wK L Λ) f g| ≤ Real.sqrt (B * (logCovF g g + (∫ x, |g x|) * (∫ y, |g y|) * (cL d * (ρG / Λ)))) := by
      refine Real.abs_le_sqrt (hCS.trans ?_)
      exact mul_le_mul hfself hgself hgg0 hB00
    rw [h1]
    calc _ ≤ |formK (wK L Λ) f g| + |∫ p : Rd d × Rd d, f p.1 * g p.2 * mm i (‖p.1 - p.2‖ / Λ)| := abs_sub _ _
      _ ≤ _ := add_le_add hA hE1
  -- the limit `Λ → ∞`
  have hinv : Tendsto (fun Λ : ℝ => ρG / Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hinv' : Tendsto (fun Λ : ℝ => ρ' / Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht1 : Tendsto (fun Λ : ℝ => Real.sqrt (B * (logCovF g g + (∫ x, |g x|) * (∫ y, |g y|) * (cL d * (ρG / Λ)))) +
      (∫ x, |f x|) * (∫ y, |g y|) * (cL d * (ρ' / Λ))) atTop (𝓝 (Real.sqrt (B * (logCovF g g + (∫ x, |g x|) * (∫ y, |g y|) * (cL d * 0))) +
        (∫ x, |f x|) * (∫ y, |g y|) * (cL d * 0))) := by
    refine Tendsto.add ?_ ((hinv'.const_mul _).const_mul _)
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((((hinv.const_mul _).const_mul _).const_add _).const_mul _)
  have hfinal := ge_of_tendsto ht1 ((eventually_ge_atTop L).mono hΛb)
  simp only [mul_zero, add_zero] at hfinal
  rwa [Real.sqrt_mul hB00] at hfinal

end GMCTilings.Forgetting
