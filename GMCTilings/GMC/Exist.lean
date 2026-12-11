import GMCTilings.GMC.Core
import GMCTilings.GMC.Riesz

/-!
# Lemma 4.C: existence of the chaos through all `δ`, with weights

`IsCovField.sq_incr_le`: `E (Y_s - Y_t)² ≤ A² (s-t)²` for `Y_δ = μ^δ(φ e^{w_δ})`. With the chaining lemma this gives `IsCovField.ae_exists_tendsto_weight`: the a.s. limit through all real `δ`, and
`‖Y_δ - lim‖₂ ≤ A δ`. With no weight this is Lemma 4.C (`IsCovField.ae_exists_isGMCLimit`).

The estimate holds on every bounded set directly from the covariance (for the field of Definition 4.A there is no need to restrict to `V₀` and recentre, as T3 does).
The range here is `β² + 2 < d`, which contains every `β` of (1.1) (ruling G11); T3's proof covers `β² < d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem ae_fst_ne_snd (hd : 1 ≤ d) : ∀ᵐ p : Rd d × Rd d, p.1 ≠ p.2 := by
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  rw [Measure.volume_eq_prod]
  have hm : MeasurableSet {p : Rd d × Rd d | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : (volume.prod volume) {p : Rd d × Rd d | p.1 = p.2} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine ae_of_all _ fun x => ?_
    have e : Prod.mk x ⁻¹' {p : Rd d × Rd d | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    simp [e]
  exact (ae_iff.2 (by simpa using h0))

theorem ae_fst_notMem {N : Set (Rd d)} (hN : volume N = 0) : ∀ᵐ p : Rd d × Rd d, p.1 ∉ N := by
  rw [Measure.volume_eq_prod]
  have hn : ∀ᵐ x : Rd d, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  exact Measure.quasiMeasurePreserving_fst.ae hn

theorem ae_snd_notMem {N : Set (Rd d)} (hN : volume N = 0) : ∀ᵐ p : Rd d × Rd d, p.2 ∉ N := by
  rw [Measure.volume_eq_prod]
  have hn : ∀ᵐ x : Rd d, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  exact Measure.quasiMeasurePreserving_snd.ae hn

/-- **The increment bound.** -/
theorem IsCovField.sq_incr_le (hd : 3 ≤ d) (hh : IsCovField h P) (β : ℝ) {w : ℝ → Rd d → ℝ} {R₀ δ₀ M : ℝ}
    {g : ℝ → Rd d → ℝ} {gbar B : Rd d → ℝ} {N : Set (Rd d)} (hw : IsWeight w R₀ δ₀ M g gbar B N) (hδ₀ : δ₀ ≤ 1)
    (hN : volume N = 0) (hwc : ∀ δ, 0 < δ → Continuous (w δ)) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφR : tsupport φ ⊆ closedBall 0 R₀)
    (hΦ : Integrable ((closedBall (0 : Rd d) R₀ ×ˢ closedBall (0 : Rd d) R₀).indicator (phiDom β gbar B))) :
    ∃ A : ℝ, 0 < A ∧ ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ →
      Integrable (fun ω => (gmcInt β (h ω) s (fun x => φ x * Real.exp (w s x)) -
        gmcInt β (h ω) t (fun x => φ x * Real.exp (w t x))) ^ 2) P ∧
      ∫ ω, (gmcInt β (h ω) s (fun x => φ x * Real.exp (w s x)) -
        gmcInt β (h ω) t (fun x => φ x * Real.exp (w t x))) ^ 2 ∂P ≤ A ^ 2 * (s - t) ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨K, hK0, hK⟩ := exists_abs_kernel_second_diff_le hd β hw hδ₀
  obtain ⟨Cφ, hCφ⟩ := hφ.bounded_above_of_compact_support hφc
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  set I₀ := ∫ p, (closedBall (0 : Rd d) R₀ ×ˢ closedBall (0 : Rd d) R₀).indicator (phiDom β gbar B) p with hI₀
  set A2 := K * Cφ ^ 2 * |I₀| + 1 with hA2
  have hA2pos : 0 < A2 := by positivity
  refine ⟨Real.sqrt A2, Real.sqrt_pos.2 hA2pos, fun t s ht hts hst hs0 => ?_⟩
  rw [Real.sq_sqrt hA2pos.le]
  have hs : 0 < s := ht.trans_le hts
  have ht0 : t ≤ δ₀ := hts.trans hs0
  have hs1 : s ≤ 1 := hs0.trans hδ₀
  have ht1 : t ≤ 1 := ht0.trans hδ₀
  set fs : Rd d → ℝ := fun x => φ x * Real.exp (w s x) with hfs
  set ft : Rd d → ℝ := fun x => φ x * Real.exp (w t x) with hft
  have hfsc : Continuous fs := hφ.mul (hwc s hs).rexp
  have hftc : Continuous ft := hφ.mul (hwc t ht).rexp
  have hfsC : HasCompactSupport fs := hφc.mul_right
  have hftC : HasCompactSupport ft := hφc.mul_right
  obtain ⟨i1, k1, e1⟩ := hh.integral_gmcInt_mul hd2 β hs hs1 hs hs1 hfsc hfsC hfsc hfsC
  obtain ⟨i2, k2, e2⟩ := hh.integral_gmcInt_mul hd2 β hs hs1 ht ht1 hfsc hfsC hftc hftC
  obtain ⟨i3, k3, e3⟩ := hh.integral_gmcInt_mul hd2 β ht ht1 hs hs1 hftc hftC hfsc hfsC
  obtain ⟨i4, k4, e4⟩ := hh.integral_gmcInt_mul hd2 β ht ht1 ht ht1 hftc hftC hftc hftC
  have hexp : ∀ ω, (gmcInt β (h ω) s fs - gmcInt β (h ω) t ft) ^ 2 =
      gmcInt β (h ω) s fs * gmcInt β (h ω) s fs - gmcInt β (h ω) s fs * gmcInt β (h ω) t ft -
        gmcInt β (h ω) t ft * gmcInt β (h ω) s fs + gmcInt β (h ω) t ft * gmcInt β (h ω) t ft := fun ω => by ring
  refine ⟨?_, ?_⟩
  · simp_rw [hexp]
    exact ((i1.sub i2).sub i3).add i4
  · simp_rw [hexp]
    have i12 : Integrable (fun ω => gmcInt β (h ω) s fs * gmcInt β (h ω) s fs - gmcInt β (h ω) s fs * gmcInt β (h ω) t ft) P :=
      i1.sub i2
    have i123 : Integrable (fun ω => gmcInt β (h ω) s fs * gmcInt β (h ω) s fs - gmcInt β (h ω) s fs * gmcInt β (h ω) t ft -
        gmcInt β (h ω) t ft * gmcInt β (h ω) s fs) P := i12.sub i3
    rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, e1, e2, e3, e4]
    -- one integral on the product
    let G : Rd d × Rd d → ℝ := fun p => φ p.1 * φ p.2 * (Real.exp (aW w β s s p.1 p.2) - Real.exp (aW w β s t p.1 p.2) -
      Real.exp (aW w β t s p.1 p.2) + Real.exp (aW w β t t p.1 p.2))
    have hsplit : ∀ p : Rd d × Rd d, fs p.1 * fs p.2 * Real.exp (aK β s s p.1 p.2) - fs p.1 * ft p.2 * Real.exp (aK β s t p.1 p.2) -
        ft p.1 * fs p.2 * Real.exp (aK β t s p.1 p.2) + ft p.1 * ft p.2 * Real.exp (aK β t t p.1 p.2) = G p := by
      intro p
      simp only [G, aW, hfs, hft, Real.exp_add]
      ring
    have hG : (∫ p : Rd d × Rd d, fs p.1 * fs p.2 * Real.exp (aK β s s p.1 p.2)) -
        (∫ p : Rd d × Rd d, fs p.1 * ft p.2 * Real.exp (aK β s t p.1 p.2)) -
        (∫ p : Rd d × Rd d, ft p.1 * fs p.2 * Real.exp (aK β t s p.1 p.2)) +
        (∫ p : Rd d × Rd d, ft p.1 * ft p.2 * Real.exp (aK β t t p.1 p.2)) = ∫ p, G p := by
      have k12 : Integrable fun p : Rd d × Rd d => fs p.1 * fs p.2 * Real.exp (aK β s s p.1 p.2) -
          fs p.1 * ft p.2 * Real.exp (aK β s t p.1 p.2) := k1.sub k2
      have k123 : Integrable fun p : Rd d × Rd d => fs p.1 * fs p.2 * Real.exp (aK β s s p.1 p.2) -
          fs p.1 * ft p.2 * Real.exp (aK β s t p.1 p.2) - ft p.1 * fs p.2 * Real.exp (aK β t s p.1 p.2) := k12.sub k3
      rw [← integral_sub k1 k2, ← integral_sub k12 k3, ← integral_add k123 k4]
      exact integral_congr_ae (ae_of_all _ hsplit)
    rw [hG]
    have hbound : ∀ᵐ p : Rd d × Rd d, ‖G p‖ ≤ (K * Cφ ^ 2 * (s - t) ^ 2) *
        (closedBall (0 : Rd d) R₀ ×ˢ closedBall (0 : Rd d) R₀).indicator (phiDom β gbar B) p := by
      filter_upwards [ae_fst_ne_snd hd1, ae_fst_notMem hN, ae_snd_notMem hN] with p hne h1 h2
      by_cases hp : p ∈ closedBall (0 : Rd d) R₀ ×ˢ closedBall (0 : Rd d) R₀
      · rw [indicator_of_mem hp]
        have hxR : ‖p.1‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hp.1
        have hyR : ‖p.2‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hp.2
        have h3 := hK t s ht hts hst hs0 p.1 p.2 hxR hyR h1 h2 hne
        have h4 : ‖φ p.1 * φ p.2‖ ≤ Cφ ^ 2 := by
          rw [norm_mul, sq]
          exact mul_le_mul (hCφ _) (hCφ _) (norm_nonneg _) hCφ0
        simp only [G]
        rw [norm_mul, Real.norm_eq_abs (Real.exp _ - _ - _ + _)]
        calc _ ≤ Cφ ^ 2 * (K * (s - t) ^ 2 * phiDom β gbar B (p.1, p.2)) :=
              mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
          _ = _ := by
              simp only [Prod.mk.eta]
              ring
      · have h0 : φ p.1 * φ p.2 = 0 := by
          by_cases h1' : p.1 ∈ closedBall (0 : Rd d) R₀
          · have h2' : p.2 ∉ closedBall (0 : Rd d) R₀ := fun h' => hp ⟨h1', h'⟩
            rw [image_eq_zero_of_notMem_tsupport (fun h' => h2' (hφR h')), mul_zero]
          · rw [image_eq_zero_of_notMem_tsupport (fun h' => h1' (hφR h')), zero_mul]
        simp only [G, h0, zero_mul, norm_zero]
        rw [indicator_of_notMem hp, mul_zero]
    have h5 := norm_integral_le_of_norm_le (hΦ.const_mul (K * Cφ ^ 2 * (s - t) ^ 2)) hbound
    rw [integral_const_mul] at h5
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine h5.trans ?_
    have hu : 0 ≤ (s - t) ^ 2 := by positivity
    calc K * Cφ ^ 2 * (s - t) ^ 2 * I₀ ≤ K * Cφ ^ 2 * (s - t) ^ 2 * |I₀| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = (K * Cφ ^ 2 * |I₀|) * (s - t) ^ 2 := by ring
      _ ≤ A2 * (s - t) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hu
          rw [hA2]
          linarith

/-- **The a.s. limit, with weights.** -/
theorem IsCovField.ae_exists_tendsto_weight (hd : 3 ≤ d) (hh : IsCovField h P) (β : ℝ) {w : ℝ → Rd d → ℝ} {R₀ δ₀ M : ℝ}
    {g : ℝ → Rd d → ℝ} {gbar B : Rd d → ℝ} {N : Set (Rd d)} (hw : IsWeight w R₀ δ₀ M g gbar B N) (hδ₀0 : 0 < δ₀)
    (hδ₀ : δ₀ ≤ 1) (hN : volume N = 0) (hwc : ContinuousOn (fun p : ℝ × Rd d => w p.1 p.2) (Ioi 0 ×ˢ univ))
    {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφR : tsupport φ ⊆ closedBall 0 R₀)
    (hΦ : Integrable ((closedBall (0 : Rd d) R₀ ×ˢ closedBall (0 : Rd d) R₀).indicator (phiDom β gbar B))) :
    ∃ A : ℝ, 0 < A ∧
      (∀ᵐ ω ∂P, ∃ L, Tendsto (fun δ => gmcInt β (h ω) δ (fun x => φ x * Real.exp (w δ x))) (𝓝[>] 0) (𝓝 L)) ∧
      ∀ L : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun δ => gmcInt β (h ω) δ (fun x => φ x * Real.exp (w δ x))) (𝓝[>] 0) (𝓝 (L ω))) →
        ∀ δ, 0 < δ → δ ≤ δ₀ →
          eLpNorm (fun ω => gmcInt β (h ω) δ (fun x => φ x * Real.exp (w δ x)) - L ω) 2 P ≤ ENNReal.ofReal (A * δ) := by
  have := hh.isProb
  have hwc' : ∀ δ, 0 < δ → Continuous (w δ) := fun δ hδ =>
    hwc.comp_continuous (f := fun x : Rd d => (δ, x)) (by fun_prop) (fun x => ⟨hδ, mem_univ _⟩)
  obtain ⟨A, hA, hinc⟩ := hh.sq_incr_le hd β hw hδ₀ hN hwc' hφ hφc hφR hΦ
  set Y : ℝ → Ω → ℝ := fun δ ω => gmcInt β (h ω) δ (fun x => φ x * Real.exp (w δ x)) with hY
  have hm : ∀ δ, 0 < δ → Measurable (Y δ) := fun δ hδ =>
    (measurable_gmcInt β hδ _ (hφ.mul (hwc' δ hδ).rexp).measurable).comp hh.measurable
  have hc : ∀ ω, ContinuousOn (fun δ => Y δ ω) (Ioi 0) := by
    intro ω
    refine continuousOn_integral_of_compact_support (f := fun δ x => φ x * Real.exp (w δ x) * gmcDens β (h ω) δ x) hφc ?_ ?_
    · exact ContinuousOn.mul (ContinuousOn.mul (hφ.comp continuous_snd).continuousOn hwc.rexp) (continuousOn_gmcDens β (h ω))
    · intro δ x _ hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨A, hA, ?_, ?_⟩
  · exact exists_ae_tendsto_of_sq_incr_le hA hδ₀0 hm hc (fun t s h1 h2 h3 h4 => (hinc t s h1 h2 h3 h4).1)
      (fun t s h1 h2 h3 h4 => (hinc t s h1 h2 h3 h4).2)
  · intro L hL δ hδ hδ'
    exact eLpNorm_sub_limit_le hA.le hm (fun t s h1 h2 h3 h4 => (hinc t s h1 h2 h3 h4).1)
      (fun t s h1 h2 h3 h4 => (hinc t s h1 h2 h3 h4).2) hL hδ hδ'

/-! ### No weight: Lemma 4.C -/

theorem isWeight_zero (R₀ δ₀ : ℝ) : IsWeight (fun _ _ => (0 : ℝ) : ℝ → Rd d → ℝ) R₀ δ₀ 0 (fun _ _ => 0) (fun _ => 0) (fun _ => 1) ∅ where
  diff := by
    intro t s x _ hts _ _ _
    simp
  g_nonneg := fun _ _ _ _ _ => le_rfl
  g_mul := fun t _ _ _ _ => by simp
  g_le := fun _ _ _ _ _ _ => le_rfl
  exp_le := fun _ _ _ _ _ _ => by simp

theorem integrable_phiDom_zero (hd : 1 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) (R : ℝ) (hR : 0 ≤ R) :
    Integrable ((closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R).indicator
      (phiDom β (fun _ => 0) (fun _ => 1))) := by
  have h1 := integrable_triKer (d := d) (α₁ := 0) (α₂ := 0) (α₃ := β ^ 2 + 2) (R := R) hd le_rfl (by positivity)
    (by linarith) (by norm_num; omega) (z := 0) (by simpa using hR)
  refine h1.congr ?_
  filter_upwards [ae_fst_ne_snd hd] with p hp
  have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  unfold triKer
  by_cases hm : p ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
  · rw [indicator_of_mem hm, indicator_of_mem hm]
    unfold phiDom rz
    simp only [neg_zero, Real.rpow_zero, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [neg_add, Real.rpow_add hr, Real.rpow_neg hr.le 2]
    norm_num
  · rw [indicator_of_notMem hm, indicator_of_notMem hm]

/-- `Y_δ` with no weight is `μ^δ(φ)`. -/
theorem gmcInt_weight_zero (β : ℝ) (h : DistRd d) (δ : ℝ) (φ : Rd d → ℝ) :
    gmcInt β h δ (fun x => φ x * Real.exp ((fun _ _ => (0 : ℝ) : ℝ → Rd d → ℝ) δ x)) = gmcInt β h δ φ := by
  simp

/-- **Lemma 4.C, existence and rate:** for `β² + 2 < d` and `φ ∈ C_c`: `μ^δ(φ)` converges a.s. through all `δ`, and in `L²` at rate `δ`. -/
theorem IsCovField.exists_tendsto_gmcInt (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {φ : Rd d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧ (∀ᵐ ω ∂P, ∃ L, Tendsto (fun δ => gmcInt β (h ω) δ φ) (𝓝[>] 0) (𝓝 L)) ∧
      ∀ L : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun δ => gmcInt β (h ω) δ φ) (𝓝[>] 0) (𝓝 (L ω))) →
        ∀ δ, 0 < δ → δ ≤ 1 → eLpNorm (fun ω => gmcInt β (h ω) δ φ - L ω) 2 P ≤ ENNReal.ofReal (A * δ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max R₀ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hsub : tsupport φ ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have := hh.ae_exists_tendsto_weight hd β (isWeight_zero R 1) one_pos le_rfl (by simp)
    continuousOn_const hφ hφc hsub (integrable_phiDom_zero hd1 hβ R hR0)
  simpa only [Real.exp_zero, mul_one] using this

/-- **Lemma 4.C, existence on `ℝ^d`.** Almost surely `μ_{H,β}` exists on `ℝ^d`, through all real `δ`. -/
theorem IsCovField.ae_exists_isGMCLimit (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) :
    ∀ᵐ ω ∂P, ∃ μ, IsGMCLimit β (h ω) μ :=
  GMCTilings.ae_exists_isGMCLimit fun _ hf hfc => (hh.exists_tendsto_gmcInt hd hβ hf hfc).choose_spec.2.1

end GMCTilings
