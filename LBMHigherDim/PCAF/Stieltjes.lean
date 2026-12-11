import LBMHigherDim.PCAF.Paths

/-!
# Stieltjes measures of clock paths and their weak convergence (blueprint L2, proofs of Theorem L2.10(f) and Lemma L2.12)

* `clockMeasure_Ioc`: for a finite, continuous, nondecreasing clock path `a`, `dA((s,t]) = a(t) − a(s)` (prototype `clockMeasure`);
* `tendsto_lintegral_stieltjes`: if continuous nondecreasing `f_k → f` pointwise, then `∫ h df_k → ∫ h df` for every continuous
  `h ≥ 0` supported in a bounded interval (Riemann–Stieltjes sums on uniform partitions).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

/-- `t ↦ a(t ∨ 0)` as a real function. -/
noncomputable def pathReal (a : ℝ≥0 → ℝ≥0∞) (t : ℝ) : ℝ := (a t.toNNReal).toReal

variable {a : ℝ≥0 → ℝ≥0∞}

theorem monotone_pathReal (ha : Monotone a) (hfin : ∀ t, a t ≠ ⊤) : Monotone (pathReal a) := fun _ _ hst =>
  ENNReal.toReal_mono (hfin _) (ha (Real.toNNReal_mono hst))

theorem continuous_pathReal (hc : Continuous a) (hfin : ∀ t, a t ≠ ⊤) : Continuous (pathReal a) :=
  ENNReal.continuousOn_toReal.comp_continuous (hc.comp continuous_real_toNNReal) fun _ => hfin _

theorem stieltjesFunction_apply_of_continuous {f : ℝ → ℝ} (hf : Monotone f) (hc : Continuous f) (t : ℝ) :
    hf.stieltjesFunction t = f t := by
  rw [Monotone.stieltjesFunction_eq]
  exact rightLim_eq_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds)

theorem measure_Ioc_of_continuous {f : ℝ → ℝ} (hf : Monotone f) (hc : Continuous f) (s t : ℝ) :
    hf.stieltjesFunction.measure (Ioc s t) = ENNReal.ofReal (f t - f s) := by
  rw [StieltjesFunction.measure_Ioc, stieltjesFunction_apply_of_continuous hf hc,
    stieltjesFunction_apply_of_continuous hf hc]

theorem clockMeasure_eq (ha : Monotone a) (hfin : ∀ t, a t ≠ ⊤) :
    clockMeasure a = (monotone_pathReal ha hfin).stieltjesFunction.measure := by
  unfold clockMeasure
  rw [dif_pos ⟨monotone_pathReal ha hfin, hfin⟩]
  rfl

theorem clockMeasure_Ioc (ha : Monotone a) (hc : Continuous a) (hfin : ∀ t, a t ≠ ⊤) (s t : ℝ) :
    clockMeasure a (Ioc s t) = ENNReal.ofReal (pathReal a t - pathReal a s) := by
  rw [clockMeasure_eq ha hfin, measure_Ioc_of_continuous _ (continuous_pathReal hc hfin)]

/-! ### Weak convergence of Stieltjes measures under pointwise convergence of continuous distribution functions -/

/-- The step approximation on the uniform partition of `(lo, hi]` into `N` cells. -/
noncomputable def stepFun (h : ℝ → ℝ) (lo hi : ℝ) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, (Ioc (lo + i * ((hi - lo) / N)) (lo + (i + 1) * ((hi - lo) / N))).indicator
    (fun _ => ENNReal.ofReal (h (lo + (i + 1) * ((hi - lo) / N)))) t

theorem lintegral_stepFun (μ : Measure ℝ) (h : ℝ → ℝ) (lo hi : ℝ) (N : ℕ) :
    ∫⁻ t, stepFun h lo hi N t ∂μ = ∑ i ∈ Finset.range N, ENNReal.ofReal (h (lo + (i + 1) * ((hi - lo) / N))) *
      μ (Ioc (lo + i * ((hi - lo) / N)) (lo + (i + 1) * ((hi - lo) / N))) := by
  unfold stepFun
  rw [lintegral_finset_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const measurableSet_Ioc]

/-- On the cell containing `t`, the step function is `h` at the right endpoint. -/
theorem stepFun_eq {h : ℝ → ℝ} {lo hi : ℝ} (hlh : lo < hi) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioc lo hi) :
    ∃ s, s ∈ Ioc lo hi ∧ |s - t| ≤ (hi - lo) / N ∧ stepFun h lo hi N t = ENNReal.ofReal (h s) := by
  set Δ : ℝ := (hi - lo) / N with hΔ
  have hΔ0 : 0 < Δ := div_pos (by linarith) (by exact_mod_cast hN)
  set i : ℕ := ⌈(t - lo) / Δ⌉₊ - 1 with hi_def
  have hpos : 0 < (t - lo) / Δ := div_pos (by linarith [ht.1]) hΔ0
  have hceil : 1 ≤ ⌈(t - lo) / Δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hi1 : ((i : ℕ) : ℝ) + 1 = ⌈(t - lo) / Δ⌉₊ := by rw [hi_def]; push_cast [Nat.cast_sub hceil]; ring
  have hlow : lo + i * Δ < t := by
    have := Nat.ceil_lt_add_one hpos.le
    have h2 : (i : ℝ) < (t - lo) / Δ := by linarith
    rw [lt_div_iff₀ hΔ0] at h2; linarith
  have hup : t ≤ lo + (i + 1) * Δ := by
    rw [hi1]
    have := Nat.le_ceil ((t - lo) / Δ)
    rw [div_le_iff₀ hΔ0] at this; linarith
  have hiN : i < N := by
    have h1 : t ≤ hi := ht.2
    have h2 : (i : ℝ) * Δ < hi - lo := by linarith
    have h3 : (i : ℝ) < N := by
      rw [hΔ, ← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hN)] at h2
      nlinarith
    exact_mod_cast h3
  refine ⟨lo + (i + 1) * Δ, ⟨by nlinarith, ?_⟩, ?_, ?_⟩
  · have : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hiN
    calc lo + (i + 1) * Δ ≤ lo + N * Δ := by gcongr
      _ = hi := by rw [hΔ]; field_simp; ring
  · rw [abs_of_nonneg (by linarith)]; linarith
  · unfold stepFun
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (show t ∈ Ioc (lo + i * Δ) (lo + (i + 1) * Δ) from ⟨hlow, hup⟩)]
    · intro j _ hji
      rw [Set.indicator_of_notMem]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        nlinarith
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        nlinarith
    · intro hi'; exact absurd (Finset.mem_range.mpr hiN) hi'

theorem stepFun_eq_zero {h : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) {N : ℕ} {t : ℝ} (ht : t ∉ Ioc lo hi) :
    stepFun h lo hi N t = 0 := by
  unfold stepFun
  refine Finset.sum_eq_zero fun i hi' => Set.indicator_of_notMem (fun hmem => ht ⟨?_, ?_⟩) _
  · have : (0 : ℝ) ≤ i * ((hi - lo) / N) := by
      have : 0 ≤ (hi - lo) / N := div_nonneg (by linarith) (by positivity)
      positivity
    linarith [hmem.1]
  · have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi'
    refine hmem.2.trans ?_
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hlh
    · calc lo + (i + 1) * ((hi - lo) / N) ≤ lo + N * ((hi - lo) / N) := by
            gcongr
        _ = hi := by field_simp; ring

/-- The two-sided bound between `h` and its step approximation, on a fine enough partition. -/
theorem exists_stepFun_bound {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) {lo hi : ℝ} (hlh : lo < hi)
    (huc : UniformContinuousOn h (Ioc lo hi)) (hsupp : ∀ t, t ∉ Ioc lo hi → h t = 0) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ t, ENNReal.ofReal (h t) ≤ stepFun h lo hi N t + (Ioc lo hi).indicator (fun _ => ENNReal.ofReal η) t ∧
      stepFun h lo hi N t ≤ ENNReal.ofReal (h t) + (Ioc lo hi).indicator (fun _ => ENNReal.ofReal η) t := by
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((hi - lo) / δ)
  have hN0 : 0 < N := by
    have : 0 < (hi - lo) / δ := div_pos (by linarith) hδ
    exact_mod_cast this.trans hN
  refine ⟨N, hN0, fun t => ?_⟩
  by_cases ht : t ∈ Ioc lo hi
  · obtain ⟨s, hsI, hst, hs⟩ := stepFun_eq (h := h) hlh hN0 ht
    have hmesh : (hi - lo) / N < δ := by
      rw [div_lt_iff₀ (by exact_mod_cast hN0)]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    have hd := hδh s hsI t ht (show dist s t < δ by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq, abs_lt] at hd
    rw [Set.indicator_of_mem ht, hs, ← ENNReal.ofReal_add (h0 s) hη.le, ← ENNReal.ofReal_add (h0 t) hη.le]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩
  · rw [stepFun_eq_zero hlh.le ht, hsupp t ht, ENNReal.ofReal_zero, Set.indicator_of_notMem ht]
    exact ⟨by simp, by simp⟩

/-- **Weak convergence of Stieltjes measures**: if continuous nondecreasing `f_k → g` pointwise, then `∫ h df_k → ∫ h dg` for
bounded measurable `h ≥ 0` vanishing off `(lo, hi]` and uniformly continuous on `(lo, hi]` (e.g. `h = 1_{(lo,hi]} c`, `c`
continuous). -/
theorem tendsto_lintegral_stieltjes {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hfm : ∀ k, Monotone (f k)) (hgm : Monotone g)
    (hfc : ∀ k, Continuous (f k)) (hgc : Continuous g) (hlim : ∀ t, Tendsto (fun k => f k t) atTop (𝓝 (g t)))
    {h : ℝ → ℝ} (hhm : Measurable h) (h0 : ∀ t, 0 ≤ h t) {lo hi : ℝ} (hlh : lo < hi)
    (huc : UniformContinuousOn h (Ioc lo hi)) {Bh : ℝ} (hBh : ∀ t, h t ≤ Bh)
    (hsupp : ∀ t, t ∉ Ioc lo hi → h t = 0) :
    Tendsto (fun k => ∫⁻ t, ENNReal.ofReal (h t) ∂(hfm k).stieltjesFunction.measure) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal (h t) ∂hgm.stieltjesFunction.measure)) := by
  set μ : ℕ → Measure ℝ := fun k => (hfm k).stieltjesFunction.measure with hμ
  set m : Measure ℝ := hgm.stieltjesFunction.measure with hm
  set L := ∫⁻ t, ENNReal.ofReal (h t) ∂m with hL
  have hmeas : Measurable fun t => ENNReal.ofReal (h t) := hhm.ennreal_ofReal
  -- the bound by step functions, for any measure
  have hstep : ∀ (ν : Measure ℝ) (N : ℕ) (η : ℝ), (∀ t, ENNReal.ofReal (h t) ≤ stepFun h lo hi N t +
      (Ioc lo hi).indicator (fun _ => ENNReal.ofReal η) t ∧ stepFun h lo hi N t ≤ ENNReal.ofReal (h t) +
      (Ioc lo hi).indicator (fun _ => ENNReal.ofReal η) t) →
      ∫⁻ t, ENNReal.ofReal (h t) ∂ν ≤ ∫⁻ t, stepFun h lo hi N t ∂ν + ENNReal.ofReal η * ν (Ioc lo hi) ∧
      ∫⁻ t, stepFun h lo hi N t ∂ν ≤ ∫⁻ t, ENNReal.ofReal (h t) ∂ν + ENNReal.ofReal η * ν (Ioc lo hi) := by
    intro ν N η hb
    have hind : ∫⁻ t, (Ioc lo hi).indicator (fun _ => ENNReal.ofReal η) t ∂ν = ENNReal.ofReal η * ν (Ioc lo hi) :=
      lintegral_indicator_const measurableSet_Ioc _
    have hsm : Measurable (stepFun h lo hi N) :=
      Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc
    constructor
    · calc ∫⁻ t, ENNReal.ofReal (h t) ∂ν ≤ ∫⁻ t, (stepFun h lo hi N t + (Ioc lo hi).indicator
            (fun _ => ENNReal.ofReal η) t) ∂ν := lintegral_mono fun t => (hb t).1
        _ = _ := by rw [lintegral_add_left hsm, hind]
    · calc ∫⁻ t, stepFun h lo hi N t ∂ν ≤ ∫⁻ t, (ENNReal.ofReal (h t) + (Ioc lo hi).indicator
            (fun _ => ENNReal.ofReal η) t) ∂ν := lintegral_mono fun t => (hb t).2
        _ = _ := by rw [lintegral_add_left hmeas, hind]
  have hμI : ∀ k, μ k (Ioc lo hi) = ENNReal.ofReal (f k hi - f k lo) := fun k =>
    measure_Ioc_of_continuous (hfm k) (hfc k) lo hi
  have hmI : m (Ioc lo hi) = ENNReal.ofReal (g hi - g lo) := measure_Ioc_of_continuous hgm hgc lo hi
  set V : ℝ := g hi - g lo + 1 with hV
  have hV0 : 0 < V := by have := hgm hlh.le; linarith
  -- finiteness of `L`
  have hLfin : L ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal Bh * m (Ioc lo hi)) ?_ ?_
    · rw [hmI]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · calc L ≤ ∫⁻ t, (Ioc lo hi).indicator (fun _ => ENNReal.ofReal Bh) t ∂m := by
            refine lintegral_mono fun t => ?_
            by_cases ht : t ∈ Ioc lo hi
            · rw [Set.indicator_of_mem ht]; exact ENNReal.ofReal_le_ofReal (hBh t)
            · rw [hsupp t ht, ENNReal.ofReal_zero]; exact bot_le
        _ = _ := lintegral_indicator_const measurableSet_Ioc _
  rw [ENNReal.tendsto_nhds hLfin]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun k => ⟨by simp [hεt], by simp [hεt]⟩
  set e : ℝ := min ε.toReal 1 with he
  have he0 : 0 < e := lt_min (ENNReal.toReal_pos hε.ne' hεt) one_pos
  have heε : ENNReal.ofReal e ≤ ε := by
    rw [ENNReal.ofReal_le_iff_le_toReal hεt]; exact min_le_left _ _
  set η : ℝ := e / (4 * V) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN0, hb⟩ := exists_stepFun_bound h0 hlh huc hsupp hη0
  -- step integrals converge (finite sums)
  have hSk : Tendsto (fun k => ∫⁻ t, stepFun h lo hi N t ∂μ k) atTop (𝓝 (∫⁻ t, stepFun h lo hi N t ∂m)) := by
    simp_rw [lintegral_stepFun]
    refine tendsto_finset_sum _ fun i _ => ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    rw [hμ]
    simp_rw [measure_Ioc_of_continuous (hfm _) (hfc _), hm, measure_Ioc_of_continuous hgm hgc]
    exact ENNReal.tendsto_ofReal ((hlim _).sub (hlim _))
  have hmfin : ENNReal.ofReal η * m (Ioc lo hi) ≠ ⊤ := by
    rw [hmI]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hSfin : ∫⁻ t, stepFun h lo hi N t ∂m ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hLfin, hmfin⟩) (hstep m N η hb).2
  have hev1 := (ENNReal.tendsto_nhds hSfin).mp hSk (ENNReal.ofReal (e / 4)) (by simp; positivity)
  have hev2 : ∀ᶠ k in atTop, f k hi - f k lo < V := by
    have := ((hlim hi).sub (hlim lo)).eventually (gt_mem_nhds (show g hi - g lo < V by linarith))
    exact this
  -- the error term
  have hηV : ∀ x : ℝ, 0 ≤ x → x ≤ V → ENNReal.ofReal η * ENNReal.ofReal x ≤ ENNReal.ofReal (e / 4) := by
    intro x hx hxV
    rw [← ENNReal.ofReal_mul hη0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hη]
    calc e / (4 * V) * x ≤ e / (4 * V) * V := by gcongr
      _ = e / 4 := by field_simp
  have hmV : ENNReal.ofReal η * m (Ioc lo hi) ≤ ENNReal.ofReal (e / 4) := by
    rw [hmI]; exact hηV _ (by linarith [hgm hlh.le]) (by linarith)
  have h4 : ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) ≤ ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal (by linarith)) heε
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hkV : ENNReal.ofReal η * μ k (Ioc lo hi) ≤ ENNReal.ofReal (e / 4) := by
    rw [hμI]
    rcases le_total (f k hi - f k lo) 0 with hneg | hpos
    · rw [ENNReal.ofReal_of_nonpos hneg, mul_zero]; exact bot_le
    · exact hηV _ hpos hk2.le
  have hu1 := hstep (μ k) N η hb
  have hm1 := hstep m N η hb
  constructor
  · -- `L − ε ≤ u_k`
    rw [tsub_le_iff_right]
    calc L ≤ ∫⁻ t, stepFun h lo hi N t ∂m + ENNReal.ofReal (e / 4) := hm1.1.trans (add_le_add le_rfl hmV)
      _ ≤ (∫⁻ t, stepFun h lo hi N t ∂μ k + ENNReal.ofReal (e / 4)) + ENNReal.ofReal (e / 4) := by
          gcongr; exact tsub_le_iff_right.mp hk1.1
      _ ≤ ((∫⁻ t, ENNReal.ofReal (h t) ∂μ k + ENNReal.ofReal (e / 4)) + ENNReal.ofReal (e / 4)) +
          ENNReal.ofReal (e / 4) := by gcongr; exact hu1.2.trans (add_le_add le_rfl hkV)
      _ ≤ ∫⁻ t, ENNReal.ofReal (h t) ∂μ k + ε := by
          rw [add_assoc, add_assoc]; gcongr; rw [← add_assoc]; exact h4
  · calc ∫⁻ t, ENNReal.ofReal (h t) ∂μ k ≤ ∫⁻ t, stepFun h lo hi N t ∂μ k + ENNReal.ofReal (e / 4) :=
          hu1.1.trans (add_le_add le_rfl hkV)
      _ ≤ (∫⁻ t, stepFun h lo hi N t ∂m + ENNReal.ofReal (e / 4)) + ENNReal.ofReal (e / 4) := by
          gcongr; exact hk1.2
      _ ≤ ((L + ENNReal.ofReal (e / 4)) + ENNReal.ofReal (e / 4)) + ENNReal.ofReal (e / 4) := by
          gcongr; exact hm1.2.trans (add_le_add le_rfl hmV)
      _ ≤ L + ε := by rw [add_assoc, add_assoc]; gcongr; rw [← add_assoc]; exact h4

end LBMHigherDim.PCAF
