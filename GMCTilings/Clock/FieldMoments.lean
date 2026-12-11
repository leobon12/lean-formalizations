import GMCTilings.Clock.Energy

/-!
# The moments of `ν_H(f)`, and positivity from two moments (block E)

For the field `H` of T3 Definition 4.A and `f ≥ 0` in `C_c`:

* `IsCovField.le_lintegral_integral_gmc`: `E ν_H(f) ≥ c_R ∫ f`, where `f` is carried by `B̄(0,R)`;
* `IsCovField.lintegral_sq_integral_gmc_le`: `E ν_H(f)² ≤ C_R ∬ f(x) f(y) |x - y|^{-β²} dx dy`.

`pos_of_moments`: a sequence with a uniform first moment from below, second moments bounded along a subsequence and an almost sure limit, has a limit which is not almost surely `0`. This is the
second moment argument of T4 Proposition 5.B(b), with `ν_H` in place of the chaos of the spherical part.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- **Positivity from two moments.** -/
theorem pos_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hm : ∀ k, Measurable (X k)) (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω))) {c C : ℝ≥0∞} (hc : 0 < c) (hcT : c ≠ ⊤) (hC : C ≠ ⊤)
    (h1 : ∀ k, c ≤ ∫⁻ ω, X k ω ∂P) (h2 : ∀ k, ∫⁻ ω, X k ω ^ 2 ∂P ≤ C) : ¬ ∀ᵐ ω ∂P, Y ω = 0 := by
  intro hY
  set c' := c / 2 with hc'
  have hc'0 : c' ≠ 0 := (ENNReal.div_pos hc.ne' (by norm_num)).ne'
  have hc'T : c' ≠ ⊤ := ENNReal.div_ne_top hcT (by norm_num)
  have hcc : c' + c' = c := ENNReal.add_halves c
  set a := C / c' + 1 with ha
  have ha0 : a ≠ 0 := by simp [ha]
  have haT : a ≠ ⊤ := by
    rw [ha]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hC hc'0, by norm_num⟩
  have hCa : C / a ≤ c' := by
    refine ENNReal.div_le_of_le_mul ?_
    calc C = C / c' * c' := (ENNReal.div_mul_cancel hc'0 hc'T).symm
      _ ≤ a * c' := by gcongr; exact le_self_add
      _ = c' * a := mul_comm _ _
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => min (X k ω) a with hF
  have hFm : ∀ k, Measurable (F k) := fun k => (hm k).min measurable_const
  have hpt : ∀ x : ℝ≥0∞, x ≤ min x a + x ^ 2 / a := by
    intro x
    by_cases hx : x ≤ a
    · rw [min_eq_left hx]
      exact le_self_add
    · rw [not_le] at hx
      refine le_trans ?_ le_add_self
      rw [ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl haT), sq]
      gcongr
  have hlow : ∀ k, c' ≤ ∫⁻ ω, F k ω ∂P := by
    intro k
    have hX2 : Measurable fun ω => X k ω ^ 2 / a := by
      simp only [div_eq_mul_inv]
      exact ((hm k).pow_const 2).mul_const _
    have hle : c ≤ ∫⁻ ω, F k ω ∂P + c' := by
      calc c ≤ ∫⁻ ω, X k ω ∂P := h1 k
        _ ≤ ∫⁻ ω, (F k ω + X k ω ^ 2 / a) ∂P := lintegral_mono fun ω => hpt _
        _ = ∫⁻ ω, F k ω ∂P + ∫⁻ ω, X k ω ^ 2 / a ∂P := lintegral_add_left (hFm k) _
        _ ≤ ∫⁻ ω, F k ω ∂P + c' := by
            gcongr
            calc ∫⁻ ω, X k ω ^ 2 / a ∂P = (∫⁻ ω, X k ω ^ 2 ∂P) / a := by
                  simp only [div_eq_mul_inv]
                  rw [lintegral_mul_const _ ((hm k).pow_const 2)]
              _ ≤ C / a := by gcongr; exact h2 k
              _ ≤ c' := hCa
    rw [← hcc] at hle
    exact ENNReal.le_of_add_le_add_right hc'T hle
  have hlimF : Tendsto (fun k => ∫⁻ ω, F k ω ∂P) atTop (𝓝 (∫⁻ ω, min (Y ω) a ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => a) hFm (fun k => ae_of_all _ fun ω => min_le_right _ _) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]
      exact haT
    · filter_upwards [hlim] with ω hω
      exact hω.min tendsto_const_nhds
  have hzero : ∫⁻ ω, min (Y ω) a ∂P = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [hY] with ω hω
      simp [hω]
  rw [hzero] at hlimF
  have hev := hlimF.eventually_lt_const (pos_iff_ne_zero.2 hc'0)
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd hk (not_lt.2 (hlow k))

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {β : ℝ} {f : Rd d → ℝ}

/-- Almost surely `μ^δ(f)` converges to `ν_H(f)`. -/
theorem IsCovField.ae_tendsto_gmcInt (hd : 3 ≤ d) (hh : IsCovField h P) (hβ : β ^ 2 + 2 < d) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∀ᵐ ω ∂P, Tendsto (fun δ => gmcInt β (h ω) δ f) (𝓝[>] 0) (𝓝 (∫ x, f x ∂(gmc β (h ω)))) := by
  filter_upwards [hh.ae_exists_isGMCLimit hd hβ] with ω hω
  exact ((gmc_isGMCLimit hω).isGMCLimitOn univ).tendsto f hf hfc (subset_univ _)

/-- **The first moment from below.** -/
theorem IsCovField.le_lintegral_integral_gmc (hd : 3 ≤ d) (hh : IsCovField h P) (hβ : β ^ 2 + 2 < d) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    ENNReal.ofReal (Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (R + 2))) * ∫ x, f x) ≤
      ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂(gmc β (h ω))) ∂P := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  obtain ⟨A, hA, -, hrate⟩ := hh.exists_tendsto_gmcInt hd hβ hf hfc
  set L : Ω → ℝ := fun ω => ∫ x, f x ∂(gmc β (h ω)) with hL
  have hLm : Measurable L := (measurable_integral_gmc β hf hfc).comp hh.measurable
  have hrate' := hrate L (hh.ae_tendsto_gmcInt hd hβ hf hfc)
  set c := Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (R + 2))) with hc
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set δ : ℝ := min 1 ((η : ℝ) / A) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos (by exact_mod_cast hη) hA)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hAδ : A * δ ≤ η := by
    calc A * δ ≤ A * ((η : ℝ) / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _ = η := by field_simp
  obtain ⟨hYi, hki, hE⟩ := hh.integral_gmcInt hd2 β hδ hδ1 hf hfc
  have hmean : c * ∫ x, f x ≤ ∫ ω, gmcInt β (h ω) δ f ∂P := by
    rw [hE, ← integral_const_mul]
    refine integral_mono (hfi.const_mul c) hki fun x => ?_
    simp only
    by_cases hx : f x = 0
    · simp [hx]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_nnK hd2 β hδ hδ1 (hR x hx)) (hf0 x)
  have hY0 : ∀ ω, 0 ≤ gmcInt β (h ω) δ f := fun ω => gmcInt_nonneg β _ hδ hf0
  have hYm : Measurable fun ω => gmcInt β (h ω) δ f := (measurable_gmcInt β hδ f hf.measurable).comp hh.measurable
  calc ENNReal.ofReal (c * ∫ x, f x) ≤ ENNReal.ofReal (∫ ω, gmcInt β (h ω) δ f ∂P) := ENNReal.ofReal_le_ofReal hmean
    _ = ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ f) ∂P := ofReal_integral_eq_lintegral_ofReal hYi (ae_of_all _ hY0)
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (L ω) + ‖gmcInt β (h ω) δ f - L ω‖ₑ) ∂P := by
        refine lintegral_mono fun ω => ?_
        set a := gmcInt β (h ω) δ f
        calc ENNReal.ofReal a ≤ ENNReal.ofReal (L ω + |a - L ω|) := ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a - L ω)])
          _ ≤ ENNReal.ofReal (L ω) + ENNReal.ofReal |a - L ω| := ENNReal.ofReal_add_le
          _ = _ := by rw [← Real.norm_eq_abs, ofReal_norm]
    _ = ∫⁻ ω, ENNReal.ofReal (L ω) ∂P + ∫⁻ ω, ‖gmcInt β (h ω) δ f - L ω‖ₑ ∂P := lintegral_add_left hLm.ennreal_ofReal _
    _ ≤ ∫⁻ ω, ENNReal.ofReal (L ω) ∂P + η := by
        gcongr
        have h1 : ∫⁻ ω, ‖gmcInt β (h ω) δ f - L ω‖ₑ ∂P = eLpNorm (fun ω => gmcInt β (h ω) δ f - L ω) 1 P := by
          rw [eLpNorm_one_eq_lintegral_enorm]
        rw [h1]
        refine (eLpNorm_le_eLpNorm_of_exponent_le (q := 2) (by norm_num) (hYm.sub hLm).aestronglyMeasurable).trans ?_
        refine (hrate' δ hδ hδ1).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hAδ

/-- **The second moment.** -/
theorem IsCovField.lintegral_sq_integral_gmc_le (hd : 3 ≤ d) (hh : IsCovField h P) (hβ : β ^ 2 + 2 < d) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    ∫⁻ ω, ENNReal.ofReal ((∫ x, f x ∂(gmc β (h ω))) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (cPotUp d + Real.log 2))) *
        ∫⁻ y, ENNReal.ofReal (f y) * ∫⁻ x, ENNReal.ofReal (f x) * rzE (β ^ 2) (x - y) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  set C := Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (cPotUp d + Real.log 2)) with hC
  have hC0 : 0 < C := Real.exp_pos _
  have hfmeas : Measurable fun x : Rd d => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  have hrz : Measurable fun p : Rd d × Rd d => rzE (β ^ 2) (p.1 - p.2) := (measurable_rzE _).comp (measurable_fst.sub measurable_snd)
  refine lintegral_ofReal_limit_le (Y := fun δ ω => (gmcInt β (h ω) δ f) ^ 2) (L := fun ω => (∫ x, f x ∂(gmc β (h ω))) ^ 2)
    (fun δ hδ => ((measurable_gmcInt β hδ f hf.measurable).comp hh.measurable).pow_const 2) ?_ ?_
  · filter_upwards [hh.ae_tendsto_gmcInt hd hβ hf hfc] with ω hω
    exact hω.pow 2
  intro δ hδ hδ1
  obtain ⟨hYi, hki, hE⟩ := hh.integral_gmcInt_mul hd2 β hδ hδ1 hδ hδ1 hf hfc hf hfc
  have e1 : ∫⁻ ω, ENNReal.ofReal ((gmcInt β (h ω) δ f) ^ 2) ∂P = ENNReal.ofReal (∫ ω, gmcInt β (h ω) δ f * gmcInt β (h ω) δ f ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hYi (ae_of_all _ fun ω => mul_self_nonneg _)]
    exact lintegral_congr fun ω => by rw [sq]
  rw [e1, hE, ofReal_integral_eq_lintegral_ofReal hki ?_]
  · have hw := isWeight_zero (d := d) R 1
    calc ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (f p.1 * f p.2 * Real.exp (aK β δ δ p.1 p.2))
        ≤ ∫⁻ p : Rd d × Rd d, ENNReal.ofReal C * (ENNReal.ofReal (f p.2) * (ENNReal.ofReal (f p.1) * rzE (β ^ 2) (p.1 - p.2))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_fst_ne_snd hd1] with p hp
          by_cases h1 : f p.1 = 0
          · simp [h1]
          by_cases h2 : f p.2 = 0
          · simp [h2]
          have hx := hR _ h1
          have hy := hR _ h2
          have hbound := exp_aW_self_le hd2 β hw le_rfl hδ hδ1 hx hy (by simp) (by simp) hp
          have hk : aW (fun _ _ => (0 : ℝ)) β δ δ p.1 p.2 = aK β δ δ p.1 p.2 := by
            unfold aW
            ring
          rw [hk] at hbound
          have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
          rw [rzE_of_ne hsub, ← ENNReal.ofReal_mul (hf0 _), ← ENNReal.ofReal_mul (hf0 _), ← ENNReal.ofReal_mul hC0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hf1 := hf0 p.1
          have hf2 := hf0 p.2
          simp only [one_mul] at hbound
          calc f p.1 * f p.2 * Real.exp (aK β δ δ p.1 p.2)
              ≤ f p.1 * f p.2 * (C * ‖p.1 - p.2‖ ^ (-β ^ 2)) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (f y) * ∫⁻ x, ENNReal.ofReal (f x) * rzE (β ^ 2) (x - y) := by
          have hm : Measurable fun p : Rd d × Rd d => ENNReal.ofReal (f p.2) * (ENNReal.ofReal (f p.1) * rzE (β ^ 2) (p.1 - p.2)) :=
            (hfmeas.comp measurable_snd).mul ((hfmeas.comp measurable_fst).mul hrz)
          rw [lintegral_const_mul _ hm, Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
          congr 1
          refine lintegral_congr fun y => ?_
          simp only
          rw [lintegral_const_mul]
          exact (hfmeas.mul ((measurable_rzE _).comp (measurable_id.sub_const y)))
  · exact ae_of_all _ fun p => mul_nonneg (mul_nonneg (hf0 _) (hf0 _)) (Real.exp_pos _).le

end Moments

end GMCTilings
