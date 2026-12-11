import LBMHigherDim.TimeChange.Inputs
import LBMHigherDim.PCAF.Revuz2.Main

/-!
# Tools for Proposition L2.17 (blueprint L2): heat-kernel mass, change of variables, a monotone-limit lemma

* `heat_comm`, `measurable_heat_uncurry₃`, `lintegral_heat_left`: `∫ p_u(x,y) dx = 1` for `u > 0`;
* `clockMeasure_Iic_of_continuous`, `lintegral_clockMeasure_orderIso`: for an order isomorphism `e` of `[0,∞)` (a full clock),
  `∫ H(e(u)) de(u) = ∫_0^∞ H(a) da` (the image of `de` under `e` is Lebesgue measure on `(0,∞)`);
* `iSup_eq_iSup_of_lintegral_eq`: two nondecreasing `ρ₁, ρ₂ ≥ 0` with `∫_0^T ρ₁(T-u) du = ∫_0^T ρ₂(T-u) du` for all `T` have
  the same limit at `∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### The heat kernel -/

theorem heat_comm (u : ℝ) (x y : Euc d) : heat u x y = heat u y x := by
  unfold heat Copy.heatK; rw [norm_sub_rev]

theorem measurable_heat_uncurry₃ : Measurable fun p : ℝ × Euc d × Euc d => heat p.1 p.2.1 p.2.2 := by
  unfold heat Copy.heatK
  fun_prop

/-- `∫ p_u(x,y) dx = 1` for `u > 0`. -/
theorem lintegral_heat_left {u : ℝ} (hu : 0 < u) (y : Euc d) : ∫⁻ x, ENNReal.ofReal (heat u x y) = 1 := by
  have hu' : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu
  have h := bm_map_eval_eq y hu'
  have hc : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu.le
  rw [hc] at h
  have h1 := congrArg (fun m : Measure (Euc d) => m univ) h
  simp only [Measure.map_apply (measurable_eval_path _) MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [h1]
  exact lintegral_congr fun x => by rw [heat_comm]

/-! ### Change of variables for a full clock -/

/-- `dA((-∞, s]) = A(s)` for a continuous nondecreasing finite clock path with `A(0) = 0`. -/
theorem clockMeasure_Iic_of_continuous {A : ℝ≥0 → ℝ≥0∞} (hAm : Monotone A) (hAc : Continuous A)
    (hfin : ∀ s, A s ≠ ⊤) (h0 : A 0 = 0) (s : ℝ) :
    clockMeasure A (Iic s) = ENNReal.ofReal (PCAF.pathReal A s) := by
  have hc := PCAF.continuous_pathReal hAc hfin
  have hz : ∀ t : ℝ, t ≤ 0 → (PCAF.monotone_pathReal hAm hfin).stieltjesFunction t = 0 := fun t ht => by
    rw [PCAF.stieltjesFunction_apply_of_continuous _ hc]
    unfold PCAF.pathReal; rw [Real.toNNReal_of_nonpos ht, h0, ENNReal.toReal_zero]
  rw [PCAF.clockMeasure_eq hAm hfin, (PCAF.monotone_pathReal hAm hfin).stieltjesFunction.measure_Iic (l := 0) ?_ s,
    PCAF.stieltjesFunction_apply_of_continuous _ hc, sub_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using (hz t ht).symm

/-- **Change of variables for a full clock**: `∫ H(e(u)) de(u) = ∫_0^∞ H(a) da`. -/
theorem lintegral_clockMeasure_orderIso (e : ℝ≥0 ≃o ℝ≥0) {H : ℝ≥0 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ u, H (e u.toNNReal) ∂clockMeasure (fun s => (e s : ℝ≥0∞)) = ∫⁻ a in Ioi (0 : ℝ), H a.toNNReal := by
  set A : ℝ≥0 → ℝ≥0∞ := fun s => (e s : ℝ≥0∞) with hA
  have hAm : Monotone A := fun s t h => ENNReal.coe_le_coe.2 (e.monotone h)
  have hAc : Continuous A := ENNReal.continuous_coe.comp e.continuous
  have hfin : ∀ s, A s ≠ ⊤ := fun s => ENNReal.coe_ne_top
  have h0 : A 0 = 0 := by
    simp only [hA, ENNReal.coe_eq_zero]
    exact e.map_bot
  set g : ℝ → ℝ := fun u => (e u.toNNReal : ℝ) with hg
  have hgc : Continuous g := NNReal.continuous_coe.comp (e.continuous.comp continuous_real_toNNReal)
  have hpr : ∀ u, PCAF.pathReal A u = g u := fun u => by simp [PCAF.pathReal, hA, hg]
  set μ := clockMeasure A with hμ
  have hIic : ∀ x : ℝ, μ.map g (Iic x) = ENNReal.ofReal x := by
    intro x
    rw [Measure.map_apply hgc.measurable measurableSet_Iic]
    rcases lt_or_ge x 0 with hx | hx
    · have : g ⁻¹' Iic x = ∅ := by
        ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, hg]
        exact hx.trans_le (NNReal.coe_nonneg _)
      rw [this, measure_empty, ENNReal.ofReal_of_nonpos hx.le]
    · set β : ℝ := (e.symm x.toNNReal : ℝ) with hβ
      have hβ0 : 0 ≤ β := NNReal.coe_nonneg _
      have hpre : g ⁻¹' Iic x = Iic β := by
        ext u
        simp only [mem_preimage, mem_Iic, hg, hβ]
        rw [← Real.toNNReal_le_iff_le_coe, e.le_symm_apply, Real.le_toNNReal_iff_coe_le hx]
      rw [hpre, hμ, clockMeasure_Iic_of_continuous hAm hAc hfin h0, hpr, hg]
      simp only [hβ, Real.toNNReal_coe, OrderIso.apply_symm_apply, Real.coe_toNNReal _ hx]
  have hIic' : ∀ x : ℝ, (volume.restrict (Ioi (0 : ℝ))) (Iic x) = ENNReal.ofReal x := by
    intro x
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
  have hmap : μ.map g = volume.restrict (Ioi 0) := by
    refine Measure.ext_of_Ioc' _ _ (fun p q _ => ?_) (fun p q hpq => ?_)
    · exact ne_top_of_le_ne_top (by rw [hIic q]; exact ENNReal.ofReal_ne_top)
        (measure_mono Ioc_subset_Iic_self)
    · have hdiff : Iic q \ Iic p = Ioc p q := by
        ext u; simp only [Set.mem_sdiff, mem_Iic, not_le, mem_Ioc]; tauto
      rw [← hdiff, measure_sdiff (Iic_subset_Iic.mpr hpq.le) measurableSet_Iic.nullMeasurableSet
        (by rw [hIic]; exact ENNReal.ofReal_ne_top), measure_sdiff (Iic_subset_Iic.mpr hpq.le)
        measurableSet_Iic.nullMeasurableSet (by rw [hIic']; exact ENNReal.ofReal_ne_top), hIic, hIic, hIic', hIic']
  calc ∫⁻ u, H (e u.toNNReal) ∂μ = ∫⁻ u, (fun a : ℝ => H a.toNNReal) (g u) ∂μ := by
        refine lintegral_congr fun u => ?_
        simp only [hg, Real.toNNReal_coe]
    _ = ∫⁻ a, H a.toNNReal ∂(μ.map g) := (lintegral_map (hH.comp measurable_real_toNNReal) hgc.measurable).symm
    _ = _ := by rw [hmap]

/-! ### A monotone-limit lemma -/

theorem iSup_le_iSup_of_lintegral_le {ρ₁ ρ₂ : ℝ → ℝ≥0∞} (h₁ : Monotone ρ₁)
    (hle : ∀ T : ℝ, 0 < T → ∫⁻ u in Ioc 0 T, ρ₁ (T - u) ≤ ∫⁻ u in Ioc 0 T, ρ₂ (T - u)) :
    ⨆ r, ρ₁ r ≤ ⨆ r, ρ₂ r := by
  set S := ⨆ r, ρ₂ r with hSdef
  suffices h : ∀ r, 0 ≤ r → ρ₁ r ≤ S from
    iSup_le fun r₀ => (h₁ (le_max_left r₀ 0)).trans (h _ (le_max_right _ _))
  intro r hr
  have key : ∀ T, r < T → ENNReal.ofReal (T - r) * ρ₁ r ≤ ENNReal.ofReal T * S := by
    intro T hT
    have hT0 : 0 < T := lt_of_le_of_lt hr hT
    calc ENNReal.ofReal (T - r) * ρ₁ r = ∫⁻ _ in Ioc 0 (T - r), ρ₁ r := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ u in Ioc 0 (T - r), ρ₁ (T - u) :=
          setLIntegral_mono' measurableSet_Ioc (fun u hu => h₁ (by linarith [hu.2]))
      _ ≤ ∫⁻ u in Ioc 0 T, ρ₁ (T - u) := lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))
      _ ≤ ∫⁻ u in Ioc 0 T, ρ₂ (T - u) := hle T hT0
      _ ≤ ∫⁻ _ in Ioc 0 T, S := lintegral_mono fun u => le_iSup ρ₂ _
      _ = ENNReal.ofReal T * S := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  by_cases hc : ρ₁ r = ⊤
  · exfalso
    have h := key (r + 1) (by linarith)
    rw [hc, show r + 1 - r = 1 by ring, ENNReal.ofReal_one, one_mul] at h
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS (top_le_iff.mp h)
  have hreal : ∀ T, r < T → (T - r) * (ρ₁ r).toReal ≤ T * S.toReal := by
    intro T hT
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) (key T hT)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)] at h
  have hle' : (ρ₁ r).toReal ≤ S.toReal := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set c := (ρ₁ r).toReal with hcdef
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hq : 0 ≤ r * c / ε := by positivity
    obtain ⟨T, hT⟩ := exists_gt (r + r * c / ε + 1)
    have hTr : r < T := by linarith
    have hT0 : 0 < T := by linarith
    have h1 := hreal T hTr
    have h3 : r * c < T * ε := by
      have : r * c / ε < T := by linarith
      rwa [div_lt_iff₀ hε] at this
    have h4 : c * T < (S.toReal + ε) * T := by nlinarith
    exact lt_of_mul_lt_mul_right h4 hT0.le
  exact (ENNReal.toReal_le_toReal hc hS).mp hle'

/-- Two nondecreasing `ρ₁, ρ₂` with `∫_0^T ρ₁(T−u) du = ∫_0^T ρ₂(T−u) du` for all `T > 0` have the same supremum. -/
theorem iSup_eq_iSup_of_lintegral_eq {ρ₁ ρ₂ : ℝ → ℝ≥0∞} (h₁ : Monotone ρ₁) (h₂ : Monotone ρ₂)
    (heq : ∀ T : ℝ, 0 < T → ∫⁻ u in Ioc 0 T, ρ₁ (T - u) = ∫⁻ u in Ioc 0 T, ρ₂ (T - u)) :
    ⨆ r, ρ₁ r = ⨆ r, ρ₂ r :=
  le_antisymm (iSup_le_iSup_of_lintegral_le h₁ fun T hT => (heq T hT).le)
    (iSup_le_iSup_of_lintegral_le h₂ fun T hT => (heq T hT).ge)

end LBMHigherDim
