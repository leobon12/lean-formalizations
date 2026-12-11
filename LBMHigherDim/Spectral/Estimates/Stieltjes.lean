import LBMHigherDim.PCAF.Stieltjes
import LBMHigherDim.Prototype.PCAF

/-!
# Block SPEC, part 2: change of variables for a continuous clock (blueprint L3, Lemma B.1)

For a continuous nondecreasing `f : ℝ → ℝ` with Stieltjes measure `df`, the image of `df` restricted to `(a,b]` under `f` is
Lebesgue measure on `(f a, f b]` (`map_restrict_Ioc_stieltjes`). Consequence for a clock path `A` (finite, continuous,
nondecreasing, `A 0 = 0`): `(n+1) ∫_{(0,t]} (A_t − A_u)^n dA_u = A_t^{n+1}` (`lintegral_clockMeasure_pow`), the identity
behind Kac's moment bound (Lemma B.1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.SpecEst

/-- **Push-forward of a continuous Stieltjes measure**: for `f` continuous and nondecreasing and `a ≤ b`, the image of
`df|_{(a,b]}` under `f` is Lebesgue measure on `(f a, f b]`. -/
theorem map_restrict_Ioc_stieltjes {f : ℝ → ℝ} (hf : Monotone f) (hc : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    (hf.stieltjesFunction.measure.restrict (Ioc a b)).map f = volume.restrict (Ioc (f a) (f b)) := by
  set μ := hf.stieltjesFunction.measure with hμ
  have hμIoc : ∀ s t : ℝ, μ (Ioc s t) = ENNReal.ofReal (f t - f s) := fun s t =>
    PCAF.measure_Ioc_of_continuous hf hc s t
  have : IsFiniteMeasure (μ.restrict (Ioc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hμIoc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((μ.restrict (Ioc a b)).map f) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic, Measure.restrict_apply (hc.measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge x (f a) with hx | hx
  · -- below the range
    have h1 : f ⁻¹' Iic x ∩ Ioc a b = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hfu hu
      exact absurd (lt_of_lt_of_le hx (hf hu.le)) (not_lt.mpr hfu)
    have h2 : Iic x ∩ Ioc (f a) (f b) = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hv h
      linarith [h]
    rw [h1, h2, measure_empty, measure_empty]
  rcases le_or_gt (f b) x with hx' | hx'
  · -- above the range
    have h1 : f ⁻¹' Iic x ∩ Ioc a b = Ioc a b := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
      intro hu
      exact (hf hu.2).trans hx'
    have h2 : Iic x ∩ Ioc (f a) (f b) = Ioc (f a) (f b) := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
      intro hv
      exact hv.2.trans hx'
    rw [h1, h2, hμIoc, Real.volume_Ioc]
  · -- inside the range: the last time `c ≤ b` with `f c ≤ x`
    set S : Set ℝ := Icc a b ∩ f ⁻¹' Iic x with hS
    have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hx⟩
    have hSbdd : BddAbove S := ⟨b, fun u hu => hu.1.2⟩
    have hScl : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hc)
    set c := sSup S with hcdef
    have hcS : c ∈ S := hScl.csSup_mem hSne hSbdd
    have hcb : c < b := by
      refine lt_of_le_of_ne hcS.1.2 fun h => ?_
      have := hcS.2
      rw [h] at this
      exact absurd (show f b ≤ x from this) (not_le.mpr hx')
    have hgt : ∀ u, c < u → u ≤ b → x < f u := fun u hcu hub => by
      by_contra hle
      push Not at hle
      have : u ∈ S := ⟨⟨hcS.1.1.trans hcu.le, hub⟩, hle⟩
      exact absurd (le_csSup hSbdd this) (not_le.mpr hcu)
    have hfc : f c = x := by
      refine le_antisymm hcS.2 ?_
      have ht : Tendsto f (𝓝[>] c) (𝓝 (f c)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hcb] with u hu
      exact (hgt u hu.1 hu.2.le).le
    have h1 : f ⁻¹' Iic x ∩ Ioc a b = Ioc a c := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨hfu, hau, hub⟩
        exact ⟨hau, le_csSup hSbdd ⟨⟨hau.le, hub⟩, hfu⟩⟩
      · rintro ⟨hau, huc⟩
        exact ⟨(hf huc).trans hfc.le, hau, huc.trans hcb.le⟩
    have h2 : Iic x ∩ Ioc (f a) (f b) = Ioc (f a) x := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨hvx, hav, _⟩
        exact ⟨hav, hvx⟩
      · rintro ⟨hav, hvx⟩
        exact ⟨hvx, hav, hvx.trans hx'.le⟩
    rw [h1, h2, hμIoc, Real.volume_Ioc, hfc]

/-- `∫_{(0,T]} (T − v)^n dv = T^{n+1}/(n+1)`, in `[0,∞]`. -/
theorem lintegral_Ioc_sub_pow {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∫⁻ v in Ioc (0 : ℝ) T, ENNReal.ofReal (T - v) ^ n = ENNReal.ofReal (T ^ (n + 1) / (n + 1)) := by
  have hcongr : ∀ v ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (T - v) ^ n = ENNReal.ofReal ((T - v) ^ n) := fun v hv =>
    (ENNReal.ofReal_pow (sub_nonneg.mpr hv.2) n).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
  have hcont : Continuous fun v : ℝ => (T - v) ^ n := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => pow_nonneg (sub_nonneg.mpr hv.2) n),
    ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_comp_sub_left (fun x => x ^ n) T, sub_self,
    sub_zero, integral_pow]
  congr 1
  ring

/-- **Clock powers** (blueprint L3, Lemma B.1): for a finite, continuous, nondecreasing clock path `A` with `A 0 = 0`,
`(n+1) ∫_{(0,t]} (A_t − A_u)^n dA_u = A_t^{n+1}`. -/
theorem lintegral_clockMeasure_pow {A : ℝ≥0 → ℝ≥0∞} (hAm : Monotone A) (hAc : Continuous A) (hfin : ∀ s, A s ≠ ⊤)
    (h0 : A 0 = 0) (t : ℝ≥0) (n : ℕ) :
    ((n : ℝ≥0∞) + 1) * ∫⁻ u in Ioc (0 : ℝ) t, (A t - A u.toNNReal) ^ n ∂clockMeasure A = A t ^ (n + 1) := by
  set g := PCAF.pathReal A with hg
  have hgm : Monotone g := PCAF.monotone_pathReal hAm hfin
  have hgc : Continuous g := PCAF.continuous_pathReal hAc hfin
  have hg0 : g 0 = 0 := by simp [hg, PCAF.pathReal, h0]
  have hgt : g t = (A t).toReal := by simp [hg, PCAF.pathReal]
  have hAt : A t = ENNReal.ofReal (g t) := by rw [hgt, ENNReal.ofReal_toReal (hfin t)]
  have hT : 0 ≤ g t := by rw [hgt]; exact ENNReal.toReal_nonneg
  set H : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (g t - v) ^ n with hH
  have hHm : Measurable H := (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const n
  have hint : ∀ u ∈ Ioc (0 : ℝ) t, (A t - A u.toNNReal) ^ n = H (g u) := fun u hu => by
    have hgu : g u = (A u.toNNReal).toReal := rfl
    have hgu0 : 0 ≤ g u := by rw [hgu]; exact ENNReal.toReal_nonneg
    simp only [hH]
    rw [ENNReal.ofReal_sub _ hgu0, ← hAt, hgu, ENNReal.ofReal_toReal (hfin _)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hint, PCAF.clockMeasure_eq hAm hfin]
  have hmap := map_restrict_Ioc_stieltjes hgm hgc (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg)
  have hgt' : g (t : ℝ) = g t := rfl
  rw [← lintegral_map hHm hgc.measurable, hmap, hg0, hgt', lintegral_Ioc_sub_pow hT n, hAt,
    ← ENNReal.ofReal_pow hT]
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [show ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one],
    ← ENNReal.ofReal_mul hn.le]
  congr 1
  field_simp

end LBMHigherDim.SpecEst
