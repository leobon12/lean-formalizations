import LBMHigherDim.Cone.TheoremC
import Mathlib

/-!
# Lemma 6.7 (blueprint L5, Lemma 6.7, corrected): growth of the recentred process

* `ae_tendsto_div_rpow` (from `RadialInput`): `S_r = o(r^{3/4})` a.s. as `r → ∞` (Borel–Cantelli on `[n+1, n+2]`: the Gaussian
  tail of `S_{n+2}` by Chernoff, and `sup_{[-1,0]} |θ_{n+2} S| ∈ L²` by Chebyshev and shift invariance).
* `lemma67_b` (Lemma 6.7(b)): `P⋆_{d,κ}`-a.s. `ω(s)/s^{3/4} → 0` as `s → +∞` and `ω(s)/|s| → 0` as `|s| → ∞` (Palm transfer,
  GMCTilings `palmLaw_compl_eq_zero`).
* `lemma67_a` (Lemma 6.7(a), as printed): `lim_{t→∞} limsup_{b→∞} P(∃ s ≥ t, |S_{b,s}| > s^{3/4}) = 0`, from Theorem C.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings GMCTilings.Cone

variable {d : ℕ}

/-- A strict inequality between continuous functions at some `s > a` holds at a rational `q > a`. -/
lemma exists_rat_gt_of_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a s : ℝ} (has : a < s)
    (hs : g s < f s) : ∃ q : ℚ, a < q ∧ g q < f q := by
  have hU : IsOpen ({r | g r < f r} ∩ Ioi a) := (isOpen_lt hg hf).inter isOpen_Ioi
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨s, hs, has⟩
  exact ⟨q, hq.2, hq.1⟩

/-- Gaussian tail by Chernoff: `N(0, v)(|x| > a) ≤ 2 exp(−a²/(2w))` for `v ≤ w`. -/
lemma gaussianReal_real_lt_abs_le {v : ℝ≥0} {w a : ℝ} (hw : 0 < w) (hvw : (v : ℝ) ≤ w) (ha : 0 ≤ a) :
    (gaussianReal 0 v).real {x | a < |x|} ≤ 2 * Real.exp (-(a ^ 2 / (2 * w))) := by
  have hsub : {x : ℝ | a < |x|} ⊆ {x | a ≤ x} ∪ {x | a ≤ -x} := fun x hx => by
    rcases le_or_gt 0 x with h | h
    · left; simp only [mem_ofPred_eq, abs_of_nonneg h] at hx ⊢; exact hx.le
    · right; simp only [mem_ofPred_eq, abs_of_neg h] at hx ⊢; exact hx.le
  have hone : ∀ μ' : ℝ, μ' = 0 → (gaussianReal μ' v).real {x | a ≤ x} ≤ Real.exp (-(a ^ 2 / (2 * w))) := by
    intro μ' hμ'
    subst hμ'
    have h1 := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 v) a (t := a / w) (div_nonneg ha hw.le)
      (integrable_exp_mul_gaussianReal _)
    rw [mgf_id_gaussianReal] at h1
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hw' : w ≠ 0 := hw.ne'
    have : (v : ℝ) * (a / w) ^ 2 / 2 ≤ w * (a / w) ^ 2 / 2 := by gcongr
    have e : -(a / w) * a + w * (a / w) ^ 2 / 2 = -(a ^ 2 / (2 * w)) := by field_simp; ring
    linarith
  have hneg : (gaussianReal 0 v).real {x | a ≤ -x} = (gaussianReal (-0) v).real {x | a ≤ x} := by
    have hms : MeasurableSet {x : ℝ | a ≤ x} := measurableSet_Ici
    rw [← gaussianReal_map_neg, map_measureReal_apply (f := fun x : ℝ => -x) measurable_neg hms]
    rfl
  calc (gaussianReal 0 v).real {x | a < |x|} ≤ (gaussianReal 0 v).real ({x | a ≤ x} ∪ {x | a ≤ -x}) :=
        measureReal_mono hsub
    _ ≤ (gaussianReal 0 v).real {x | a ≤ x} + (gaussianReal 0 v).real {x | a ≤ -x} := measureReal_union_le _ _
    _ ≤ Real.exp (-(a ^ 2 / (2 * w))) + Real.exp (-(a ^ 2 / (2 * w))) := by
        rw [hneg]; exact add_le_add (hone 0 rfl) (hone (-0) neg_zero)
    _ = _ := by ring

/-- `exp(−x) ≤ 24 x⁻⁴` for `x > 0`. -/
lemma exp_neg_le_inv_pow_four {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 * (x ^ 4)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp x hx.le 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  rw [Real.exp_neg]
  have hx4 : 0 < x ^ 4 := by positivity
  rw [inv_le_comm₀ (Real.exp_pos x) (by positivity), mul_inv, inv_inv]
  linarith

/-- **Borel–Cantelli** under `RadialInput`: a.s. eventually `|S_u| ≤ c (n+1)^{3/4}` on `[n+1, n+2]`. -/
theorem ae_eventually_abs_le_rpow {P : Measure C(ℝ, ℝ)} (hP : RadialInput P) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ S ∂P, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc ((n : ℝ) + 1) (n + 2), |S u| ≤ c * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  have hprob := hP.prob
  obtain ⟨U, hUm, hUb, hU2⟩ := hP.sup_moment
  obtain ⟨C, hC⟩ := hP.gaussian
  set a : ℕ → ℝ := fun n => c * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) / 2 with ha_def
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have ha : ∀ n, 0 < a n := fun n => by have := Real.rpow_pos_of_pos (hn1 n) (3 / 4); positivity
  have ha2 : ∀ n : ℕ, a n ^ 2 = c ^ 2 / 4 * ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := fun n => by
    rw [ha_def]; simp only
    rw [div_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (hn1 n).le]
    norm_num; ring
  set A : ℕ → Set C(ℝ, ℝ) := fun n => {S | a n < |S ((n : ℝ) + 2)|} with hA_def
  set B : ℕ → Set C(ℝ, ℝ) := fun n => {S | a n < U (pathShift ((n : ℝ) + 2) S)} with hB_def
  -- the pointwise bound off `A n ∪ B n`
  have hpt : ∀ n S, S ∉ A n ∪ B n → ∀ u ∈ Icc ((n : ℝ) + 1) (n + 2), |S u| ≤ c * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by
    intro n S hS u hu
    have h1 : |S ((n : ℝ) + 2)| ≤ a n := not_lt.1 fun h => hS (Or.inl h)
    have h2 : U (pathShift ((n : ℝ) + 2) S) ≤ a n := not_lt.1 fun h => hS (Or.inr h)
    have h3 := hUb (pathShift ((n : ℝ) + 2) S) (u - ((n : ℝ) + 2)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [pathShift_apply, show (n : ℝ) + 2 + (u - ((n : ℝ) + 2)) = u by ring] at h3
    have h4 : |S u| ≤ |S u - S ((n : ℝ) + 2)| + |S ((n : ℝ) + 2)| := by
      have := abs_sub_abs_le_abs_sub (S u) (S ((n : ℝ) + 2)); linarith
    have : c * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) = a n + a n := by rw [ha_def]; ring
    linarith
  -- the second moment of `U`
  set K : ℝ := ∫ S, U S ^ 2 ∂P with hK
  have hK0 : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hUint : Integrable (fun S => U S ^ 2) P := hU2.integrable_sq
  have hBle : ∀ n, P (B n) ≤ ENNReal.ofReal (4 * K / c ^ 2 * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹) := by
    intro n
    have hshift : P (B n) = P {S | a n < U S} := by
      have hm : MeasurableSet {S : C(ℝ, ℝ) | a n < U S} := measurableSet_lt measurable_const hUm
      show P (pathShift ((n : ℝ) + 2) ⁻¹' {S | a n < U S}) = _
      rw [← Measure.map_apply (measurable_pathShift _) hm, hP.shift]
    rw [hshift]
    have hsub : {S : C(ℝ, ℝ) | a n < U S} ⊆ {S | ENNReal.ofReal (a n ^ 2) ≤ ENNReal.ofReal (U S ^ 2)} := fun S hS =>
      ENNReal.ofReal_le_ofReal (by have := ha n; have h : a n < U S := hS; nlinarith)
    refine (measure_mono hsub).trans ?_
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P) (f := fun S => ENNReal.ofReal (U S ^ 2))
      ((hUm.pow_const 2).ennreal_ofReal.aemeasurable) (ENNReal.ofReal (a n ^ 2))
    rw [← ofReal_integral_eq_lintegral_ofReal hUint (ae_of_all _ fun _ => sq_nonneg _)] at hmk
    have hpos : ENNReal.ofReal (a n ^ 2) ≠ 0 := by simpa using (ha n).ne'
    calc P {S | ENNReal.ofReal (a n ^ 2) ≤ ENNReal.ofReal (U S ^ 2)}
        ≤ ENNReal.ofReal K / ENNReal.ofReal (a n ^ 2) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hmk
      _ = ENNReal.ofReal (K / a n ^ 2) := by rw [ENNReal.ofReal_div_of_pos (pow_pos (ha n) 2)]
      _ = _ := by
          congr 1
          rw [ha2]
          have : 0 < ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (hn1 n) _
          field_simp
  have hAle : ∀ n, P (A n) ≤ ENNReal.ofReal (2 * 24 * ((c ^ 2 / (8 * (3 + |C|))) ^ 4)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹) := by
    intro n
    obtain ⟨v, hv, hvle⟩ := hC ((n : ℝ) + 2)
    have hm : MeasurableSet {x : ℝ | a n < |x|} := measurableSet_lt measurable_const measurable_abs
    have hAeq : P (A n) = ENNReal.ofReal ((gaussianReal 0 v).real {x | a n < |x|}) := by
      rw [ofReal_measureReal (measure_ne_top _ _), ← hv, Measure.map_apply (continuous_eval_const _).measurable hm]
      rfl
    rw [hAeq]
    refine ENNReal.ofReal_le_ofReal ?_
    set w : ℝ := (3 + |C|) * ((n : ℝ) + 1) with hw
    have hw0 : 0 < w := by positivity
    have hvw : (v : ℝ) ≤ w := by
      have : |(n : ℝ) + 2| = (n : ℝ) + 2 := abs_of_pos (by positivity)
      rw [this] at hvle
      have := le_abs_self C
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [abs_nonneg C]
    refine (gaussianReal_real_lt_abs_le hw0 hvw (ha n).le).trans ?_
    set x : ℝ := c ^ 2 / (8 * (3 + |C|)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) with hx
    have hx0 : 0 < x := by have := Real.rpow_pos_of_pos (hn1 n) (1 / 2 : ℝ); positivity
    have hxe : a n ^ 2 / (2 * w) = x := by
      rw [ha2, hw, hx]
      have h32 : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) := by
        rw [← Real.rpow_add_one (hn1 n).ne']; norm_num
      rw [h32]
      have : (0 : ℝ) < 3 + |C| := by positivity
      field_simp
      ring
    rw [hxe]
    have h4 : x ^ 4 = (c ^ 2 / (8 * (3 + |C|))) ^ 4 * ((n : ℝ) + 1) ^ 2 := by
      rw [hx, mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (hn1 n).le]
      norm_num
    have := exp_neg_le_inv_pow_four hx0
    rw [h4, mul_inv] at this
    linarith
  -- summability
  have hsA : Summable fun n : ℕ => 2 * 24 * ((c ^ 2 / (8 * (3 + |C|))) ^ 4)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    simpa using this
  have hsB : Summable fun n : ℕ => 4 * K / c ^ 2 * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
    simpa using this
  have hsum : ∑' n, P (A n ∪ B n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (measure_union_le _ _).trans (add_le_add (hAle n) (hBle n)))
    rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsA,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsB]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  filter_upwards [ae_eventually_notMem hsum] with S hS
  exact hS.mono fun n hn => hpt n S hn

/-- `S_r = o(r^{3/4})` a.s. as `r → ∞`, under `RadialInput`. -/
theorem ae_tendsto_div_rpow {P : Measure C(ℝ, ℝ)} (hP : RadialInput P) :
    ∀ᵐ S ∂P, Tendsto (fun s : ℝ => S s / s ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
  have h := ae_all_iff.2 fun k : ℕ => ae_eventually_abs_le_rpow hP (c := ((k : ℝ) + 1)⁻¹) (by positivity)
  filter_upwards [h] with S hS
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hkε : ((k : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hS k)
  refine ⟨(N : ℝ) + 1, fun s hs => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs1 : 1 ≤ s := by linarith
  have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hfl2 : s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
  have hNf : N + 1 ≤ ⌊s⌋₊ := Nat.le_floor (by push_cast; linarith)
  set n := ⌊s⌋₊ - 1 with hndef
  have hn : (n : ℝ) + 1 = ⌊s⌋₊ := by
    rw [hndef, Nat.cast_sub (by omega : 1 ≤ ⌊s⌋₊)]; push_cast; ring
  have hb := hN n (by omega) s ⟨by rw [hn]; exact hfl, by linarith⟩
  have hpow : ((n : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ s ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by rw [hn]; exact hfl) (by norm_num)
  have hspos : 0 < s ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hspos, div_lt_iff₀ hspos]
  calc |S s| ≤ ((k : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := hb
    _ ≤ ((k : ℝ) + 1)⁻¹ * s ^ (3 / 4 : ℝ) := by gcongr
    _ < ε * s ^ (3 / 4 : ℝ) := by gcongr

/-- The growth rate is preserved by the recentred shifts. -/
lemma tendsto_pathShift_div_rpow {S : C(ℝ, ℝ)} (hS : Tendsto (fun s : ℝ => S s / s ^ (3 / 4 : ℝ)) atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun s : ℝ => pathShift t S s / s ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun s : ℝ => s ^ (3 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h1 : Tendsto (fun s : ℝ => S t / s ^ (3 / 4 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have hsh : Tendsto (fun s : ℝ => t + s) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h2 : Tendsto (fun s : ℝ => S (t + s) / (t + s) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := hS.comp hsh
  have h3 : Tendsto (fun s : ℝ => ((t + s) / s) ^ (3 / 4 : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun s : ℝ => (t + s) / s) atTop (𝓝 1) := by
      have e : ∀ᶠ s : ℝ in atTop, t / s + 1 = (t + s) / s := by
        filter_upwards [eventually_gt_atTop 0] with s hs
        field_simp
      have := ((tendsto_const_nhds (x := t)).div_atTop tendsto_id).add_const 1
      rw [zero_add] at this
      exact this.congr' e
    have hc := (Real.continuousAt_rpow_const 1 (3 / 4 : ℝ) (Or.inl one_ne_zero)).tendsto.comp this
    rw [Real.one_rpow] at hc
    exact hc
  have h4 := (h2.mul h3).sub h1
  rw [zero_mul, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-t))] with s hs
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hts : 0 < t + s := by have := lt_of_le_of_lt (le_max_right _ _) hs; linarith
  rw [pathShift_apply, Real.div_rpow hts.le hs0.le]
  have h5 : (t + s) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hts _).ne'
  have h6 : s ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  field_simp

/-- The rational form of `ω(s) = o(s^{3/4})`. -/
def growthSet : Set C(ℝ, ℝ) :=
  {ω | ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ q → |ω q| ≤ ((k : ℝ) + 1)⁻¹ * (q : ℝ) ^ (3 / 4 : ℝ)}

lemma measurableSet_growthSet : MeasurableSet growthSet := by
  have e : growthSet = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ,
      {ω : C(ℝ, ℝ) | (N : ℝ) ≤ q → |ω q| ≤ ((k : ℝ) + 1)⁻¹ * (q : ℝ) ^ (3 / 4 : ℝ)} := by
    ext ω; simp [growthSet]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q => ?_
  by_cases hq : (N : ℝ) ≤ q
  · simp only [hq, true_implies]
    exact measurableSet_le (continuous_eval_const _).measurable.abs measurable_const
  · simp [hq]

lemma tendsto_iff_mem_growthSet (ω : C(ℝ, ℝ)) :
    Tendsto (fun s : ℝ => ω s / s ^ (3 / 4 : ℝ)) atTop (𝓝 0) ↔ ω ∈ growthSet := by
  constructor
  · intro h k
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h ((k : ℝ) + 1)⁻¹ (by positivity)
    refine ⟨⌈max N₀ 1⌉₊, fun q hq => ?_⟩
    have hq' : max N₀ 1 ≤ q := (Nat.le_ceil _).trans hq
    have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hq')
    have := hN₀ q ((le_max_left _ _).trans hq')
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos hq0 _),
      div_lt_iff₀ (Real.rpow_pos_of_pos hq0 _)] at this
    exact this.le
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    have hkε : ((k : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (by linarith)
    obtain ⟨N, hN⟩ := h k
    refine ⟨(N : ℝ) + 1, fun s hs => ?_⟩
    have hs0 : 0 < s := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    have hb : |ω s| ≤ ((k : ℝ) + 1)⁻¹ * s ^ (3 / 4 : ℝ) := by
      by_contra hlt
      obtain ⟨q, hq, hq'⟩ := exists_rat_gt_of_lt (f := fun r => |ω r|) (g := fun r => ((k : ℝ) + 1)⁻¹ * r ^ (3 / 4 : ℝ))
        (continuous_abs.comp ω.continuous) (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
        (a := N) (by linarith) (not_le.1 hlt)
      exact absurd (hN q hq.le) (not_le.2 hq')
    have hspos : 0 < s ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hs0 _
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hspos, div_lt_iff₀ hspos]
    calc |ω s| ≤ ((k : ℝ) + 1)⁻¹ * s ^ (3 / 4 : ℝ) := hb
      _ < ε * s ^ (3 / 4 : ℝ) := by gcongr

/-- **Lemma 6.7(b)** (every `d ≥ 2`, `κ > 0`): `P⋆_{d,κ}`-a.s., `ω(s)/s^{3/4} → 0` as `s → +∞` and `ω(s)/|s| → 0` as
`|s| → ∞`. -/
theorem lemma67_b (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ ω ∂(coneRadialLaw d κ), Tendsto (fun s : ℝ => ω s / s ^ (3 / 4 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => ω t / |t|) (cocompact ℝ) (𝓝 0) := by
  have hA := radialInput_lgfRadialLaw' hd
  have hR := hA.recordLaw hκ
  have h1 : coneRadialLaw d κ growthSetᶜ = 0 := by
    rw [coneRadialLaw_eq_palmLaw]
    refine hR.palmLaw_compl_eq_zero measurableSet_growthSet ?_
    filter_upwards [ae_tendsto_div_rpow hA] with S hS y
    rw [← tendsto_iff_mem_growthSet]
    exact tendsto_pathShift_div_rpow hS _
  have h2 := hR.ae_sublinear_palmLaw
  rw [← coneRadialLaw_eq_palmLaw] at h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h2] with ω hω hs
  refine ⟨(tendsto_iff_mem_growthSet ω).2 (not_not.1 hω), (isSublinear_iff_tendsto ω).1 hs⟩

/-- The event `{∃ s ≥ t, |ω(s)| > s^{3/4}}` of Lemma 6.7(a). -/
def growthEvent (t : ℝ) : Set C(ℝ, ℝ) := {ω | ∃ s, t ≤ s ∧ s ^ (3 / 4 : ℝ) < |ω s|}

lemma measurableSet_growthEvent (t : ℝ) : MeasurableSet[tailSigma t] (growthEvent t) := by
  have e : growthEvent t = {ω : C(ℝ, ℝ) | t ^ (3 / 4 : ℝ) < |ω t|} ∪
      ⋃ q : {q : ℚ // t < q}, {ω : C(ℝ, ℝ) | ((q : ℚ) : ℝ) ^ (3 / 4 : ℝ) < |ω q|} := by
    ext ω
    simp only [growthEvent, mem_union, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hts, hs⟩
      rcases eq_or_lt_of_le hts with rfl | hlt
      · exact Or.inl hs
      · obtain ⟨q, hq, hq'⟩ := exists_rat_gt_of_lt (f := fun r => |ω r|) (g := fun r => r ^ (3 / 4 : ℝ))
          (continuous_abs.comp ω.continuous) (Real.continuous_rpow_const (by norm_num)) hlt hs
        exact Or.inr ⟨⟨q, hq⟩, hq'⟩
    · rintro (h | ⟨q, hq⟩)
      · exact ⟨t, le_rfl, h⟩
      · exact ⟨q, q.2.le, hq⟩
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · exact (measurable_eval_tailSigma le_rfl) (measurableSet_lt measurable_const measurable_abs)
  · exact (measurable_eval_tailSigma q.2.le) (measurableSet_lt measurable_const measurable_abs)

/-- **Lemma 6.7(a)** (as printed, every `d ≥ 2`): `lim_{t→∞} limsup_{b→∞} P(sup_{s≥t} |S_{b,s}| s^{−3/4} > 1) = 0`, in the
form: for every `ε > 0` there is `t₀` such that for every `t ≥ t₀` the probability is `≤ ε` for all large `b`. -/
theorem lemma67_a (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∃ b₀ : ℝ, ∀ b ≥ b₀, (firstPassageLaw d κ b).real (growthEvent t) ≤ ε := by
  have hA := radialInput_lgfRadialLaw' hd
  have hR := hA.recordLaw hκ
  have hprob : IsProbabilityMeasure (coneRadialLaw d κ) := hR.isProbabilityMeasure_palmLaw
  have hanti : Antitone growthEvent := fun t t' htt ω ⟨s, hs, h⟩ => ⟨s, htt.trans hs, h⟩
  have hmeas : ∀ t, MeasurableSet (growthEvent t) := fun t => tailSigma_le_borel t _ (measurableSet_growthEvent t)
  have hnull : coneRadialLaw d κ (⋂ n : ℕ, growthEvent n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((lemma67_b hd hκ).mono fun ω hω hmem => ?_)
    · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hω.1 1 one_pos
      obtain ⟨n, hn⟩ := exists_nat_ge (max N₀ 1)
      obtain ⟨s, hs, hlt⟩ := mem_iInter.1 hmem n
      have hs' : max N₀ 1 ≤ s := hn.trans hs
      have hs0 : 0 < s := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hs')
      have := hN₀ s ((le_max_left _ _).trans hs')
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
        div_lt_iff₀ (Real.rpow_pos_of_pos hs0 _), one_mul] at this
      linarith
  have htend := tendsto_measure_iInter_atTop (μ := coneRadialLaw d κ) (s := fun n : ℕ => growthEvent n)
    (fun n => (hmeas n).nullMeasurableSet) (fun m n hmn => hanti (by exact_mod_cast hmn)) ⟨0, measure_ne_top _ _⟩
  rw [hnull] at htend
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 htend).2 (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (by positivity)))
  refine ⟨n₀, fun t ht => ?_⟩
  have hPt : (coneRadialLaw d κ).real (growthEvent t) ≤ ε / 2 := by
    have h1 : coneRadialLaw d κ (growthEvent t) ≤ ENNReal.ofReal (ε / 2) :=
      (measure_mono (hanti ht)).trans (hn₀ n₀ le_rfl).le
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  obtain ⟨b₀, hb₀⟩ := Metric.tendsto_atTop.1 (isFirstPassageLimit_coneRadialLaw hd hκ t) (ε / 2) (by positivity)
  refine ⟨b₀, fun b hb => ?_⟩
  have := hR.isProbabilityMeasure_levelLaw b
  have hprobF : IsProbabilityMeasure (firstPassageLaw d κ b) := this
  have h1 := abs_real_sub_le_tvOn (μ := firstPassageLaw d κ b) (ν := coneRadialLaw d κ) (measurableSet_growthEvent t)
  have h2 := hb₀ b hb
  rw [Real.dist_eq, sub_zero] at h2
  have := (abs_le.1 h1).2
  linarith [le_abs_self (tvOn t (firstPassageLaw d κ b) (coneRadialLaw d κ))]

end LBMHigherDim
