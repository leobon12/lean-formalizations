import PositiveQMetric.S03.Inputs
import PositiveQMetric.S03.Quantile
import PositiveQMetric.Assembly.Vocab
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Identifying the upper point exponent

SV-03.2, paper (3.2), text lines 671–680 (PDF p. 13). Only the genuine
Lemma 2.7 comparison and the elementary §2 growth bound are external inputs.
The statements concern upper limits, without assuming an exponent limit.
-/

set_option autoImplicit false
noncomputable section
open Filter Set Topology

namespace PositiveQMetric

/-- The positive physical cutoff corresponding to real logarithmic time. -/
def realDyadicScale (t : ℝ) : Scale :=
  ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩

private theorem limsup_eq_of_sub_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    {f g : α → ℝ} (hflo : l.IsBoundedUnder (· ≥ ·) f)
    (hfhi : l.IsBoundedUnder (· ≤ ·) f)
    (h : Tendsto (fun x => g x - f x) l (𝓝 0)) :
    limsup g l = limsup f l := by
  have hsum : (f + (fun x => g x - f x)) = g := by funext x; simp
  have hu := limsup_add_le hflo hfhi h.isCoboundedUnder_le h.isBoundedUnder_le
  have hl := le_limsup_add hfhi hflo.isCobounded_flip
    h.isBoundedUnder_le h.isBoundedUnder_ge
  rw [hsum, h.limsup_eq, add_zero] at hu
  rw [hsum, h.liminf_eq, add_zero] at hl
  exact le_antisymm hu hl

private theorem map_nat_floor_real_atTop :
    Filter.map (Nat.floor : ℝ → ℕ) atTop = atTop := by
  apply le_antisymm tendsto_nat_floor_atTop
  rw [Filter.le_def]
  intro s hs
  change {t : ℝ | ⌊t⌋₊ ∈ s} ∈ atTop at hs
  obtain ⟨t, ht⟩ := eventually_atTop.1 hs
  refine eventually_atTop.2 ⟨⌈t⌉₊, fun n hn => ?_⟩
  have htn : t ≤ (n : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast hn)
  change n ∈ s
  simpa using ht (n : ℝ) htn

private theorem sqrt_error_tendsto_zero (C L : ℝ) (hL : L ≠ 0) :
    Tendsto (fun t : ℝ => C * (Real.sqrt t + 1) / (t * L)) atTop (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((hs.add hi).const_mul C).div_const L
  simp only [zero_add, mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hs2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  field_simp
  linear_combination -C * hs2

theorem log_inv_realDyadicScale (t : ℝ) :
    Real.log (1 / (realDyadicScale t).1) = t * Real.log 2 := by
  rw [one_div, Real.log_inv, realDyadicScale,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem tendsto_realDyadicScale :
    Tendsto realDyadicScale atTop Assembly.smallScales := by
  rw [Assembly.smallScales, tendsto_comap_iff]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.atTop_mul_const_of_neg (neg_neg_iff_pos.mpr hL))
  convert h using 1
  funext t
  change (2 : ℝ) ^ (-t) = Real.exp (t * (-Real.log 2))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private theorem realDyadicScale_logTime (ε : Scale) :
    realDyadicScale (Real.log (1 / ε.1) / Real.log 2) = ε := by
  apply Subtype.ext
  change (2 : ℝ) ^ (-(Real.log (1 / ε.1) / Real.log 2)) = ε.1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have he : Real.log 2 * -(Real.log (1 / ε.1) / Real.log 2) = Real.log ε.1 := by
    rw [one_div, Real.log_inv]
    field_simp
  rw [he, Real.exp_log ε.2]

private theorem map_realDyadicScale_atTop :
    Filter.map realDyadicScale atTop = Assembly.smallScales := by
  apply le_antisymm tendsto_realDyadicScale
  have hv : Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝[>] 0) := by
    apply tendsto_inf.2
    exact ⟨tendsto_comap, tendsto_principal.2 (Eventually.of_forall (fun ε => ε.2))⟩
  have ht : Tendsto (fun ε : Scale => Real.log (1 / ε.1) / Real.log 2)
      Assembly.smallScales atTop := by
    have h := (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hv)).atTop_div_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    simpa only [one_div, Real.log_inv, Function.comp_def] using h
  have hm := Filter.map_mono (m := realDyadicScale) ht
  rw [Filter.map_map] at hm
  simp only [Function.comp_def, realDyadicScale_logTime] at hm
  change Filter.map id Assembly.smallScales ≤ Filter.map realDyadicScale atTop at hm
  rwa [Filter.map_id] at hm

/-- On the positive scale carrier, right-hand and ambient approach to zero agree. -/
theorem right_smallScale_eq_assembly :
    Filter.comap (fun ε : Scale => ε.1) (𝓝[>] (0 : ℝ)) = Assembly.smallScales := by
  rw [nhdsWithin, Filter.comap_inf, Filter.comap_principal]
  have hpre : (fun ε : Scale => ε.1) ⁻¹' Set.Ioi (0 : ℝ) = Set.univ := by
    ext ε
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact ε.2
  rw [hpre, Filter.principal_univ, inf_top_eq]
  rfl

/-- The raw upper point growth rate, exactly `limsup log₂(b_n)/n`. -/
def upperPointExponent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (ξ q : ℝ) : ℝ :=
  limsup (fun n : ℕ => Real.log (pointQuantile P X ξ q n) / Real.log 2 / (n : ℝ)) atTop

/-- The raw pinned upper growth rate appearing in the literal definition (2.9). -/
def upperPinnedExponent (a : Scale → ℝ) : ℝ :=
  limsup (fun ε : Scale => Real.log (a ε) / Real.log (1 / ε.1)) Assembly.smallScales

/-- The continuous-cutoff/dyadic upper-limit adapter for Lemma 2.7.
No normalized logarithm at `n=0` is used in its asymptotic estimates. -/
theorem point_quantile_limsup_eq (b : ℕ → ℝ) (a : Scale → ℝ)
    (hcomp : BufferedPointComparisonInput b a) (hgrowth : ElementaryPointGrowthInput a) :
    limsup (fun n : ℕ => Real.log (b n) / Real.log 2 / (n : ℝ)) atTop =
      upperPinnedExponent a := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℝ → ℝ := fun t => Real.log (a (realDyadicScale t)) / (t * Real.log 2)
  let g : ℝ → ℝ := fun t => Real.log (b ⌊t⌋₊) / ((⌊t⌋₊ : ℝ) * Real.log 2)
  obtain ⟨D, hD, hgrowth⟩ := hgrowth
  have hfb : ∀ᶠ t in atTop, |f t| ≤ D := by
    rw [right_smallScale_eq_assembly] at hgrowth
    simpa only [f, log_inv_realDyadicScale] using
      tendsto_realDyadicScale.eventually hgrowth
  have hflo : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨-D, hfb.mono (fun _ h => (abs_le.mp h).1)⟩
  have hfhi : atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨D, hfb.mono (fun _ h => (abs_le.mp h).2)⟩
  have hfnorm : atTop.IsBoundedUnder (· ≤ ·) (norm ∘ f) :=
    ⟨D, by
      change ∀ᶠ t in atTop, ‖f t‖ ≤ D
      simpa only [Real.norm_eq_abs] using hfb⟩
  obtain ⟨C, hC, hc⟩ := hcomp
  have hn : Tendsto (fun t : ℝ => (⌊t⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have he : Tendsto (fun t : ℝ =>
      (Real.log (b ⌊t⌋₊) - Real.log (a (realDyadicScale t))) /
        ((⌊t⌋₊ : ℝ) * Real.log 2)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((sqrt_error_tendsto_zero C (Real.log 2) hL.ne').comp hn)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hL.le)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hL.le)
    exact hc ⌊t⌋₊ t (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one t)
  have hr : Tendsto (fun t : ℝ => t / (⌊t⌋₊ : ℝ) - 1) atTop (𝓝 0) := by
    have h := (tendsto_nat_floor_div_atTop.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [inv_one, sub_self, inv_div] using h
  have hp := Filter.isBoundedUnder_le_mul_tendsto_zero hfnorm hr
  have hdiff : Tendsto (fun t => g t - f t) atTop (𝓝 0) := by
    have hsum := he.add hp
    simp only [zero_add] at hsum
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hn1 : (1 : ℕ) ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by simpa using ht)
    have hn0 : (⌊t⌋₊ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < ⌊t⌋₊)
    dsimp only [f, g]
    field_simp
    ring
  have heq := limsup_eq_of_sub_tendsto_zero hflo hfhi hdiff
  have hdisc : limsup g atTop =
      limsup (fun n : ℕ => Real.log (b n) / Real.log 2 / (n : ℝ)) atTop := by
    change limsup ((fun n : ℕ => Real.log (b n) / ((n : ℝ) * Real.log 2)) ∘ Nat.floor) atTop = _
    rw [Filter.limsup_comp, map_nat_floor_real_atTop]
    congr 1
    funext n
    rw [div_div, mul_comm]
  have hcont : limsup f atTop = upperPinnedExponent a := by
    unfold upperPinnedExponent
    rw [← map_realDyadicScale_atTop, ← Filter.limsup_comp]
    congr 1
    funext t
    exact congrArg (fun z => Real.log (a (realDyadicScale t)) / z)
      (log_inv_realDyadicScale t).symm
  exact hdisc.symm.trans (heq.trans hcont)

/-- Equation (3.2)'s equality of raw upper growth rates for the lower point quantile. -/
theorem upper_point_exponent_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (ξ q : ℝ)
    (a : Scale → ℝ) (hcomp : BufferedPointComparisonInput (pointQuantile P X ξ q) a)
    (hgrowth : ElementaryPointGrowthInput a) :
    upperPointExponent P X ξ q = upperPinnedExponent a :=
  point_quantile_limsup_eq (pointQuantile P X ξ q) a hcomp hgrowth

/-- The parameter identification `Q_p=Q` in (3.2), using the shared literal
pinned median and upper-exponent formula (2.9). -/
theorem point_exponent_Q_eq (p : Assembly.Parameters) {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : ℕ → Ω → C(Space p.d, ℝ)) (q : ℝ)
    (hcomp : BufferedPointComparisonInput (pointQuantile P X p.ξ.1 q) (Assembly.a p))
    (hgrowth : ElementaryPointGrowthInput (Assembly.a p)) :
    (1 + upperPointExponent P X p.ξ.1 q) / p.ξ.1 = Assembly.Q p := by
  rw [upper_point_exponent_eq P X p.ξ.1 q (Assembly.a p) hcomp hgrowth]
  simp only [Assembly.Q, upperPinnedExponent, div_eq_mul_inv, mul_comm]

#print axioms point_quantile_limsup_eq
#print axioms upper_point_exponent_eq
#print axioms point_exponent_Q_eq

end PositiveQMetric
