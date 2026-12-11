import PositiveQMetric.S04.GaussianFunctionals
import PositiveQMetric.S04.SetDistanceExhaustion

/-!
# SV-04.3: unrestricted Gaussian set distances

Paper Lemma 4.1, (4.4), lines 911–949. This is the representation-independent
exhaustion argument. The compact Gaussian concentration theorem is applied
only before passing to the unrestricted limit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

theorem gaussian_unrestricted_log_setDistance_concentration {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Space d → Ω → ℝ) (hX : IsGaussianProcess X P)
    (hc : ∀ ω, Continuous fun z => X z ω) (hm : ∀ z, Measurable (X z))
    (h0 : ∀ z, ∫ ω, X z ω ∂P = 0)
    (hint : ∀ V : Set (Space d), IsCompact V → Integrable (fun ω => ⨆ z : V, |X z ω|) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ z, Var[X z; P] ≤ σ ^ 2) (ξ : ℝ)
    {A B : Set (Space d)} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) (hAB : Disjoint A B) :
    Integrable (fun ω => Real.log (lfppSetDist ξ (fun z => X z ω) univ A B)) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (lfppSetDist ξ (fun z => X z ω) univ A B) -
        ∫ ω, Real.log (lfppSetDist ξ (fun z => X z ω) univ A B) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (|ξ| * σ) ^ 2))) := by
  obtain ⟨R, -, hbound⟩ := (hA.union hB).isBounded.exists_pos_norm_le
  have hAR : A ⊆ closedBall 0 R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]; exact hbound z (Or.inl hz)
  have hBR : B ⊆ closedBall 0 R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]; exact hbound z (Or.inr hz)
  obtain ⟨V, hV, C, -, hdom⟩ :=
    log_lfppSetDist_closedBall_uniform_bound ξ hA hAne hB.isClosed hBne hAB hAR hBR
  let Zk := fun k : ℕ => fun ω => Real.log (lfppSetDist ξ (fun z => X z ω) (closedBall 0 (R + k)) A B)
  let Z := fun ω => Real.log (lfppSetDist ξ (fun z => X z ω) univ A B)
  let G := fun ω => C + |ξ| * ⨆ z : V, |X z ω|
  have hG : Integrable G P := (integrable_const C).add ((hint V hV).const_mul |ξ|)
  have hdom' : ∀ k ω, |Zk k ω| ≤ G ω := fun k ω => hdom _ (hc ω) k
  have hmeask : ∀ k, Measurable (Zk k) := fun k =>
    measurable_gaussian_field_functional X hc hm (isCompact_closedBall 0 (R + k))
      (isSupLipschitzOn_log_lfppSetDist ξ (Subset.refl _) A B)
  have hpos : ∀ ω, 0 < lfppSetDist ξ (fun z => X z ω) univ A B := fun ω =>
    lfppSetDist_pos (hc ω) hA hAne hB.isClosed hBne hAB (fun x _ y _ => pcwJoined_univ x y)
  have hlim : ∀ ω, Tendsto (fun k => Zk k ω) atTop (𝓝 (Z ω)) := fun ω =>
    (Real.continuousAt_log (hpos ω).ne').tendsto.comp
      (lfppSetDist_closedBall_tendsto ξ (fun z => X z ω) hAne hBne hAR hBR)
  have hmZ : Measurable Z :=
    (measurable_lfppSetDist hc hm isOpen_univ convex_univ.isPreconnected
      (subset_univ _) (subset_univ _) ξ).log
  have hglobal : ∀ ω, |Z ω| ≤ G ω := fun ω =>
    le_of_tendsto (hlim ω).abs (Eventually.of_forall fun k => hdom' k ω)
  refine ⟨Integrable.mono' hG hmZ.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
  · simpa only [Real.norm_eq_abs] using hglobal ω
  · intro t ht
    apply measure_abs_sub_integral_ge_le_of_tendsto
      (fun k => (hmeask k).aestronglyMeasurable) hG hdom' hlim (by fun_prop) _ ht
    intro k u hu
    exact (gaussian_field_functional_concentration X hX hc hm h0
      (isCompact_closedBall 0 (R + k)) (hint _ (isCompact_closedBall 0 (R + k))) hσ hvar
      (isSupLipschitzOn_log_lfppSetDist ξ (Subset.refl _) A B)).2 u hu

/-- Quantile/mean comparison for a positive variable from a Gaussian log
tail. Lower quantiles may have atoms; no uniqueness of medians is needed. -/
theorem log_quantile_mean_window_of_gaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ℝ}
    (hm : AEMeasurable D P) (hpos : ∀ᵐ ω ∂P, 0 < D ω)
    {μ σ : ℝ} (hσ : 0 < σ)
    (htail : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (D ω) - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    |Real.log (LQGMetric.lowerQuantile (P.map D) (ENNReal.ofReal q)) - μ| ≤
      quantileConst q * σ := by
  have hh := abs_lowerQuantile_sub_le_of_tail hm.log hσ htail
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  rw [← log_lowerQuantile_map_eq hm hpos (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)] at hh
  simpa only [ENNReal.toReal_ofReal hq0.le, mul_comm] using hh

/-- Median-centred concentration and fixed-level windows follow uniformly
from a mean-centred Gaussian log tail with variance `c (n+1)`. -/
theorem log_median_tail_of_gaussian_mean_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ)
    (hm : ∀ n, AEMeasurable (D n) P) (hpos : ∀ n, ∀ᵐ ω ∂P, 0 < D n ω)
    {c : ℝ} (hc : 0 < c) (μ : ℕ → ℝ)
    (htail : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (D n ω) - μ n|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (c * ((n : ℝ) + 1)))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |Real.log (D n ω) -
        Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal (1 / 2 : ℝ)))|} ≤
      ENNReal.ofReal (C * Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1)))) := by
  let K := quantileConst (1 / 2)
  let B := 2 * Real.exp (K ^ 2 / 2)
  let C := max B (8 * c)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := lt_of_lt_of_le hB (le_max_left _ _)
  refine ⟨C, hC, fun n t ht => ?_⟩
  let σ := Real.sqrt (c * ((n : ℝ) + 1))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσsq : σ ^ 2 = c * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have htail' : ∀ u : ℝ, 0 ≤ u → P {ω | u ≤ |Real.log (D n ω) - μ n|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
    simpa only [hσsq] using htail n
  have hshift := log_quantile_mean_window_of_gaussian_tail (hm n) (hpos n) hσ htail'
    (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hh := gaussian_tail_recenter hσ (quantileConst_nonneg (1 / 2)) hshift htail' ht
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hden : 8 * σ ^ 2 ≤ C * ((n : ℝ) + 1) := by
    rw [hσsq]
    have h := mul_le_mul_of_nonneg_right (le_max_right B (8 * c))
      (show 0 ≤ (n : ℝ) + 1 by positivity)
    nlinarith
  have hexp : Real.exp (-t ^ 2 / (8 * σ ^ 2)) ≤
      Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden
  exact mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hC.le

theorem log_quantile_levels_of_gaussian_mean_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ)
    (hm : ∀ n, AEMeasurable (D n) P) (hpos : ∀ n, ∀ᵐ ω ∂P, 0 < D n ω)
    {c : ℝ} (hc : 0 < c) (μ : ℕ → ℝ)
    (htail : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (D n ω) - μ n|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (c * ((n : ℝ) + 1))))))
    {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    ∀ n : ℕ,
      |Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal v))| ≤
        ((quantileConst q + quantileConst v) * Real.sqrt c) * Real.sqrt ((n : ℝ) + 1) := by
  intro n
  have hσ : 0 < Real.sqrt (c * ((n : ℝ) + 1)) := by positivity
  have ht : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (D n ω) - μ n|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (Real.sqrt (c * ((n : ℝ) + 1))) ^ 2))) := by
    simpa only [Real.sq_sqrt (show 0 ≤ c * ((n : ℝ) + 1) by positivity)] using htail n
  have hq := log_quantile_mean_window_of_gaussian_tail (hm n) (hpos n) hσ ht hq0 hq1
  have hv := log_quantile_mean_window_of_gaussian_tail (hm n) (hpos n) hσ ht hv0 hv1
  have htri := abs_sub_le
    (Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal q))) (μ n)
    (Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal v)))
  rw [abs_sub_comm (μ n)] at htri
  rw [Real.sqrt_mul hc.le] at hq hv
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.gaussian_unrestricted_log_setDistance_concentration
#print axioms PositiveQMetric.log_quantile_mean_window_of_gaussian_tail
#print axioms PositiveQMetric.log_median_tail_of_gaussian_mean_tail
#print axioms PositiveQMetric.log_quantile_levels_of_gaussian_mean_tail
