import ChargeContinuity.A2Main
import ChargeContinuity.SkelA

/-!
# `A2xMain`, statements 1 and 2

* `main_s : Skel.StA2s d K`: the averages of `h` at the levels `k + l`, `l ≤ C' log(k+2)`, near `x`. This is `A2.depth_tail`, for every `u ≥ 0`.
* `main_t : Skel.StA2t d K`: `X(z + rO·) + f` is the field pinned by `φ`, `f` continuous, `sup |f|` on a ball tight uniformly in `(z,r,O)`, for EVERY density `φ`.
  The tool `A2.similarO_Hfine` is for a radial density. For `φ` arbitrary and `η = Skel.pinA d` radial: `f = -corr η - (pinO η h, φ)`, and the law of the number `(pinO η h, φ)` does not depend on `(z,r,O)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (affineComp ofCont)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A2x

variable {d : ℕ} [NeZero d]

theorem main_s (K : NoiseKernel d) : Skel.StA2s d K := by
  intro hd φ F hF Q C' hC'
  obtain ⟨c, C, hc, hC, h⟩ := A2.depth_tail K hd φ hF Q hC'
  refine ⟨c, C, hc, hC, fun {Ω _ P} S k u hu => ?_⟩
  have hu0 : 0 ≤ u := (mul_nonneg hC.le (Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))).trans hu
  refine (measure_mono fun ω hω => ?_).trans (h S k u hu0)
  by_contra hn
  refine hω fun l hl x hx y hxy => not_lt.1 fun hlt => hn ⟨l, hl, x, hx, y, hxy, hlt⟩

/-- a probability measure on the line gives small mass to `{|x| > M}` for large `M` -/
theorem exists_tight (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ μ {x | M < |x|} ≤ ENNReal.ofReal ε := by
  have h : Tendsto (fun n : ℕ => μ {x | (n : ℝ) < |x|}) atTop (𝓝 (μ (⋂ n : ℕ, {x | (n : ℝ) < |x|}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const measurable_id.abs).nullMeasurableSet)
      (fun m n hmn x (hx : (n : ℝ) < |x|) => lt_of_le_of_lt (Nat.cast_le.2 hmn) hx) ⟨0, measure_ne_top _ _⟩
  have h0 : (⋂ n : ℕ, {x : ℝ | (n : ℝ) < |x|}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact (mem_iInter.1 hx n).not_gt hn
  rw [h0, measure_empty] at h
  obtain ⟨n, hn, hn1⟩ := ((h.eventually_le_const (ENNReal.ofReal_pos.2 hε)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast hn1, hn⟩

omit [NeZero d] in
theorem ofCont_const_apply (a : ℝ) (φ : PinDensity (Space d)) : ofCont (ContinuousMap.const (Space d) a) φ.toFun = a := by
  rw [HigherDimLQGMetric.ofCont_apply]
  simp only [ContinuousMap.const_apply, integral_mul_const, φ.mass, one_mul]

omit [NeZero d] in
/-- **Two pins in the same frame**: the field pinned by `φ` is the one pinned by `η` minus a number -/
theorem pinO_change (φ η : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : Distr d) :
    A2.pinO φ hr O z g = A2.pinO η hr O z g + ofCont (ContinuousMap.const _ (-(A2.pinO η hr O z g φ.toFun))) := by
  have e : ∀ ρ : PinDensity (Space d), A2.pinO ρ hr O z g = similarO hr O z g + ofCont (ContinuousMap.const _ (-(similarO hr O z g ρ.toFun))) := fun _ => rfl
  have h1 : A2.pinO η hr O z g φ.toFun = similarO hr O z g φ.toFun + -(similarO hr O z g η.toFun) := by
    rw [e η]
    change similarO hr O z g φ.toFun + ofCont _ φ.toFun = _
    rw [ofCont_const_apply]
  rw [h1, e φ, e η, add_assoc, ← HigherDimLQGMetric.ofCont_add]
  congr 2; ext x
  simp

theorem main_t (K : NoiseKernel d) : Skel.StA2t d K := by
  intro hd φ R r₀ r₁ hr₀ ε hε
  have hd0 : 0 < d := by omega
  set η : PinDensity (Space d) := Skel.pinA d
  have hη := Skel.pinA_radial hd0
  set A : ℝ := max 1 (max R (max r₁ r₀⁻¹)) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAR : R ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAr₁ : r₁ ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAr₀ : r₀⁻¹ ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c, C, hc, hC, h⟩ := A2.corr_tail K hd η (Metric.isBounded_closedBall (x := (0 : Space d)) (r := R)) hA1
  -- the correction
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧ C * Real.exp (-c * u ^ 2) ≤ ε / 2 := by
    have h1 : Tendsto (fun u : ℝ => C * Real.exp (-c * u ^ 2)) atTop (𝓝 (C * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
      exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_neg_of_pos hc)
    rw [mul_zero] at h1
    obtain ⟨u, h2, h3⟩ := ((h1.eventually_le_const (half_pos hε)).and (eventually_gt_atTop 0)).exists
    exact ⟨u, h3, h2⟩
  -- the number `(pinO η h, φ)`
  have hev : Measurable fun g : Distr d => g φ.toFun := HigherDimLQGMetric.measurable_distOn_apply φ.toFun
  have := (Nrm.law_spec hd0 η).1
  have : IsProbabilityMeasure ((Nrm.law η).map fun g : Distr d => g φ.toFun) := ⟨by rw [Measure.map_apply hev MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨M, hM0, hM⟩ := exists_tight ((Nrm.law η).map fun g : Distr d => g φ.toFun) (half_pos hε)
  refine ⟨u + M, by positivity, fun {Ω _ P} S z r hr O hz hr1 hr2 => ?_⟩
  have hs := (A2.isSpherePinnedField_h hd S).field
  obtain ⟨hp, hl⟩ := A2.isPinnedField_pinO hd0 η hs hr O z
  have hpm : Measurable fun ω => A2.pinO η hr O z (S.h ω) := by
    have h1 : Measurable fun g : Distr d => Plane.rot O (affineComp r z g) :=
      HigherDimLQGMetric.measurable_distOn_iff.2 fun ψ => (HigherDimLQGMetric.measurable_distOn_apply (Plane.push O ψ)).comp (HigherDimLQGMetric.measurable_affineComp r z)
    have e : (fun ω => A2.pinO η hr O z (S.h ω)) = fun ω => Lfp.repin η (Plane.rot O (affineComp r z (S.h ω))) := funext fun ω => by rw [A2.pinO, A2.similarO_rot hd0]; rfl
    rw [e]; exact ((Lfp.measurable_repin η).comp h1).comp (A2.measurable_h S)
  let N : Ω → ℝ := fun ω => A2.pinO η hr O z (S.h ω) φ.toFun
  have hN : Measurable N := hev.comp hpm
  let f : Ω → C(Space d, ℝ) := fun ω => -(A2.corr η S hr O z ω) + ContinuousMap.const _ (-(N ω))
  have hf : ∀ ω, addF (similarO hr O z (S.Hfine ω)) (f ω) = A2.pinO φ hr O z (S.h ω) := fun ω => by
    rw [pinO_change φ η hr O z (S.h ω)]
    change similarO hr O z (S.Hfine ω) + ofCont (f ω) = _
    rw [A2.similarO_Hfine hη S hr O z ω]
    change A2.pinO η hr O z (S.h ω) + ofCont (A2.corr η S hr O z ω) + ofCont (f ω) = _
    rw [add_assoc, ← HigherDimLQGMetric.ofCont_add]
    congr 2
    exact add_neg_cancel_left _ _
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    change Measurable fun ω => -(A2.mean η hr z (S.h ω) - S.G ω (z + r • O x)) + -(N ω)
    exact (((A2.measurable_mean η hd0 hr z).comp (A2.measurable_h S)).sub ((ContinuousMap.measurable_iff_eval.1 (A2.measurable_G S)) _)).neg.add hN.neg
  · simp only [hf]
    exact (A2.isPinnedField_pinO hd0 φ hs hr O z).1
  · have h1 := h S hr O z ((inv_le_of_inv_le₀ hr₀ hAr₀).trans hr1) (hr2.trans hAr₁) (hz.trans hAR) u hu0.le
    have h2 : P {ω | M < |N ω|} ≤ ENNReal.ofReal (ε / 2) := by
      have hB : MeasurableSet {x : ℝ | M < |x|} := measurableSet_lt measurable_const measurable_id.abs
      rw [← hl, Measure.map_map hev hpm, Measure.map_apply (hev.comp hpm) hB] at hM
      exact hM
    have h3 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [Skel.Off, h3]
    refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal hu)) h2)
    intro ω hω
    by_contra hn
    have hn' : ¬ (_ ∨ _) := hn
    simp only [mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn'
    refine hω fun x hx => ?_
    change |-(A2.corr η S hr O z ω x) + -(N ω)| ≤ u + M
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    exact add_le_add (hn'.1 x hx) hn'.2

end ChargeContinuity.A2x
