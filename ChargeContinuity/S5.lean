import ChargeContinuity.S5Det
import ChargeContinuity.S5Zero

/-!
# `StS5`: simultaneous separation, (8.2)

`main : StS4a d → StS5 d`, the exact statement `Skel.StS5`.

Proof. `F = B̄(c,r') ⊂ U` contains the given compact set in its interior. For `J ⊆ ℝ` let `gam J g = inf {low F δ (D_s g) : s ∈ S ∩ J}`; it is a Borel function of the field, and `gam J = 0` does not change under bounded continuous shifts. So for every `J` almost surely `gam J = 0`, or almost surely `gam J ≠ 0`.
If for some `t ∈ I` the first holds for all `J = (t - 1/(n+1), t + 1/(n+1))`, then `StS4a` for `S ∪ {t}` gives a realization which contradicts `limit`. So every `t ∈ I` has a neighbourhood `J` with `gam J ≠ 0` a.s.; by compactness `gam I ≠ 0` a.s., and `gam I ≤ M_s(x,y)` by `low_le_wdist`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible)
open NonposCharge (Setup weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S5

variable {d : ℕ}

/-- `inf {low F δ (D_s g) : s ∈ S ∩ J}` -/
def gam (D : ℝ → Distr d → LSCMetric (Space d)) (S : Set ℝ) (F : Set (Space d)) (δ : ℝ) (J : Set ℝ) (g : Distr d) : ℝ≥0∞ := ⨅ s ∈ S ∩ J, low F δ (D s g).toExtMetric

variable {D : ℝ → Distr d → LSCMetric (Space d)} {S : Set ℝ} {F : Set (Space d)} {δ : ℝ}

theorem gam_mono {J J' : Set ℝ} (h : J ⊆ J') (g : Distr d) : gam D S F δ J' g ≤ gam D S F δ J g := biInf_mono fun _ hs => ⟨hs.1, h hs.2⟩

theorem gam_union (J J' : Set ℝ) (g : Distr d) : gam D S F δ (J ∪ J') g = min (gam D S F δ J g) (gam D S F δ J' g) := by
  rw [gam, inter_union_distrib_left, iInf_union]; rfl

variable [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ}

theorem measurable_gam (hD : IsFam K χ D) (hS : S.Countable) (h0 : ∀ s ∈ S, 0 < s) (hF : IsCompact F) (J : Set ℝ) : Measurable (gam D S F δ J) := by
  refine Measurable.biInf _ (hS.mono inter_subset_left) fun s hs => ?_
  exact (measurable_low hF δ).comp (hD s (h0 s hs.1)).measurable

omit [NeZero d] in
/-- a factor which is bounded on `S` does not matter for `gam = 0` -/
theorem stab_gam {a b : ℝ} (ha : 0 < a) (hS : S ⊆ Icc a b) (J : Set ℝ) {g : Distr d}
    (h : ∀ s ∈ S, Reg (D s g).toExtMetric ∧ ∀ f : C(Space d, ℝ), (D s (addF g f)).toExtMetric = weylMet (D s g).toExtMetric fun x => Real.exp (s * f x)) : Stab (gam D S F δ J) g := by
  intro f B hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hc : ∀ s : ℝ, Continuous fun x => Real.exp (s * f x) := fun s => Real.continuous_exp.comp (f.continuous.const_mul s)
  have hb : ∀ s ∈ S, ∀ x, |s * f x| ≤ b * B := fun s hs x => by
    have h1 : 0 ≤ s := ha.le.trans (hS hs).1
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul (hS hs).2 (hB x) (abs_nonneg _) (h1.trans (hS hs).2)
  have up : gam D S F δ J (addF g f) ≤ ENNReal.ofReal (Real.exp (b * B)) * gam D S F δ J g := by
    simp only [gam, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
    refine iInf₂_mono fun s hs => ?_
    rw [(h s hs.1).2 f]
    exact low_weyl_le (h s hs.1).1 (hc s) (fun _ => Real.exp_pos _) (Real.exp_pos _) fun x => Real.exp_le_exp.2 (abs_le.1 (hb s hs.1 x)).2
  have lo : ENNReal.ofReal (Real.exp (-(b * B))) * gam D S F δ J g ≤ gam D S F δ J (addF g f) := by
    simp only [gam, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
    refine iInf₂_mono fun s hs => ?_
    rw [(h s hs.1).2 f]
    exact le_low_weyl (h s hs.1).1 (hc s) (fun _ => Real.exp_pos _) (Real.exp_pos _) fun x => Real.exp_le_exp.2 (abs_le.1 (hb s hs.1 x)).1
  constructor <;> intro h0
  · rw [h0] at lo
    exact (mul_eq_zero.1 (le_zero_iff.1 lo)).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · rw [h0, mul_zero] at up
    exact le_zero_iff.1 up

/-- **`StS5` from `StS4a`.** -/
theorem main (hd : 2 ≤ d) (hS4a : StS4a d) : StS5 d := by
  intro K χ D hD a b ha hab hI
  obtain ⟨p₀, hp₀⟩ := hS4a K χ D hD a b ha hab hI
  refine ⟨p₀, fun p hp c R w Pl hw S hSc hS F₀ hF₀ hF₀U a' ha' Ω _ P N => ?_⟩
  have := N.isProbabilityMeasure
  have hadm : IsAdmissible N.h P := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd N).field
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => ha.trans_le (hS hs).1
  -- the compact set `F` and the distance `δ`
  obtain ⟨r, hr, hF₀r⟩ := exists_lt_subset_ball hF₀.isClosed hF₀U
  obtain ⟨r', hr1, hr2⟩ := exists_between hr
  set F : Set (Space d) := Metric.closedBall c r' with hFdef
  have hF : IsCompact F := isCompact_closedBall _ _
  have hFU : F ⊆ Metric.ball c R := Metric.closedBall_subset_ball hr2
  set δ : ℝ := min a' (r' - r) with hδdef
  have hδ : 0 < δ := lt_min ha' (sub_pos.2 hr1)
  -- zero-one law
  have zo : ∀ J : Set ℝ, (∀ᵐ ω ∂P, gam D S F δ J (N.h ω) = 0) ∨ ∀ᵐ ω ∂P, gam D S F δ J (N.h ω) ≠ 0 := fun J =>
    zero_one hd (measurable_gam hD hSc hpos hF J) (fun P' _ g hg => (B9.ae_weylMet hD hSc hpos hg).mono fun ω h => stab_gam ha hS J h) N
  -- every parameter has a good neighbourhood
  have loc : ∀ t ∈ Icc a b, ∃ J ∈ 𝓝 t, ∀ᵐ ω ∂P, gam D S F δ J (N.h ω) ≠ 0 := fun t ht => by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, gam D S F δ (Metric.ball t (1 / (n + 1))) (N.h ω) = 0 := ae_all_iff.2 fun n =>
      (zo _).resolve_right (hcon _ (Metric.ball_mem_nhds t (by positivity)))
    have h2 := hp₀ p hp c R w Pl hw (insert t S) (hSc.insert t) (insert_subset ht hS) N
    obtain ⟨ω, h3, h4, Fe, h5⟩ := (h1.and h2).exists
    have h6 : ∀ n : ℕ, ∃ s ∈ S ∩ Metric.ball t (1 / (n + 1)), low F δ (D s (N.h ω)).toExtMetric < ENNReal.ofReal (1 / (n + 1)) := fun n => by
      have h7 : gam D S F δ (Metric.ball t (1 / (n + 1))) (N.h ω) < ENNReal.ofReal (1 / (n + 1)) := by rw [h3 n]; exact ENNReal.ofReal_pos.2 (by positivity)
      simpa only [gam, iInf_lt_iff, exists_prop] using h7
    choose s hs hs' using h6
    have hst : Tendsto s atTop (𝓝 t) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (Metric.mem_ball.1 (hs n).2).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    exact limit (E := fun s => D s (N.h ω)) Metric.isOpen_ball hF hFU (A6.bdy_cont hw.weight) hw.weight.one_le h5 (mem_insert t S) ht (h4 t (mem_insert t S)) hδ (fun n => mem_insert_of_mem _ (hs n).1) hst hs'
  -- compactness of the interval
  have glob : ∀ᵐ ω ∂P, gam D S F δ (Icc a b) (N.h ω) ≠ 0 := by
    refine isCompact_Icc.induction_on (p := fun J => ∀ᵐ ω ∂P, gam D S F δ J (N.h ω) ≠ 0) (ae_of_all _ fun ω => by simp [gam]) (fun J J' h h1 => h1.mono fun ω h2 h3 => h2 (le_zero_iff.1 ((gam_mono h _).trans h3.le)))
      (fun J J' h h' => ?_) fun t ht => ?_
    · filter_upwards [h, h'] with ω h1 h2
      rw [gam_union]
      exact (lt_min (pos_iff_ne_zero.2 h1) (pos_iff_ne_zero.2 h2)).ne'
    · obtain ⟨J, hJ, h⟩ := loc t ht
      exact ⟨J, mem_nhdsWithin_of_mem_nhds hJ, h⟩
  filter_upwards [glob, B9.ae_weylMet hD hSc hpos hadm] with ω h1 h2
  have h3 : min (gam D S F δ (Icc a b) (N.h ω)) 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨(min (gam D S F δ (Icc a b) (N.h ω)) 1).toReal, ENNReal.toReal_pos (lt_min (pos_iff_ne_zero.2 h1) one_pos).ne' h3, fun s hs x hx y hy hxy => ?_⟩
  rw [ENNReal.ofReal_toReal h3]
  refine (min_le_left _ _).trans ((iInf₂_le s ⟨hs, hS hs⟩).trans ?_)
  exact low_le_wdist (h2 s hs).1 hw.weight.one_le hr1 (min_le_left _ _) (min_le_right _ _) (Metric.ball_subset_closedBall (hF₀r hx)) (Metric.ball_subset_closedBall (hF₀r hy)) hxy

end ChargeContinuity.S5
