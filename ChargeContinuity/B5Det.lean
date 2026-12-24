import ChargeContinuity.SkelB

/-!
# `StB5`, part 1: chains of good points (one realization)

* `exists_good`: an open site has a good point.
* `chain`: along a nearest-neighbour path of sites the cost is at most the number of sites times the cost of one step.
* `ae_weyl`: `D_t^{X_k+f}` against `D_t^{X_k}` in a set `F`, for all `t ∈ T`, all continuous `f` and all `F` at once.
* `tr`: from the cost of an edge in units of level `k` to a cost for `X_k + f`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B5
open Skel

variable {d : ℕ}

theorem chain {E : ExtMetric (Space d)} {F : Set (Space d)} {c : ℝ≥0∞} {G : Zd d → Space d → Prop} {j : Zd d} {w : Space d} (hw : G j w) :
    ∀ (γ : List (Zd d)) (i : Zd d) (z : Space d), γ.IsChain LAdj → γ.head? = some i → γ.getLast? = some j → (∀ i ∈ γ, ∃ z, G i z) →
      (∀ i ∈ γ, ∀ z z', G i z → G i z' → intDist E F z z' ≤ c) → (∀ i ∈ γ, ∀ i' ∈ γ, LAdj i i' → ∀ z z', G i z → G i' z' → intDist E F z z' ≤ c) → G i z → intDist E F z w ≤ γ.length * c
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | [y], i, z, _, h0, h1, _, h3, _, h5 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h0 h1
    subst h0; subst h1
    simpa using h3 y (by simp) z w h5 hw
  | y :: y' :: l, i, z, hc, h0, h1, h2, h3, h4, h5 => by
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    obtain ⟨hc1, hc2⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨z', hz'⟩ := h2 y' (by simp)
    have h6 := chain hw (y' :: l) y' z' hc2 rfl (by rwa [List.getLast?_cons_cons] at h1) (fun i hi => h2 i (List.mem_cons_of_mem _ hi)) (fun i hi => h3 i (List.mem_cons_of_mem _ hi))
      (fun i hi i' hi' => h4 i (List.mem_cons_of_mem _ hi) i' (List.mem_cons_of_mem _ hi')) hz'
    refine (Tkt.intDist_triangle z z' w).trans ((add_le_add (h4 y (by simp) y' (by simp) hc1 z z' h5 hz') h6).trans_eq ?_)
    rw [List.length_cons (a := y)]; push_cast; ring

variable [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β b Λ : ℝ} {T : Set ℝ} {R : ℝ}

theorem exists_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {k : ℕ} {i : Zd d} {ω : Ω} (h : OpenSite S χ D β T R k i ω) : ∃ z, GoodPt S χ D β T R k i ω z := by
  by_contra hn
  have h1 : {z | ¬ GoodPt S χ D β T R k i ω z} = univ := eq_univ_of_forall fun z hz => hn ⟨z, hz⟩
  have := h.1
  have h2 := h.2.2
  rw [h1, measure_univ] at h2
  exact absurd h2 (not_le.2 (ENNReal.div_lt_of_lt_mul (by norm_num)))

/-- the Weyl rule in all sets `F`, for all `t ∈ T` and all continuous `f` -/
theorem ae_weyl (hD : IsPar K χ D b Λ T) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ∈ T, ∀ (f : C(Space d, ℝ)) (F : Set (Space d)) (M : ℝ), (∀ y ∈ F, f y ≤ M) → ∀ x y,
      intDist (D t (addF (Xk S k ω) f)).toExtMetric F x y ≤ ENNReal.ofReal (Real.exp (t * M)) * intDist (D t (Xk S k ω)).toExtMetric F x y := by
  have := S.isProbabilityMeasure
  refine (ae_ball_iff hD.countable).2 fun t ht => ?_
  have h1 := hD.fam t (hD.pos t ht)
  have h2 : AllChargeCovariance.IsAdmissible (Xk S k) P := A2.isAdmissible_Xk S k
  filter_upwards [A7.ae_reg h1 P _ h2, h1.weyl P _ h2] with ω h hw f F M hM x y
  have hc : Continuous fun z => Real.exp (t * f z) := Real.continuous_exp.comp (f.continuous.const_mul t)
  have e : (D t (addF (Xk S k ω) f)).toExtMetric = weylMet (D t (Xk S k ω)).toExtMetric fun z => Real.exp (t * f z) := ExtMetric.ext fun p => by
    rw [h.weylMet_apply hc fun _ => Real.exp_pos _]; exact hw f p.1 p.2
  rw [e]
  exact Tkt.intDist_weylMet_le h hc (fun _ => Real.exp_pos _) (Real.exp_pos _) (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM z hz) (hD.pos t ht).le)) x y

theorem msh_rpow (k : ℕ) (s : ℝ) : (2 : ℝ) ^ (k * s) * msh k ^ s = 1 := by
  rw [msh, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne'

theorem tr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {k : ℕ} {ω : Ω} {t M a L : ℝ} {E : ExtMetric (Space d)} {F : Set (Space d)}
    (h : ∀ x y, intDist E F x y ≤ ENNReal.ofReal (Real.exp (t * M)) * intDist (D t (Xk S k ω)).toExtMetric F x y) {i : Zd d} (hF : Metric.closedBall (sctr k i) (L * msh k) ⊆ F) {z z' : Space d}
    (hc : ecost S χ D L t k i z z' ω ≤ ENNReal.ofReal a) : intDist E F z z' ≤ ENNReal.ofReal (Real.exp (t * M) * (msh k ^ χ t * a)) := by
  refine (h z z').trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ((Tkt.intDist_anti hF z z').trans ?_) _
  have h0 : 0 ≤ msh k ^ χ t := (Real.rpow_pos_of_pos (msh_pos k) _).le
  have h1 := mul_le_mul_right hc (ENNReal.ofReal (msh k ^ χ t))
  rw [ecost, ← mul_assoc, ← ENNReal.ofReal_mul h0, mul_comm (msh k ^ χ t), msh_rpow, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul h0] at h1
  exact h1

end ChargeContinuity.B5
