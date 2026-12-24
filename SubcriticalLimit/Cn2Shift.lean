import NonposCharge.Defs.S09
import HigherDimLQGMetric.Sec10.Lemma103Det
import PositiveQMetric.S17.ProfileBounds

/-!
# Lemma 10.1, deterministic part, for metrics which may be infinite

`M` is one realization of the metric: a locally regular extended metric on `ℝ^d` (Definition 9.1 of `NonposCharge`); infinite distances and singular points are allowed, so this
covers the critical parameter. `f` is the bump `s8bBump d`, equal to `1` on `U = B(e₁/2, 3/4) ∋ 0, e₁`, with support in `B(e₁/2, 1)`, and `g = f - mean of f on the unit sphere`,
`g = a > 0` on `U`. With `ψ(t) = (e^{ζ t g} · M)(0, e₁)`:
* `ψ(t') ≤ e^{ζ|t'-t|} ψ(t)`;
* `ψ(t) ≤ e^{ζ t a} M(0, e₁; U)`, so `ψ(t) → 0` as `t → -∞`, if `M(0, e₁; U) < ∞`;
* `ψ(t) ≥ e^{ζ t a} m` with `m > 0`, so `ψ(t) → ∞` as `t → ∞`.
Hence every interval `(a, b)`, `0 < a < b ≤ ∞`, contains `ψ(q)` for a rational `q` (`exists_shift_mem`).

The paper uses two functions `f`, `u`; one is enough.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric LQGMetric.MetricGeometry NonposCharge
open HigherDimLQGMetric
open HigherDimLFPP (e₁)
open scoped ENNReal

namespace SubcriticalLimit.Cn2

variable {d : ℕ}

/-- `ψ(t) = (e^{ζ t g} · M)(0, e₁)`. -/
def psi (ζ : ℝ) (M : ExtMetric (Space d)) (t : ℝ) : ℝ≥0∞ := M.weightedDistOn (fun z => Real.exp (ζ * s8bShift d t z)) univ (0, e₁ d)

theorem weyl_eq_psi {M : ExtMetric (Space d)} (hM : IsLocallyRegular M) (ζ t : ℝ) : NonposCharge.weyl M (fun z => Real.exp (ζ * s8bShift d t z)) (0, e₁ d) = psi ζ M t := by
  have h : Continuous fun z : Space d => Real.exp (ζ * s8bShift d t z) := by fun_prop
  exact weyl_eq_weightedDistOn M (h.comp hM.continuous_val) (fun _ => Real.exp_pos _) _

theorem psi_le_exp_mul (hd : 1 ≤ d) {ζ : ℝ} (hζ : 0 ≤ ζ) (M : ExtMetric (Space d)) (t t' : ℝ) : psi ζ M t' ≤ ENNReal.ofReal (Real.exp (ζ * |t' - t|)) * psi ζ M t := by
  unfold psi
  rw [← M.weightedDistOn_const_mul _ _ _ (Real.exp_pos _)]
  refine M.weightedDistOn_mono_weight univ (fun x _ => ?_) _
  rw [← Real.exp_add, add_comm]
  exact Real.exp_le_exp.2 (s8bShift_le hd hζ t t' x)

/-- `M(0, e₁; U)`. -/
def tubeDist (M : ExtMetric (Space d)) : ℝ≥0∞ := internalEDist (M.pt '' s8bDom d) (M.pt 0) (M.pt (e₁ d))

theorem psi_le_tube (hd : 1 ≤ d) (ζ : ℝ) (M : ExtMetric (Space d)) (t : ℝ) : psi ζ M t ≤ ENNReal.ofReal (Real.exp (ζ * (t * (1 - s8bMean d)))) * tubeDist M := by
  refine (M.weightedDistOn_anti _ (subset_univ (s8bDom d)) _).trans ?_
  rw [M.weightedDistOn_congr_weight (v := fun _ => Real.exp (ζ * (t * (1 - s8bMean d)))) _ fun x hx => by rw [s8bShift_eq_of_mem t hx]]
  exact (M.weightedDistOn_const (s8bDom d) (Real.exp_pos _) ⟨0, s8b_zero_mem_dom hd⟩ ⟨e₁ d, s8b_e₁_mem_dom hd⟩).le

/-- First exit from `U`. -/
theorem exists_psi_lower (hd : 1 ≤ d) {M : ExtMetric (Space d)} (hM : IsLocallyRegular M) : ∃ m : ℝ≥0∞, 0 < m ∧ ∀ ζ t : ℝ, ENNReal.ofReal (Real.exp (ζ * (t * (1 - s8bMean d)))) * m ≤ psi ζ M t := by
  have h1 : M.val ⁻¹' s8bDom d ∈ 𝓝 (M.pt 0) := (s8b_isOpen_dom.preimage hM.continuous_val).mem_nhds (s8b_zero_mem_dom hd)
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedEBall.mem_iff.1 h1
  refine ⟨min (edist (M.pt 0) (M.pt (e₁ d))) R, lt_min ?_ hR, fun ζ t => ?_⟩
  · exact pos_iff_ne_zero.2 fun h => s8b_zero_ne_e₁ hd ((M.eq_zero_iff _ _).1 h)
  · have h2 := weylDistOn_ge_min (w := (fun z => Real.exp (ζ * s8bShift d t z)) ∘ M.val) (U := M.pt '' univ) (x := M.pt 0) (R := R) (m := Real.exp (ζ * (t * (1 - s8bMean d))))
      (fun y _ hy => by
        have h3 : M.val y ∈ s8bDom d := hb (show y ∈ Metric.closedEBall (M.pt 0) R from Metric.mem_closedEBall.2 (by rwa [edist_comm]))
        simp only [Function.comp_apply]
        rw [s8bShift_eq_of_mem t h3]) (M.pt (e₁ d))
    exact h2

/-- **Every interval contains `ψ(q)` for a rational `q`.** -/
theorem exists_shift_mem (hd : 1 ≤ d) {ζ : ℝ} (hζ : 0 < ζ) {M : ExtMetric (Space d)} (hM : IsLocallyRegular M) (hfin : tubeDist M < ∞) {a b : ℝ≥0∞} (ha : 0 < a) (hab : a < b) :
    ∃ q : ℚ, psi ζ M q ∈ Ioo a b := by
  have ha0 := s8b_one_sub_mean_pos hd
  have hat : a ≠ ∞ := hab.ne_top
  -- the step `δ`: `e^{ζδ} a < b`
  obtain ⟨δ, hδ, hstep⟩ : ∃ δ : ℚ, 0 < δ ∧ ENNReal.ofReal (Real.exp (ζ * δ)) * a < b := by
    have h1 : Tendsto (fun x : ℝ => ENNReal.ofReal (Real.exp (ζ * x)) * a) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp (ζ * 0)) * a)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ => Real.exp (ζ * x))).tendsto 0) (Or.inr hat)
    rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hab))
    obtain ⟨δ, h3, h4⟩ := exists_rat_btwn he
    refine ⟨δ, by exact_mod_cast h3, h2 ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_pos h3]
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hc : 0 < ζ * ((δ : ℝ) * (1 - s8bMean d)) := by positivity
  -- far to the left the value is at most `a`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, psi ζ M (-(N * δ : ℝ)) ≤ a := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n * (ζ * ((δ : ℝ) * (1 - s8bMean d)))))) * tubeDist M) atTop (𝓝 (0 * tubeDist M)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hfin.ne)
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc))
    rw [zero_mul] at h1
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds ha)).exists
    refine ⟨N, (psi_le_tube hd ζ M _).trans (le_of_eq_of_le ?_ hN.le)⟩
    congr 3; ring
  -- far to the right it is larger
  have hex : ∃ n : ℕ, a < psi ζ M ((n - N : ℝ) * δ) := by
    obtain ⟨m, hm, hlow⟩ := exists_psi_lower hd hM
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp ((n - N : ℝ) * (ζ * ((δ : ℝ) * (1 - s8bMean d))))) * m) atTop (𝓝 (∞ * m)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl ENNReal.top_ne_zero)
      refine ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp (Tendsto.atTop_mul_const hc ?_))
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [ENNReal.top_mul hm.ne'] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds (lt_top_iff_ne_top.2 hat))).exists
    refine ⟨n, hn.trans_le (le_of_eq_of_le ?_ (hlow ζ _))⟩
    congr 3; ring
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, a < psi ζ M ((n - N : ℝ) * δ) ∧ ∀ k < n, psi ζ M ((k - N : ℝ) * δ) ≤ a := ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_lt.1 (Nat.find_min hex hk)⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    refine absurd hn (not_lt.2 (le_of_eq_of_le ?_ hN))
    congr 1; push_cast; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨((k.succ : ℕ) - (N : ℕ) : ℚ) * δ, ?_⟩
  rw [show (((((k.succ : ℕ) : ℚ) - ((N : ℕ) : ℚ)) * δ : ℚ) : ℝ) = ((k.succ : ℕ) - N : ℝ) * δ by push_cast; ring]
  refine ⟨hn, lt_of_le_of_lt ?_ hstep⟩
  refine (psi_le_exp_mul hd hζ.le M ((k - N : ℝ) * δ) _).trans ?_
  rw [show ((k.succ : ℕ) - N : ℝ) * δ - (k - N : ℝ) * δ = δ by push_cast; ring, abs_of_pos hδ']
  exact mul_le_mul' le_rfl (hmin k (Nat.lt_succ_self k))

end SubcriticalLimit.Cn2
