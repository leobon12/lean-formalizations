import ThickPoints.LhDefs
import HigherDimLQGMetric.Collapse.Tube
import PositiveQMetric.S05.ShellLower
import PositiveQMetric.S05.B_Discharges

/-!
# The two deterministic length bounds of step L5b

* `exists_first_level`, `exists_crossing`: the part of a path between two levels of a continuous function.
* `acrossDist_le_passageLength`: a path which crosses a cube shell has at least the length given by the crossing distance of the shell and by a lower bound for the second summand of the weight.
* `ball_le_passageLength`: a path which leaves the ball `B(x,r)` has at least the length `r e^{-ξ m}`, if `f ≤ m` on the ball.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist)
open HigherDimLFPP.DGZ (cbox obox)
open LQGMetric.MetricGeometry
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Lh

variable {d : ℕ}

/-- A continuous function which reaches a level from below has a first time on the level. -/
theorem exists_first_level {g : ℝ → ℝ} (hg : Continuous g) {s t c : ℝ} (hst : s ≤ t) (hs : g s ≤ c) (ht : c ≤ g t) :
    ∃ v ∈ Icc s t, g v = c ∧ ∀ r ∈ Icc s v, g r ≤ c := by
  have hcomp : IsCompact (Icc s t ∩ {r | c ≤ g r}) := isCompact_Icc.inter_right (isClosed_Ici.preimage hg)
  obtain ⟨v, ⟨hv, hvc⟩, hmin⟩ := hcomp.exists_isLeast ⟨t, ⟨hst, le_rfl⟩, ht⟩
  have hbelow : ∀ r ∈ Icc s v, r ≠ v → g r ≤ c := fun r hr hrv => by
    by_contra h
    exact hrv (le_antisymm hr.2 (hmin ⟨⟨hr.1, hr.2.trans hv.2⟩, (not_le.1 h).le⟩))
  have hvc' : g v = c := by
    obtain ⟨r, hr, hrc⟩ := intermediate_value_Icc hv.1 hg.continuousOn ⟨hs, hvc⟩
    have : v ≤ r := hmin ⟨⟨hr.1, hr.2.trans hv.2⟩, hrc.ge⟩
    rw [le_antisymm this hr.2]; exact hrc
  refine ⟨v, hv, hvc', fun r hr => ?_⟩
  by_cases h : r = v
  · rw [h, hvc']
  · exact hbelow r hr h

/-- The part of a path between the levels `c₁ < c₂` of a continuous function. -/
theorem exists_crossing {g : ℝ → ℝ} (hg : Continuous g) {c₁ c₂ : ℝ} (hc : c₁ < c₂) (h0 : g 0 ≤ c₁) (h1 : c₂ ≤ g 1) :
    ∃ u v, 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧ g u = c₁ ∧ g v = c₂ ∧ ∀ r ∈ Icc u v, c₁ ≤ g r ∧ g r ≤ c₂ := by
  obtain ⟨u, hu, hgu, hafter⟩ := HigherDimLQGMetric.exists_last_level hg zero_le_one h0 (hc.trans_le h1)
  obtain ⟨v, hv, hgv, hbefore⟩ := exists_first_level hg hu.2 (hgu.le.trans hc.le) h1
  exact ⟨u, v, hu.1, hv.1, hv.2, hgu, hgv, fun r hr => ⟨hafter r ⟨hr.1, hr.2.trans hv.2⟩, hbefore r hr⟩⟩

/-- The distance of the sup norm to the centre, as a function on `Space d`. -/
def supDist (x z : Space d) : ℝ := ‖WithLp.ofLp z - WithLp.ofLp x‖

theorem continuous_supDist (x : Space d) : Continuous (supDist x) := ((PiLp.continuous_ofLp 2 _).sub continuous_const).norm

theorem supDist_le_iff {x z : Space d} {r : ℝ} (hr : 0 ≤ r) : supDist x z ≤ r ↔ z ∈ cbox x r := by
  rw [supDist, pi_norm_le_iff_of_nonneg hr]; rfl

theorem supDist_lt_iff {x z : Space d} {r : ℝ} (hr : 0 < r) : supDist x z < r ↔ z ∈ obox x r := by
  rw [supDist, pi_norm_lt_iff hr]; rfl

theorem supDist_le_norm (x z : Space d) : supDist x z ≤ ‖z - x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le (z - x) i

/-- **A path which crosses the shell `(x; ρ₁, ρ₂)`.** The weight is `e^{-ξ(f+g)}`, and `g ≤ m` on the shell. -/
theorem acrossDist_le_passageLength {ξ : ℝ} (hξ : 0 < ξ) {f g : Space d → ℝ} (hf : Continuous f) {x : Space d} {ρ₁ ρ₂ m : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    (hg : ∀ z ∈ cbox x ρ₂, ρ₁ ≤ ‖z - x‖ → g z ≤ m) (P : Curve d) (h0 : P 0 = x) (hP1 : P 1 ∉ cbox x ρ₂) :
    ENNReal.ofReal (Real.exp (-ξ * m)) * ENNReal.ofReal (acrossDist ξ (fun z => -f z) x ρ₂ ρ₁) ≤ passageLength ξ (fun z => f z + g z) P := by
  have h2 : 0 < ρ₂ := h1.trans h12
  set Q : ℝ → Space d := IccExtend zero_le_one P with hQ
  have hQc : Continuous Q := P.continuous.Icc_extend'
  have hQ0 : Q 0 = x := by rw [hQ, IccExtend_left]; exact h0
  have hQ1 : Q 1 = P 1 := by rw [hQ, IccExtend_right]; rfl
  obtain ⟨u, v, hu, huv, hv, hgu, hgv, hmid⟩ := exists_crossing ((continuous_supDist x).comp hQc) h12
    (by rw [Function.comp_apply, hQ0, supDist, sub_self, norm_zero]; exact h1.le)
    (by rw [Function.comp_apply, hQ1]; exact (not_le.1 fun h => hP1 ((supDist_le_iff h2.le).1 h)).le)
  simp only [Function.comp_apply] at hgu hgv hmid
  have hcross := acrossDist_le_weightedLength (finiteCutoffDistanceInput_holds d) ξ ⟨fun z => -f z, hf.neg⟩ huv hQc.continuousOn (w := x) h12
    (Or.inl ⟨(supDist_le_iff h1.le).1 hgu.le, fun h => ((supDist_lt_iff h2).2 h).ne hgv⟩)
  have hfac := coarse_factor_weightedLength ξ hξ.le (fun z => -g z) (fun z => -f z) (P := Q) (m := -m) hu huv hv fun t ht =>
    neg_le_neg (hg _ ((supDist_le_iff h2.le).1 (hmid t ht).2) ((hmid t ht).1.trans (supDist_le_norm _ _)))
  have e1 : ξ * -m = -ξ * m := by ring
  have e2 : (fun z => Real.exp (ξ * (-g z + -f z))) = fun z => Real.exp (-ξ * (f z + g z)) := by funext z; congr 1; ring
  rw [e1, e2] at hfac
  exact (mul_le_mul' le_rfl hcross).trans hfac

/-- **A path which leaves the ball `B(x,r)`.** -/
theorem ball_le_passageLength {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} {x : Space d} {r m : ℝ} (hr : 0 ≤ r) (hf : ∀ z, ‖z - x‖ ≤ r → f z ≤ m)
    (P : Curve d) (h0 : P 0 = x) (hP1 : r ≤ ‖P 1 - x‖) : ENNReal.ofReal (r * Real.exp (-ξ * m)) ≤ passageLength ξ f P := by
  set Q : ℝ → Space d := IccExtend zero_le_one P with hQ
  have hQc : Continuous Q := P.continuous.Icc_extend'
  have hQ0 : Q 0 = x := by rw [hQ, IccExtend_left]; exact h0
  have hQ1 : Q 1 = P 1 := by rw [hQ, IccExtend_right]; rfl
  obtain ⟨v, hv, hgv, hbefore⟩ := exists_first_level (g := fun t => ‖Q t - x‖) (hQc.sub continuous_const).norm zero_le_one (by simpa [hQ0] using hr) (by simpa [hQ1] using hP1)
  have hlen : ENNReal.ofReal r ≤ curveLength Q 0 v := by
    refine le_trans (le_of_eq ?_) (edist_le_curveLength Q hv.1)
    rw [edist_dist, hQ0, dist_comm, dist_eq_norm, hgv]
  calc ENNReal.ofReal (r * Real.exp (-ξ * m)) = ENNReal.ofReal (Real.exp (-ξ * m)) * ENNReal.ofReal r := by rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (Real.exp (-ξ * m)) * curveLength Q 0 v := mul_le_mul' le_rfl hlen
    _ ≤ HigherDimLQGMetric.weightedLength (fun z => Real.exp (-ξ * f z)) Q 0 v :=
        HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hv.1 fun s hs => Real.exp_le_exp.2 (by nlinarith [hf _ (hbefore s hs)])
    _ ≤ passageLength ξ f P := HigherDimLQGMetric.weightedLength_mono_interval le_rfl hv.1 hv.2

end ThickPoints.Lh
