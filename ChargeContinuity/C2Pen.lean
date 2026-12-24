import ChargeContinuity.C2Int

/-!
# `StC2`, part 2: the penalty of a set which contains a cheap step, seen from `v`

`pen_le_step`: `U_i ≤ 2ηm + 2ηm/t + 18d/(t(1-q₀))`. The exponential form of (3.7) is used with `x ≤ M + e^{t(x-M)}/t`, `M = 2ηm/t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge.Proofs.Mean (Fld sh sh_apply)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace ChargeContinuity.C2
open Skel Skel.Sec3
variable {d : ℕ}

theorem ofReal_le_split {t M x s : ℝ} (ht : 0 < t) : ENNReal.ofReal (x + s) ≤ ENNReal.ofReal (M + s) + ENNReal.ofReal (t⁻¹ * Real.exp (-(t * M)) * Real.exp (t * x)) := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  have h1 := Real.add_one_le_exp (-(t * M) + t * x)
  rw [mul_assoc, ← Real.exp_add]
  have h2 : t⁻¹ * (t * (x - M)) ≤ t⁻¹ * Real.exp (-(t * M) + t * x) := mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 ht).le
  rw [inv_mul_cancel_left₀ ht.ne'] at h2
  linarith

/-- the map from the coordinate `s ∈ J` to the level on the step -/
theorem mp_level {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : ℝ) : MeasurePreserving (fun s : ℝ => σ * (s + e)) volume volume := by
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using measurePreserving_add_right (volume : Measure ℝ) e
  · simp only [neg_one_mul]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).comp (measurePreserving_add_right (volume : Measure ℝ) e)

theorem volume_J' (T : Tgt d) (m : ℕ) (i : Fin 2) : volume (T.J m i) = ENNReal.ofReal (msh m / (2 * d)) := by
  rw [Tgt.J, Real.volume_closedBall]; congr 1; ring

theorem pen_le_step {D : ExtMetric (Space d)} {f : Fld d} {χ t η δ : ℝ} {m : ℕ} {T : Tgt d} {i : Fin 2} {P : ℝ → Space d} {a b c : ℝ} (h : StepData D f χ t η m (T.z i) (T.j i) (T.s i) P a b c)
    (ht : 0 < t) (hδ : t * δ ≤ 1 / 2) (hη : η ≤ Real.log 2 / 4) {v : Space d} (hv : ‖v‖ ≤ msh m / (100 * d)) (hosc : |f m (T.z i + v) - f m (T.z i)| ≤ η * m)
    {A : Set (Space d)} (hA : ∀ s ∈ Icc a c, P s - v ∈ A) :
    pen (χ / t - δ) m T i (sh v f) A ≤ ENNReal.ofReal (2 * η * m / t + η * m) + ENNReal.ofReal (18 * d / (t * (1 - q₀))) := by
  set z := T.z i
  set j := T.j i
  set σ := T.s i
  have hd := StepData.dpos j
  have hr := msh_pos m
  have hq := q₀_lt
  have hσ2 : σ * σ = 1 := by rcases h.sgn with h | h <;> simp [h]
  set M := 2 * η * m / t with hM
  have htM : t * M = 2 * η * m := by rw [hM]; field_simp
  let I : Set ℝ := Icc (σ * P a j + msh m / (5 * d)) (σ * P a j + 4 * msh m / (5 * d))
  let X : ℕ → ℝ → ℝ := fun l w => f (m + l) (hit P j σ a b w) - f m z - (χ / t - δ) * (l * Real.log 2)
  let B : ℕ → ℝ → ℝ≥0∞ := fun l w => ENNReal.ofReal (t⁻¹ * Real.exp (-(t * M)) * Real.exp (t * X l w))
  have hBm : ∀ l, Measurable (B l) := fun l => by
    have h1 : Measurable fun w => f (m + l) (hit P j σ a b w) := (f (m + l)).continuous.measurable.comp h.measurable_hit
    exact ((Real.measurable_exp.comp (((h1.sub_const _).sub_const _).const_mul t)).const_mul _).ennreal_ofReal
  have hBi : ∀ l, ∫⁻ w in I, B l w ≤ ENNReal.ofReal (9 * msh m / t * q₀ ^ l) := fun l => by
    have h1 := h.exp_int ht hδ hη l
    have hp : 0 ≤ t⁻¹ * Real.exp (-(t * M)) := by positivity
    simp only [B, ENNReal.ofReal_mul hp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_mul hp, htM]
    refine le_of_eq (congrArg _ ?_)
    have : Real.exp (-(2 * η * m)) * Real.exp (2 * η * m) = 1 := by rw [← Real.exp_add]; simp
    calc _ = (Real.exp (-(2 * η * m)) * Real.exp (2 * η * m)) * (9 * msh m / t * q₀ ^ l) := by field_simp
      _ = _ := by rw [this, one_mul]
  let φ : ℝ → ℝ := fun s => σ * (s + v j)
  have hφ : MeasurePreserving φ volume volume := mp_level h.sgn (v j)
  have hvk : ∀ k, |v k| ≤ msh m / (100 * d) := fun k => (abs_coord_le v k).trans hv
  -- the levels of the points of `J`, moved by `v`, are in the middle part of the step
  have hJ : ∀ s ∈ T.J m i, φ s ∈ I := fun s hs => by
    rw [Tgt.J, Metric.mem_closedBall, Real.dist_eq] at hs
    have h1 : |σ * (s - (z j + σ * (msh m / (2 * d))))| ≤ msh m / (4 * d) := by rwa [abs_mul, show |σ| = 1 by rcases h.sgn with h | h <;> simp [h], one_mul]
    have h2 : |σ * v j| ≤ msh m / (100 * d) := by rw [abs_mul, show |σ| = 1 by rcases h.sgn with h | h <;> simp [h], one_mul]; exact hvk j
    have h3 : |σ * (P a j - z j)| ≤ msh m / (100 * d) := by rw [abs_mul, show |σ| = 1 by rcases h.sgn with h | h <;> simp [h], one_mul]; exact h.ctr j
    have e : φ s = σ * P a j + msh m / (2 * d) + σ * (s - (z j + σ * (msh m / (2 * d)))) + σ * v j - σ * (P a j - z j) := by
      change σ * (s + v j) = _
      linear_combination (msh m / (2 * d)) * hσ2
    rw [abs_le] at h1 h2 h3
    have e2 : msh m / (2 * d) = 50 * (msh m / (100 * d)) := by field_simp; norm_num
    have e4 : msh m / (4 * d) = 25 * (msh m / (100 * d)) := by field_simp; norm_num
    have e5 : msh m / (5 * d) = 20 * (msh m / (100 * d)) := by field_simp; norm_num
    have e6 : 4 * msh m / (5 * d) = 80 * (msh m / (100 * d)) := by field_simp; norm_num
    have e7 : 0 < msh m / (100 * d) := by positivity
    rw [e2] at e
    rw [e2, e4] at h1
    constructor <;> rw [e] <;> [rw [e5]; rw [e6]] <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  -- the pointwise bound
  have hpt : ∀ s ∈ T.J m i, secPen (χ / t - δ) m T i (sh v f) A s ≤ ENNReal.ofReal (M + η * m) + ∑' l, B l (φ s) := fun s hs => by
    set y := hit P j σ a b (φ s) with hy
    obtain ⟨s', hs', hys⟩ := h.hit_mem (φ s)
    have hI := hJ s hs
    have e5 : 0 < msh m / (5 * d) := by positivity
    have e6 : 4 * msh m / (5 * d) = 4 * (msh m / (5 * d)) := by ring
    have e7 : msh m / d = 5 * (msh m / (5 * d)) := by field_simp
    have hyj : y j = s + v j := by
      have h1 : σ * y j = σ * (s + v j) := h.hit_level (by linarith [hI.1]) (by linarith [hI.2])
      have h2 := congrArg (σ * ·) h1
      simp only [← mul_assoc, hσ2, one_mul] at h2
      exact h2
    have hW : y - v ∈ A ∩ T.W m i ∧ (y - v) j = s := by
      refine ⟨⟨?_, fun k => ?_⟩, by rw [PiLp.sub_apply, hyj]; ring⟩
      · rw [hy, hys]; exact hA s' ⟨hs'.1, hs'.2.trans h.mem.2⟩
      · have h1 : |y k - P a k| ≤ msh m := by rw [hy, hys]; exact (abs_coord_le (P s' - P a) k).trans (h.near s' hs')
        have h2 : msh m / (100 * d) ≤ msh m / 2 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast Fin.pos j
          exact div_le_div_of_nonneg_left hr.le two_pos (by linarith)
        have h3 := h.ctr k
        have h4 := hvk k
        rw [PiLp.sub_apply]
        rw [abs_le] at h1 h3 h4 ⊢
        constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]
    refine (min_le_right _ _).trans ((iInf₂_le (y - v) hW).trans (iSup_le fun l => ?_))
    rw [sh_apply, sh_apply, sub_add_cancel]
    have h1 : f (m + l) y - f m (z + v) - (χ / t - δ) * (l * Real.log 2) ≤ X l (φ s) + η * m := by
      have := (abs_le.1 hosc).1
      change _ ≤ f (m + l) y - f m z - (χ / t - δ) * (l * Real.log 2) + η * m
      linarith
    refine (ENNReal.ofReal_le_ofReal h1).trans ((ofReal_le_split (M := M) ht).trans (add_le_add le_rfl ?_))
    exact ENNReal.le_tsum (f := fun l => B l (φ s)) l
  have hsum : ∫⁻ s in T.J m i, ∑' l, B l (φ s) ≤ ENNReal.ofReal (9 * msh m / (t * (1 - q₀))) := by
    calc _ ≤ ∫⁻ s in φ ⁻¹' I, ∑' l, B l (φ s) := lintegral_mono_set hJ
      _ = ∫⁻ w in I, ∑' l, B l w := hφ.setLIntegral_comp_preimage measurableSet_Icc (Measurable.tsum hBm)
      _ = ∑' l, ∫⁻ w in I, B l w := lintegral_tsum fun l => (hBm l).aemeasurable
      _ ≤ ∑' l, ENNReal.ofReal (9 * msh m / t * q₀ ^ l) := ENNReal.tsum_le_tsum hBi
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by have := q₀_pos; positivity) ((summable_geometric_of_lt_one q₀_pos.le hq).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one q₀_pos.le hq]
        congr 1; rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm t]
  have hJm : MeasurableSet (T.J m i) := Metric.isClosed_closedBall.measurableSet
  have hd2 : 0 < msh m / (2 * d) := by positivity
  rw [pen]
  refine ENNReal.div_le_of_le_mul ((setLIntegral_mono' hJm hpt).trans ?_)
  rw [lintegral_add_left measurable_const, setLIntegral_const, volume_J', add_mul]
  refine add_le_add le_rfl (hsum.trans ?_)
  rw [← ENNReal.ofReal_mul (by have : 0 < 1 - q₀ := by linarith
                               positivity)]
  refine le_of_eq (congrArg _ ?_)
  have : 1 - q₀ ≠ 0 := by linarith
  field_simp; norm_num

end ChargeContinuity.C2
