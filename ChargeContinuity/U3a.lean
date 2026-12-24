import ChargeContinuity.SkelSU
import ChargeContinuity.A3Main
import ChargeContinuity.CanNoAssign
import NonposCharge.Proofs.S15Ato

/-!
# `StU3a`: the law of the crossing cost `T(D_t^h)` charges every interval of `(0,∞)` (paper, page 44)

* `shell_weyl_le`, one realization: if the weight `w` is the constant `c` on `C_{2ρ}`, then the crossing cost of `w·E` is at most `c T(E)`. A path from `C_ρ` to `∂C_{2ρ}` is cut at its first point on `∂C_{2ρ}`; before that it stays in `C_{2ρ}`.
* `ae_shell_add`: if `f = u` on `C_{2ρ}`, then `T(D^{g+f}) = e^{tu} T(D^g)` almost surely, for every admissible field `g`. The other inequality is the first one for the field `g + f` and the function `-f`.
* `main`: `f = uφ`, `φ` a bump function which is `1` on `C_{2ρ}` and vanishes off the open unit ball, so the shift keeps the pin. If `T(D^h)` avoids `(a,b)` almost surely, then by `StA3` so does `e^{tu} T(D^h)`, for all rational `u` at once. But `T(D^h) ∈ (0,∞)`.

-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible cylinder)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.U3a

variable {d : ℕ} [NeZero d]

/-- a path from `C_ρ` to `∂C_{2ρ}` has a first point on `∂C_{2ρ}`; before it the path is in `C_{2ρ}` -/
theorem exists_first {γ : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ cube d (rho d)) (hb : γ b ∈ frontier (cube d (2 * rho d))) :
    ∃ s ∈ Icc a b, γ s ∈ frontier (cube d (2 * rho d)) ∧ ∀ r ∈ Icc a s, γ r ∈ cube d (2 * rho d) := by
  have hr := ST.rho_pos (d := d)
  let S : Set ℝ := Icc a b ∩ γ ⁻¹' frontier (cube d (2 * rho d))
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hS.exists_isLeast ⟨b, right_mem_Icc.2 hab, hb⟩
  refine ⟨s, hs, hs', fun r hrs => ?_⟩
  by_contra hno
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc_right (hrs.2.trans hs.2)
  obtain ⟨z, ⟨q, hq, rfl⟩, hz⟩ : (γ '' Icc a r ∩ frontier (cube d (2 * rho d))).Nonempty :=
    CanNo.meets_frontier (ST.isClosed_cube _) (isPreconnected_Icc.image γ (hγ.mono hsub)) ⟨γ a, ⟨a, left_mem_Icc.2 hrs.1, rfl⟩, fun i => by linarith [ha i]⟩
      ⟨γ r, ⟨r, right_mem_Icc.2 hrs.1, rfl⟩, hno⟩
  have h1 : s ≤ q := hmin ⟨hsub hq, hz⟩
  have h2 : r = s := le_antisymm hrs.2 (h1.trans hq.2)
  exact hno (h2 ▸ (ST.isClosed_cube _).frontier_subset hs')

/-- **One realization**: a weight which is `c` on `C_{2ρ}` multiplies the crossing cost by at most `c`. -/
theorem shell_weyl_le (E : LSCMetric (Space d)) (hL : E.toExtMetric.IsLength) (hc : Curves E) {w : Space d → ℝ} {c : ℝ} (hc0 : 0 < c) (hw : ∀ x ∈ cube d (2 * rho d), w x = c) :
    (⨅ x ∈ cube d (rho d), ⨅ y ∈ frontier (cube d (2 * rho d)), NonposCharge.weyl E.toExtMetric w (x, y)) ≤ ENNReal.ofReal c * shellCrossing E := by
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc0).ne'
  simp only [shellCrossing, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  rw [mul_comm (ENNReal.ofReal c), ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt fun e he => ?_
  have h1 : E.toExtMetric.internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) < e := by rw [E.toExtMetric.internal_univ hL]; exact he
  rw [E.toExtMetric.internal_eq_iInf_len] at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, a, b, hγ, -, rfl, rfl, hlen⟩ := h1
  have hfin := (hlen.trans_le le_top).ne
  obtain ⟨s, hs, hs1, hs2⟩ := exists_first hγ.1 (hc γ a b hγ hfin) hx hy
  have hle : E.toExtMetric.len γ a s ≤ E.toExtMetric.len γ a b := by rw [← E.toExtMetric.len_add γ hs.1 hs.2]; exact le_self_add
  have hγ' : E.toExtMetric.IsCurve γ a s := ⟨hs.1, hγ.2.mono (Icc_subset_Icc_right hs.2)⟩
  have hfin' : E.toExtMetric.len γ a s ≠ ∞ := ne_top_of_le_ne_top hfin hle
  refine lt_of_le_of_lt ?_ (hle.trans_lt hlen)
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm _ (ENNReal.ofReal c)]
  refine ((iInf₂_le (γ a) hx).trans (iInf₂_le (γ s) hs1)).trans ((NonposCharge.weyl_le _ w hγ' hfin').trans (le_of_eq ?_))
  exact NonposCharge.Proofs.lintegral_arclength_const hγ'.1 hγ'.2 hfin' fun r hr => by rw [hw _ (hs2 r hr)]

variable {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω]

/-- `T(D^{g+f}) ≤ e^{tu} T(D^g)` if `f = u` on `C_{2ρ}`, for an admissible field `g` -/
theorem ae_shell_add_le (hD : IsMetricAssignment K t χ D) (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, ∀ (f : C(Space d, ℝ)) (u : ℝ), (∀ x ∈ cube d (2 * rho d), f x = u) → shellCrossing (D (addF (g ω) f)) ≤ ENNReal.ofReal (Real.exp (t * u)) * shellCrossing (D (g ω)) := by
  filter_upwards [hD.weyl P g hg, hD.length P g hg, hD.curves P g hg] with ω hw hl hc f u hf
  have h := shell_weyl_le (D (g ω)) hl hc (w := fun z => Real.exp (t * f z)) (Real.exp_pos (t * u)) fun x hx => by rw [hf x hx]
  simp only [← hw f] at h
  exact h

/-- **`T(D^{g+f}) = e^{tu} T(D^g)`** almost surely if `f = u` on `C_{2ρ}`, for an admissible field `g` -/
theorem ae_shell_add (hD : IsMetricAssignment K t χ D) (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsAdmissible g P) (f : C(Space d, ℝ)) {u : ℝ} (hf : ∀ x ∈ cube d (2 * rho d), f x = u) :
    ∀ᵐ ω ∂P, shellCrossing (D (addF (g ω) f)) = ENNReal.ofReal (Real.exp (t * u)) * shellCrossing (D (g ω)) := by
  have hg' : IsAdmissible (fun ω => addF (g ω) f) P := AllChargeCovariance.ST.IsAdmissible.add_cont hg (f := fun _ => f) measurable_const
  filter_upwards [ae_shell_add_le hD P g hg, ae_shell_add_le hD P _ hg'] with ω h1 h2
  refine le_antisymm (h1 f u hf) ?_
  have h3 := h2 (-f) (-u) fun x hx => by simp [hf x hx]
  rw [A3.addF_neg] at h3
  calc ENNReal.ofReal (Real.exp (t * u)) * shellCrossing (D (g ω))
      ≤ ENNReal.ofReal (Real.exp (t * u)) * (ENNReal.ofReal (Real.exp (t * -u)) * shellCrossing (D (addF (g ω) f))) := by gcongr
    _ = shellCrossing (D (addF (g ω) f)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp

/-- a bump function which is `1` on `C_{2ρ}` and `0` off the open unit ball -/
theorem exists_bump : ∃ φ : PositiveQMetric.Test d, (∀ x ∈ cube d (2 * rho d), φ x = 1) ∧ ∀ x : Space d, 1 ≤ ‖x‖ → φ x = 0 := by
  have hr := ST.rho_pos (d := d)
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
  obtain ⟨φ, -, -, h1, h2⟩ := NonposCharge.Proofs.exists_test_bump (CanNo.isCompact_cube (d := d) (r := 2 * rho d) (by positivity)) (Metric.isOpen_ball (x := (0 : Space d)) (ε := 1)) Metric.isBounded_ball
    ((CanNo.cube_subset_ball (by positivity)).trans (Metric.closedBall_subset_ball (by
      have : √(d : ℝ) * (2 * rho d) = 1 / 100 := by unfold rho; field_simp; norm_num
      rw [this]; norm_num)))
  exact ⟨φ, h1, fun x hx => h2 x (by simpa using hx)⟩

/-- **`StU3a`.** The law of `T(D_t^h)` charges every interval of `(0,∞)`. -/
theorem main (hd : 2 ≤ d) : StU3a d := by
  intro K χ D hD t ht a b ha hab Ω _ P _ h hh
  have hadm := ST.isAdmissible_of_field hh.field
  obtain ⟨φ, h1, h2⟩ := exists_bump (d := d)
  by_contra hP
  have h0 := measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 hP))
  let f : ℚ → C(Space d, ℝ) := fun u => (u : ℝ) • ⟨φ, φ.continuous⟩
  have hT : Measurable[cylinder ⊤] fun g => shellCrossing (D t g) := fun _ hs => (hD t ht).measurable (CanNo.measurable_shellCrossing hs)
  have hA : MeasurableSet[cylinder ⊤] {g | ¬ (ENNReal.ofReal a < shellCrossing (D t g) ∧ shellCrossing (D t g) < ENNReal.ofReal b)} := (hT measurableSet_Ioo).compl
  have h3 : ∀ u : ℚ, ∀ᵐ ω ∂P, ¬ (ENNReal.ofReal a < shellCrossing (D t (addF (h ω) (f u))) ∧ shellCrossing (D t (addF (h ω) (f u))) < ENNReal.ofReal b) := fun u =>
    A3.ae_shift_of_law hd (f := f u) (Or.inl ⟨hh, fun x hx => by simp [f, h2 x hx.ge]⟩)
      (A3.exists_cm (one_le_two.trans hd) (f := f u) (φ.contDiff.const_smul (u : ℝ)) (φ.hasCompactSupport.smul_left (f := fun _ => (u : ℝ)))) ((ae_map_iff hh.field.measurable.aemeasurable hA).2 h0)
  have h4 : ∀ u : ℚ, ∀ᵐ ω ∂P, shellCrossing (D t (addF (h ω) (f u))) = ENNReal.ofReal (Real.exp (t * u)) * shellCrossing (D t (h ω)) := fun u =>
    ae_shell_add (hD t ht) P h hadm (f u) fun x hx => by simp [f, h1 x hx]
  obtain ⟨ω, h3, h4, h5, h6⟩ := ((ae_all_iff.2 h3).and ((ae_all_iff.2 h4).and (CanNo.ae_crossing_assignment (hD t ht) P h hadm))).exists
  -- one outcome: some rational `u` moves the value into `(a,b)`
  set τ := (shellCrossing (D t (h ω))).toReal with hτ
  have hτ0 : 0 < τ := ENNReal.toReal_pos h5.ne' h6.ne
  have e : shellCrossing (D t (h ω)) = ENNReal.ofReal τ := (ENNReal.ofReal_toReal h6.ne).symm
  have hcont : Continuous fun u : ℝ => Real.exp (t * u) * τ := by fun_prop
  have hm : 0 < (a + b) / 2 := by linarith
  obtain ⟨u, hu1, hu2⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.preimage hcont) ⟨Real.log ((a + b) / 2 / τ) / t, by
    have : Real.exp (t * (Real.log ((a + b) / 2 / τ) / t)) * τ = (a + b) / 2 := by
      rw [mul_div_cancel₀ _ ht.ne', Real.exp_log (by positivity), div_mul_cancel₀ _ hτ0.ne']
    change _ * _ ∈ Ioo a b
    rw [this]; constructor <;> linarith⟩
  refine h3 u ?_
  rw [h4 u, e, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hu1)).2 hu1, (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).2 hu2⟩

end ChargeContinuity.U3a
