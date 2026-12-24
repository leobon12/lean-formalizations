import ChargeContinuity.SkelSU
import ChargeContinuity.X2Med
import NonposCharge.Proofs.S15Epi

/-!
# `StU2`: the crossing cost `T(D) = D(C_ρ, ∂C_{2ρ})` along a sequence of parameters (paper, page 44)

* `shellCrossing_tendsto`, one realization: if `E_n → E` in the lsc topology, the `E_n` are length metrics whose finite curves are Euclidean continuous, the level `ρ` is not inner bad and the level `2ρ` is not outer bad for `E`, then `T(E_n) → T(E)`.
* `main`: the step, from `StU1` as an explicit hypothesis. The convergence `D_{t_n} → D_t` comes from the modification at the countably many parameters `t`, `t_n`.
* `main_pos`: moreover `T(D_t) ∈ (0,∞)` almost surely.

`liminf ≥` is lower semicontinuity on the compact set `C_ρ × ∂C_{2ρ}`; `limsup ≤` uses a pair in `{|x|_∞ < ρ} × {|y|_∞ > 2ρ}` with almost minimal distance (the two levels are good), its recovery points, and that a path between them meets `∂C_{2ρ}` (`X2.shellCrossing_le`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (InnerBad OuterBad)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.U2

variable {d : ℕ}

theorem supN_le_iff {r : ℝ} (hr : 0 ≤ r) (x : Space d) : supN d x ≤ r ↔ x ∈ cube d r := by
  change ‖WithLp.ofLp x‖ ≤ r ↔ _
  rw [pi_norm_le_iff_of_nonneg hr]; rfl

/-- on `∂C_r` the norm `|x|_∞` is `r` -/
theorem supN_of_frontier {r : ℝ} (hr : 0 < r) {x : Space d} (hx : x ∈ frontier (cube d r)) : supN d x = r := by
  obtain ⟨h1, i, hi⟩ := (ST.mem_frontier_cube hr x).1 hx
  refine le_antisymm ((supN_le_iff hr.le x).2 h1) ?_
  rw [← hi]
  exact norm_le_pi_norm (WithLp.ofLp x) i

theorem frontier_cube_nonempty [NeZero d] {r : ℝ} (hr : 0 < r) : (frontier (cube d r)).Nonempty := by
  refine ⟨EuclideanSpace.single 0 r, (ST.mem_frontier_cube hr _).2 ⟨fun i => ?_, 0, by simp [abs_of_pos hr]⟩⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simp [abs_of_pos hr]
  · simp [hi, hr.le]

/-- **`T(E_n) → T(E)`** for one realization. -/
theorem shellCrossing_tendsto [NeZero d] {En : ℕ → LSCMetric (Space d)} {E : LSCMetric (Space d)} (h : LscConverges En E)
    (hL : ∀ n, (En n).toExtMetric.IsLength) (hc : ∀ n, Curves (En n))
    (hi : ¬ InnerBad E.toExtMetric (supN d) 0 (rho d)) (ho : ¬ OuterBad E.toExtMetric (supN d) 0 (2 * rho d)) :
    Tendsto (fun n => shellCrossing (En n)) atTop (𝓝 (shellCrossing E)) := by
  have hr := ST.rho_pos (d := d)
  have hr2 : 0 < 2 * rho d := by positivity
  have hN := NonposCharge.Proofs.continuous_seminorm (supN d)
  have h' : Tendsto (fun n => (En n).toEpigraph) atTop (𝓝 E.toEpigraph) := (continuous_induced_dom.tendsto E).comp ((ST.lscConverges_iff En E).1 h)
  refine NonposCharge.Proofs.tendsto_setDist_of_approx (U := {x | supN d x < rho d}) (V := {x | 2 * rho d < supN d x}) h' (CanNo.isCompact_cube hr.le) (CanNo.isCompact_frontier_cube hr2.le)
    ⟨0, fun i => by simp [hr.le]⟩ (frontier_cube_nonempty hr2) CanNo.disjoint_shell (isOpen_lt hN continuous_const) (isOpen_lt continuous_const hN)
    (fun x hx hxn e he => ?_) (fun x hx hxn e he => ?_) (fun n => le_rfl) fun n x hx y hy => ?_
  · obtain ⟨x', h1, h2⟩ := NonposCharge.Proofs.approx_of_not_innerBad hi x (by simpa using (supN_le_iff hr.le x).2 hx) hxn e he
    exact ⟨x', by simpa using h1, h2⟩
  · by_contra hno
    push Not at hno
    exact ho ⟨x, hxn, by simpa using supN_of_frontier hr2 hx, e, he, fun y hy => hno y (by simpa using hy)⟩
  · exact X2.shellCrossing_le (En n) (hL n) (hc n) ((supN_le_iff hr.le x).1 (le_of_lt hx)) fun h1 => not_le.2 hy ((supN_le_iff hr2.le y).2 h1)

variable [NeZero d]

/-- **`StU2`.** Almost surely `T(D_{t_n}) → T(D_t)`. -/
theorem main (hU1 : StU1 d) : StU2 d := by
  intro K χ D hD a b ha _ Dhat hM tn t htn ht hlim Ω _ P _ h hh
  have hr := ST.rho_pos (d := d)
  have h0 : ∀ n, 0 < tn n := fun n => ha.trans_le (htn n).1
  have hadm := ST.isAdmissible_of_field hh.field
  filter_upwards [hM.continuous P h hh, hM.modification P h hh t ht, ae_all_iff.2 fun n => hM.modification P h hh (tn n) (htn n),
    ae_all_iff.2 fun n => (hD _ (h0 n)).length P h hadm, ae_all_iff.2 fun n => (hD _ (h0 n)).curves P h hadm,
    hU1 K χ D hD t (rho d) (ha.trans_le ht.1) hr P h hh, hU1 K χ D hD t (2 * rho d) (ha.trans_le ht.1) (by positivity) P h hh] with ω h1 h2 h3 h4 h5 h6 h7
  have hc := h1 tn t htn ht hlim
  simp only [h2, h3] at hc
  exact shellCrossing_tendsto hc h4 h5 h6.1 h7.2

/-- **`StU2` with the values of the limit**: almost surely `T(D_{t_n}) → T(D_t)` and `0 < T(D_t) < ∞`. -/
theorem main_pos (hU1 : StU1 d) {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {Dhat : Distr d → ℝ → LSCMetric (Space d)} (hM : IsModOn (Icc a b) D Dhat) {tn : ℕ → ℝ} {t : ℝ} (htn : ∀ n, tn n ∈ Icc a b) (ht : t ∈ Icc a b) (hlim : Tendsto tn atTop (𝓝 t))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => shellCrossing (D (tn n) (h ω))) atTop (𝓝 (shellCrossing (D t (h ω)))) ∧ 0 < shellCrossing (D t (h ω)) ∧ shellCrossing (D t (h ω)) < ∞ :=
  (main hU1 K χ D hD a b ha hab Dhat hM tn t htn ht hlim P h hh).and (CanNo.ae_crossing_assignment (hD t (ha.trans_le ht.1)) P h (ST.isAdmissible_of_field hh.field))

end ChargeContinuity.U2
