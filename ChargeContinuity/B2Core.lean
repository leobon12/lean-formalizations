import ChargeContinuity.SkelB
import ChargeContinuity.A7Skel

/-!
# `StB2`, part 1: one path, one realization

`len_affine_ge`: a path of `D` with `D(z+rx, z+ry) = c M(x,y)`, seen in the coordinates `z + r·`, is a path of `M`, and `c` times its `M`-length is at most its `D`-length.
`exit_core`: if every path of `M` in `B̄(0,N+1)` of diameter `≥ 1` has length `≥ m`, and the field gets a continuous function `f ≥ a` on `B̄(x,r)`, then every path of the new metric from `x` to distance `r` has length `≥ e^{ta} c m`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel (IsPath)
open scoped ENNReal

namespace ChargeContinuity.B2
variable {d : ℕ}

/-- change of coordinates for a path -/
theorem len_affine_ge {D M : ExtMetric (Space d)} {z : Space d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, D (z + r • x, z + r • y) = ENNReal.ofReal c * M (x, y))
    {Q : ℝ → Space d} {v v' : ℝ} (hQ : IsPath D Q v v') :
    IsPath M (fun s => r⁻¹ • (Q s - z)) v v' ∧ ENNReal.ofReal c * M.len (fun s => r⁻¹ • (Q s - z)) v v' ≤ D.len Q v v' := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hle : ∀ a b, M (r⁻¹ • (a - z), r⁻¹ • (b - z)) = ENNReal.ofReal c⁻¹ * D (a, b) := fun a b => by
    have h1 := h (r⁻¹ • (a - z)) (r⁻¹ • (b - z))
    rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel, add_sub_cancel] at h1
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  have hf : LipschitzWith (Real.toNNReal c⁻¹) (fun q : D.Space => M.pt (r⁻¹ • (D.val q - z))) := fun p q => (hle (D.val p) (D.val q)).le
  have hl : M.len (fun s => r⁻¹ • (Q s - z)) v v' ≤ ENNReal.ofReal c⁻¹ * D.len Q v v' :=
    (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := D.pt ∘ Q) (s := Icc v v') (mapsTo_univ _ _)
  refine ⟨⟨⟨hQ.curve.1, hf.continuous.comp_continuousOn hQ.curve.2⟩, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.finite) hl⟩, ?_⟩
  calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * D.len Q v v') := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- **One realization.** `D` is the metric of `X_k`, `M` the metric of the zoomed field, `D'` the metric after `f` is added. -/
theorem exit_core {D D' M : ExtMetric (Space d)} (hD : Reg D) {t : ℝ} {f : C(Space d, ℝ)} (hf : ∀ p, D' p = NonposCharge.weyl D (fun y => Real.exp (t * f y)) p) (ht : 0 ≤ t)
    {z x : Space d} {r c N m a : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, D (z + r • x, z + r • y) = ENNReal.ofReal c * M (x, y)) (hx : ‖x - z‖ ≤ N * r)
    (hM : ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath M Q v v' → MapsTo Q (Icc v v') (Metric.closedBall 0 (N + 1)) → 1 ≤ Metric.diam (Q '' Icc v v') → ENNReal.ofReal m ≤ M.len Q v v')
    (ha : ∀ y, ‖x - y‖ ≤ r → a ≤ f y) {Q : ℝ → Space d} {v v' : ℝ} (hQ : IsPath D' Q v v') (h0 : Q v = x) (h1 : r ≤ ‖Q v' - x‖) :
    ENNReal.ofReal (Real.exp (t * a)) * (ENNReal.ofReal c * ENNReal.ofReal m) ≤ D'.len Q v v' := by
  have hw : Continuous fun y => Real.exp (t * f y) := Real.continuous_exp.comp (f.continuous.const_mul t)
  have hp : ∀ y, 0 < Real.exp (t * f y) := fun _ => Real.exp_pos _
  have e : D' = weylMet D fun y => Real.exp (t * f y) := ExtMetric.ext fun p => by rw [Tkt.weylMet_val hD hw hp]; exact hf p
  subst e
  have hQ1 := (Tkt.weylMet_curve hD hw hp).1 ⟨hQ.curve, hQ.finite⟩
  have hcont : ContinuousOn Q (Icc v v') := NonposCharge.Proofs.isCurve_continuousOn hD hQ1.1
  obtain ⟨s, hs, hs1, hs2⟩ := A7.exists_first_level (f := fun y => ‖y - x‖) (q := r) (by fun_prop) hcont (by simp [h0, hr.le]) ⟨v', right_mem_Icc.2 hQ.curve.1, h1⟩
  have hball : ∀ q ∈ Icc v s, ‖x - Q q‖ ≤ r := fun q hq => by
    rw [norm_sub_rev]
    rcases hq.2.eq_or_lt with rfl | hlt
    · exact hs1.le
    · exact (hs2 q ⟨hq.1, hlt⟩).le
  have hQs : IsPath D Q v s := A7.isPath_sub ⟨hQ1.1, hQ1.2⟩ le_rfl hs.1 hs.2
  obtain ⟨g1, g2⟩ := len_affine_ge hr hc h hQs
  have hmaps : MapsTo (fun q => r⁻¹ • (Q q - z)) (Icc v s) (Metric.closedBall 0 (N + 1)) := fun q hq => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    have := norm_sub_le_norm_sub_add_norm_sub (Q q) x z
    have h3 := hball q hq
    rw [norm_sub_rev] at h3
    linarith
  have hdiam : 1 ≤ Metric.diam ((fun q => r⁻¹ • (Q q - z)) '' Icc v s) := by
    have h3 := Metric.dist_le_diam_of_mem (Metric.isBounded_closedBall.subset (image_subset_iff.2 hmaps)) (mem_image_of_mem _ (right_mem_Icc.2 hs.1)) (mem_image_of_mem _ (left_mem_Icc.2 hs.1))
    refine le_trans (le_of_eq ?_) h3
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, h0, norm_smul, hs1, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have g3 := hM _ _ _ g1 hmaps hdiam
  have g4 := (Tkt.len_weylMet_bounds hD hw hp hQs.curve hQs.finite (l := Real.exp (t * a)) (fun q hq => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ha _ (hball q hq)) ht))
    (Λ := (sSup ((fun q => Real.exp (t * f (Q q))) '' Icc v s))) (fun q hq => le_csSup
      ((isCompact_Icc.image_of_continuousOn (hw.comp_continuousOn (hcont.mono (Icc_subset_Icc le_rfl hs.2)))).bddAbove) (mem_image_of_mem _ hq))).1
  calc _ ≤ ENNReal.ofReal (Real.exp (t * a)) * D.len Q v s := by gcongr; exact (by gcongr : _ ≤ _).trans g2
    _ ≤ _ := g4
    _ ≤ _ := NonposCharge.Proofs.Bind.len_mono _ Q le_rfl hs.2

end ChargeContinuity.B2
