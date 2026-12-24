import ChargeContinuity.SkelQSim
import ChargeContinuity.SkelDDef
import ChargeContinuity.C3Meas
import ChargeContinuity.A6Ex
import ChargeContinuity.A6Log

/-!
# `StQ2b`, part 1: frames as orthogonal maps, time shift of a path, the weight at a given depth

* `exists_iso`: an orthonormal pair `(e₁,e₂)` is the image of the first two basis vectors under an orthogonal map.
* `wlen_shift`: the weighted length does not change under a shift of time.
* `weight_depth`: `w_B ≤ C n^p` on the ball of radius `1 - 1/n`.
* `ball_center`: a closed ball in an open ball.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open LQGMetric.MetricGeometry (curveLength)
open ChargeContinuity.Skel
open scoped ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Q2b
variable {d : ℕ}

/-! ### Frames -/

theorem exists_iso {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) (e : Space d × Space d) (h : ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ ⟪e.1, e.2⟫ = 0) :
    ∃ O : Space d ≃ₗᵢ[ℝ] Space d, O (EuclideanSpace.single i₀ 1) = e.1 ∧ O (EuclideanSpace.single i₁ 1) = e.2 := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  let v : Fin d → Space d := fun i => if i = i₀ then e.1 else e.2
  have hv0 : v i₀ = e.1 := by simp [v]
  have hv1 : v i₁ = e.2 := by simp [v, hi.symm]
  have hv : Orthonormal ℝ (({i₀, i₁} : Set (Fin d)).domRestrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl | rfl⟩
      · change ‖v _‖ = 1; rw [hv0]; exact h1
      · change ‖v _‖ = 1; rw [hv1]; exact h2
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · change ⟪v _, v _⟫ = 0; rw [hv0, hv1]; exact h3
      · change ⟪v _, v _⟫ = 0; rw [hv0, hv1, real_inner_comm]; exact h3
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, ?_, ?_⟩
  · rw [b.repr_symm_single, hb i₀ (by simp), hv0]
  · rw [b.repr_symm_single, hb i₁ (by simp), hv1]

/-- the level of a point of the trial ball -/
theorem inner_frame {i₀ : Fin d} {O : Space d ≃ₗᵢ[ℝ] Space d} {e₁ : Space d} (h : O (EuclideanSpace.single i₀ 1) = e₁) (o y : Space d) (r : ℝ) : ⟪e₁, O (o + r • y)⟫ = o i₀ + r * y i₀ := by
  rw [← h, O.inner_map_map, EuclideanSpace.inner_single_left]; simp

/-! ### Time shift -/

theorem wlen_shift {M : ExtMetric (Space d)} (w : Space d → ℝ) {P : ℝ → Space d} {u v : ℝ} (h : IsPath M P u v) (c : ℝ) : wlen M w (fun τ => P (τ + c)) (u - c) (v - c) = wlen M w P u v := by
  have h' : IsPath M (fun τ => P (τ + c)) (u - c) (v - c) := C3.isPath_shift h c
  rw [wlen, wlen, dite_eq_left h, dite_eq_left h', NonposCharge.arcIntegral, NonposCharge.arcIntegral]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (-c)).toMeasurableEquiv
  have he : ∀ τ, e τ = τ - c := fun _ => rfl
  have hν : curveArclengthMeasure (M.pt ∘ fun τ => P (τ + c)) h'.curve.1 h'.curve.2 h'.finite = (curveArclengthMeasure (M.pt ∘ P) h.curve.1 h.curve.2 h.finite).map e := by
    have : IsFiniteMeasure (curveArclengthMeasure (M.pt ∘ fun τ => P (τ + c)) h'.curve.1 h'.curve.2 h'.finite) := ⟨(curveArclengthMeasure_univ _ _ _ _).trans_lt (lt_top_iff_ne_top.2 h'.finite)⟩
    refine Measure.ext_of_Ioc _ _ fun s t _ => ?_
    have hpre : e ⁻¹' Ioc s t = Ioc (s + c) (t + c) := by
      ext τ; simp only [mem_preimage, he, mem_Ioc, lt_sub_iff_add_lt, sub_le_iff_le_add]
    rw [e.map_apply, hpre]
    refine (arcM_Ioc _ _ _ s t).trans (Eq.trans ?_ (arcM_Ioc h.curve.1 h.curve.2 h.finite (s + c) (t + c)).symm)
    have e1 : max (s + c) u = max s (u - c) + c := by rw [max_add_add_right s (u - c) c |>.symm, sub_add_cancel]
    have e2 : min (t + c) v = min t (v - c) + c := by rw [min_add_add_right t (v - c) c |>.symm, sub_add_cancel]
    rw [e1, e2]
    simp only [add_le_add_iff_right]
    split_ifs
    · rfl
    · have h2 := A7.len_shift M P c (max s (u - c)) (min t (v - c))
      rw [add_comm c, add_comm c] at h2
      rw [← show M.len P (max s (u - c) + c) (min t (v - c) + c) = curveLength (M.pt ∘ P) (max s (u - c) + c) (min t (v - c) + c) from rfl, ← h2]
      simp only [add_comm c]; rfl
  rw [hν, MeasureTheory.lintegral_map_equiv]
  simp only [he, sub_add_cancel]

/-! ### The weight at a given depth -/

theorem weight_depth [NeZero d] {w : Space d → ℝ} {p : ℝ} {Pl : Set (Space d)} (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hp : 0 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℝ) (y : Space d), 0 < n → ‖y‖ ≤ 1 - n⁻¹ → w y ≤ C * n ^ p := by
  obtain ⟨C, hC, h⟩ := A6.weight_le Metric.isOpen_ball Metric.isBounded_ball hw hp
  refine ⟨C, hC, fun n y hn hy => ?_⟩
  have hi := inv_pos.2 hn
  have hy1 : y ∈ Metric.ball (0 : Space d) 1 := mem_ball_zero_iff.2 (by linarith)
  refine (h y hy1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [A6.clr_ball 0 one_pos hy1, sub_zero]
  have h1 : (1 - ‖y‖) ^ (-p) ≤ n⁻¹ ^ (-p) := Real.rpow_le_rpow_of_nonpos hi (by linarith) (by linarith)
  rwa [Real.inv_rpow hn.le, Real.rpow_neg hn.le, inv_inv] at h1

/-! ### Balls -/

theorem ball_center [NeZero d] {o z : Space d} {r R : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall o r ⊆ Metric.ball z R) : ‖o - z‖ + r ≤ R := by
  by_cases h0 : o - z = 0
  · let e : Space d := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have h1 := h (show o + r • e ∈ Metric.closedBall o r by simp [norm_smul, he, abs_of_nonneg hr])
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm, h0, zero_add, norm_smul, he, mul_one, Real.norm_of_nonneg hr] at h1
    rw [h0, norm_zero, zero_add]; exact h1.le
  · have hn : 0 < ‖o - z‖ := norm_pos_iff.2 h0
    have h1 := h (show o + (r * ‖o - z‖⁻¹) • (o - z) ∈ Metric.closedBall o r by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel_right₀ hn.ne'])
    rw [Metric.mem_ball, dist_eq_norm, show o + (r * ‖o - z‖⁻¹) • (o - z) - z = (1 + r * ‖o - z‖⁻¹) • (o - z) by rw [add_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, inv_mul_cancel_right₀ hn.ne'] at h1
    exact h1.le

end ChargeContinuity.Q2b
