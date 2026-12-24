import AlmostSureLFPP.LocCore

/-!
# Step J19 (a): recovery near a curve, `main_a : Skel.StJ19a d`

A near-minimal curve of `e^{ψ f_i}T_n` between recovery points of the ends of `P`; the weight `f_i` of `exists_weight` for `K = tr P` keeps it near `P`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open LQGMetric.MetricGeometry
open Metric (infDist)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Loc
open AlmostSureLFPP.Skel
variable {d : ℕ}

theorem mem_cbox_of_dist {x y : Space d} {r : ℝ} (h : dist x y ≤ r) : x ∈ cbox y r := fun i =>
  (show |x i - y i| ≤ dist x y by rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) i).trans h

/-- a curve of length close to the distance -/
theorem exists_curve_lt {D : ExtMetric (Space d)} (hD : D.IsLength) {x y : Space d} {c : ℝ≥0∞} (h : D (x, y) < c) :
    ∃ (l : ℝ) (P : ℝ → Space d), D.IsCurve P 0 l ∧ P 0 = x ∧ P l = y ∧ D.len P 0 l < c := by
  have h' : NonposCharge.intDist D univ x y < c := by
    have h1 := hD x y
    have h2 : D.pt '' univ = univ := image_univ_of_surjective fun z => ⟨D.val z, rfl⟩
    rw [NonposCharge.intDist, h2, h1]; exact h
  obtain ⟨l, P, hl, -, h0, h1, h2, h3⟩ := exists_unit_path h'
  have hlip : LipschitzOnWith 1 (D.pt ∘ P) (Icc 0 l) := fun s hs t ht => by
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]; exact h3 s hs t ht
  exact ⟨l, P, ⟨hl, hlip.continuousOn⟩, h0, h1, (len_le_of_lip hlip).trans_lt (by rwa [sub_zero])⟩

theorem main_a (d : ℕ) : StJ19a d := by
  intro _ ψ C f D φ hLim P a b ρ η hρ hη hP
  obtain ⟨E, hE, hcomp⟩ := hLim.lim
  have hψ := hLim.pos
  have hC : 0 < C := zero_lt_one.trans_le hLim.one_le
  have hPc : ContinuousOn P (Icc a b) := hLim.cont P a b hP.curve hP.finite
  have hab := hP.curve.1
  set K : Set (Space d) := tr P a b with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hPc
  have haK : P a ∈ K := mem_image_of_mem _ (left_mem_Icc.2 hab)
  have hbK : P b ∈ K := mem_image_of_mem _ (right_mem_Icc.2 hab)
  set ℓ := (D.toExtMetric.len P a b).toReal with hℓ
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hℓe : D.toExtMetric.len P a b = ENNReal.ofReal ℓ := (ENNReal.ofReal_toReal hP.finite).symm
  -- the error `u = ψ δ`
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ, 0 < u ∧ Real.exp u * (Real.exp u * (C * ℓ) + η / 2) < C * ℓ + η := by
    have hc : Tendsto (fun u : ℝ => Real.exp u * (Real.exp u * (C * ℓ) + η / 2)) (𝓝[>] 0) (𝓝 (Real.exp 0 * (Real.exp 0 * (C * ℓ) + η / 2))) :=
      ((by fun_prop : Continuous fun u : ℝ => Real.exp u * (Real.exp u * (C * ℓ) + η / 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := hc.eventually (gt_mem_nhds (show Real.exp 0 * (Real.exp 0 * (C * ℓ) + η / 2) < C * ℓ + η by rw [Real.exp_zero]; linarith))
    obtain ⟨u, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨u, h3, h2⟩
  set B : ℝ := Real.exp u * (C * ℓ) + η / 2 with hB
  have hB0 : 0 < B := by positivity
  have hψu : ψ * (u / ψ) = u := mul_div_cancel₀ _ hψ.ne'
  obtain ⟨i, hi1, hi2, -, hi4⟩ := exists_weight hψ hLim.dir D hLim.cont hK ⟨_, haK⟩ (r := ρ / 3) (η := u / ψ) (by positivity) (by positivity) (C * (B + 1))
  have h3 : 3 * (ρ / 3) = ρ := by ring
  rw [h3] at hi2 hi4
  -- the ends
  have hEP : E i (P a, P b) < ENNReal.ofReal B := by
    have h1 : expWeight ψ (f i) D (P a, P b) ≤ ENNReal.ofReal (Real.exp u) * ENNReal.ofReal ℓ := by
      rw [← hℓe]
      refine (weyl_le _ _ hP.curve hP.finite).trans (Bind.arcIntegral_le _ _ fun t ht => Real.exp_le_exp.2 ?_)
      have h2 := (abs_le.1 (hi1 (P t) (by rw [Metric.infDist_zero_of_mem (mem_image_of_mem P ht)]; positivity))).2
      calc ψ * f i (P t) ≤ ψ * (u / ψ) := by gcongr
        _ = u := hψu
    refine ((hcomp i _).2.trans (mul_le_mul_right h1 _)).trans_lt ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hB0).2 (by rw [hB]; linarith [mul_left_comm C (Real.exp u) ℓ])
  obtain ⟨p, hp, hEp⟩ := Appendix.EpigraphFun.recovery_of_tendsto (hE i) (P a, P b)
  have hpa : Tendsto (fun n => (p n).1) atTop (𝓝 (P a)) := (continuous_fst.tendsto _).comp hp
  have hpb : Tendsto (fun n => (p n).2) atTop (𝓝 (P b)) := (continuous_snd.tendsto _).comp hp
  -- the layer
  have hlay : ∀ᶠ n in atTop, ∀ q ∈ {x | infDist x K ≤ 2 * (ρ / 3)} ×ˢ ({y | infDist y K ≤ ρ} ∩ {y | ρ ≤ infDist y K}), ENNReal.ofReal B < pathMet ψ (φ n + f i) q := by
    refine eventually_gt (hE i) ((isCompact_infDist_le hK ⟨_, haK⟩ _).prod ((isCompact_infDist_le hK ⟨_, haK⟩ _).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt K)))) ?_
    rintro ⟨x, y⟩ ⟨hx, -, hy⟩
    have h1 := (mul_le_mul_right (hi4 x y hx hy) (ENNReal.ofReal C⁻¹)).trans (hcomp i (x, y)).1
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hC.ne'] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one B)).trans_le h1
  filter_upwards [hlay, hEp.eventually (gt_mem_nhds hEP), hpa.eventually (Metric.closedBall_mem_nhds _ (show 0 < ρ / 3 by positivity)), hpb.eventually (Metric.closedBall_mem_nhds _ hρ)] with n h1 h2 h4 h5
  obtain ⟨l, Q, hQ, hQ0, hQl, hQlen⟩ := exists_curve_lt (pathMet_isLength ψ (φ n + f i)) h2
  have hQc := ((pathMet_isCurve_iff _ _ _ _ _).1 hQ).2
  have hstart : infDist (Q 0) K ≤ 2 * (ρ / 3) := by
    refine (Metric.infDist_le_dist_of_mem haK).trans ?_
    rw [hQ0]; exact (Metric.mem_closedBall.1 h4).trans (by linarith)
  have hin : ∀ t ∈ Icc 0 l, infDist (Q t) K ≤ ρ := fun t ht => le_of_not_gt fun h6 => by
    obtain ⟨w, hw, hwρ⟩ := intermediate_value_Icc ht.1 ((Metric.continuous_infDist_pt K).comp_continuousOn (hQc.mono (Icc_subset_Icc le_rfl ht.2))) (show ρ ∈ Icc _ _ from ⟨hstart.trans (by linarith), h6.le⟩)
    have h7 := h1 (Q 0, Q w) ⟨hstart, hwρ.le, hwρ.ge⟩
    have h8 := ((pathMet ψ (φ n + f i)).le_len Q hw.1).trans (Bind.len_mono _ Q le_rfl (hw.2.trans ht.2))
    exact (h7.trans_le h8).not_ge hQlen.le
  refine ⟨Q, 0, l, isCurve_congr hQ, ?_, ?_, ?_, ?_⟩
  · rw [hQ0]; exact mem_cbox_of_dist ((Metric.mem_closedBall.1 h4).trans (by linarith))
  · rw [hQl]; exact mem_cbox_of_dist (Metric.mem_closedBall.1 h5)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hy, h⟩ := hK.exists_infDist_eq_dist ⟨_, haK⟩ (Q t)
    exact ⟨y, hy, mem_cbox_of_dist (h ▸ hin t ht)⟩
  · refine (len_le_add hψ.le (φ n) (f i) hQ (c := u / ψ) fun t ht => hi2 _ (hin t ht)).trans ?_
    rw [hψu, hℓe, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (by positivity) hη.le]
    calc _ ≤ ENNReal.ofReal (Real.exp u) * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (Real.exp u * B) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hu'.le

end AlmostSureLFPP.Loc
