import NonposCharge.Proofs.S14AxPath
/-!
# (M1) for one realization gives `NonposCharge.IsLocallyRegular`

So all theorems of `NonposCharge` about locally regular metrics (compact constraints, minimizers, weights) apply to every metric with (M1), for every `d` and without any growth of balls.
The proof is the one of `NonposCharge.Proofs.isLocallyRegular_of_shells`, with the continuity of finite rectifiable curves as a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal
namespace StrongConfluence.Lm2
variable {d : ℕ}
/-- (M1), one realization: lsc separating length metric whose finite rectifiable curves are Euclidean continuous => `IsLocallyRegular`. Every `d`, no growth. -/
theorem isLocallyRegular_of_curves (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength)
    (hcurve : ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b → D.toExtMetric.len P a b ≠ ∞ → ContinuousOn P (Icc a b)) :
    IsLocallyRegular D.toExtMetric where
  isLength := hlen
  lsc_below V _ := by
    refine ⟨1, one_pos, fun x y x₀ y₀ _ _ _ _ hx hy _ => ?_⟩
    have h1 : Tendsto (fun n => (x n, y n)) atTop (𝓝 (x₀, y₀)) := hx.prodMk_nhds hy
    exact (lowerSemicontinuousAt_iff_le_liminf.1 (D.lowerSemicontinuous (x₀, y₀))).trans (liminf_le_liminf_of_le h1)
  escape_pos V hV ϱ hϱ := by
    have hw : ∀ x y, D (x, y) = weyl D.toExtMetric (fun _ => (1 : ℝ)) (x, y) := fun x y => by
      rw [weyl_const _ hlen one_pos, ENNReal.ofReal_one, one_mul]; rfl
    let g : Space d × (Fin d → ℝ) → Space d × Space d := fun q => (q.1, q.1 + WithLp.toLp 2 q.2)
    have hg : Continuous g := continuous_fst.prodMk (continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    have hS : IsCompact (g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ)) := (hV.prod (isCompact_sphere _ _)).image hg
    refine (iInf_compact_pos D hS ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    · rintro _ ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ h
      have h1 : x = x + WithLp.toLp 2 u := h
      have h2 : WithLp.toLp 2 u = (0 : Space d) := by simpa using h1.symm
      have h3 : u = 0 := congrArg WithLp.ofLp h2
      rw [mem_sphere_zero_iff_norm, h3, norm_zero] at hu
      exact hϱ.ne hu
    · change _ ≤ D (x, y)
      rw [hw]
      refine le_weyl fun P a b hP hL ha hb => ?_
      simp only at ha hb
      have hc := hcurve P a b hP hL
      let r : ℝ → ℝ := fun t => ‖WithLp.ofLp (P t) - WithLp.ofLp x‖
      have hr : ContinuousOn r (Icc a b) :=
        (((PiLp.continuous_ofLp 2 _).comp_continuousOn hc).sub continuousOn_const).norm
      have hra : r a = 0 := by simp only [r, ha, sub_self, norm_zero]
      have hrb : ϱ ≤ r b := by
        by_contra h
        refine hy fun i => ?_
        have h1 := norm_le_pi_norm (WithLp.ofLp (P b) - WithLp.ofLp x) i
        rw [hb] at h1
        exact h1.trans_lt (hb ▸ not_le.1 h)
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hP.1 hr ⟨hra.le.trans hϱ.le, hrb⟩
      have hmem : (x, P t) ∈ g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ) := by
        refine ⟨(x, WithLp.ofLp (P t) - WithLp.ofLp x), ⟨hx, mem_sphere_zero_iff_norm.2 hrt⟩, Prod.ext rfl ?_⟩
        change x + WithLp.toLp 2 (WithLp.ofLp (P t) - WithLp.ofLp x) = P t
        rw [WithLp.toLp_sub]; simp
      refine (iInf₂_le (x, P t) hmem).trans ?_
      rw [hw, ← ha]
      exact weyl_le_sub D.toExtMetric _ hP hL le_rfl ht.1 ht.2
end StrongConfluence.Lm2
