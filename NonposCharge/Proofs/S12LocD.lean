import NonposCharge.Proofs.S10Cmp
import NonposCharge.Proofs.S09StaMark

/-!
# Theorem 12.4 (`thm:localconv`), fourth part: limits in new coordinates

`famMet_scale`: let `D_n`, `D'_n` be sequences of metrics with the properties `Good` whose families converge to `M`, `M'`. If `D_n(rx,ry) = c_n (e^{g_n} · D'_n)(x,y)`, `g_n → g` and `c_n → c`, then the same
relation holds for the metrics `inf_F M^F` and `inf_F M'^F`. This is the inequality in both directions in Step 2 of the proof, with approximating points instead of polycubes `F`, `F₂`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Loc12
open S10Loc

variable {d : ℕ}

theorem good_comp {D : ℕ → ExtMetric (Space d)} (h : Good D) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Good (D ∘ φ) where
  reg n := h.reg (φ n)
  esc V hV ϱ hϱ := by
    obtain ⟨δ, hδ, h1⟩ := h.esc V hV ϱ hϱ
    exact ⟨δ, hδ, fun n => h1 (φ n)⟩
  spl V hV y r ε hr hε := by
    obtain ⟨η, hη, h1⟩ := h.spl V hV y r ε hr hε
    exact ⟨η, hη, hφ.eventually h1⟩

/-- Approximability in new coordinates. -/
theorem apr_scale {D : ℕ → ExtMetric (Space d)} {r : PosReal} {G : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : Apr D G (affE r 0 x) (affE r 0 y) c) :
    Apr (fun n => affMet 1 r 0 (D n)) ((affE r 0).symm '' G) x y c := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  have hc : Continuous (affE (d := d) r 0).symm := by
    change Continuous fun y : Space d => (r : ℝ)⁻¹ • (y - 0)
    fun_prop
  refine ⟨fun n => (affE r 0).symm (u n), fun n => (affE r 0).symm (v n), ?_, ?_, fun c' hc' => (h c' hc').mono fun n hn => ?_⟩
  · simpa [Function.comp_def] using (hc.tendsto _).comp hu
  · simpa [Function.comp_def] using (hc.tendsto _).comp hv
  · rw [affMet_intDist]
    simpa [image_image] using hn

theorem apr_unscale {D : ℕ → ExtMetric (Space d)} {r : PosReal} {G : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : Apr (fun n => affMet 1 r 0 (D n)) G x y c) :
    Apr D (affE r 0 '' G) (affE r 0 x) (affE r 0 y) c := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  have hc : Continuous (affE (d := d) r 0) := by
    change Continuous fun y : Space d => 0 + (r : ℝ) • y
    fun_prop
  refine ⟨fun n => affE r 0 (u n), fun n => affE r 0 (v n), (hc.tendsto _).comp hu, (hc.tendsto _).comp hv, fun c' hc' => (h c' hc').mono fun n hn => ?_⟩
  beta_reduce at hn
  rw [affMet_intDist] at hn
  simpa using hn

/-- The relation without weights. -/
theorem famMet_affMet {D E : ℕ → ExtMetric (Space d)} (hD : Good D) (hE : Good E) {M N : FamLSC d} (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F)))
    (hN : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (N F))) {r : PosReal} (h : ∀ n, E n = affMet 1 r 0 (D n)) : famMet N = affMet 1 r 0 (famMet M) := by
  have e : E = fun n => affMet 1 r 0 (D n) := funext h
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  have e1 : affMet 1 r 0 (famMet M) (x, y) = famMet M (affE r 0 x, affE r 0 y) := by
    rw [affMet_apply]; simp [affE]
  rw [e1, hE.famMet_eq hN, hD.famMet_eq hM]
  refine le_antisymm (le_iInf fun F => ?_) (le_iInf fun F => ?_)
  · rcases eq_top_or_lt_top (ev M F (affE r 0 x) (affE r 0 y)) with h1 | h1
    · rw [h1]; exact le_top
    have h2 := apr_scale (apr_ev hD.reg hM h1)
    rw [← e] at h2
    have hc : Continuous (affE (d := d) r 0).symm := by
      change Continuous fun y : Space d => (r : ℝ)⁻¹ • (y - 0)
      fun_prop
    obtain ⟨m, hm⟩ := exists_bigPoly ((NonposCharge.Proofs.isCompact_polycube F).image hc)
    exact (iInf_le _ (bigPoly d m)).trans (ev_le hE.reg hN (h2.mono hm le_rfl))
  · rcases eq_top_or_lt_top (ev N F x y) with h1 | h1
    · rw [h1]; exact le_top
    have h2 := apr_ev hE.reg hN h1
    rw [e] at h2
    have hc : Continuous (affE (d := d) r 0) := by
      change Continuous fun y : Space d => 0 + (r : ℝ) • y
      fun_prop
    obtain ⟨m, hm⟩ := exists_bigPoly ((NonposCharge.Proofs.isCompact_polycube F).image hc)
    exact (iInf_le _ (bigPoly d m)).trans (ev_le hD.reg hM ((apr_unscale h2).mono hm le_rfl))

/-- `e^{g + log c} · D = c (e^g · D)`. -/
theorem weyl_const_mul {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (g : C(Space d, ℝ)) (c : PosReal) :
    weylMet D (ew (g + ContinuousMap.const _ (Real.log c))) = smulMet c (weylMet D (ew g)) := by
  have h := Sys.weyl_add_const hD 1 (Real.log c) g.continuous
  have e : expPos (1 * Real.log c) = c := Subtype.ext (by change Real.exp (1 * Real.log c) = c; rw [one_mul, Real.exp_log c.2])
  rw [e] at h
  simp only [one_mul] at h
  exact h

/-- **The relation (12.6) for limits.** -/
theorem famMet_scale {D D' : ℕ → ExtMetric (Space d)} (hD : Good D) (hD' : Good D') {M M' : FamLSC d} (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F)))
    (hM' : ∀ F, Tendsto (fun n => (D' n).fam F) atTop (𝓝 (M' F))) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀))
    {c : ℕ → PosReal} {c₀ : PosReal} (hc : Tendsto c atTop (𝓝 c₀)) {r : PosReal}
    (h : ∀ n, affMet 1 r 0 (D n) = smulMet (c n) (weylMet (D' n) (ew (g n)))) :
    affMet 1 r 0 (famMet M) = smulMet c₀ (weylMet (famMet M') (ew g₀)) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  let f : ℕ → C(Space d, ℝ) := fun n => g n + ContinuousMap.const _ (Real.log (c n))
  have hf : Tendsto f atTop (𝓝 (g₀ + ContinuousMap.const _ (Real.log c₀))) := by
    refine hg.add ((ContinuousMap.continuous_const'.tendsto _).comp ?_)
    exact (Real.continuousAt_log c₀.2.ne').tendsto.comp ((continuous_subtype_val.tendsto _).comp hc)
  have hE := hD'.weyl hf
  obtain ⟨N, φ, hφ, hN⟩ := CompactSpace.tendsto_subseq fun n => (weylMet (D' n) (ew (f n))).fam
  have hN' := tendsto_pi_nhds.1 hN
  have h1 := famMet_affMet (good_comp hD hφ.tendsto_atTop) (good_comp hE hφ.tendsto_atTop) (fun F => (hM F).comp hφ.tendsto_atTop) hN'
    (r := r) fun n => by
      change weylMet (D' (φ n)) (ew (f (φ n))) = _
      rw [weyl_const_mul (hD'.reg _), ← h]; rfl
  have h2 := (good_comp hD' hφ.tendsto_atTop).famMet_weyl (fun F => (hM' F).comp hφ.tendsto_atTop) (hf.comp hφ.tendsto_atTop) hN'
  rw [← h1, h2, weyl_const_mul (hD'.isLocallyRegular hM')]

end NonposCharge.Proofs.Loc12
