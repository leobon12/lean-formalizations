import SmallParameterAllDim.Conformal.Improve.Det
import SmallParameterAllDim.Conformal.Improve.Defs
import SmallParameterAllDim.Conformal.GoodAnnulus
import ConformalDimension.Inputs.Proper

/-!
# The improvement step from the good annuli (packet C14; [C] Lemma 4.5 and the proof of Prop 4.6)

`mobImprove_of_cover` (C13's coverings by good annuli, one `α ∈ (1/2, 1)`, plus properness
`ConformalDimension.strong_proper`, through the deterministic core `Improve/Det.lean`), `mobImprove_of_smallScale`
(from C9's `MobSmallScaleLE`, at `α = 3/4`) and `mobImprove_holds` (every `d ≥ 2`, `ξ ∈ subcritSet d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 3. The improvement step from the good-annulus coverings -/

/-- `annCl w (α r) r ⊆ A(w, r) = ann w (r/4) (4r)` for `α > 1/4`, `r > 0` -/
theorem annCl_subset_ann_shell {w : Rd d} {α r : ℝ} (hα : 1 / 4 < α) (hr : 0 < r) :
    annCl w (α * r) r ⊆ ann w (r / 4) (4 * r) := fun x hx => by
  have h1 : α * r ≤ ‖x - w‖ := hx.1
  have h2 : ‖x - w‖ ≤ r := hx.2
  exact ⟨by nlinarith, by linarith⟩

/-- **The improvement step from the good-annulus coverings** ([C] Prop 4.6, proof; planar model
`SmallGammaGeodesics.CC.confImprove_of_goodAnnulus_strong`). Hypotheses: a strong assignment with `√(2d) < Q` (for
properness, `ConformalDimension.strong_proper`) and, for one `α ∈ (1/2, 1)` and one `M ≥ 0`, the conclusion of C13's
`mobGoodAnnulus_cover` (the a.s. coverings by half-balls of good annuli `IsMobGoodAnnulus D ϕ α M δ`). Conclusion:
`MobImprove` with `θ = M/(M+1)`. -/
theorem mobImprove_of_cover (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : Real.sqrt (2 * d) < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {α M : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1)
    (hM : 0 ≤ M)
    (hcov : ∀ δ : ℝ, 0 < δ →
      ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
        IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
        (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
        ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → K ⊆ V → ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
          ∃ w ∈ gridPts (sharpMesh n ^ 2 / (10 * d)), ∃ k : ℕ,
            sharpMesh n ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh n ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
            closedBall w (4 * (1 / 2 ^ k)) ⊆ V ∧
            IsMobGoodAnnulus D ϕ α M δ (1 / 2 ^ k) w (h ω) (hbar ω) (f ω)) :
    MobImprove d ξ Q D := by
  refine ⟨M / (M + 1), div_nonneg hM (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
  intro δ hδ C hC ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc hratio
  filter_upwards [hcov δ hδ ϕ σ W V hϕ P h hbar f hh hhb hf hc, hratio,
    ConformalDimension.strong_proper hd hξ hQ hD P h hh, hD.length P h hh.isLGFPlusCont]
    with ω hcv hrat hprop hlen
  have : ProperSpace (D (h ω)).Space := hprop
  have hCp : 0 < improveConst M δ C := by linarith [one_add_le_improveConst hM hC]
  have hα4 : 1 / 4 < α := by linarith
  intro z _ w _
  refine le_mul_internal_of_local (D (h ω)) (E := mobMetric D ϕ V (hbar ω) (f ω))
    (fun a b c => mobMetric_triangle a b c) hCp (fun K hK hKV => ?_) z w
  obtain ⟨κ, hκ, hκV⟩ := hK.exists_cthickening_subset_open hϕ.isOpen_V hKV
  refine local_improve_det (D (h ω)) hlen (fun a b c => mobMetric_triangle a b c) hα hα1 hM hδ.le hC hrat hK hκ
    hκV (fun w r => 0 < r ∧ closedBall w (4 * r) ⊆ V ∧ IsMobGoodAnnulus D ϕ α M δ r w (h ω) (hbar ω) (f ω))
    (fun w r hg => hg.1) ?_ ?_ ?_
  · -- (4.12) in pairwise form
    rintro w r ⟨hr, -, hgood⟩ u hu u' hu' v hv v' hv'
    calc ENNReal.ofReal ((D (h ω)).1 (u, u'))
        ≤ (D (h ω)).internal (ann w (r / 4) (4 * r)) u u' := ContMetric.ofReal_le_internal _ _ _ _
      _ ≤ gaM (D (h ω)) α r w := by
          unfold gaM
          exact le_iSup₂_of_le (f := fun u _ => ⨆ v ∈ sphere w (α * r),
            (D (h ω)).internal (ann w (r / 4) (4 * r)) u v) u hu
            (le_iSup₂_of_le (f := fun v _ => (D (h ω)).internal (ann w (r / 4) (4 * r)) u v) u' hu' le_rfl)
      _ ≤ ENNReal.ofReal M * gaEll (D (h ω)) α r w := hgood.1
      _ ≤ ENNReal.ofReal M * (D (h ω)).internal (ann w (r / 4) (4 * r)) v v' := by
          gcongr
          unfold gaEll setDistIn
          exact iInf₂_le_of_le v hv (iInf₂_le_of_le v' hv' le_rfl)
      _ ≤ ENNReal.ofReal M * (D (h ω)).internal (annCl w (α * r) r) v v' := by
          gcongr
          exact ContMetric.internal_anti _ (annCl_subset_ann_shell hα4 hr) _ _
  · -- (4.13) in multiplicative form
    rintro w r ⟨hr, hball, hgood⟩ u hu v hv
    have hAV : ann w (r / 4) (4 * r) ⊆ V := fun x hx =>
      hball (by rw [mem_closedBall, dist_eq_norm]; exact hx.2.le)
    have hℓ : gaEll (D (h ω)) α r w ≤ (D (h ω)).internal (ann w (r / 4) (4 * r)) u v := by
      unfold gaEll setDistIn
      exact iInf₂_le_of_le u hu (iInf₂_le_of_le v hv le_rfl)
    calc mobMetric D ϕ V (hbar ω) (f ω) u v
        ≤ mobMetric D ϕ (ann w (r / 4) (4 * r)) (hbar ω) (f ω) u v := mobMetric_anti hAV u v
      _ ≤ (D (h ω)).internal (ann w (r / 4) (4 * r)) u v + ENNReal.ofReal δ * gaEll (D (h ω)) α r w :=
          hgood.2 u hu v hv
      _ ≤ (D (h ω)).internal (ann w (r / 4) (4 * r)) u v +
            ENNReal.ofReal δ * (D (h ω)).internal (ann w (r / 4) (4 * r)) u v := by gcongr
      _ = ENNReal.ofReal (1 + δ) * (D (h ω)).internal (ann w (r / 4) (4 * r)) u v := by
          rw [ENNReal.ofReal_add zero_le_one hδ.le, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ ENNReal.ofReal (1 + δ) * (D (h ω)).internal (annCl w (α * r) r) u v := by
          gcongr
          exact ContMetric.internal_anti _ (annCl_subset_ann_shell hα4 hr) _ _
  · -- good balls of radius `≤ ε` around every point of the thickening
    intro ε hε x hx
    have hev := hcv (cthickening κ K) hK.cthickening hκV
    have hsm : ∀ᶠ n : ℕ in atTop, sharpMesh n ≤ ε := sharpMesh_tendsto_zero'.eventually (Iic_mem_nhds hε)
    obtain ⟨n, hn, hn'⟩ := (hev.and hsm).exists
    obtain ⟨w, -, k, -, hk2, hxw, hball, hgood⟩ := hn x hx
    exact ⟨w, 1 / 2 ^ k, ⟨by positivity, hball, hgood⟩, hk2.trans hn', by rw [dist_eq_norm]; exact hxw⟩

/-- **The improvement step from the one-sided small-scale comparison** (C9's `MobSmallScaleLE`), through C13's
`mobGoodAnnulus_cover_of_smallScale` at `α = 3/4`. -/
theorem mobImprove_of_smallScale (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : Real.sqrt (2 * d) < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) :
    MobImprove d ξ Q D := by
  obtain ⟨M, hM, H⟩ := mobGoodAnnulus_cover_of_smallScale hd hD hS (α := 3 / 4) (by norm_num) (by norm_num)
  exact mobImprove_of_cover hd hξ hQ hD (by norm_num) (by norm_num) hM.le H

/-- **The improvement step, every `d ≥ 2`** (`ξ ∈ subcritSet d`, strong assignment at `(ξ, distExp d ξ)`). -/
theorem mobImprove_holds (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobImprove d ξ (distExp d ξ) D :=
  mobImprove_of_smallScale hd hξ.1 hξ.2 hD (mobSmallScaleLE_holds hd hξ hD)

end SmallParameterAllDim.Mob

end
