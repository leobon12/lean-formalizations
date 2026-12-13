import CriticalCase.CD.Rooting.FieldRooting
import ConformalDimension.Rooting.Instance

/-!
# The root constant read through the field split (PLAN-CD-ENDGAME step CCREP, ruling CR29)

Source: CD l. 1168–1172 (the field split "h = X + g") and l. 1182–1188 (the constant `c_x = f_x(0)` of the local Weyl
model at a root); plan `planning/PLAN-CD-ENDGAME.md` (CR28), ruling CR29 of `planning/RULINGS.md`, statement
`planning/reports/P-CD-E-ID.md` §3. Report: `planning/reports/P-CD-E-CCREP.md`.

The constant is the value at `x` of the continuous function `h − 𝔉(F)` (FS's measurable fine limit `fineLim τ F`, read at
the point through `sphereAvg · 0 x`), minus the limit of the centering constants `avg_σ F_{τ_k}` of FS's fine limit:
`rootConst τ x F h = sphereAvg (h − fineLim τ F) 0 x − lim_k ∫ F_{τ_k} dσ`.

* Unrooted (`F = H` the band field, `h = h̄`): almost surely `h̄ − 𝔉(H) = coarse + ⟨h̄, θ⟩ + W(s_∞)` (FS's identification
  `𝔉(H) = (h − coarse) − W(s_∞)` and `sphereAvg_lgfReal_ae_eq_neg_hbar_theta`), and along a refined deterministic
  sequence `τ` the sphere averages `∫ H_{τ_k} dσ = W(s_{τ_k})` converge to `W(s_∞)` (Borel–Cantelli).
* Rooted (`F = H + P^x ζ`, `h = h̄ + ψ_ζ`): rooting commutes with the fine limit (FS's `isFineLim_add_radialProj`), so
  `h − 𝔉(F)` is unchanged, while the sphere average of the radial projection converges to `−cX x ζ`
  (`rc_tendsto_sphere_radialProj`). This produces the extra `cX x ζ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open ConformalDimension.Chaos (bandField hbar)
open CriticalCase.Chaos (radialProj)

variable {d : ℕ}

/-! ## The deterministic functional -/

section Det

/-- The limit along `τ` of the centering constants `∫ F_{τ_k} dσ` of the fine limit (`0` if there is none). -/
def rcAvgLim (τ : ℕ → ℕ) (F : ℝ × Rd d → ℝ) : ℝ :=
  limUnder atTop fun k => ∫ u, sliceV F (τ k) u ∂(unitSphereProb d)

/-- **The root constant**: the value at `x` of `h − 𝔉(F)` minus the limit of the centering constants of `𝔉`. -/
def rootConst (τ : ℕ → ℕ) (x : Rd d) (F : ℝ × Rd d → ℝ) (h : DistRd d) : ℝ :=
  sphereAvg (h - fineLim τ F) 0 x - rcAvgLim τ F

theorem measurable_rcAvgLim (τ : ℕ → ℕ) : Measurable (rcAvgLim (d := d) τ) := by
  have hm : ∀ k, Measurable fun F : ℝ × Rd d → ℝ => ∫ u, sliceV F (τ k) u ∂(unitSphereProb d) := by
    intro k
    have h := measurable_integral_slice (μ := unitSphereProb d) (g := fun _ => (1 : ℝ)) continuous_const
      ((τ k : ℕ) : ℝ)
    simpa only [one_mul] using h
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun k (F : ℝ × Rd d → ℝ) => ∫ u, sliceV F (τ k) u ∂(unitSphereProb d))
    fun k => (hm k).stronglyMeasurable).measurable

theorem measurable_rootConst (τ : ℕ → ℕ) :
    Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => rootConst τ p.1 p.2.1 p.2.2 := by
  have h1 : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => (p.2.2 - fineLim τ p.2.1, (0 : ℝ), p.1) :=
    (measurable_snd.snd.sub ((measurable_fineLim τ).comp measurable_snd.fst)).prodMk
      (measurable_const.prodMk measurable_fst)
  exact (measurable_sphereAvg.comp h1).sub ((measurable_rcAvgLim τ).comp measurable_snd.fst)

/-- The value at a point of a continuous function plus a constant. -/
theorem rc_sphereAvg_zero_addConst (hd : 1 ≤ d) (f : C(Rd d, ℝ)) (c : ℝ) (x : Rd d) :
    sphereAvg (addConst (ofCont f) c) 0 x = f x + c := by
  have := isProbabilityMeasure_unitSphereProb hd
  rw [addConst_def, ← ofCont_add, sphereAvg_ofCont]
  simp

/-- A fine limit along `τ` is a fine limit along every subsequence `τ ∘ σ`. -/
theorem rc_isFineLim_comp {τ σ : ℕ → ℕ} {F : ℝ × Rd d → ℝ} {T : DistRd d} (h : IsFineLim τ F T)
    (hσ : Tendsto σ atTop atTop) : IsFineLim (τ ∘ σ) F T :=
  fun j => (h j).comp hσ

variable [NeZero d]

/-- The sphere average of the radial projection of a continuous `ζ` of linear growth converges to `−cX x ζ`. -/
theorem rc_tendsto_sphere_radialProj (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    Tendsto (fun t : ℝ => ∫ u, radialProj x u ζ t ∂(unitSphereProb d)) atTop (𝓝 (-cX x ζ)) := by
  have hlim : Tendsto (fun t : ℝ => sphKk x t * ζ t - ∫ u in (0 : ℝ)..t, sphD x u * ζ u) atTop
      (𝓝 (0 - cX x ζ)) :=
    (fs_tendsto_sphKk_mul hd x hζg).sub
      (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_sphD_mul hd x hζ hζg) tendsto_id)
  rw [← zero_sub]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e2 : (fun u => radialProj x u ζ t) = fun u =>
      CriticalCase.Chaos.Rooting.kap t (u - x) * ζ t - ∫ s in (0 : ℝ)..t, kDer (u - x) s * ζ s :=
    funext fun u => fs_radialProj_eq x u ζ ht
  rw [e2, integral_sub ((integrable_unitSphereProb_of_continuous (fs_continuous_kap_sub x t)).mul_const _)
      (integrable_unitSphereProb_of_continuous (fs_continuous_innerI x hζ t)),
    integral_mul_const, fs_integral_sphere_inner x hζ hζg ht.le]
  rfl

end Det

/-! ## The band field and the rooted band field -/

section Prob

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- Almost surely `h̄ − 𝔉(H)`, with FS's identification `𝔉(H) = fsT`, is the coarse field plus
`⟨h̄, θ⟩ + W(s_∞)`. -/
theorem rc_ae_hbar_sub_fsT (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, hbar P W ω - fsT P W ω =
      addConst (ofCont (ConformalDimension.Rooting.coarseC P W ω)) (hbar P W ω (theta d) + W (fsSinf d) ω) := by
  filter_upwards [ConformalDimension.Rooting.sphereAvg_lgfReal_ae_eq_neg_hbar_theta hW] with ω hω
  ext φ
  rw [addConst_apply, ofCont_apply]
  show hbar P W ω φ - fsT P W ω φ = _
  rw [ConformalDimension.Chaos.hbar_apply ω φ, hω, fsT, addConst_apply]
  show _ - ((Field.lgfReal P W ω φ - ofCont (ConformalDimension.Rooting.coarseC P W ω) φ) + _) = _
  rw [ofCont_apply]
  ring

/-- A deterministic sequence of times along which, almost surely, the band field has fine limit `fsT` **and** its
sphere averages converge to `W(s_∞)`. -/
theorem rc_exists_seq (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∀ᵐ ω ∂P,
      IsFineLim τ (fun p => bandField P W p.1 p.2 ω) (fsT P W ω) ∧
      Tendsto (fun k => ∫ u, bandField P W (τ k) u ω ∂(unitSphereProb d)) atTop (𝓝 (W (fsSinf d) ω)) := by
  obtain ⟨τ₀, hτ₀, hfine⟩ := fs_exists_fineSeq hd hW
  have he : Tendsto (fun n => ‖fsSt (d := d) ((τ₀ n : ℕ) : ℝ) - fsSinf d‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 ((fs_tendsto_fsSt hd).comp hτ₀)).pow 2
    simpa using h
  obtain ⟨σ, hσk, hσ⟩ := fs_exists_diag (fun _ n => ‖fsSt (d := d) ((τ₀ n : ℕ) : ℝ) - fsSinf d‖ ^ 2)
    (fun _ => he)
  have hσt : Tendsto σ atTop atTop := tendsto_atTop_mono hσk tendsto_id
  refine ⟨τ₀ ∘ σ, hτ₀.comp hσt, ?_⟩
  have h1 := fs_ae_tendsto_wn hW (P := P) (v := fun k => fsSt (d := d) ((τ₀ (σ k) : ℕ) : ℝ)) (hσ (0, 0))
  have h2 : ∀ᵐ ω ∂P, ∀ k, ∫ u, bandField P W ((τ₀ (σ k) : ℕ) : ℝ) u ω ∂(unitSphereProb d) =
      W (fsSt ((τ₀ (σ k) : ℕ) : ℝ)) ω :=
    ae_all_iff.2 fun k => fs_ae_integral_sphere hd hW _
  filter_upwards [hfine, h1, h2] with ω hω1 hω2 hω3
  exact ⟨rc_isFineLim_comp hω1 hσt, hω2.congr fun k => (hω3 k).symm⟩

/-- **STEP CCREP** (ruling CR29; ID's report §3): the constant of the root sampler, read through CD's field split. -/
theorem exists_rootConst [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    ∃ cc₀ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ,
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc₀ p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, ∀ x, cc₀ x (fun p => bandField P W p.1 p.2 ω) (hbar P W ω) =
        Rooting.coarsePt P W x ω + hbar P W ω (HigherDimLQGMetric.theta d)) ∧
      ∀ {L : ℝ}, 0 < L → ∀ {Q}, CriticalCase.Prob.IsQL L Q → ∀ᵐ x ∂volume, ∀ᵐ q ∂(P.prod Q),
        cc₀ x (rootedBand P W x q) (rootedField P W x q) =
          Rooting.coarsePt P W x q.1 + hbar P W q.1 (HigherDimLQGMetric.theta d) + cX x (rootPath P W x q) := by
  obtain ⟨τ, hτ, hgood⟩ := rc_exists_seq hd hW
  have hdiff := rc_ae_hbar_sub_fsT hW
  have hd1 : 1 ≤ d := by omega
  refine ⟨rootConst τ, measurable_rootConst τ, ?_, ?_⟩
  · filter_upwards [hgood, hdiff] with ω h1 h2
    intro x
    have hA : rcAvgLim τ (fun p => bandField P W p.1 p.2 ω) = W (fsSinf d) ω := by
      unfold rcAvgLim
      refine Tendsto.limUnder_eq (h1.2.congr fun k => ?_)
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      exact (sliceV_of_continuous (F := fun p => bandField P W p.1 p.2 ω)
        (CriticalCase.Chaos.continuous_bandPathFun ω _) u).symm
    rw [rootConst, h1.1.fineLim_eq, h2, rc_sphereAvg_zero_addConst hd1, hA,
      ConformalDimension.Rooting.coarseC_apply]
    ring
  · intro L hL Q hQ
    have hQp : IsProbabilityMeasure Q := hQ.1
    refine ae_of_all _ fun x => ?_
    filter_upwards [ae_prod_of_ae_fst (ν := Q) hgood, ae_prod_of_ae_fst (ν := Q) hdiff,
      rlw_ae_rootPath_linGrowth hW hL hQ x] with q h1 h2 h3
    have hζ := rlw_continuous_rootPath P W x q
    have hR : IsFineLim τ (rootedBand P W x q)
        (fsT P W q.1 + GMCTilings.distOfFun (rootFieldDens x (rootPath P W x q))) := by
      rw [fs_rootedBand_eq]
      exact isFineLim_add_radialProj hd hτ (fun t => CriticalCase.Chaos.continuous_bandPathFun q.1 t) h1.1 x hζ h3
    have hF : rootedField P W x q - fineLim τ (rootedBand P W x q) = hbar P W q.1 - fsT P W q.1 := by
      rw [hR.fineLim_eq, rootedField]; abel
    have hsl : ∀ t : ℝ, 0 < t → ∫ u, sliceV (rootedBand P W x q) t u ∂(unitSphereProb d) =
        (∫ u, bandField P W t u q.1 ∂(unitSphereProb d)) +
          ∫ u, radialProj x u (rootPath P W x q) t ∂(unitSphereProb d) := by
      intro t ht
      have hc1 : Continuous fun y => bandField P W t y q.1 := CriticalCase.Chaos.continuous_bandPathFun q.1 t
      have hc2 := fs_continuous_radialProj x hζ ht
      have e : ∀ u, sliceV (rootedBand P W x q) t u =
          bandField P W t u q.1 + radialProj x u (rootPath P W x q) t := by
        intro u
        rw [fs_rootedBand_eq]
        exact sliceV_of_continuous
          (F := fun p => bandField P W p.1 p.2 q.1 + radialProj x p.2 (rootPath P W x q) p.1) (hc1.add hc2) u
      simp_rw [e]
      exact integral_add (integrable_unitSphereProb_of_continuous hc1)
        (integrable_unitSphereProb_of_continuous hc2)
    have hτ' : Tendsto (fun k => ((τ k : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hτ
    have hA : rcAvgLim τ (rootedBand P W x q) = W (fsSinf d) q.1 - cX x (rootPath P W x q) := by
      unfold rcAvgLim
      refine Tendsto.limUnder_eq ?_
      have hlim := h1.2.add ((rc_tendsto_sphere_radialProj hd x hζ h3).comp hτ')
      rw [sub_eq_add_neg]
      refine hlim.congr' ?_
      filter_upwards [hτ'.eventually (eventually_gt_atTop 0)] with k hk
      exact (hsl _ hk).symm
    rw [rootConst, hF, h2, rc_sphereAvg_zero_addConst hd1, hA, ConformalDimension.Rooting.coarseC_apply]
    ring

end Prob

end CriticalCase.CD.Rooting
