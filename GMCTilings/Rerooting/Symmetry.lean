import GMCTilings.Rerooting.ClockR
import GMCTilings.Clock.Energy

/-!
# The two-point measure and its symmetry (block F)

The Campbell formula says that `𝔐₂ = 𝕄(dg, dw) dF_{g,w}(s)` is
`bmR(dw) ds |w_s|^{-α²} 𝔏(dg₁) δ_{(g₁ - α log|· - w_s| - α log|·|, w, s)}`,
where `𝔏` is translation invariant. `symm_twoPointLint`: this expression is invariant under `(g, w, s) ↦ (g(w_s + ·), w_{s+·} - w_s, -s)`, by the translation invariance of `𝔏`, the stationarity of `bmR`, and `s ↦ -s`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `-α log|· - z|`, as a distribution. -/
noncomputable def logD (α : ℝ) (z : Euc d) : DistRd d := distOfFun (logIns α z)

/-- The translation of the insertion. -/
theorem affineComp_logD (hd : 1 ≤ d) (α : ℝ) (y z : Euc d) : affineComp 1 z (logD α y) = logD α (y - z) := by
  ext φ
  have hl := locallyIntegrable_logIns (d := d) hd α y
  have hl0 := locallyIntegrable_logIns (d := d) hd α (y - z)
  unfold logD
  rw [affineComp_one_apply, distOfFun_apply hl, distOfFun_apply hl0]
  have hpull : ∀ x : Euc d, testAffinePull 1 z φ x = φ (x - z) := fun x => by
    rw [testAffinePull_apply one_ne_zero]
    simp
  have e : ∀ x : Euc d, testAffinePull 1 z φ x * logIns α y x = (fun v => φ v * logIns α (y - z) v) (x - z) := fun x => by
    simp [hpull, logIns, sub_sub_sub_cancel_right]
  simp_rw [e]
  exact integral_sub_right_eq_self (fun v => φ v * logIns α (y - z) v) z

/-- The pairing of the insertion is continuous in the point. -/
theorem continuous_logD_apply (hd : 1 ≤ d) (α : ℝ) (φ : TestRd d) : Continuous fun z : Euc d => logD α z φ := by
  have e : (fun z : Euc d => logD α z φ) = fun z => α * markovLogPot φ z := by
    funext z
    unfold logD markovLogPot
    rw [distOfFun_apply (locallyIntegrable_logIns hd α z), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [logIns]
    rw [norm_sub_rev]
    ring
  rw [e]
  exact continuous_const.mul (continuous_markovLogPot hd φ)

theorem measurable_add_logD (hd : 1 ≤ d) (α : ℝ) : Measurable fun p : DistRd d × Euc d => p.1 + logD α p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun p : DistRd d × Euc d => p.1 φ + logD α p.2 φ
  exact ((measurable_distOn_apply φ).comp measurable_fst).add ((continuous_logD_apply hd α φ).measurable.comp measurable_snd)

variable {α : ℝ}

/-- The field with two insertions. -/
noncomputable def twoIns (α : ℝ) (g₁ : DistRd d) (z : Euc d) : DistRd d := g₁ + logD α z + logD α 0

theorem measurable_twoIns (hd : 1 ≤ d) (α : ℝ) : Measurable fun p : DistRd d × Euc d => twoIns α p.1 p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun p : DistRd d × Euc d => p.1 φ + logD α p.2 φ + logD α 0 φ
  exact (((measurable_distOn_apply φ).comp measurable_fst).add ((continuous_logD_apply hd α φ).measurable.comp measurable_snd)).add_const _

/-- The rerooting at time `s` of a field with two insertions. -/
theorem affineComp_twoIns (hd : 1 ≤ d) (α : ℝ) (g₁ : DistRd d) (z : Euc d) :
    affineComp 1 z (twoIns α g₁ z) = twoIns α (affineComp 1 z g₁) (-z) := by
  unfold twoIns
  rw [affineComp_add, affineComp_add, affineComp_logD hd, affineComp_logD hd, sub_self, zero_sub]
  abel

/-- The right side of the Campbell formula, as a functional. -/
noncomputable def twoPointLint (α : ℝ) (𝔏 : Measure (DistRd d)) (Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ s, rzE (α ^ 2) (w s) * ∫⁻ g₁, Ψ ((twoIns α g₁ (w s), w), s) ∂𝔏 ∂(volume : Measure ℝ) ∂(bmR d)

theorem measurable_evalPathTime : Measurable fun p : PathR d × ℝ => p.1 p.2 :=
  (continuous_eval : Continuous fun p : PathR d × ℝ => p.1 p.2).measurable

/-- The inner function `G(w, s) = |w_s|^{-α²} ∫ Ψ d𝔏` is jointly measurable. -/
theorem measurable_twoPointInner (hd : 1 ≤ d) (α : ℝ) {𝔏 : Measure (DistRd d)} [SFinite 𝔏] {Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable fun p : PathR d × ℝ => rzE (α ^ 2) (p.1 p.2) * ∫⁻ g₁, Ψ ((twoIns α g₁ (p.1 p.2), p.1), p.2) ∂𝔏 := by
  refine ((measurable_rzE _).comp measurable_evalPathTime).mul ?_
  have hj : Measurable fun q : (PathR d × ℝ) × DistRd d => Ψ ((twoIns α q.2 (q.1.1 q.1.2), q.1.1), q.1.2) := by
    have h1 : Measurable fun q : (PathR d × ℝ) × DistRd d => ((q.2, q.1.1 q.1.2) : DistRd d × Euc d) :=
      measurable_snd.prodMk (measurable_evalPathTime.comp measurable_fst)
    have h2 : Measurable fun q : (PathR d × ℝ) × DistRd d => twoIns α q.2 (q.1.1 q.1.2) :=
      Measurable.comp (g := fun p : DistRd d × Euc d => twoIns α p.1 p.2)
        (f := fun q : (PathR d × ℝ) × DistRd d => ((q.2, q.1.1 q.1.2) : DistRd d × Euc d)) (measurable_twoIns hd α) h1
    exact hΨ.comp ((h2.prodMk (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  exact hj.lintegral_prod_right'

/-- **The symmetry of the two-point measure.** -/
theorem symm_twoPointLint (hd : 1 ≤ d) (α : ℝ) {𝔏 : Measure (DistRd d)} [SFinite 𝔏] (h𝔏 : ∀ z : Euc d, 𝔏.map (affineComp 1 z) = 𝔏)
    {Ψ : (DistRd d × PathR d) × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    twoPointLint α 𝔏 (fun p => Ψ (rerootX p.2 p.1, -p.2)) = twoPointLint α 𝔏 Ψ := by
  set G : PathR d × ℝ → ℝ≥0∞ := fun p => rzE (α ^ 2) (p.1 p.2) * ∫⁻ g₁, Ψ ((twoIns α g₁ (p.1 p.2), p.1), p.2) ∂𝔏 with hG
  have hGm : Measurable G := measurable_twoPointInner hd α hΨ
  have hzero : ∀ᵐ w ∂bmR d, w 0 = 0 := by
    have h1 : ∀ᵐ x ∂bm2 d, glueR x 0 = 0 := Eventually.of_forall fun x => by
      simp [glueR]
    rw [← map_glueR_bm2]
    have hm : MeasurableSet {w : PathR d | w 0 = 0} := measurableSet_eq_fun (measurable_evalR 0) measurable_const
    rw [ae_map_iff measurable_glueR.aemeasurable hm]
    exact h1
  -- the left side at fixed `(w, s)`
  have hinner : ∀ᵐ w ∂bmR d, ∀ s : ℝ,
      rzE (α ^ 2) (w s) * ∫⁻ g₁, Ψ (rerootX s (twoIns α g₁ (w s), w), -s) ∂𝔏 = G (shiftR s w, -s) := by
    filter_upwards [hzero] with w hw s
    have hval : shiftR s w (-s) = -w s := by
      simp [hw]
    have hF : Measurable fun g₁ : DistRd d => Ψ ((twoIns α g₁ (-w s), shiftR s w), -s) := by
      have h1 : Measurable fun g₁ : DistRd d => twoIns α g₁ (-w s) :=
        Measurable.comp (g := fun p : DistRd d × Euc d => twoIns α p.1 p.2) (f := fun g₁ : DistRd d => (g₁, -w s)) (measurable_twoIns hd α)
          (measurable_id.prodMk measurable_const)
      exact hΨ.comp ((h1.prodMk measurable_const).prodMk measurable_const)
    have hsec : ∫⁻ g₁, Ψ (rerootX s (twoIns α g₁ (w s), w), -s) ∂𝔏 = ∫⁻ g₁, Ψ ((twoIns α g₁ (-w s), shiftR s w), -s) ∂𝔏 := by
      conv_rhs => rw [← h𝔏 (w s)]
      rw [lintegral_map hF (measurable_affineComp 1 (w s))]
      refine lintegral_congr fun g₁ => ?_
      simp only [rerootX]
      rw [affineComp_twoIns hd]
    have hnorm : rzE (α ^ 2) (w s) = rzE (α ^ 2) (-w s) := by
      unfold rzE
      rw [enorm_neg]
    simp only [hG, hval]
    rw [hsec, hnorm]
  unfold twoPointLint
  simp only
  calc ∫⁻ w, ∫⁻ s, rzE (α ^ 2) (w s) * ∫⁻ g₁, Ψ (rerootX s (twoIns α g₁ (w s), w), -s) ∂𝔏 ∂(volume : Measure ℝ) ∂(bmR d)
      = ∫⁻ w, ∫⁻ s, G (shiftR s w, -s) ∂(volume : Measure ℝ) ∂(bmR d) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hinner] with w hw
        exact lintegral_congr hw
    _ = ∫⁻ s, ∫⁻ w, G (shiftR s w, -s) ∂(bmR d) ∂(volume : Measure ℝ) := by
        refine lintegral_lintegral_swap ?_
        have hsh : Measurable fun p : PathR d × ℝ => ((shiftR p.2 p.1, -p.2) : PathR d × ℝ) := by
          refine Measurable.prodMk (measurable_toPathR fun t => ?_) measurable_snd.neg
          have h1 : Measurable fun p : PathR d × ℝ => p.1 (p.2 + t) :=
            measurable_evalPathTime.comp (measurable_fst.prodMk (measurable_snd.add_const t))
          exact h1.sub measurable_evalPathTime
        exact (hGm.comp hsh).aemeasurable
    _ = ∫⁻ s, ∫⁻ w, G (w, -s) ∂(bmR d) ∂(volume : Measure ℝ) := by
        refine lintegral_congr fun s => ?_
        have hm : Measurable (shiftR (d := d) s) := by
          refine measurable_toPathR fun t => ?_
          exact (measurable_evalR _).sub (measurable_evalR _)
        have hGs : Measurable fun w : PathR d => G (w, -s) := hGm.comp (measurable_id.prodMk measurable_const)
        conv_rhs => rw [← map_shiftR_bmR (d := d) s]
        rw [lintegral_map hGs hm]
    _ = ∫⁻ s, ∫⁻ w, G (w, s) ∂(bmR d) ∂(volume : Measure ℝ) :=
        lintegral_neg_eq_self (fun s => ∫⁻ w, G (w, s) ∂(bmR d))
    _ = ∫⁻ w, ∫⁻ s, G (w, s) ∂(volume : Measure ℝ) ∂(bmR d) :=
        lintegral_lintegral_swap (hGm.comp measurable_swap).aemeasurable

end Rerooting
end GMCTilings
