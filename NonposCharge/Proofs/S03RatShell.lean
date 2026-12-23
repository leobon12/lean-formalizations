import NonposCharge.Defs.S03
import NonposCharge.Proofs.S02IndLocal
import NonposCharge.Proofs.S02Path
import PositiveQMetric.S09.Surgery

/-!
# Lemma 3.3 (`lem:shell`): scaling and locality of a shell crossing
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The shell crossing as the real number `acrossDist` of the library. -/
theorem shellCross_eq_ofReal (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (m : ℕ) (z : Space d) :
    shellCross ξ f m z = ENNReal.ofReal (acrossDist ξ f z ((2 : ℝ) ^ (1 - (m : ℝ))) ((2 : ℝ) ^ (-(m : ℝ)))) :=
  weightedSetDistanceIn_eq_ofReal ξ hf ⟨_, add_smul_e₁_mem_lsph hd z (Real.rpow_nonneg zero_le_two _)⟩
    ⟨_, add_smul_e₁_mem_lsph hd z (Real.rpow_nonneg zero_le_two _)⟩ fun x _ y _ => pcwJoined_univ x y

/-- The paths can be restricted to `C_{2^{1-m}}(z)`. -/
theorem shellCross_eq_cbox (hd : 0 < d) (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (m : ℕ) (z : Space d) :
    shellCross ξ f m z = weightedSetDistanceIn ξ f (cbox z ((2 : ℝ) ^ (1 - (m : ℝ)))) (cbox z ((2 : ℝ) ^ (-(m : ℝ))))
      (lsph z ((2 : ℝ) ^ (1 - (m : ℝ)))) := by
  rw [shellCross_eq_ofReal hd ξ hf, closed_crossing_eq_ofReal_acrossDist hd ξ hf z (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))]

/-- **Lemma 3.3** (`lem:shell`). -/
theorem shell_scaling [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : IsKernelRadius K R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {m : ℕ} {t : ℝ≥0} (hmt : (m : ℝ≥0) ≤ t) (z : Space d) :
    P.map (fun ω => shellCross ξ (fun x => S.H m t x ω) m z) =
      P.map (fun ω => ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) * S.T ξ (t - m) ω) ∧
    Measurable[noiseBlockSigma P S.W (noiseBox (cbox z ((2 : ℝ) ^ (1 - (m : ℝ)))) (R * (2 : ℝ) ^ (-(m : ℝ)))
        ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(m : ℝ))))]
      fun ω => shellCross ξ (fun x => S.H m t x ω) m z := by
  have hd0 : 0 < d := by omega
  have hmt' : (m : ℝ) ≤ t := by exact_mod_cast hmt
  have h2 : ∀ q : ℝ, (0 : ℝ) < (2 : ℝ) ^ q := fun q => Real.rpow_pos_of_pos two_pos _
  have hsub : ((t - m : ℝ≥0) : ℝ) = t - m := by rw [NNReal.coe_sub hmt, NNReal.coe_natCast]
  constructor
  · set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hr
    have hr0 : 0 < r := h2 _
    have hb := S.band_le (s := 0) (t := ((t - m : ℝ≥0) : ℝ)) (t - m : ℝ≥0).2
    have e1 : (2 : ℝ) ^ (-((t - m : ℝ≥0) : ℝ)) = (2 : ℝ) ^ (-(t : ℝ)) / r := by
      rw [hr, ← Real.rpow_sub two_pos, hsub]; congr 1; ring
    have e2 : (2 : ℝ) ^ (-(0 : ℝ)) = r / r := by rw [div_self hr0.ne', neg_zero, Real.rpow_zero]
    rw [e1, e2] at hb
    have h := map_acrossDist_sim_eq (S.band_le hmt') hb S.whiteNoise S.whiteNoise K.2 z hr0 (h2 _) ξ 0 2 1
    have e3 : r * 2 = (2 : ℝ) ^ (1 - (m : ℝ)) := by
      rw [sub_eq_neg_add, Real.rpow_add two_pos, Real.rpow_one]
    rw [smul_zero, add_zero, mul_one, e3] at h
    have hm1 : Measurable fun ω => acrossDist ξ (fun x => S.H m t x ω) z ((2 : ℝ) ^ (1 - (m : ℝ))) r :=
      measurable_acrossDist (S.continuous_H hmt') (S.measurable_H hmt') ξ z _ _
    have hm2 : Measurable fun ω => r * acrossDist ξ (fun x => S.H 0 ((t - m : ℝ≥0) : ℝ) x ω) 0 2 1 :=
      (measurable_acrossDist hb.continuous hb.measurable ξ 0 2 1).const_mul r
    have h' := congrArg (Measure.map ENNReal.ofReal) h
    rw [Measure.map_map ENNReal.measurable_ofReal hm1, Measure.map_map ENNReal.measurable_ofReal hm2] at h'
    convert h' using 2
    · funext ω
      exact shellCross_eq_ofReal hd0 ξ (S.continuous_H hmt' ω) m z
    · funext ω
      simp only [Function.comp_apply]
      rw [ENNReal.ofReal_mul hr0.le, Setup.T, crossing_eq_ofReal hd0 ξ (S.sharp _ ω).continuous]
      rfl
  · have hrho : (0 : ℝ) < (2 : ℝ) ^ (1 - (m : ℝ)) := h2 _
    have hU : IsOpen (cbox z ((2 : ℝ) ^ (1 - (m : ℝ)))) ∨ (IsClosed (cbox z ((2 : ℝ) ^ (1 - (m : ℝ)))) ∧
        Convex ℝ (cbox z ((2 : ℝ) ^ (1 - (m : ℝ)))) ∧ (interior (cbox z ((2 : ℝ) ^ (1 - (m : ℝ))))).Nonempty) := by
      refine Or.inr ⟨HigherDimLFPP.DGZ.isClosed_cbox _ _, PositiveQMetric.convex_cbox' _ _, z,
        interior_maximal (fun y hy i => (hy i).le) (HigherDimLFPP.DGZ.isOpen_obox z _) fun i => ?_⟩
      simpa using hrho
    have hA : cbox z ((2 : ℝ) ^ (-(m : ℝ))) ⊆ cbox z ((2 : ℝ) ^ (1 - (m : ℝ))) := fun y hy i =>
      (hy i).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    obtain ⟨_, _, _, _, h⟩ := (polygonal_paths_suffice hd hξ hU).2.2 (cbox z ((2 : ℝ) ^ (-(m : ℝ)))) (lsph z ((2 : ℝ) ^ (1 - (m : ℝ))))
      hA fun y hy => hy.1
    have h1 := (@h Ω (noiseBlockSigma P S.W (noiseBox (cbox z ((2 : ℝ) ^ (1 - (m : ℝ)))) (R * (2 : ℝ) ^ (-(m : ℝ)))
        ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(m : ℝ))))) (fun ω x => S.H m t x ω) (fun ω => (S.continuous_H hmt' ω).continuousOn)
      fun x hx => measurable_noiseBlockSigma (S.measurable_H hmt' x) (bandKer_supported hR hx m t) ((S.band_le hmt').ae_eq x)).1
    rw [show (fun ω => shellCross ξ (fun x => S.H m t x ω) m z) = _ from
      funext fun ω => shellCross_eq_cbox hd0 ξ (S.continuous_H hmt' ω) m z]
    exact h1

end NonposCharge.Proofs
