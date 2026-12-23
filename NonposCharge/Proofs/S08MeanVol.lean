import NonposCharge.Proofs.S08MeanThe

/-!
# Proposition 8.5 (`prop:conc`), part 17: the uniform distribution of `u`, the dyadic decomposition

`uni m` is the uniform distribution on `C_{r/16}`. `eLpNorm_M0`: `‖𝖬(σ,y)‖₁ ≤ (8·2^m)^d ξ (∫K) σ`. `lint_scales`: the integral over `(σ,y)` is at most the sum of the integrals over the dyadic scales.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}

theorem volume_cbox0 {r : ℝ} (hr : 0 ≤ r) : volume (cbox (0 : Space d) r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have h1 : cbox (0 : Space d) r = WithLp.ofLp ⁻¹' Icc (fun _ : Fin d => -r) fun _ => r := by
    ext x
    simp only [cbox, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, PiLp.zero_apply, sub_zero, abs_le, forall_and]
  rw [h1, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith)]
  congr 2; ring

/-- the uniform distribution on `C_{r/16}` -/
abbrev uni (d m : ℕ) : Measure (Space d) := ProbabilityTheory.cond volume (cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16))

theorem volume_uni (m : ℕ) : volume (cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16)) = ENNReal.ofReal ((((8 * 2 ^ m) ^ d : ℕ) : ℝ)⁻¹) := by
  rw [volume_cbox0 (by positivity)]
  congr 1
  push_cast
  rw [← inv_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  congr 1
  field_simp; norm_num

instance isProb_uni (m : ℕ) : IsProbabilityMeasure (uni d m) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [volume_uni]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [volume_uni]; exact ENNReal.ofReal_ne_top

theorem uni_le (m : ℕ) : uni d m ≤ ENNReal.ofReal (((8 * 2 ^ m) ^ d : ℕ) : ℝ) • volume := by
  rw [uni, ProbabilityTheory.cond, volume_uni, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
  exact Measure.le_iff'.2 fun s => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

theorem uni_mem (m : ℕ) : ∀ᵐ u ∂(uni d m), u ∈ cbox (0 : Space d) 1 := by
  have h1 : MeasurableSet (cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16)) := (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet
  have h2 : (2 : ℝ) ^ (-(m : ℝ)) / 16 ≤ 1 := by
    have : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 m.cast_nonneg)
    linarith
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem h1] with u hu i
  exact (hu i).trans h2

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {ξ η : ℝ} {a : ℕ} {M : MarkData d} {G : ℕ → Set (Space d)} {k : ℕ}

theorem memLp_M0 (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (μ : Measure (Space d × Fld d)) [IsFiniteMeasure μ] (q : ℝ × Space d) :
    MemLp (fun p => M0 S ξ η a M G k p q) 2 μ := by
  obtain ⟨B, hB0, hB⟩ := exists_bk_bound K M.n
  refine MemLp.of_bound ((measurable_M0 hξ hM hG).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ξ * B) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (M0_nonneg hξ p q)]
  exact (M0_le_Mk hξ p q).trans (Mk_le hξ hM hG hB0 hB _ _ _)

theorem eLpNorm_M0 (hd : 3 ≤ d) (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (Λ : Measure (Fld d)) [IsProbabilityMeasure Λ] {q : ℝ × Space d}
    (hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1) :
    eLpNorm (fun p => M0 S ξ η a M G k p q) 1 ((uni d M.m).prod Λ) ≤ ENNReal.ofReal (((8 * 2 ^ M.m) ^ d : ℕ) * (ξ * Ki K) * q.1) := by
  have h1 : Measurable fun p => ENNReal.ofReal (M0 S ξ η a M G k p q) := ((measurable_M0 hξ hM hG).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp only [Real.enorm_of_nonneg (M0_nonneg hξ _ _)]
  rw [lintegral_prod_symm _ h1.aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (((8 * 2 ^ M.m) ^ d : ℕ) * (ξ * Ki K) * q.1)) fun f => ?_).trans (by simp)
  refine (lintegral_mono' (uni_le M.m) fun u => ENNReal.ofReal_le_ofReal (M0_le_Mk hξ (u, f) q)).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact mul_le_mul_right (lint_Mk_u hd hξ hM hG f hq) _

theorem exists_dy {n : ℕ} {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1) : ∃ i < n, σ ∈ dy i := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  set l := -Real.logb 2 σ with hl
  have e : σ = (2 : ℝ) ^ (-l) := by rw [hl, neg_neg, Real.rpow_logb two_pos (by norm_num) h0]
  have h1 : 0 ≤ l := by rw [hl]; linarith [Real.logb_neg one_lt_two h0 hσ.2]
  have h2 : l < n := by
    have := hσ.1
    rw [e, Real.rpow_lt_rpow_left_iff one_lt_two] at this
    linarith
  refine ⟨⌊l⌋₊, (Nat.floor_lt h1).2 h2, ?_, ?_⟩
  · rw [e, Real.rpow_lt_rpow_left_iff one_lt_two]; linarith [Nat.lt_floor_add_one l]
  · rw [e, Real.rpow_le_rpow_left_iff one_lt_two]; linarith [Nat.floor_le h1]

theorem lint_scales {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] {n : ℕ} (g : ℝ × Y → ℝ≥0∞) (h : ∀ σ ∉ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1, ∀ y, g (σ, y) = 0) :
    ∫⁻ q, g q ∂(volume.prod ν) ≤ ∑ i ∈ Finset.range n, ∫⁻ σ in dy i, ∫⁻ y, g (σ, y) ∂ν := by
  refine (lintegral_prod_le _).trans ?_
  have hU : MeasurableSet (⋃ i : Fin n, dy i) := MeasurableSet.iUnion fun i => measurableSet_Ioc
  calc ∫⁻ σ, ∫⁻ y, g (σ, y) ∂ν ≤ ∫⁻ σ, (⋃ i : Fin n, dy i).indicator (fun σ => ∫⁻ y, g (σ, y) ∂ν) σ := by
        refine lintegral_mono fun σ => ?_
        by_cases hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1
        · obtain ⟨i, hi, hi'⟩ := exists_dy hσ
          rw [indicator_of_mem (mem_iUnion.2 ⟨⟨i, hi⟩, hi'⟩)]
        · simp only [h σ hσ, lintegral_zero]; exact zero_le
    _ = ∫⁻ σ in ⋃ i : Fin n, dy i, ∫⁻ y, g (σ, y) ∂ν := lintegral_indicator hU _
    _ ≤ ∑' i : Fin n, ∫⁻ σ in dy i, ∫⁻ y, g (σ, y) ∂ν := lintegral_iUnion_le _ _
    _ = _ := by rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun i => ∫⁻ σ in dy i, ∫⁻ y, g (σ, y) ∂ν)]

end NonposCharge.Proofs.Mean
