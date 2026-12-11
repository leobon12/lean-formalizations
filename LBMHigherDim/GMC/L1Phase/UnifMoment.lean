import LBMHigherDim.GMC.L1Phase.MollLogCorr

/-!
# Uniform positive moments of the mollified GMC approximations, every subcritical parameter (packet LBM-GMC1)

* `volume_restrict_closedBall_le_sum`: `vol|_{B̄(0,R)} ≤ Σ_{z ∈ F} vol|_{B(z,1)}` for a finite `F ⊂ B̄(0,R)`;
* `IsLogCorrFamily.exists_lintegral_chaosMass_closedBall_rpow_le`: `sup_{ε ∈ (0,1]} E I_ε(B̄(0,R))^q < ∞` for `1 ≤ q`,
  `βq < 2d` (LBM-MOM's Prop L1.18 on unit balls, plus a finite cover);
* `ofReal_gmcInt_le`: `µ^δ(f) ≤ A·N_R · I_δ(B̄(0,R))` for `0 ≤ f ≤ A` supported in `B̄(0,R)`;
* **`GMCTilings.IsCovField.exists_lintegral_gmcInt_rpow_le`** (blueprint L1, Thm L1.17 for GMCTilings' mollifier):
  `sup_{δ ∈ (0,1]} E µ^δ(f)^q < ∞` for `f ≥ 0` in `C_c`, `1 ≤ q`, `β² q < 2d` — for every `β² < 2d` some `q > 1` works.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A closed ball is covered by finitely many unit balls centred in it. -/
theorem volume_restrict_closedBall_le_sum (R : ℝ) :
    ∃ F : Finset (Rd d), (∀ z ∈ F, ‖z‖ ≤ R) ∧
      volume.restrict (closedBall (0 : Rd d) R) ≤ ∑ z ∈ F, volume.restrict (ball z 1) := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Rd d) R) one_pos
  refine ⟨htf.toFinset, fun z hz => ?_, ?_⟩
  · have := hts ((Set.Finite.mem_toFinset htf).1 hz)
    simpa using this
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.restrict_apply hs]
    calc volume (s ∩ closedBall (0 : Rd d) R) ≤ volume (⋃ z ∈ htf.toFinset, s ∩ ball z 1) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hcov hx.2)
          exact Set.mem_iUnion₂.2 ⟨z, (Set.Finite.mem_toFinset htf).2 hz, hx.1, hxz⟩
      _ ≤ ∑ z ∈ htf.toFinset, volume (s ∩ ball z 1) := measure_biUnion_finset_le _ _

section LogCorr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ}

/-- **Uniform positive moments on a closed ball** (Thm L1.17, Prop L1.18 of LBM-MOM, plus a finite cover). -/
theorem IsLogCorrFamily.exists_lintegral_chaosMass_closedBall_rpow_le (hX : IsLogCorrFamily P X C β) {q : ℝ}
    (hq : 1 ≤ q) (hqβ : β * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ ω, chaosMass (volume.restrict (closedBall (0 : Rd d) R)) (C ε) (X ε ω) ^ q ∂P ≤ K := by
  obtain ⟨F, hFR, hle⟩ := volume_restrict_closedBall_le_sum (d := d) R
  obtain ⟨K₀, -, hball⟩ := hX.exists_lintegral_chaosMass_ball_rpow_le hq hqβ R
  refine ⟨(F.card : ℝ≥0∞) ^ (q - 1) * ∑ _z ∈ F, ENNReal.ofReal K₀, ?_, fun ε hε hε1 => ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
      (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)
  have hF := hX.field ε hε hε1
  calc ∫⁻ ω, chaosMass (volume.restrict (closedBall (0 : Rd d) R)) (C ε) (X ε ω) ^ q ∂P
      ≤ ∫⁻ ω, (∑ z ∈ F, chaosMass (volume.restrict (ball z 1)) (C ε) (X ε ω)) ^ q ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← chaosMass_finset_sum_measure]
        exact ENNReal.rpow_le_rpow (chaosMass_mono_measure hle _ _) (by linarith)
    _ ≤ ∫⁻ ω, (F.card : ℝ≥0∞) ^ (q - 1) *
          ∑ z ∈ F, chaosMass (volume.restrict (ball z 1)) (C ε) (X ε ω) ^ q ∂P := by
        refine lintegral_mono fun ω => ?_
        have := ENNReal.rpow_sum_le_const_mul_sum_rpow F
          (fun z => chaosMass (volume.restrict (ball z 1)) (C ε) (X ε ω)) hq
        simpa using this
    _ = (F.card : ℝ≥0∞) ^ (q - 1) *
          ∑ z ∈ F, ∫⁻ ω, chaosMass (volume.restrict (ball z 1)) (C ε) (X ε ω) ^ q ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_finsetSum']
        intro z _
        exact ((hF.measurable_chaosMassAt (ν := volume.restrict (ball z 1)) measurable_id).pow_const q).aemeasurable
    _ ≤ (F.card : ℝ≥0∞) ^ (q - 1) * ∑ _z ∈ F, ENNReal.ofReal K₀ := by
        gcongr with z hz
        have := hball z (hFR z hz) 1 one_pos le_rfl ε hε hε1
        simpa using this

end LogCorr

/-- The bound `N_R` of the mean-density normalizer `n_δ` on `B̄(0,R)` (GMCTilings `nnK_le`). -/
noncomputable def nnKBound (d : ℕ) (β R : ℝ) : ℝ :=
  Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2)))

/-- `µ^δ(f) ≤ A N_R I_δ(S)` for `0 ≤ f ≤ A` vanishing off a Borel set `S ⊆ B̄(0,R)`. -/
theorem ofReal_gmcInt_le_set (hd : 2 ≤ d) (β : ℝ) (g : DistRd d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {f : Rd d → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {A R : ℝ} (hA : ∀ x, f x ≤ A) {S : Set (Rd d)}
    (hS : MeasurableSet S) (hfS : ∀ x, x ∉ S → f x = 0) (hSR : ∀ x ∈ S, ‖x‖ ≤ R) :
    ENNReal.ofReal (gmcInt β g δ f) ≤ ENNReal.ofReal (A * nnKBound d β R) *
      chaosMass (volume.restrict S) (mollCovFam d β δ) (fun x => β * g (mollTest δ x)) := by
  rw [gmcInt_eq_famMass hd β g hδ hf hf0]
  refine ENNReal.ofReal_toReal_le.trans ?_
  unfold famMass chaosMass chaosMassAt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
  refine lintegral_mono fun x => ?_
  have hw : Real.exp (β * g (mollTest δ x) - β ^ 2 / 2 * Copy.covBil (mollTest δ x) (mollTest δ x)) =
      IsCGField.wick (mollCovFam d β δ) (fun x => β * g (mollTest δ x)) (id x) := by
    simp only [IsCGField.wick, mollCovFam, id, Copy.covBil_eq]
    congr 1
    ring
  rw [hw]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := nnK_le hd β hδ hδ1 (hSR x hx)
    have h2 := nnK_pos β δ x
    have hA0 : 0 ≤ A := (hf0 x).trans (hA x)
    calc f x * nnK β δ x ≤ A * nnK β δ x := mul_le_mul_of_nonneg_right (hA x) h2.le
      _ ≤ A * nnKBound d β R := mul_le_mul_of_nonneg_left h1 hA0
  · simp only [hfS x hx, zero_mul, ENNReal.ofReal_zero]
    exact bot_le

/-- `µ^δ(f) ≤ A N_R I_δ(B̄(0,R))` for `0 ≤ f ≤ A` vanishing off `B̄(0,R)`. -/
theorem ofReal_gmcInt_le (hd : 2 ≤ d) (β : ℝ) (g : DistRd d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {f : Rd d → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {A R : ℝ} (hA : ∀ x, f x ≤ A)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    ENNReal.ofReal (gmcInt β g δ f) ≤ ENNReal.ofReal (A * nnKBound d β R) *
      chaosMass (volume.restrict (closedBall (0 : Rd d) R)) (mollCovFam d β δ) (fun x => β * g (mollTest δ x)) :=
  ofReal_gmcInt_le_set hd β g hδ hδ1 hf hf0 hA measurableSet_closedBall
    (fun x hx => hR x (by simpa using hx)) fun x hx => by simpa using hx

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Uniform positive moments of the mollified approximations** (blueprint L1, Thm L1.17 for GMCTilings' mollifier):
`sup_{δ ∈ (0,1]} E µ^δ(f)^q < ∞` for `f ≥ 0` in `C_c`, `1 ≤ q`, `β² q < 2d`. -/
theorem _root_.GMCTilings.IsCovField.exists_lintegral_gmcInt_rpow_le (hd : 2 ≤ d) (hh : IsCovField h P) {β q : ℝ}
    (hq : 1 ≤ q) (hqβ : β ^ 2 * q < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ f) ^ q ∂P ≤ K := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfc
  have hA' : ∀ x, f x ≤ A := fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hA x)
  have hfR : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    (not_le.2 hx) (by simpa using hR hm)
  obtain ⟨K, hK, hbd⟩ := (hh.isLogCorrFamily_moll hd β).exists_lintegral_chaosMass_closedBall_rpow_le hq hqβ R
  have hq0 : 0 ≤ q := by linarith
  refine ⟨ENNReal.ofReal (A * nnKBound d β R) ^ q * K, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq0 ENNReal.ofReal_ne_top) hK, fun δ hδ hδ1 => ?_⟩
  calc ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ f) ^ q ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (A * nnKBound d β R) * chaosMass (volume.restrict (closedBall (0 : Rd d) R))
          (mollCovFam d β δ) (mollFieldFam β h δ ω)) ^ q ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (ofReal_gmcInt_le hd β (h ω) hδ hδ1 hf hf0 hA' hfR) hq0
    _ = ENNReal.ofReal (A * nnKBound d β R) ^ q * ∫⁻ ω, chaosMass (volume.restrict (closedBall (0 : Rd d) R))
          (mollCovFam d β δ) (mollFieldFam β h δ ω) ^ q ∂P := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (A * nnKBound d β R) ^ q * K := by
        gcongr
        exact hbd δ hδ hδ1

end LBMHigherDim
