import PositiveQMetric.S05.Inputs
import PositiveQMetric.Prelim.E21SharpLocalMean
import PositiveQMetric.Prelim.E21BandConcentration
import HigherDimLQGMetric.DGZ.FKG

/-!
# Lower tail of the coarse infimum, sharp model (second prover)

Discharges `CoarseInfimumTailInput` (declared in `S05/Inputs.lean`; producing steps
SV-02.1–.6: Lemma 2.4 applied to the infimum, with the mean bound of Lemma 2.5, as
used at paper text lines 1245–1250 in Lemma 5.2) for the ACTUAL sharp model: the field
is a family of continuous sharp versions `H_k` of (2.1) (F-0's `IsSharpVersion`), the
cutoff field is `X_n = H_n` and the coarse field of the split (4.1) is `G_(ℓ,n) = H_ℓ`.

For a bounded set `V ⊆ closedBall 0 R` and every depth `ℓ`, with `K = C + 1`:
`P[∃ x ∈ V, H_ℓ(x) < -K(ℓ+1) - u] ≤ 2 exp(-u²/(2K(ℓ+1)))`.

* `ℓ ≥ 1`: the functional `F(f) = -sup_{closedBall 0 R} (-f) = inf f` is `1`-Lipschitz
  for the sup norm, so E-21's Gaussian concentration (Lemma 2.4,
  `gaussian_concentration_band` = HDM `measure_abs_sub_integral_ge_le_of_isSupLipschitzOn`)
  applies with variance parameter `log(1/2^-ℓ) = ℓ log 2`; its mean is at least
  `-C(ℓ log 2 + 1)` by E-21's `sharp_field_enlarged_sup_mean` (Lemma 2.5) applied to the
  band version `-H_ℓ` of the white noise `-W` (HDM `isWhiteNoise_neg`, `isBandVersion_neg`).
* `ℓ = 0`: the zero-depth sharp field vanishes everywhere almost surely, so the event
  is null (the source's "the sharp zero-depth field is deterministic").
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- The supremum over a closed ball is `1`-Lipschitz for the sup norm on that ball,
among continuous functions. -/
theorem B_abs_iSup_sub_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {φ ψ : Space d → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) {M : ℝ}
    (hM : ∀ z ∈ closedBall (0 : Space d) R, |φ z - ψ z| ≤ M) :
    |(⨆ z : closedBall (0 : Space d) R, φ z) - ⨆ z : closedBall (0 : Space d) R, ψ z| ≤ M := by
  have hne : Nonempty (closedBall (0 : Space d) R) := ⟨⟨0, mem_closedBall_self hR⟩⟩
  have hb : ∀ f : Space d → ℝ, Continuous f →
      BddAbove (range fun z : closedBall (0 : Space d) R => f z) := by
    intro f hf
    refine ((isCompact_closedBall (0 : Space d) R).image hf).bddAbove.mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  rw [abs_sub_le_iff]
  constructor
  · have : (⨆ z : closedBall (0 : Space d) R, φ z) ≤
        (⨆ z : closedBall (0 : Space d) R, ψ z) + M := by
      refine ciSup_le fun z => ?_
      have h1 := (abs_sub_le_iff.mp (hM z z.2)).1
      have h2 := le_ciSup (hb ψ hψ) z
      linarith
    linarith
  · have : (⨆ z : closedBall (0 : Space d) R, ψ z) ≤
        (⨆ z : closedBall (0 : Space d) R, φ z) + M := by
      refine ciSup_le fun z => ?_
      have h1 := (abs_sub_le_iff.mp (hM z z.2)).2
      have h2 := le_ciSup (hb φ hφ) z
      linarith
    linarith

/-- The infimum functional `f ↦ -sup(-f)` on a closed ball is `1`-sup-Lipschitz. -/
theorem B_isSupLipschitzOn_negSupNeg {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    HigherDimLQGMetric.DGZ.IsSupLipschitzOn (closedBall (0 : Space d) R) 1
      (fun f => -⨆ z : closedBall (0 : Space d) R, -f z) := by
  intro φ ψ hφ hψ M _ hM
  have h := B_abs_iSup_sub_le hR (φ := fun z => -ψ z) (ψ := fun z => -φ z) hψ.neg hφ.neg
    (M := M) fun z hz => by
      show |-ψ z - -φ z| ≤ M
      rw [neg_sub_neg]
      exact hM z hz
  rw [one_mul, show (-⨆ z : closedBall (0 : Space d) R, -φ z) -
      (-⨆ z : closedBall (0 : Space d) R, -ψ z) =
      (⨆ z : closedBall (0 : Space d) R, -ψ z) - ⨆ z : closedBall (0 : Space d) R, -φ z by ring]
  exact h

/-- **Lower tail of the infimum of the sharp field on a ball, every depth.** -/
theorem sharp_infimum_lower_tail {d : ℕ} [NeZero d] (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Wn : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P Wn →
      ∀ (ℓ : ℕ) {H : Space d → Ω → ℝ},
      HigherDimLFPP.IsBandVersion P Wn K.1 ((2 : ℝ) ^ (-(ℓ : ℝ))) 1 H →
      ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ closedBall (0 : Space d) (R * 1),
          H x ω < -Kc * ((ℓ : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * Kc * ((ℓ : ℝ) + 1))) := by
  obtain ⟨C₁, hC₁, hmean⟩ := sharp_field_enlarged_sup_mean K.2 hR
  refine ⟨C₁ + 1, by linarith, ?_⟩
  intro Ω _ P _ Wn hW ℓ H hH u hu
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · -- depth zero: the field vanishes everywhere almost surely
    subst hℓ
    have hH1 : HigherDimLFPP.IsBandVersion P Wn K.1 1 1 H := by
      simpa using hH
    have hzero : HigherDimLFPP.IsBandVersion P Wn K.1 1 1 (fun _ _ => 0) := by
      refine ⟨fun _ => continuous_const, fun _ => measurable_const, fun x => ?_⟩
      have hnorm : ‖HigherDimLFPP.bandVec K.1 1 1 x‖ = 0 := by
        have hh := HigherDimLFPP.norm_bandVec_sq K.2 (a := 1) (b := 1) zero_lt_one le_rfl x
        norm_num at hh
        rw [hh, norm_zero]
      have hh := hW.ae_eq_zero_of_norm_eq_zero (fun _ : Fin 1 => HigherDimLFPP.bandVec K.1 1 1 x)
        (fun _ => (1 : ℝ)) (by simpa using hnorm)
      filter_upwards [hh] with ω hω
      simpa using hω.symm
    have hae := hH1.ae_eq_forall hzero
    have hnull : P {ω | ∃ x ∈ closedBall (0 : Space d) (R * 1),
        H x ω < -(C₁ + 1) * (((0 : ℕ) : ℝ) + 1) - u} = 0 := by
      rw [← compl_compl {ω | _}, ← mem_ae_iff]
      filter_upwards [hae] with ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
      intro x _
      rw [hω x]
      push_cast
      nlinarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · -- positive depth: Gaussian concentration around a mean at least `-C₁(ℓ log 2 + 1)`
    set a := (2 : ℝ) ^ (-(ℓ : ℝ)) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hloga : Real.log (1 / a) = ℓ * Real.log 2 := by
      rw [one_div, Real.log_inv, ha, Real.log_rpow (by norm_num)]
      ring
    have hlogpos : 0 < Real.log (1 / a) := by
      rw [hloga]
      have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
      positivity
    set F : (Space d → ℝ) → ℝ := fun f => -⨆ z : closedBall (0 : Space d) (R * 1), -f z with hF
    have hFlip : HigherDimLQGMetric.DGZ.IsSupLipschitzOn (closedBall (0 : Space d) (R * 1)) 1 F :=
      B_isSupLipschitzOn_negSupNeg (by positivity)
    -- the mean
    obtain ⟨_, hint⟩ := hmean (HigherDimLQGMetric.DGZ.isWhiteNoise_neg hW) ha0 ha1 ha1
      (HigherDimLQGMetric.DGZ.isBandVersion_neg hH) 0
    have hmeanF : -(C₁ * (Real.log (1 / a) + 1)) ≤ ∫ ω, F (fun z => H z ω) ∂P := by
      simp only [hF]
      rw [integral_neg]
      linarith
    have hmeanK : -(C₁ + 1) * ((ℓ : ℝ) + 1) ≤ ∫ ω, F (fun z => H z ω) ∂P := by
      refine le_trans ?_ hmeanF
      rw [hloga]
      have : C₁ * ((ℓ : ℝ) * Real.log 2 + 1) ≤ C₁ * ((ℓ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hC₁.le
      nlinarith
    -- the concentration bound
    have hconc := HigherDimLQGMetric.DGZ.measure_abs_sub_integral_ge_le_of_isSupLipschitzOn
      K.2 hW ha0 ha1 hH (isCompact_closedBall (0 : Space d) (R * 1)) hFlip hu
    have hsub : {ω | ∃ x ∈ closedBall (0 : Space d) (R * 1),
        H x ω < -(C₁ + 1) * ((ℓ : ℝ) + 1) - u} ⊆
        {ω | u ≤ |F (fun z => H z ω) - ∫ ω', F (fun z => H z ω') ∂P|} := by
      rintro ω ⟨x, hx, hlt⟩
      have hb : BddAbove (range fun z : closedBall (0 : Space d) (R * 1) => -H z ω) := by
        refine ((isCompact_closedBall (0 : Space d) (R * 1)).image
          (hH.continuous ω).neg).bddAbove.mono ?_
        rintro _ ⟨z, rfl⟩
        exact ⟨z, z.2, rfl⟩
      have hFx : F (fun z => H z ω) ≤ H x ω := by
        simp only [hF]
        have := le_ciSup hb ⟨x, hx⟩
        simp only at this
        linarith
      simp only [mem_ofPred_eq]
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans
      (hconc.trans (ENNReal.ofReal_le_ofReal ?_)))
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [one_pow, mul_one, neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
    rw [hloga]
    nlinarith

/-- **`CoarseInfimumTailInput` for the sharp model** (`X_n = H_n`, `G_(ℓ,n) = H_ℓ`),
for every bounded set `V`. -/
theorem coarseInfimumTail_sharp {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Wn : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P Wn) (K : NoiseKernel d)
    (Hc : ℕ → Ω → C(Space d, ℝ))
    (hH : ∀ k : ℕ, IsSharpVersion P Wn K (k : ℝ≥0) (fun x ω => Hc k ω x))
    (V : Set (Space d)) (hV : Bornology.IsBounded V) :
    CoarseInfimumTailInput P Hc (fun ℓ _ => Hc ℓ) V := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : Space d)
  obtain ⟨Kc, hKc, htail⟩ := sharp_infimum_lower_tail K (R := max R 0) (le_max_right _ _)
  have hVsub : V ⊆ closedBall (0 : Space d) (max R 0 * 1) := by
    rw [mul_one]
    exact hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hBV : ∀ k : ℕ, HigherDimLFPP.IsBandVersion P Wn K.1 ((2 : ℝ) ^ (-(k : ℝ))) 1
      (fun x ω => Hc k ω x) := by
    intro k
    have h := hH k
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
    exact h
  have hmain : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ V, Hc k ω x < -Kc * ((k : ℝ) + 1) - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * Kc * ((k : ℝ) + 1))) := by
    intro k u hu
    refine (measureReal_mono ?_).trans (htail hW k (hBV k) u hu)
    rintro ω ⟨x, hx, hlt⟩
    exact ⟨x, hVsub hx, hlt⟩
  exact ⟨Kc, by linarith, fun ℓ n _ u hu => hmain ℓ u hu, fun n u hu => hmain n u hu⟩

end PositiveQMetric

#print axioms PositiveQMetric.sharp_infimum_lower_tail
#print axioms PositiveQMetric.coarseInfimumTail_sharp
