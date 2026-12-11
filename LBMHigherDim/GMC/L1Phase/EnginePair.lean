import LBMHigherDim.GMC.L1Phase.EngineLimit

/-!
# The good-points engine: the masses and the two-point identity (packet LBM-GMC1; blueprint L1, Thm L1.7)

For a regularization `A`, weights `n_A` and `f ≥ 0`:
* `regM`: `M^A_ε(f) = ∫ f n_A(ε,·) e^{αZ(A ε x) − α² Var/2} dx` (in `[0,∞]`);
* `truncM`: its good part `J^A_ε(f)` (factor `goodW` over the scales `n₀ ≤ k ≤ ⌊log 1/ε⌋`);
* `badM`: the bad part; `regM_eq` : `M = J + bad`;
* `lintegral_truncM_mul_eq` (Tonelli): `E[J^A_ε J^B_δ] = ∬ f(x) n_A f(y) n_B · pairT(…) dx dy`;
* `lintegral_badM_le` (step 1 integrated): `E[bad^A_ε] ≤ (∫ f n_A) · pTail`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : I → Ω → ℝ}

/-- `M^A_ε(f)(ω) = ∫ f(x) n_A(ε,x) e^{αZ(A ε x) − α² Var/2} dx`. -/
noncomputable def regM (P : Measure Ω) (Z : I → Ω → ℝ) (α : ℝ) (A : ℝ → Rd d → I) (nA : ℝ → Rd d → ℝ)
    (f : Rd d → ℝ) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x * nA ε x) * ENNReal.ofReal (wickZ P Z α (A ε x) ω)

/-- The good part `J^A_ε(f)`. -/
noncomputable def truncM (P : Measure Ω) (Z : I → Ω → ℝ) (α gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ)
    (A : ℝ → Rd d → I) (nA : ℝ → Rd d → ℝ) (f : Rd d → ℝ) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x * nA ε x) *
    ENNReal.ofReal (wickZ P Z α (A ε x) ω * goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun k => Z k ω))

/-- The bad part. -/
noncomputable def badM (P : Measure Ω) (Z : I → Ω → ℝ) (α gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ)
    (A : ℝ → Rd d → I) (nA : ℝ → Rd d → ℝ) (f : Rd d → ℝ) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x * nA ε x) *
    ENNReal.ofReal (wickZ P Z α (A ε x) ω * (1 - goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun k => Z k ω)))

section Meas

variable (hZm : ∀ i, Measurable (Z i))

/-- Covariances of jointly measurable centred families are measurable. -/
theorem measurable_cov_of_joint {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] [SFinite P]
    {U : E → I} {V : F → I} (hU : Measurable fun q : Ω × E => Z (U q.2) q.1)
    (hV : Measurable fun q : Ω × F => Z (V q.2) q.1) (hZc : ∀ i, P[Z i] = 0) :
    Measurable fun q : E × F => cov[Z (U q.1), Z (V q.2); P] := by
  have e : (fun q : E × F => cov[Z (U q.1), Z (V q.2); P]) = fun q => ∫ ω, Z (U q.1) ω * Z (V q.2) ω ∂P := by
    funext q
    rw [covariance, hZc, hZc]
    simp
  rw [e]
  have hm : Measurable fun p : (E × F) × Ω => Z (U p.1.1) p.2 * Z (V p.1.2) p.2 :=
    (hU.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hV.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_wickZ_joint {α : ℝ} {A : Rd d → I} (hA : Measurable fun q : Ω × Rd d => Z (A q.2) q.1)
    (hAv : Measurable fun x => cov[Z (A x), Z (A x); P]) :
    Measurable fun q : Ω × Rd d => wickZ P Z α (A q.2) q.1 := by
  unfold wickZ
  exact ((hA.const_mul α).sub (((hAv.comp measurable_snd).const_mul (α ^ 2)).div_const 2)).exp

theorem measurable_goodW_joint {G : ℕ → Rd d → I} (hG : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1)
    (gb : ℝ) (S : Finset ℕ) : Measurable fun q : Ω × Rd d => goodW G gb S q.2 (fun k => Z k q.1) := by
  unfold goodW
  exact Finset.measurable_prod _ fun k _ => continuous_cutχ.measurable.comp ((hG k).sub_const _)

end Meas

variable [IsProbabilityMeasure P]

/-- `M = J + bad`. -/
theorem regM_eq (α gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ) (A : ℝ → Rd d → I) (nA : ℝ → Rd d → ℝ) (f : Rd d → ℝ)
    (ε : ℝ) (ω : Ω) (hG : Measurable fun x => goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun k => Z k ω))
    (hw : Measurable fun x => wickZ P Z α (A ε x) ω) (hf : Measurable fun x => f x * nA ε x) :
    regM P Z α A nA f ε ω = truncM P Z α gb G n0 A nA f ε ω + badM P Z α gb G n0 A nA f ε ω := by
  unfold regM truncM badM
  have hm : Measurable fun x => ENNReal.ofReal (f x * nA ε x) *
      ENNReal.ofReal (wickZ P Z α (A ε x) ω * goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun k => Z k ω)) :=
    (hf.ennreal_ofReal).mul (hw.mul hG).ennreal_ofReal
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun x => ?_
  rw [← mul_add, ← ENNReal.ofReal_add (mul_nonneg (wickZ_pos P Z α _ ω).le (goodW_nonneg G gb _ x _))
    (mul_nonneg (wickZ_pos P Z α _ ω).le (sub_nonneg.2 (goodW_le_one G gb _ x _)))]
  congr 2
  ring

/-- **Tonelli for the good parts**: `E[J^A_ε J^B_δ] = ∬ f n_A f n_B pairT`. -/
theorem lintegral_truncM_mul_eq {α gb : ℝ} {G : ℕ → Rd d → I} (n0 : ℕ) {A B : ℝ → Rd d → I}
    {nA nB : ℝ → Rd d → ℝ} {f : Rd d → ℝ} (hf : Measurable f) {ε δ : ℝ}
    (hAm : Measurable fun q : Ω × Rd d => Z (A ε q.2) q.1) (hAv : Measurable fun x => cov[Z (A ε x), Z (A ε x); P])
    (hBm : Measurable fun q : Ω × Rd d => Z (B δ q.2) q.1) (hBv : Measurable fun x => cov[Z (B δ x), Z (B δ x); P])
    (hGm : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1) (hnA : Measurable (nA ε)) (hnB : Measurable (nB δ)) :
    ∫⁻ ω, truncM P Z α gb G n0 A nA f ε ω * truncM P Z α gb G n0 B nB f δ ω ∂P =
      ∫⁻ q : Rd d × Rd d, ENNReal.ofReal (f q.1 * nA ε q.1) * ENNReal.ofReal (f q.2 * nB δ q.2) *
        pairT P Z α gb G (Finset.Icc n0 (scaleIdx ε)) (Finset.Icc n0 (scaleIdx δ)) (A ε q.1) (B δ q.2) q.1 q.2 := by
  set Fa : Ω × Rd d → ℝ≥0∞ := fun q => ENNReal.ofReal (wickZ P Z α (A ε q.2) q.1 *
    goodW G gb (Finset.Icc n0 (scaleIdx ε)) q.2 (fun k => Z k q.1)) with hFa
  set Fb : Ω × Rd d → ℝ≥0∞ := fun q => ENNReal.ofReal (wickZ P Z α (B δ q.2) q.1 *
    goodW G gb (Finset.Icc n0 (scaleIdx δ)) q.2 (fun k => Z k q.1)) with hFb
  have hFam : Measurable Fa :=
    ((measurable_wickZ_joint hAm hAv).mul (measurable_goodW_joint hGm gb _)).ennreal_ofReal
  have hFbm : Measurable Fb :=
    ((measurable_wickZ_joint hBm hBv).mul (measurable_goodW_joint hGm gb _)).ennreal_ofReal
  have hca : Measurable fun x => ENNReal.ofReal (f x * nA ε x) := (hf.mul hnA).ennreal_ofReal
  have hcb : Measurable fun x => ENNReal.ofReal (f x * nB δ x) := (hf.mul hnB).ennreal_ofReal
  -- the product of the two `x`-integrals
  have hprod : ∀ ω, truncM P Z α gb G n0 A nA f ε ω * truncM P Z α gb G n0 B nB f δ ω =
      ∫⁻ q : Rd d × Rd d, ENNReal.ofReal (f q.1 * nA ε q.1) * Fa (ω, q.1) *
        (ENNReal.ofReal (f q.2 * nB δ q.2) * Fb (ω, q.2)) := fun ω => by
    unfold truncM
    rw [Measure.volume_eq_prod]
    exact (lintegral_prod_mul (μ := volume) (ν := volume)
      (f := fun x => ENNReal.ofReal (f x * nA ε x) * Fa (ω, x))
      (g := fun y => ENNReal.ofReal (f y * nB δ y) * Fb (ω, y))
      (hca.mul (hFam.comp (measurable_const.prodMk measurable_id))).aemeasurable
      (hcb.mul (hFbm.comp (measurable_const.prodMk measurable_id))).aemeasurable).symm
  simp_rw [hprod]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun q => ?_
    have e : ∀ ω, ENNReal.ofReal (f q.1 * nA ε q.1) * Fa (ω, q.1) * (ENNReal.ofReal (f q.2 * nB δ q.2) * Fb (ω, q.2)) =
        ENNReal.ofReal (f q.1 * nA ε q.1) * ENNReal.ofReal (f q.2 * nB δ q.2) * (Fa (ω, q.1) * Fb (ω, q.2)) :=
      fun ω => by ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    rfl
  · refine Measurable.aemeasurable ?_
    refine ((hca.comp (measurable_fst.comp measurable_snd)).mul (hFam.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))).mul ((hcb.comp (measurable_snd.comp measurable_snd)).mul
      (hFbm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

/-- **Step 1 integrated**: `E[bad^A_ε] ≤ (∫ f n_A(ε,·)) · pTail(n₀)`, given the covariance bounds of step 1 on the
support of `f`. -/
theorem lintegral_badM_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    {α gb c : ℝ} (hα : 0 ≤ α) (hb : α < gb) {G : ℕ → Rd d → I} (n0 : ℕ) {A : ℝ → Rd d → I} {nA : ℝ → Rd d → ℝ}
    {f : Rd d → ℝ} (hf : Measurable f) {ε : ℝ} {R : ℝ} (hfR : ∀ x, R < ‖x‖ → f x = 0)
    (hAm : Measurable fun q : Ω × Rd d => Z (A ε q.2) q.1) (hAv : Measurable fun x => cov[Z (A ε x), Z (A ε x); P])
    (hGm : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1) (hnA : Measurable (nA ε))
    (hvar : ∀ k : ℕ, ∀ x : Rd d, ‖x‖ ≤ R → cov[Z (G k x), Z (G k x); P] ≤ k + c)
    (hup : ∀ k : ℕ, ∀ x : Rd d, ‖x‖ ≤ R → cov[Z (G k x), Z (A ε x); P] ≤ k + c) :
    ∫⁻ ω, badM P Z α gb G n0 A nA f ε ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal (f x * nA ε x)) * ENNReal.ofReal (pTail c α gb n0) := by
  unfold badM
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    by_cases hx : ‖x‖ ≤ R
    · refine mul_le_mul_of_nonneg_left ?_ bot_le
      refine (lintegral_wickZ_one_sub_goodW_le hZ hZm hZc G hα hb.le _ x (A ε x)
        (fun k _ => hvar k x hx) (fun k _ => hup k x hx)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le k)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum]
      unfold pTail
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hr1 := tailR_lt_one hb
      unfold tailR at hr1
      have h := geom_sum_Ico_le_of_lt_one (m := n0) (n := scaleIdx ε + 1) (Real.exp_pos _).le hr1
      have e : Finset.Icc n0 (scaleIdx ε) = Finset.Ico n0 (scaleIdx ε + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [e]
      exact h
    · simp only [hfR x (not_le.1 hx), zero_mul, ENNReal.ofReal_zero, zero_mul, le_refl]
  · refine Measurable.aemeasurable ?_
    exact ((hf.mul hnA).ennreal_ofReal.comp measurable_snd).mul
      (((measurable_wickZ_joint hAm hAv).mul ((measurable_goodW_joint hGm gb _).const_sub 1)).ennreal_ofReal)

end LBMHigherDim
