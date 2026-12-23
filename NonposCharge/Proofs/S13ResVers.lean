import NonposCharge.Proofs.S13ResField
import NonposCharge.Checks.S13

/-!
# `Ψ_t * h` and the residual field `h_t - Ψ_t * h` (for Lemma 13.1(b))
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} (Ψ : ResidKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
theorem integral_dil_sub (t : ℝ) (x : Space d) : ∫ z, Ψ.dil t (x - z) = 1 := by
  rw [integral_sub_left_eq_self (Ψ.dil t) volume x]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  simp only [ResidKernel.dil]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume Ψ.toFun _ (hR := h2.le), Ψ.integral_eq_one]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact mul_inv_cancel₀ (pow_pos h2 _).ne'

omit [NeZero d] in
theorem tendsto_integral_cutTest {t : ℝ} (ht : 0 ≤ t) (χ : Test d) (hχ : χ 0 = 1) (x : Space d) :
    Tendsto (fun N => ∫ z, Ψ.cutTest t χ N x z) atTop (𝓝 1) := by
  obtain ⟨A, hA⟩ := exists_cfun_adm Ψ ht χ x
  rw [← integral_dil_sub Ψ t x]
  simp_rw [cutTest_eq]
  refine tendsto_integral_of_dominated_convergence (fun z => A * wt z) (fun N => (hA _).cont.aestronglyMeasurable)
    (integrable_wt.const_mul A) (fun N => Eventually.of_forall (hA _).bound) (Eventually.of_forall fun z => ?_)
  have hc : Continuous fun s : ℝ => cfun Ψ t χ x s z := (χ.continuous.comp ((continuous_id.pow 2).smul continuous_const)).mul continuous_const
  have h := (hc.tendsto 0).comp tendsto_param
  simpa [cfun, hχ, Function.comp_def] using h

theorem h_apply (S : Setup K P) (ω : Ω) (φ : Test d) :
    S.h ω φ = fineCoarseSum S.Hfine S.g ω φ - S.sphereConst ω * ∫ x, φ x := by
  rw [S.h_eq_spherePinnedField]
  change addConst _ (-S.sphereConst ω) φ = _
  rw [addConst_apply]; ring

theorem measurable_sphereConst (S : Setup K P) : Measurable S.sphereConst :=
  (measurable_sphereAvg_left 1 0).comp S.isPrePinned.measurable

/-- The kernel of the residual field. -/
def evec (t : ℝ≥0) (x : Space d) : WhiteNoiseIndex d :=
  (if t = 0 then 0 else HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x) + coarseVector K ⟨1, zero_lt_one⟩ x -
    cvec K (nice_dil Ψ t.2) x

theorem ae_sharp_eq (S : Setup K P) (t : ℝ≥0) (x : Space d) : (fun ω => S.H 0 t x ω) =ᵐ[P]
    S.W (if t = 0 then 0 else HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x) := by
  split_ifs with h
  · subst h
    have h0 : S.W 0 =ᵐ[P] fun _ => (0 : ℝ) := by simpa using S.whiteNoise.sub_ae 0 0
    filter_upwards [h0] with ω hω
    rw [hω]; exact S.band_self 0 x ω
  · exact (S.band 0 t (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))).ae_eq x

theorem ae_contDiff_sharp (hd : 3 ≤ d) (S : Setup K P) (t : ℝ≥0) : ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => S.H 0 t x ω := by
  rcases eq_or_ne t 0 with rfl | h
  · refine Eventually.of_forall fun ω => ?_
    have : (fun x => S.H 0 ((0 : ℝ≥0) : ℝ) x ω) = fun _ => 0 := funext fun x => S.band_self 0 x ω
    rw [this]; exact contDiff_const
  · exact (band_field_smooth hd S (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (lt_add_one (t : ℝ))).1

/-- **Existence of `Ψ_t * h`**, with its smoothness and the kernel of the residual field. -/
theorem exists_isResidField (hd : 3 ≤ d) (S : Setup K P) : ∃ Y, IsResidField S Ψ Y ∧ ∀ t : ℝ≥0,
    (∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t ω) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.ht t ω - Y t ω)) ∧
    ∀ x, (fun ω => (S.ht t ω - Y t ω) x) =ᵐ[P] S.W (evec Ψ t x) := by
  choose V hVc hVm hV hVs hVl using fun t : ℝ≥0 => exists_conv Ψ S t
  let Y : ℝ≥0 → Ω → C(Space d, ℝ) := fun t ω => ⟨fun x => V t x ω - S.sphereConst ω, (hVc t ω).sub continuous_const⟩
  refine ⟨Y, ⟨fun t => ContinuousMap.measurable_iff_eval.2 fun x => (hVm t x).sub (measurable_sphereConst S), fun t χ hχ => ?_⟩,
    fun t => ⟨?_, fun x => ?_⟩⟩
  · have hχ0 : χ 0 = 1 := hχ.self_of_nhds
    filter_upwards [hVl t χ hχ0] with ω hω x
    simp_rw [h_apply]
    have h := (hω x).sub ((tendsto_integral_cutTest Ψ t.2 χ hχ0 x).const_mul (S.sphereConst ω))
    rwa [mul_one] at h
  · filter_upwards [hVs t, ae_contDiff_sharp hd S t, S.ae_contDiff_g] with ω h1 h2 h3
    have h4 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t ω) := h1.sub contDiff_const
    refine ⟨h4, ContDiff.sub (f := fun x => S.ht t ω x) ?_ h4⟩
    exact h2.add (h3.sub contDiff_const)
  · filter_upwards [hV t x, ae_sharp_eq S t x, S.coarse.ae_eq x, S.whiteNoise.sub_ae ((if t = 0 then 0 else
      HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x) + coarseVector K ⟨1, zero_lt_one⟩ x) (cvec K (nice_dil Ψ t.2) x),
      S.whiteNoise.add_ae (if t = 0 then 0 else HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x)
        (coarseVector K ⟨1, zero_lt_one⟩ x)] with ω h1 h2 h3 h4 h5
    rw [evec, h4, h5, ← h1, ← h2]
    change (S.H 0 t x ω + (S.g ω x - S.sphereConst ω)) - (V t x ω - S.sphereConst ω) = _
    rw [h3, coarseIntegral]; ring

/-- `Ψ_t * h` is unique up to a null set. -/
theorem residField_unique {S : Setup K P} {Y Y' : ℝ≥0 → Ω → C(Space d, ℝ)} (hY : IsResidField S Ψ Y) (hY' : IsResidField S Ψ Y') (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Y t ω = Y' t ω := by
  obtain ⟨θ, hθ⟩ := exists_isCutoff (d := d)
  have hχ : ∀ᶠ y in 𝓝 (0 : Space d), θ y = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    exact hθ.one y (by simpa using hy)
  filter_upwards [hY.ae_lim t _ hχ, hY'.ae_lim t _ hχ] with ω h1 h2
  exact ContinuousMap.ext fun x => tendsto_nhds_unique (h1 x) (h2 x)

end NonposCharge.Proofs.S13Res
