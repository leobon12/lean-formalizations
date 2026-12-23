import NonposCharge.Proofs.S13ResCut
import NonposCharge.Proofs.S13ResRep
import NonposCharge.Proofs.S02Band

/-!
# The field `Ψ_t * h` exists (for Lemma 13.1(b))
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} (Ψ : ResidKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem memLp_cfun {t : ℝ} (ht : 0 ≤ t) (χ : Test d) (x : Space d) (s : ℝ) : MemLp (tfun K (cfun Ψ t χ x s)) 2 volume :=
  ((exists_cfun_adm Ψ ht χ x).choose_spec s).memLp K

/-- The kernel of the pairing with `χ(s²·) Ψ_t(x-·)`. -/
def cutVec {t : ℝ} (ht : 0 ≤ t) (χ : Test d) (x : Space d) (s : ℝ) : WhiteNoiseIndex d := (memLp_cfun Ψ ht χ x s).toLp _

theorem exists_cutVec_lip {t : ℝ} (ht : 0 ≤ t) (χ : Test d) (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (x x' : Space d) (s s' : ℝ),
    ‖x‖ ≤ R → ‖x'‖ ≤ R → ‖cutVec Ψ ht χ x s - cutVec Ψ ht χ x' s'‖ ≤ L * (‖x - x'‖ + |s - s'|) := by
  obtain ⟨L, hL0, hL⟩ := exists_cfun_lip Ψ ht χ R
  refine ⟨L * ‖(memLp_env K).toLp _‖, by positivity, fun x x' s s' hx hx' => ?_⟩
  rw [mul_right_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hi : ∀ x s, Integrable (cfun Ψ t χ x s) := fun x s => ((exists_cfun_adm Ψ ht χ x).choose_spec s).integrable
  filter_upwards [Lp.coeFn_sub (cutVec Ψ ht χ x s) (cutVec Ψ ht χ x' s'), (memLp_cfun Ψ ht χ x s).coeFn_toLp,
    (memLp_cfun Ψ ht χ x' s').coeFn_toLp, (memLp_env K).coeFn_toLp] with p h1 h2 h3 h4
  rw [h1, Pi.sub_apply, cutVec, cutVec, h2, h3, h4, ← tfun_sub K (hi x s) (hi x' s'), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (env_nonneg K p)]
  exact abs_tfun_le K ⟨(continuous_cfun Ψ t χ x s).sub (continuous_cfun Ψ t χ x' s'), hL x x' s s' hx hx'⟩ p

/-- A version of the cutoff family which is continuous in the point and the cutoff parameter together. -/
theorem exists_cutVec_version {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (χ : Test d) :
    ∃ Z : Space d → ℝ → Ω → ℝ, (∀ ω, Continuous fun q : Space d × ℝ => Z q.1 q.2 ω) ∧ ∀ x s, Z x s =ᵐ[P] W (cutVec Ψ ht χ x s) := by
  obtain ⟨Y, hYc, -, hY⟩ := exists_version_of_lipschitz hW
      (fun q : Fin (d + 1) → ℝ => cutVec Ψ ht χ (WithLp.toLp 2 (Fin.tail q)) (q 0)) fun R => by
    obtain ⟨L, hL0, hL⟩ := exists_cutVec_lip Ψ ht χ (√(d : ℝ) * R)
    refine ⟨L * (√(d : ℝ) + 1), by positivity, fun q q' hq hq' => ?_⟩
    have hR : ∀ a : Fin (d + 1) → ℝ, ‖(WithLp.toLp 2 (Fin.tail a) : Space d)‖ ≤ √(d : ℝ) * ‖a‖ := fun a =>
      (norm_toLp_le_sqrt_dim_mul_norm (Fin.tail a)).trans (mul_le_mul_of_nonneg_left (norm_fin_tail_le a) (Real.sqrt_nonneg _))
    refine (hL _ _ _ _ ((hR q).trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)))
      ((hR q').trans (mul_le_mul_of_nonneg_left hq' (Real.sqrt_nonneg _)))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    have h1 : ‖(WithLp.toLp 2 (Fin.tail q) : Space d) - WithLp.toLp 2 (Fin.tail q')‖ ≤ √(d : ℝ) * ‖q - q'‖ := by
      rw [← WithLp.toLp_sub]; exact hR (q - q')
    have h2 : |q 0 - q' 0| ≤ ‖q - q'‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q - q') 0
    linarith
  have hp : Continuous fun p : Space d × ℝ => (Fin.cons p.2 (WithLp.ofLp p.1) : Fin (d + 1) → ℝ) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using (continuous_snd : Continuous fun p : Space d × ℝ => p.2)
    · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_fst : Continuous fun p : Space d × ℝ => p.1))
  refine ⟨fun x h => Y (Fin.cons h (WithLp.ofLp x)), fun ω => (hYc ω).comp hp, fun x h => ?_⟩
  simpa only [Fin.tail_cons, Fin.cons_zero, WithLp.toLp_ofLp] using hY (Fin.cons h (WithLp.ofLp x))

omit [NeZero d] in
theorem cutTest_eq (t : ℝ) (χ : Test d) (N : ℕ) (x : Space d) :
    (Ψ.cutTest t χ N x : Space d → ℝ) = cfun Ψ t χ x ((2 : ℝ) ^ (-(N : ℝ) / 2)) := by
  funext z
  change χ _ * _ = χ _ * _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 4
  push_cast; ring

theorem tendsto_param : Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℝ) / 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => -(N : ℝ) / 2) atTop atBot := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    simpa only [neg_div, Function.comp_def] using tendsto_neg_atTop_atBot.comp h1
  exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp h

/-- `Ψ_t * (H_{0,∞} + g)`. -/
theorem exists_conv (S : Setup K P) (t : ℝ≥0) : ∃ V : Space d → Ω → ℝ, (∀ ω, Continuous fun x => V x ω) ∧ (∀ x, Measurable (V x)) ∧
    (∀ x, V x =ᵐ[P] S.W (cvec K (nice_dil Ψ t.2) x)) ∧ (∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => V x ω) ∧
    ∀ χ : Test d, χ 0 = 1 → ∀ᵐ ω ∂P, ∀ x, Tendsto (fun N => fineCoarseSum S.Hfine S.g ω (Ψ.cutTest t χ N x)) atTop (𝓝 (V x ω)) := by
  have hs := contDiff_cvec K (nice_dil Ψ t.2)
  obtain ⟨V, hVc, hVm, hV⟩ := exists_version_of_contDiff S.whiteNoise (hs.of_le (by exact_mod_cast le_top))
  refine ⟨V, hVc, hVm, hV, ae_contDiff_of_contDiff S.whiteNoise hs hVc hV, fun χ hχ => ?_⟩
  obtain ⟨Z, hZc, hZ⟩ := exists_cutVec_version Ψ S.whiteNoise t.2 χ
  have h0 : ∀ᵐ ω ∂P, ∀ x, Z x 0 ω = V x ω := by
    refine ae_forall_eq_of_continuous (X := fun x ω => Z x 0 ω) (fun ω => (hZc ω).comp (continuous_id.prodMk continuous_const)) hVc fun x => ?_
    refine (hZ x 0).trans (EventuallyEq.trans (Eq.eventuallyEq ?_) (hV x).symm)
    congr 1
    refine Lp.ext (((memLp_cfun Ψ t.2 χ x 0).coeFn_toLp).trans (EventuallyEq.trans (Eq.eventuallyEq ?_) (coeFn_cvec K _ x).symm))
    congr 1
    funext z
    simp [cfun, hχ]
  have hN : ∀ᵐ ω ∂P, ∀ (N : ℕ) (x : Space d), fineCoarseSum S.Hfine S.g ω (Ψ.cutTest t χ N x) = Z x ((2 : ℝ) ^ (-(N : ℝ) / 2)) ω := by
    refine ae_all_iff.2 fun N => ?_
    refine ae_forall_eq_of_continuous (X := fun x ω => fineCoarseSum S.Hfine S.g ω (Ψ.cutTest t χ N x))
      (Y := fun x ω => Z x ((2 : ℝ) ^ (-(N : ℝ) / 2)) ω)
      (fun ω => (fineCoarseSum S.Hfine S.g ω).continuous.comp (continuous_cutTest Ψ t χ N))
      (fun ω => (hZc ω).comp (continuous_id.prodMk continuous_const)) fun x => ?_
    refine (S.isPrePinned.ae_pairing _).trans (EventuallyEq.trans (Eq.eventuallyEq ?_) (hZ x _).symm)
    congr 1
    refine Lp.ext ((coeFn_prePinnedVector K _).trans (EventuallyEq.trans (Eq.eventuallyEq ?_) ((memLp_cfun Ψ t.2 χ x _).coeFn_toLp).symm))
    rw [cutTest_eq]; rfl
  filter_upwards [h0, hN] with ω h1 h2 x
  simp_rw [h2, ← h1 x]
  have hc : Continuous fun s : ℝ => Z x s ω := (hZc ω).comp (continuous_const.prodMk continuous_id)
  exact (hc.tendsto 0).comp tendsto_param

end NonposCharge.Proofs.S13Res
