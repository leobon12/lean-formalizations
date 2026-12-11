import GMCTilings.Field.RadialInput
import GMCTilings.Cone.Drawdown

/-!
# Block A discharges block C's named input

`Cone.RadialInput (lgfRadialLaw d)`, for every `d ≥ 3`: `S` is a probability law, `S_0 = 0`, stationary increments, sublinearity, Gaussian marginals with variance at most `|t|`, and the second moment
of the supremum on `[-1, 0]` (Lemma 2.C with (2.b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace GMCTilings

variable {d : ℕ}

/-- `φ(|t|) ≤ |t|`. -/
lemma phiMA_abs_le (hd : 3 ≤ d) (t : ℝ) : phiMA d |t| ≤ |t| := by
  have := abs_phiMA_sub_le (d := d) hd |t| 0
  rw [phiMA_zero, sub_zero, sub_zero, abs_abs] at this
  exact (le_abs_self _).trans this

/-- The supremum of `|S|` on `[-1, 0]`. -/
noncomputable def supBack (S : C(ℝ, ℝ)) : ℝ := ‖S.restrict (Icc (-1 : ℝ) 0)‖

lemma continuous_supBack : Continuous supBack := by
  unfold supBack
  exact continuous_norm.comp (ContinuousMap.continuous_restrict _)

lemma abs_le_supBack (S : C(ℝ, ℝ)) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) : |S u| ≤ supBack S := by
  have := (S.restrict (Icc (-1 : ℝ) 0)).norm_coe_le_norm ⟨u, hu⟩
  rw [Real.norm_eq_abs] at this
  exact this

/-- The bound of `supBack` by the supremum on `[0, 1]` of the reversal. -/
lemma ofReal_supBack_sq_le (S : C(ℝ, ℝ)) :
    ENNReal.ofReal (supBack S ^ 2) ≤ ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (pathRev S t ^ 2) := by
  have hne : Nonempty (Icc (-1 : ℝ) 0) := ⟨⟨0, by simp⟩⟩
  set g := S.restrict (Icc (-1 : ℝ) 0) with hg
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (g.continuous.norm.continuousOn)
  have hxle : ‖g‖ ≤ ‖g x‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => hx (mem_univ y)
  have hxeq : ‖g‖ = |S x.1| := le_antisymm hxle (by
    have := g.norm_coe_le_norm x
    rwa [Real.norm_eq_abs] at this)
  refine le_iSup₂_of_le (-x.1) ⟨by linarith [x.2.2], by linarith [x.2.1]⟩ ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  show ‖g‖ ^ 2 = (-S (- -x.1)) ^ 2
  rw [hxeq, neg_neg, neg_sq, sq_abs]

/-- **`E sup_{u∈[-1,0]} S_u² < ∞`**, from Lemma 2.C and (2.b). -/
theorem lintegral_supBack_sq_lt_top (hd : 3 ≤ d) :
    ∫⁻ S, ENNReal.ofReal (supBack S ^ 2) ∂(lgfRadialLaw d) < ⊤ := by
  have hmS : Measurable fun S : C(ℝ, ℝ) => ENNReal.ofReal (supBack S ^ 2) :=
    (continuous_supBack.measurable.pow_const 2).ennreal_ofReal
  -- by (2.b), the integrand may be evaluated at `pathRev S`
  have e1 : ∫⁻ S, ENNReal.ofReal (supBack S ^ 2) ∂(lgfRadialLaw d) =
      ∫⁻ S, ENNReal.ofReal (supBack (pathRev S) ^ 2) ∂(lgfRadialLaw d) := by
    conv_lhs => rw [← map_pathRev_lgfRadialLaw hd]
    exact lintegral_map hmS measurable_pathRev
  rw [e1]
  have hrr : ∀ S : C(ℝ, ℝ), pathRev (pathRev S) = S := fun S => by
    ext t
    simp [pathRev]
  have hle : ∀ S : C(ℝ, ℝ), ENNReal.ofReal (supBack (pathRev S) ^ 2) ≤
      ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (S t ^ 2) := fun S => by
    have := ofReal_supBack_sq_le (pathRev S)
    rwa [hrr] at this
  refine (lintegral_mono hle).trans_lt ?_
  -- transfer to the Wiener law
  rw [← map_twoSidedWienerLaw_maPath hd]
  have hm2 : Measurable fun S : C(ℝ, ℝ) => ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (S t ^ 2) := by
    -- the supremum over `[0,1]` is the supremum of the (continuous) function `pathRev`-free form
    have : (fun S : C(ℝ, ℝ) => ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (S t ^ 2)) =
        fun S => ENNReal.ofReal (‖S.restrict (Icc (0 : ℝ) 1)‖ ^ 2) := by
      funext S
      have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
      set g := S.restrict (Icc (0 : ℝ) 1) with hg
      obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (g.continuous.norm.continuousOn)
      have hxle : ‖g‖ ≤ ‖g x‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => hx (mem_univ y)
      have hxeq : ‖g‖ = |S x.1| := le_antisymm hxle (by
        have := g.norm_coe_le_norm x
        rwa [Real.norm_eq_abs] at this)
      apply le_antisymm
      · refine iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
        have := g.norm_coe_le_norm ⟨t, ht⟩
        rw [Real.norm_eq_abs] at this
        have h2 : |S t| ≤ ‖g‖ := this
        calc S t ^ 2 = |S t| ^ 2 := (sq_abs _).symm
          _ ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      · refine le_iSup₂_of_le x.1 x.2 (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        rw [hxeq, sq_abs]
    rw [this]
    have hc : Continuous fun S : C(ℝ, ℝ) => ‖S.restrict (Icc (0 : ℝ) 1)‖ :=
      continuous_norm.comp (ContinuousMap.continuous_restrict _)
    exact (hc.measurable.pow_const 2).ennreal_ofReal
  rw [lintegral_map hm2 (measurable_maPath d)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_SSupSq_lt_top (d := d) hd isBMPath_id)
  filter_upwards [isBMPath_id.ae_polyGrowth] with f hf
  have hf' : PolyGrowth f := hf
  have e2 : ∀ t, maPath d f t = Sd d f t := maPath_apply hd hf'
  simp only [e2]
  exact le_rfl

/-- **`Cone.RadialInput (lgfRadialLaw d)`**: block A discharges block C's named input. -/
theorem radialInput_lgfRadialLaw (hd : 3 ≤ d) : Cone.RadialInput (lgfRadialLaw d) := by
  have hprob := radial_lgf_prob d hd
  have hG := isGaussianProcess_lgfRadialLaw (d := d) hd
  refine ⟨hprob, ae_eval_zero_lgfRadialLaw hd, map_pathShift_lgfRadialLaw hd, ?_, ⟨0, fun t => ?_⟩, ?_⟩
  · filter_upwards [radial_lgf_sublinear d hd] with S hS
    exact (Cone.isSublinear_iff_tendsto S).2 hS
  · refine ⟨(phiMA d |t|).toNNReal, ?_, ?_⟩
    · have := (hG.hasGaussianLaw_eval t).map_eq_gaussianReal
      rw [integral_eval_lgfRadialLaw hd, variance_eval_lgfRadialLaw hd] at this
      exact this
    · rw [Real.coe_toNNReal', add_zero]
      exact max_le (phiMA_abs_le hd t) (abs_nonneg t)
  · refine ⟨supBack, continuous_supBack.measurable, fun S u hu => abs_le_supBack S hu, ?_⟩
    rw [memLp_two_iff_integrable_sq continuous_supBack.measurable.aestronglyMeasurable]
    refine ⟨(continuous_supBack.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun S => sq_nonneg _)]
    exact lintegral_supBack_sq_lt_top hd

end GMCTilings
