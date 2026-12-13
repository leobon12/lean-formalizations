import LFPPSmallDisorder.Bridge.Difference
import LFPPSmallDisorder.Bridge.Coupling
import LFPPSmallDisorder.Bridge.Measurable
import HigherDimLQGMetric.KernelIndep.GenericSup
import HigherDimLQGMetric.KernelIndep.Asymptotic
import HigherDimLQGMetric.KernelIndep.KernelIndep

/-!
# B3 (part 2) — Mollified field versus band field, uniformly on the box (packet P-LS-B3)

SD (1.2) l. 39–47; LS-L1 N7 (blueprint `blueprint/LS-L1.md` §5.2, Steps 1 and 4). Plan
`planning/PACKETS-LS.md` §8 B3, headline `P_B3_coupling_sup`.

Coupling: B2's white noise `sdWN d`, its LGF `sdLGF d` and SD's normalized field `sdHn d` (`Bridge/Coupling`),
the kernel `κ₀ = kappa0 d` of the host Gram vector, and band versions `H ε` of `H_{ε,1}` built from the same
white noise (`HigherDimLQGMetric.exists_bandVersion_family`).

* `sdB3_rem_ae_eq`: `h*_ε(x) − H_ε(x) = W(sdRemVec φ ε x)` a.s. for the unnormalized field (each `x`);
* `sdB3_sdField_sdHn`: `h*_ε` of the normalized field is that of `sdLGF` minus the one random constant
  `S = sphereAvg (sdLGF ω) 1 0` (`L1:N4#normalization`, Step 1 of the blueprint; `∫ φ = 1`);
* `sdB3_sup_tail` (**`L1:N7`**): Gaussian tail of the supremum over the box `[-2, 2]^d` of the remainder.
  The box is reached through the 1-Lipschitz clamp `sdClamp`, and the chaining/union bound is the host's
  `HigherDimLQGMetric.vecSup_tail` (a grid of mesh `ε` plus the block tail for any continuous
  W-representation `z ↦ W(v_z)` with `‖v_z‖² ≤ V`, `‖v_z − v_w‖² ≤ L ‖z − w‖² / ε²`; this closes the SOURCE_GAP
  `L1:N7#block-tail` with no copy needed), fed with `L1:N5` and `L1:N6`;
* headline `P_B3_coupling_sup` (probe text verbatim).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd WN bandVec)
open HigherDimLQGMetric (TestRd DistRd testAffinePull gramVec subTheta theta kappa0)

variable {d : ℕ}

/-! ## The clamp onto the box `[-2, 2]^d` -/

/-- Coordinatewise clamp onto `[-2, 2]^d`. -/
def sdClamp (z : Rd d) : Rd d := WithLp.toLp 2 fun i => max (min (z i) 2) (-2)

theorem sdClamp_apply (z : Rd d) (i : Fin d) : sdClamp z i = max (min (z i) 2) (-2) := rfl

theorem sdClamp_mem_box (z : Rd d) : sdClamp z ∈ HigherDimLFPP.Osc.box (0 : Rd d) 2 := by
  intro i
  rw [sdClamp_apply]
  simp only [PiLp.zero_apply, sub_zero, abs_le]
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by norm_num)

theorem sdClamp_of_mem {z : Rd d} (hz : ∀ i, |z i| ≤ 2) : sdClamp z = z := by
  ext i
  rw [sdClamp_apply, min_eq_left (abs_le.1 (hz i)).2, max_eq_left (abs_le.1 (hz i)).1]

theorem norm_sdClamp_sub_le (z w : Rd d) : ‖sdClamp z - sdClamp w‖ ≤ ‖z - w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simp only [PiLp.sub_apply, sdClamp_apply, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

theorem continuous_sdClamp : Continuous (sdClamp : Rd d → Rd d) :=
  (LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact norm_sdClamp_sub_le z w).continuous

/-- Points of the box `[-2, 2]^d` have norm at most `2 √d`. -/
theorem sdB3_norm_le_of_mem_box {z : Rd d} (hz : z ∈ HigherDimLFPP.Osc.box (0 : Rd d) 2) :
    ‖z‖ ≤ Real.sqrt d * 2 := by
  have h := HigherDimLFPP.Osc.norm_sub_le_sqrt_mul z 0
  rw [sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  have := hz i
  simp only [PiLp.zero_apply, sub_zero] at this
  simpa only [WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs] using this

/-! ## The white-noise representation and the normalization constant -/

/-- `h*_ε(x) − H_ε(x) = W(sdRemVec φ ε x)` a.s., for the unnormalized field `sdLGF d`. -/
theorem sdB3_rem_ae_eq (hd : 1 ≤ d) (φ : TestRd d) {H : Rd d → (ℕ → ℝ) → ℝ} {ε : ℝ}
    (hH : HigherDimLFPP.IsBandVersion LQGDimension.ExistAsm.stdP (sdWN d) (kappa0 d) ε 1 H)
    (x : Rd d) :
    (fun ω => sdField φ ε (sdLGF d ω) x - H x ω) =ᵐ[LQGDimension.ExistAsm.stdP]
      sdWN d (sdRemVec φ ε x) := by
  have hW := (sdPair_spec (d := d) hd).1
  filter_upwards [(sdPair_spec (d := d) hd).2.2 (testAffinePull (-ε) x φ), hH.ae_eq x,
    hW.sub_ae (sdFieldVec φ ε x) (bandVec (kappa0 d) ε 1 x),
    hW.smul_ae (ε ^ d)⁻¹ (gramVec (subTheta (testAffinePull (-ε) x φ)))] with ω h1 h2 h3 h4
  rw [sdRemVec, h3, sdFieldVec, h4, sdField, h1, h2]

/-- The random constant of the normalization: `S ω = sphereAvg (sdLGF d ω) 1 0`. -/
def sdNormConst (d : ℕ) (ω : ℕ → ℝ) : ℝ := HigherDimLQGMetric.sphereAvg (sdLGF d ω) 1 0

/-- **Step 1 (normalization)**: `h*_ε` of SD's normalized field is `h*_ε` of `sdLGF` minus `S`
(`φ` has mass one). -/
theorem sdB3_sdField_sdHn {φ : TestRd d} (h1 : ∫ x, φ x = 1) {ε : ℝ} (hε : 0 < ε) (ω : ℕ → ℝ)
    (x : Rd d) : sdField φ ε (sdHn d ω) x = sdField φ ε (sdLGF d ω) x - sdNormConst d ω := by
  rw [sdField, sdField, sdHn, HigherDimLQGMetric.addConst_apply, sdB3_integral_pull h1 hε x,
    mul_add, ← sdNormConst]
  field_simp
  ring

theorem sdB3_measurable_sdNormConst (hd : 2 ≤ d) : Measurable (sdNormConst d) := by
  have e : sdNormConst d = fun ω => sdLGF d ω (theta d) - sdHn d ω (theta d) := by
    funext ω
    rw [sdHn, HigherDimLQGMetric.addConst_apply, HigherDimLQGMetric.integral_theta, mul_one,
      sdNormConst]
    ring
  rw [e]
  exact ((HigherDimLQGMetric.measurable_distOn_apply _).comp
      (sdPair_spec (d := d) (by omega)).2.1.measurable).sub
    ((HigherDimLQGMetric.measurable_distOn_apply _).comp (measurable_sdHn hd))

/-- A real random variable has vanishing tails. -/
theorem sdB3_tendsto_measure_abs_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : Measurable S) :
    Tendsto (fun c : ℝ => P {ω | c < |S ω|}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun c : ℝ => {ω | c < |S ω|})
    (fun c => (measurableSet_lt measurable_const (continuous_abs.measurable.comp hS)).nullMeasurableSet)
    (fun c c' hcc' ω hω => lt_of_le_of_lt hcc' hω) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ c : ℝ, {ω | c < |S ω|}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨|S ω|, le_rfl⟩
  rw [he, measure_empty] at h
  exact h

/-! ## The supremum tail (`L1:N7`) -/

theorem sdB3_box_sup_bddAbove {f : Rd d → ℝ} (hf : Continuous f) :
    BddAbove (Set.range fun z : HigherDimLFPP.Osc.box (0 : Rd d) 2 => f z.1) := by
  obtain ⟨M, hM⟩ := (HigherDimLFPP.Osc.isCompact_box (0 : Rd d) 2).bddAbove_image
    hf.continuousOn
  exact ⟨M, by rintro _ ⟨z, rfl⟩; exact hM ⟨z.1, z.2, rfl⟩⟩

/-- **`L1:N7`** (Lemma A.1 of [1] in every dimension, for SD's mollifier): Gaussian tail of the
supremum over `[-2, 2]^d` of `h*_ε − H_ε` for the unnormalized field, uniformly in `ε ∈ (0, 1)`. -/
theorem sdB3_sup_tail (hd : 2 ≤ d) {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) :
    ∃ V L : ℝ, 0 < V ∧ 0 < L ∧ ∀ H : ℝ → Rd d → (ℕ → ℝ) → ℝ,
      (∀ ε ∈ Ioo (0 : ℝ) 1,
        HigherDimLFPP.IsBandVersion LQGDimension.ExistAsm.stdP (sdWN d) (kappa0 d) ε 1 (H ε)) →
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
        LQGDimension.ExistAsm.stdP {ω |
          HigherDimLFPP.SupB.supMean d L V (d * Real.log (4 / ε + 1)) + u ≤
            ⨆ z : HigherDimLFPP.Osc.box (0 : Rd d) 2,
              |sdField φ ε (sdLGF d ω) (sdClamp z.1) - H ε (sdClamp z.1) ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * V))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨V, hV, hVb⟩ := exists_sdRemVec_norm_sq_le h0 h1 (Real.sqrt d * 2)
  obtain ⟨L₁, hL₁, hL₁b⟩ := exists_sdRemVec_sub_sq_le h0 h1
  refine ⟨V, max L₁ (4 * V), hV, lt_max_of_lt_left hL₁, fun H hH ε hε u hu => ?_⟩
  have hW := (sdPair_spec (d := d) (by omega)).1
  have hε0 := hε.1
  set v : Rd d → WN d := fun z => sdRemVec φ ε (sdClamp z) with hv
  have hvV : ∀ z, ‖v z‖ ^ 2 ≤ V := fun z =>
    hVb ε hε _ (sdB3_norm_le_of_mem_box (sdClamp_mem_box z))
  have hvL : ∀ z w, ‖v z - v w‖ ^ 2 ≤ max L₁ (4 * V) * ‖z - w‖ ^ 2 / ε ^ 2 := by
    intro z w
    have hcw := norm_sdClamp_sub_le z w
    have hsq : ‖sdClamp z - sdClamp w‖ ^ 2 ≤ ‖z - w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcw 2
    have hq : ‖sdClamp z - sdClamp w‖ ^ 2 / ε ^ 2 ≤ ‖z - w‖ ^ 2 / ε ^ 2 := by gcongr
    have hq0 : 0 ≤ ‖sdClamp z - sdClamp w‖ ^ 2 / ε ^ 2 := by positivity
    rcases le_or_gt ‖sdClamp z - sdClamp w‖ ε with h | h
    · calc ‖v z - v w‖ ^ 2 ≤ L₁ * ‖sdClamp z - sdClamp w‖ ^ 2 / ε ^ 2 := hL₁b ε hε _ _ h
        _ = L₁ * (‖sdClamp z - sdClamp w‖ ^ 2 / ε ^ 2) := by ring
        _ ≤ max L₁ (4 * V) * (‖z - w‖ ^ 2 / ε ^ 2) :=
            mul_le_mul (le_max_left _ _) hq hq0 (hL₁.le.trans (le_max_left _ _))
        _ = max L₁ (4 * V) * ‖z - w‖ ^ 2 / ε ^ 2 := by ring
    · have h1' : 1 ≤ ‖sdClamp z - sdClamp w‖ ^ 2 / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hε0.le h.le 2
      have h2 : ‖v z - v w‖ ^ 2 ≤ 2 * ‖v z‖ ^ 2 + 2 * ‖v w‖ ^ 2 := by
        have := norm_sub_le (v z) (v w)
        nlinarith [norm_nonneg (v z - v w), norm_nonneg (v z), norm_nonneg (v w),
          sq_nonneg (‖v z‖ - ‖v w‖)]
      calc ‖v z - v w‖ ^ 2 ≤ 4 * V := by linarith [hvV z, hvV w]
        _ ≤ 4 * V * (‖sdClamp z - sdClamp w‖ ^ 2 / ε ^ 2) := le_mul_of_one_le_right (by linarith) h1'
        _ ≤ max L₁ (4 * V) * (‖z - w‖ ^ 2 / ε ^ 2) :=
            mul_le_mul (le_max_right _ _) hq hq0 ((by linarith : (0 : ℝ) ≤ 4 * V).trans
              (le_max_right _ _))
        _ = max L₁ (4 * V) * ‖z - w‖ ^ 2 / ε ^ 2 := by ring
  set X : Rd d → (ℕ → ℝ) → ℝ :=
    fun z ω => sdField φ ε (sdLGF d ω) (sdClamp z) - H ε (sdClamp z) ω with hX
  have hXc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    ((continuous_sdField φ hε0.ne' (sdLGF d ω)).comp continuous_sdClamp).sub
      (((hH ε hε).continuous ω).comp continuous_sdClamp)
  have hXm : ∀ z, Measurable (X z) := fun z =>
    ((measurable_sdField_apply φ ε (sdClamp z)).comp
      (sdPair_spec (d := d) (by omega)).2.1.measurable).sub ((hH ε hε).measurable (sdClamp z))
  have hXae : ∀ z, X z =ᵐ[LQGDimension.ExistAsm.stdP] sdWN d (v z) := fun z =>
    sdB3_rem_ae_eq (by omega) φ (hH ε hε) (sdClamp z)
  have h := HigherDimLQGMetric.vecSup_tail hW v hε0 (lt_max_of_lt_left hL₁) hV hvV hvL hXc hXm hXae
    (0 : Rd d) (by norm_num : (0 : ℝ) ≤ 2) hu
  rw [show (2 : ℝ) * 2 / ε = 4 / ε by ring] at h
  exact h

/-! ## The headline -/

/-- The convergence part of the headline, for B2's coupling and any band family on its white noise. -/
theorem sdB3_tendsto (hd : 2 ≤ d) {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    {δ : ℝ} (hδ : 0 < δ) (H : ℝ → Rd d → (ℕ → ℝ) → ℝ)
    (hH : ∀ ε ∈ Ioo (0 : ℝ) 1,
      HigherDimLFPP.IsBandVersion LQGDimension.ExistAsm.stdP (sdWN d) (kappa0 d) ε 1 (H ε)) :
    Tendsto (fun ε : ℝ => LQGDimension.ExistAsm.stdP
      {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧ δ * Real.log ε⁻¹ < |sdField φ ε (sdHn d ω) x - H ε x ω|})
      (𝓝[>] 0) (𝓝 0) := by
  have hW := (sdPair_spec (d := d) (by omega)).1
  have := hW.isProbabilityMeasure
  obtain ⟨V, L, hV, hL, htail⟩ := sdB3_sup_tail hd h0 h1
  have hSm := sdB3_measurable_sdNormConst hd
  have hlog := HigherDimLQGMetric.log_inv_tendsto_atTop
  have htS : Tendsto (fun ε : ℝ => LQGDimension.ExistAsm.stdP
      {ω | δ / 2 * Real.log ε⁻¹ < |sdNormConst d ω|}) (𝓝[>] 0) (𝓝 0) :=
    (sdB3_tendsto_measure_abs_gt hSm).comp (hlog.const_mul_atTop (half_pos hδ))
  have htG : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * Real.exp (-(Real.log ε⁻¹ / (2 * V)))))
      (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ => Real.log ε⁻¹ / (2 * V)) (𝓝[>] 0) atTop :=
      hlog.atTop_div_const (by positivity)
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul 2
    have he' := ENNReal.tendsto_ofReal he
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using he'
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (HigherDimLFPP.SupB.supMean d L V (d * Real.log (4 / ε + 1)) +
        Real.sqrt (Real.log ε⁻¹)) / Real.log ε⁻¹ < δ / 2 :=
    (HigherDimLQGMetric.supMean_plus_sqrt_sublinear d L V).eventually
      (Iio_mem_nhds (half_pos hδ))
  have hsum := htG.add htS
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hsmall] with ε hε hsmallε
  have hε0 := hε.1
  have hℓ : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 hε)
  set ℓ := Real.log ε⁻¹ with hℓdef
  set m := HigherDimLFPP.SupB.supMean d L V (d * Real.log (4 / ε + 1)) with hm
  have hm' : m + Real.sqrt ℓ < δ / 2 * ℓ := by
    have := (div_lt_iff₀ hℓ).1 hsmallε
    linarith
  have hsub : {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧ δ * ℓ < |sdField φ ε (sdHn d ω) x - H ε x ω|} ⊆
      {ω | m + Real.sqrt ℓ ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Rd d) 2,
          |sdField φ ε (sdLGF d ω) (sdClamp z.1) - H ε (sdClamp z.1) ω|} ∪
        {ω | δ / 2 * ℓ < |sdNormConst d ω|} := by
    rintro ω ⟨x, hx, hlt⟩
    by_cases hS : δ / 2 * ℓ < |sdNormConst d ω|
    · exact Or.inr hS
    · left
      replace hS := not_lt.1 hS
      rw [sdB3_sdField_sdHn h1 hε0] at hlt
      have hxb : x ∈ HigherDimLFPP.Osc.box (0 : Rd d) 2 := by
        intro i
        simpa only [PiLp.zero_apply, sub_zero] using hx i
      have habs : |sdField φ ε (sdLGF d ω) x - sdNormConst d ω - H ε x ω| ≤
          |sdField φ ε (sdLGF d ω) x - H ε x ω| + |sdNormConst d ω| := by
        have e : sdField φ ε (sdLGF d ω) x - sdNormConst d ω - H ε x ω =
            (sdField φ ε (sdLGF d ω) x - H ε x ω) + -sdNormConst d ω := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have hY : δ / 2 * ℓ < |sdField φ ε (sdLGF d ω) x - H ε x ω| := by nlinarith
      have hc : Continuous fun z => |sdField φ ε (sdLGF d ω) (sdClamp z) - H ε (sdClamp z) ω| :=
        (((continuous_sdField φ hε0.ne' (sdLGF d ω)).comp continuous_sdClamp).sub
          (((hH ε hε).continuous ω).comp continuous_sdClamp)).abs
      have hle := le_ciSup (sdB3_box_sup_bddAbove hc) ⟨x, hxb⟩
      simp only [sdClamp_of_mem hx] at hle
      show m + Real.sqrt ℓ ≤ _
      linarith
  have hA := htail H hH ε hε (Real.sqrt ℓ) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hℓ.le] at hA
  calc LQGDimension.ExistAsm.stdP {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧
        δ * ℓ < |sdField φ ε (sdHn d ω) x - H ε x ω|}
      ≤ LQGDimension.ExistAsm.stdP ({ω | m + Real.sqrt ℓ ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Rd d) 2,
          |sdField φ ε (sdLGF d ω) (sdClamp z.1) - H ε (sdClamp z.1) ω|} ∪
        {ω | δ / 2 * ℓ < |sdNormConst d ω|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(ℓ / (2 * V)))) +
        LQGDimension.ExistAsm.stdP {ω | δ / 2 * ℓ < |sdNormConst d ω|} := by
        gcongr
        refine hA.trans (le_of_eq ?_)
        congr 3
        ring

/-- **B3** (`L1:N5`–`L1:N7`; probe text verbatim): the mollified normalized field and the band field built
from the same white noise and the same kernel differ by `o(log ε⁻¹)` uniformly on `[-2, 2]^d`, in
(outer) probability. -/
theorem P_B3_coupling_sup (d : ℕ) (hd : 2 ≤ d) :
    ∃ (κ : Rd d → ℝ) (W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ) (hn : (ℕ → ℝ) → DistRd d)
      (H : ℝ → Rd d → (ℕ → ℝ) → ℝ),
      HigherDimLFPP.IsLFPPKernel κ ∧ IsSDCoupling d W hn ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, HigherDimLFPP.IsBandVersion LQGDimension.ExistAsm.stdP W κ ε 1 (H ε)) ∧
      ∀ φ : TestRd d, (∀ x : Rd d, 0 ≤ φ x) → (∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) → ∫ x : Rd d, φ x = 1 →
        ∀ δ : ℝ, 0 < δ →
          Tendsto (fun ε : ℝ => LQGDimension.ExistAsm.stdP
            {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧ δ * Real.log ε⁻¹ < |sdField φ ε (hn ω) x - H ε x ω|})
            (𝓝[>] 0) (𝓝 0) := by
  have hW := (sdPair_spec (d := d) (by omega)).1
  obtain ⟨H, hH⟩ := HigherDimLQGMetric.exists_bandVersion_family
    (HigherDimLQGMetric.wns_isLFPPKernel (d := d)) hW
  exact ⟨kappa0 d, sdWN d, sdHn d, H, HigherDimLQGMetric.wns_isLFPPKernel, isSDCoupling_sdHn hd, hH,
    fun φ h0 _ h1 δ hδ => sdB3_tendsto hd h0 h1 hδ H hH⟩

end LFPPSmallDisorder
