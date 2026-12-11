import MinkowskiContent.Field.Filtration
import LQGMetric.Papers.DDDF.FieldExpTail
import LQGMetric.Gaussian.SupTailField

/-!
# The coupling `h̄ = X + F` (blueprint A §A3.4)

Source: [MC] §3 (the paragraph after (3.2): the whole-space field is the fine field plus a continuous Gaussian
function); blueprint `blueprint/A.md` §A3.4.

With `h = lgfReal P W` (HigherDimLQGMetric's white-noise realization of the whole-space LGF), its normalization
`h̄ = h − h₁(0)` (ConformalDimension's `hbar P W`, a normalized LGF for `d ≥ 2`) and the fine field `X = h − c₁`:

* `couplingF P W := c₁ − h₁(0)`, a random continuous function; `hbar_eq_addFun`: **`h̄ = X + F` for every `ω`**;
  `fieldX_eq_addFun_hbar`, `fineX_eq_addFun_hbar`: `X = h̄ − F`, `X^{<e^{-t}} = h̄ − (F + X_t)`.
* `isLGFPlusCont_fieldX`, `isLGFPlusCont_fineX`, `isLGFPlusCont_fineShift`: `X`, `X^{<e^{-t}}` and the rescaled fine
  fields are LGFs plus continuous functions, so the axioms of strong metrics apply to them;
  `isLGFPlusCont_affineComp`: `h(r · + z)` is LGF plus continuous whenever `h` is.
* `exists_dominator_couplingF`: for every `R` there is a measurable `M ≥ |F|` on `B̄(0, R)` with
  `E e^{l M} < ∞` for every real `l` (exponential moments of `sup_{B̄(0,R)} |F|`; chaining + Borell–TIS for
  `c₁ − c₁(0)`, Gaussian tails of `c₁(0)` and `h₁(0)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp affinePt wnsPt sphereAvg
  IsLGFPlusCont IsWholeSpaceLGF)
open ConformalDimension.Field (lgfReal)
open ConformalDimension.Chaos (hbar)

namespace MinkowskiContent.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The coupling `h̄ = X + F` -/

/-- **The coupling function** `F := c₁ − h₁(0)` (with `h = lgfReal P W`). -/
def couplingF [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  coarsePtC P W 1 ω - ContinuousMap.const (Rd d) (sphereAvg (lgfReal P W ω) 1 0)

theorem couplingF_apply [NeZero d] (ω : Ω) (x : Rd d) :
    couplingF P W ω x = coarsePt P W 1 x ω - sphereAvg (lgfReal P W ω) 1 0 := rfl

theorem measurable_couplingF [NeZero d] (hW : IsWhiteNoise P W) : Measurable (couplingF P W) :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    (measurable_coarsePt 1 x).sub
      (HigherDimLQGMetric.Measurable.sphereAvg (ConformalDimension.Field.measurable_lgfReal hW) 1 0)

/-- **`h̄ = X + F`** for every `ω`. -/
theorem hbar_eq_addFun [NeZero d] (ω : Ω) : hbar P W ω = addFun (fieldX P W ω) (couplingF P W ω) := by
  rw [hbar, addConst, addFun, addFun, fieldX, couplingF, HigherDimLQGMetric.ofCont_sub]
  have e : ContinuousMap.const (Rd d) (-sphereAvg (lgfReal P W ω) 1 0) =
      -ContinuousMap.const (Rd d) (sphereAvg (lgfReal P W ω) 1 0) := by
    ext x; simp
  rw [e, HigherDimLQGMetric.ofCont_neg]
  abel

/-- `X = h̄ − F` for every `ω`. -/
theorem fieldX_eq_addFun_hbar [NeZero d] (ω : Ω) :
    fieldX P W ω = addFun (hbar P W ω) (-couplingF P W ω) := by
  rw [hbar_eq_addFun, addFun, addFun, HigherDimLQGMetric.ofCont_neg]
  abel

/-- `X^{<e^{-t}} = h̄ − (F + X_t)` for every `ω`. -/
theorem fineX_eq_addFun_hbar [NeZero d] (t : ℝ) (ω : Ω) :
    fineX P W t ω = addFun (hbar P W ω) (-(couplingF P W ω + coarseC P W t ω)) := by
  rw [fineX, fieldX_eq_addFun_hbar, addFun, addFun, HigherDimLQGMetric.ofCont_neg,
    HigherDimLQGMetric.ofCont_neg, HigherDimLQGMetric.ofCont_add]
  abel

/-! ## LGF plus continuous -/

/-- `h(r · + z)` is an LGF plus a continuous function whenever `h` is (`r > 0`). -/
theorem isLGFPlusCont_affineComp {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) {r : ℝ} (hr : 0 < r)
    (z : Rd d) : IsLGFPlusCont (fun ω => affineComp r z (h ω)) P := by
  obtain ⟨hm, f, hf, hlgf⟩ := hh
  refine ⟨HigherDimLQGMetric.Measurable.affineComp hm r z, fun ω => (f ω).comp (affinePt r z), ?_, ?_⟩
  · exact ContinuousMap.measurable_iff_eval.2 fun x =>
      ContinuousMap.measurable_iff_eval.1 hf (affinePt r z x)
  · have e : (fun ω => affineComp r z (h ω) - ofCont ((f ω).comp (affinePt r z))) =
        fun ω => affineComp r z (h ω - ofCont (f ω)) := by
      funext ω
      rw [HigherDimLQGMetric.affineComp_sub, HigherDimLQGMetric.affineComp_ofCont hr]
    rw [e]
    exact hlgf.affineComp hr z

/-- **`X` is an LGF plus a continuous function**: `X − (−c₁) = h`. -/
theorem isLGFPlusCont_fieldX [NeZero d] (hW : IsWhiteNoise P W) : IsLGFPlusCont (fieldX P W) P := by
  refine ⟨measurable_fieldX hW, fun ω => -coarsePtC P W 1 ω,
    ContinuousMap.measurable_iff_eval.2 fun x => (measurable_coarsePt 1 x).neg, ?_⟩
  have e : (fun ω => fieldX P W ω - ofCont (-coarsePtC P W 1 ω)) = lgfReal P W := by
    funext ω
    rw [fieldX, HigherDimLQGMetric.ofCont_neg, sub_neg_eq_add, sub_add_cancel]
  rw [e]
  exact ConformalDimension.Field.isWholeSpaceLGF_lgfReal hW

/-- **`X^{<e^{-t}}` is an LGF plus a continuous function**: `X^{<e^{-t}} − (−(c₁ + X_t)) = h`. -/
theorem isLGFPlusCont_fineX [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) :
    IsLGFPlusCont (fineX P W t) P := by
  refine ⟨measurable_fineX hW t, fun ω => -(coarsePtC P W 1 ω + coarseC P W t ω),
    ContinuousMap.measurable_iff_eval.2 fun x =>
      ((measurable_coarsePt 1 x).add (measurable_bandField t x)).neg, ?_⟩
  have e : (fun ω => fineX P W t ω - ofCont (-(coarsePtC P W 1 ω + coarseC P W t ω))) =
      lgfReal P W := by
    funext ω
    rw [fineX, fieldX, HigherDimLQGMetric.ofCont_neg, HigherDimLQGMetric.ofCont_add]
    abel
  rw [e]
  exact ConformalDimension.Field.isWholeSpaceLGF_lgfReal hW

/-- **The rescaled fine field `X'_{t,z}` is an LGF plus a continuous function.** -/
theorem isLGFPlusCont_fineShift [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) :
    IsLGFPlusCont (fineShift P W t z) P :=
  isLGFPlusCont_affineComp (isLGFPlusCont_fineX hW t) (Real.exp_pos (-t)) z

/-! ## Exponential moments of `sup |F|` -/

/-- `exp(l |X|)` is integrable when `X =ᵐ W f` (a centred Gaussian). -/
theorem integrable_exp_mul_abs_of_ae_eq (hW : IsWhiteNoise P W) {X : Ω → ℝ} (hXm : Measurable X)
    {f : WN d} (hX : X =ᵐ[P] W f) (l : ℝ) : Integrable (fun ω => Real.exp (l * |X ω|)) P := by
  have hlaw := hW.hasLaw_single f
  have h1 : ∀ c : ℝ, Integrable (fun ω => Real.exp (c * W f ω)) P := fun c => by
    have h := hlaw.integrable_comp (f := fun x : ℝ => Real.exp (c * x))
      (integrable_exp_mul_gaussianReal c)
    simpa only [Function.comp_def] using h
  refine ((h1 l).add (h1 (-l))).mono'
    (Real.continuous_exp.measurable.comp (hXm.abs.const_mul l)).aestronglyMeasurable ?_
  filter_upwards [hX] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, hω, Pi.add_apply]
  rcases le_total 0 (W f ω) with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-l * W f ω)]
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (l * W f ω)]

/-- **Exponential moments from a Gaussian tail**: if `X ≥ 0` is measurable and `P(X ≥ x) ≤ A e^{-x²/c}` for every
`x ≥ 0` (`c > 0`), then `e^{l X}` is integrable for every real `l` (via `E e^{X²/(2c)} < ∞` and
`l X ≤ l² c/2 + X²/(2c)`). -/
theorem integrable_exp_of_gaussTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω)
    (hXm : Measurable X) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (htail : ∀ x, 0 ≤ x → P.real {ω | x ≤ X ω} ≤ A * Real.exp (-x ^ 2 / c)) (l : ℝ) :
    Integrable (fun ω => Real.exp (l * X ω)) P := by
  set Z : Ω → ℝ := fun ω => X ω ^ 2 / (2 * c) with hZ
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => by positivity
  have hZm : Measurable Z := (hXm.pow_const 2).div_const _
  have hZtail : ∀ t, 0 < t →
      1 * Real.exp (1 * t) * P.real {ω | t ≤ Z ω} ≤ A * Real.exp (-1 * t) := by
    intro t ht
    have hsub : {ω | t ≤ Z ω} ⊆ {ω | Real.sqrt (2 * c * t) ≤ X ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have h2 : 2 * c * t ≤ X ω ^ 2 := by
        rw [hZ, le_div_iff₀ (by positivity)] at hω
        linarith
      calc Real.sqrt (2 * c * t) ≤ Real.sqrt (X ω ^ 2) := Real.sqrt_le_sqrt h2
        _ = X ω := by rw [Real.sqrt_sq (hX0 ω)]
    have h1 := (measureReal_mono hsub).trans (htail _ (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt (by positivity), show -(2 * c * t) / c = -2 * t by field_simp] at h1
    calc 1 * Real.exp (1 * t) * P.real {ω | t ≤ Z ω}
        ≤ Real.exp t * (A * Real.exp (-2 * t)) := by
          rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = A * Real.exp (-1 * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hlint := LQGMetric.DDDF.lintegral_exp_le_of_tail hZ0 hZm.aemeasurable one_pos le_rfl one_pos hA
    hZtail
  have hint : Integrable (fun ω => Real.exp (Z ω)) P := by
    refine ⟨(Real.continuous_exp.measurable.comp hZm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    simp only [one_mul] at hlint
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine (hint.const_mul (Real.exp (l ^ 2 * c / 2))).mono'
    (Real.continuous_exp.measurable.comp (hXm.const_mul l)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ (X ω / c - l) ^ 2 * c / 2 := by positivity
  have e : (X ω / c - l) ^ 2 * c / 2 = X ω ^ 2 / (2 * c) - l * X ω + l ^ 2 * c / 2 := by
    field_simp
    ring
  rw [hZ]
  linarith

/-- **Exponential moments of `sup_{B̄(0,R)} |F|`**: there is a measurable `M ≥ 0` dominating `|F|` on `B̄(0, R)` with
`E e^{l M} < ∞` for every real `l` (`d ≥ 2`). -/
theorem exists_dominator_couplingF [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (R : ℝ) :
    ∃ M : Ω → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
      (∀ ω (x : Rd d), ‖x‖ ≤ R → |couplingF P W ω x| ≤ M ω) ∧
      ∀ l : ℝ, Integrable (fun ω => Real.exp (l * M ω)) P := by
  have hP := hW.isProbabilityMeasure
  set R' : ℝ := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos hR'1
  set K : Set (Rd d) := Metric.closedBall 0 R' with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R')
  have : Nonempty K := ⟨⟨0, Metric.mem_closedBall_self hR'0.le⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
  set Y : Rd d → Ω → ℝ := coarsePt P W 1 with hY
  set S : Ω → ℝ := fun ω => sphereAvg (lgfReal P W ω) 1 0 with hS
  have hSm : Measurable S :=
    HigherDimLQGMetric.Measurable.sphereAvg (ConformalDimension.Field.measurable_lgfReal hW) 1 0
  -- the oscillation on `K`
  have hfc : ∀ ω, Continuous fun z : K => |Y z ω - Y 0 ω| := fun ω =>
    (((continuous_coarsePt 1 ω).comp continuous_subtype_val).sub continuous_const).abs
  have hfb : ∀ ω, BddAbove (range fun z : K => |Y z ω - Y 0 ω|) := fun ω =>
    (isCompact_range (hfc ω)).bddAbove
  set O : Ω → ℝ := fun ω => ⨆ q : ℕ, |Y (u q) ω - Y 0 ω| with hO
  have hOeq : ∀ ω, O ω = ⨆ z : K, |Y z ω - Y 0 ω| := fun ω =>
    (LQGMetric.SupTail.iSup_eq_iSup_denseSeq (hfc ω) hu (hfb ω)).symm
  have hOle : ∀ ω (z : K), |Y z ω - Y 0 ω| ≤ O ω := fun ω z => by
    rw [hOeq]; exact le_ciSup (hfb ω) z
  have hO0 : ∀ ω, 0 ≤ O ω := fun ω => (abs_nonneg _).trans (hOle ω ⟨0, Metric.mem_closedBall_self hR'0.le⟩)
  have hOm : Measurable O := Measurable.iSup fun q => ((measurable_coarsePt 1 _).sub (measurable_coarsePt 1 0)).abs
  -- the Gaussian tail of `O`
  obtain ⟨Lκ, hLκ0, hLκ⟩ := HigherDimLQGMetric.exists_norm_wnsPt_sub_sq_le (d := d)
  set L₁ : ℝ := max Lκ 1 with hL₁
  have hL₁0 : 0 < L₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hincr : ∀ z w : Rd d, ‖wnsPt 1 z - wnsPt 1 w‖ ^ 2 ≤ L₁ * ‖z - w‖ ^ 2 / 1 ^ 2 := fun z w => by
    rw [one_pow, div_one]
    exact (by simpa using hLκ 1 one_pos z w : ‖wnsPt 1 z - wnsPt 1 w‖ ^ 2 ≤ Lκ * ‖z - w‖ ^ 2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  set K₀ : ℝ := HigherDimLFPP.Osc.blockConst d L₁ R' with hK₀
  have hK₀0 : 0 ≤ K₀ := HigherDimLFPP.Osc.blockConst_nonneg d hR'0.le
  set σ2 : ℝ := R' ^ 2 * L₁ with hσ2
  have hσ20 : 0 < σ2 := by positivity
  set A : ℝ := 2 * Real.exp (K₀ ^ 2 / (2 * σ2)) with hA
  have htail : ∀ x, 0 ≤ x → P.real {ω | x ≤ O ω} ≤ A * Real.exp (-x ^ 2 / (16 * σ2)) := by
    intro x hx
    rcases le_or_gt x (2 * K₀) with hxK | hxK
    · refine measureReal_le_one.trans ?_
      have h1 : x ^ 2 ≤ 4 * K₀ ^ 2 := by nlinarith
      have h2 : -x ^ 2 / (16 * σ2) ≥ -(K₀ ^ 2 / (2 * σ2)) := by
        rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 : ℝ) ≤ 2 * Real.exp 0 := by rw [Real.exp_zero]; norm_num
        _ ≤ A * Real.exp (-x ^ 2 / (16 * σ2)) := by
          rw [hA, mul_assoc, ← Real.exp_add]
          gcongr
          linarith
    · set τ : ℝ := x / 2 - K₀ with hτ
      have hτ0 : 0 ≤ τ := by linarith
      have hsub : {ω | x ≤ O ω} ⊆ {ω | ∃ z ∈ Metric.closedBall (0 : Rd d) (R' * 1),
          HigherDimLFPP.Osc.blockConst d L₁ R' + τ < |Y z ω - Y 0 ω|} := by
        intro ω hω
        simp only [mem_ofPred_eq] at hω
        have hlt : K₀ + τ < ⨆ z : K, |Y z ω - Y 0 ω| := by
          rw [← hOeq]; linarith
        obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hlt
        exact ⟨z, by rw [mul_one]; exact z.2, hz⟩
      have hbt := HigherDimLQGMetric.wns_block_tail hW (continuous_coarsePt 1) (coarsePt_ae hW one_pos)
        one_pos hL₁0.le hincr 0 hR'0.le hτ0
      have h1 : P.real {ω | x ≤ O ω} ≤ 2 * Real.exp (-τ ^ 2 / (2 * (R' ^ 2 * L₁))) :=
        (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hbt)
      refine h1.trans ?_
      rw [hA, mul_assoc, ← Real.exp_add]
      gcongr
      rw [← hσ2]
      have h8 : x ^ 2 ≤ 8 * τ ^ 2 + 8 * K₀ ^ 2 := by rw [hτ]; nlinarith [sq_nonneg (x - 4 * K₀)]
      have e1 : -τ ^ 2 / (2 * σ2) = (-8 * τ ^ 2) / (16 * σ2) := by field_simp; ring
      have e2 : K₀ ^ 2 / (2 * σ2) + -x ^ 2 / (16 * σ2) = (8 * K₀ ^ 2 - x ^ 2) / (16 * σ2) := by
        field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hOint : ∀ l : ℝ, Integrable (fun ω => Real.exp (l * O ω)) P :=
    integrable_exp_of_gaussTail hO0 hOm (by rw [hA]; positivity) (mul_pos (by norm_num) hσ20) htail
  -- the dominator
  refine ⟨fun ω => |Y 0 ω| + |S ω| + O ω, ((measurable_coarsePt 1 0).abs.add hSm.abs).add hOm,
    fun ω => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hO0 ω), fun ω x hx => ?_, fun l => ?_⟩
  · have hxK : x ∈ K := by
      rw [hK, Metric.mem_closedBall, dist_zero_right]
      exact hx.trans (le_max_left _ _)
    have h1 := hOle ω ⟨x, hxK⟩
    rw [couplingF_apply]
    calc |Y x ω - S ω| = |(Y x ω - Y 0 ω) + Y 0 ω + -S ω| := by ring_nf
      _ ≤ |Y x ω - Y 0 ω| + |Y 0 ω| + |-S ω| := abs_add_three _ _ _
      _ ≤ O ω + |Y 0 ω| + |S ω| := by rw [abs_neg]; linarith
      _ = |Y 0 ω| + |S ω| + O ω := by ring
  · have h1 := integrable_exp_mul_abs_of_ae_eq hW (measurable_coarsePt 1 0) (coarsePt_ae hW one_pos 0)
      (3 * |l|)
    have h2 := integrable_exp_mul_abs_of_ae_eq hW hSm
      (ConformalDimension.Chaos.sphereAvg_lgfReal_ae hd hW) (3 * |l|)
    have h3 := hOint (3 * |l|)
    refine ((h1.add h2).add h3).mono'
      (Real.continuous_exp.measurable.comp ((((measurable_coarsePt 1 0).abs.add hSm.abs).add
        hOm).const_mul l)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    set a := |Y 0 ω| with ha
    set b := |S ω| with hb
    set c := O ω with hc
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := abs_nonneg _
    have hc0 : 0 ≤ c := hO0 ω
    have hl : l * (a + b + c) ≤ 3 * |l| * max a (max b c) := by
      have h1 : l * (a + b + c) ≤ |l| * (a + b + c) :=
        mul_le_mul_of_nonneg_right (le_abs_self l) (by positivity)
      have h2 : a + b + c ≤ 3 * max a (max b c) := by
        have := le_max_left a (max b c)
        have := le_max_left b c
        have := le_max_right b c
        have := le_max_right a (max b c)
        linarith
      nlinarith [abs_nonneg l]
    have hmax : Real.exp (3 * |l| * max a (max b c)) ≤
        Real.exp (3 * |l| * a) + Real.exp (3 * |l| * b) + Real.exp (3 * |l| * c) := by
      have ea := Real.exp_pos (3 * |l| * a)
      have eb := Real.exp_pos (3 * |l| * b)
      have ec := Real.exp_pos (3 * |l| * c)
      rcases le_total a (max b c) with h | h
      · rw [max_eq_right h]
        rcases le_total b c with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [max_eq_left h]; linarith
    calc Real.exp (l * (a + b + c)) ≤ Real.exp (3 * |l| * max a (max b c)) := Real.exp_le_exp.2 hl
      _ ≤ _ := hmax
      _ = _ := rfl

end MinkowskiContent.Field
