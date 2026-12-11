import ConformalDimension.Chaos.NormCov
import HigherDimLQGMetric.WNSplit.Split

/-!
# The fine field `X^{<r}`, the coarse field `X_t` and the coupling objects (blueprint A §A3.2, §A3.4)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §3, (3.2)–(3.3); blueprint `blueprint/A.md` §A3.2 (the
"FineField" package, shared with part B) and §A3.4.

Everything is defined for an arbitrary white noise `W` on `L²(ℝ × ℝ^d)` (Euclidean scale coordinate first) over an
arbitrary probability space `(Ω, P)`; junk values are used when `W` is not a white noise.

* `coarsePt P W b x`: a continuous (in `x`, for every `ω`) version of `x ↦ W(wnsPt b x)`, the coarse field of
  HigherDimLQGMetric's split at cutoff `b` (scales `≥ b`, normalized at the unit scale); `coarsePtC` is the bundled
  continuous function.
* `fieldX P W`: **the fine field `X`** of (3.2), `X := h − c₁` with `h = lgfReal P W` (HigherDimLQGMetric's white-noise
  realization of the whole-space LGF) and `c₁ = coarsePt P W 1`: a random distribution for every `ω`, with pairings
  `⟨X, φ⟩ = W(wnsFine 1 φ)` a.s. (noise of Euclidean scales `(0, 1)`; `MinkowskiContent.Field.fieldX_ae`).
* `coarseC P W t`: **the coarse field `X_t = H_{e^{-t}}`**, ConformalDimension's band field
  `ConformalDimension.Chaos.bandField P W t` (jointly continuous in `(t, x)`, `= 0` for `t ≤ 0`), bundled.
* `fineX P W t`: **the fine field `X^{<e^{-t}}` below scale `e^{-t}`**, `X − X_t`, so that `X = X^{<e^{-t}} + X_t`
  for every `ω` and every `t` (`fieldX_eq_addFun`, (F2)). For `t ≤ 0` it is `X`.
* `fineShift P W t z`: the rescaled fine field `X'_{t,z} = X^{<r}(r · + z)`, `r = e^{-t}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp wnsPt)

namespace MinkowskiContent.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The coarse point field `x ↦ W(wnsPt b x)` -/

/-- A continuous version of `x ↦ W(wnsPt b x)` exists (`b > 0`): Kolmogorov–Čentsov with the increment bound
`‖wnsPt b x − wnsPt b x'‖² ≤ L ‖x − x'‖² / b²`. -/
theorem exists_coarsePt_version (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) :
    ∃ Y : Rd d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧ (∀ x, Measurable (Y x)) ∧
      ∀ x, Y x =ᵐ[P] W (wnsPt b x) := by
  obtain ⟨L, hL0, hL⟩ := HigherDimLQGMetric.exists_norm_wnsPt_sub_sq_le (d := d)
  exact HigherDimLQGMetric.wns_exists_version hW (u := wnsPt b) (c := L / b ^ 2) (by positivity)
    fun z w => by
      rw [← mul_div_right_comm]
      exact hL b hb z w

/-- **The coarse field at cutoff `b`**: a fixed continuous version of `x ↦ W(wnsPt b x)` (`0` if `W` is not a white
noise or `b ≤ 0`). -/
def coarsePt (P : Measure Ω) (W : WN d → Ω → ℝ) (b : ℝ) : Rd d → Ω → ℝ := by
  classical
  exact if h : IsWhiteNoise P W ∧ 0 < b then (exists_coarsePt_version h.1 h.2).choose
    else fun _ _ => 0

theorem coarsePt_eq (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) :
    coarsePt P W b = (exists_coarsePt_version hW hb).choose := by
  rw [coarsePt, dite_eq_left ⟨hW, hb⟩]

theorem continuous_coarsePt (b : ℝ) (ω : Ω) : Continuous fun x => coarsePt P W b x ω := by
  by_cases h : IsWhiteNoise P W ∧ 0 < b
  · rw [coarsePt_eq h.1 h.2]
    exact (exists_coarsePt_version h.1 h.2).choose_spec.1 ω
  · rw [coarsePt, dite_eq_right h]
    exact continuous_const

theorem measurable_coarsePt (b : ℝ) (x : Rd d) : Measurable (coarsePt P W b x) := by
  by_cases h : IsWhiteNoise P W ∧ 0 < b
  · rw [coarsePt_eq h.1 h.2]
    exact (exists_coarsePt_version h.1 h.2).choose_spec.2.1 x
  · rw [coarsePt, dite_eq_right h]
    exact measurable_const

theorem coarsePt_ae (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) (x : Rd d) :
    coarsePt P W b x =ᵐ[P] W (wnsPt b x) := by
  rw [coarsePt_eq hW hb]
  exact (exists_coarsePt_version hW hb).choose_spec.2.2 x

/-- The coarse field at cutoff `b` as a random continuous function. -/
def coarsePtC (P : Measure Ω) (W : WN d → Ω → ℝ) (b : ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  ⟨fun x => coarsePt P W b x ω, continuous_coarsePt b ω⟩

@[simp]
theorem coarsePtC_apply (b : ℝ) (ω : Ω) (x : Rd d) : coarsePtC P W b ω x = coarsePt P W b x ω := rfl

theorem measurable_coarsePtC (b : ℝ) : Measurable (coarsePtC P W b) :=
  ContinuousMap.measurable_iff_eval.2 fun x => measurable_coarsePt b x

/-! ## The coarse field `X_t = H_{e^{-t}}` (ConformalDimension's band field) -/

open ConformalDimension.Chaos (bandField bandT) in
/-- The band field is jointly continuous for every `ω` (also in the junk case). -/
theorem continuous_bandField (ω : Ω) :
    Continuous fun p : ℝ × Rd d => bandField P W p.1 p.2 ω := by
  by_cases hW : IsWhiteNoise P W
  · exact (ConformalDimension.Chaos.isBandField_bandField hW).continuous ω
  · have e : bandField P W = fun _ _ _ => 0 := by
      rw [bandField, dite_eq_right hW]
    rw [e]
    exact continuous_const

open ConformalDimension.Chaos (bandField) in
theorem measurable_bandField (t : ℝ) (x : Rd d) : Measurable (bandField P W t x) := by
  by_cases hW : IsWhiteNoise P W
  · exact (ConformalDimension.Chaos.isBandField_bandField hW).measurable t x
  · have e : bandField P W = fun _ _ _ => 0 := by
      rw [bandField, dite_eq_right hW]
    rw [e]
    exact measurable_const

open ConformalDimension.Chaos (bandField) in
/-- **The coarse field `X_t = H_{e^{-t}}`** of (3.3) as a random continuous function: ConformalDimension's band field
`x ↦ W(bandT t x)` (noise of Euclidean scales `(e^{-t}, 1)`), jointly continuous in `(t, x)`. -/
def coarseC (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  ⟨fun x => bandField P W t x ω,
    (continuous_bandField ω).comp (continuous_const.prodMk continuous_id)⟩

open ConformalDimension.Chaos (bandField) in
@[simp]
theorem coarseC_apply (t : ℝ) (ω : Ω) (x : Rd d) : coarseC P W t ω x = bandField P W t x ω := rfl

theorem measurable_coarseC (t : ℝ) : Measurable (coarseC P W t) :=
  ContinuousMap.measurable_iff_eval.2 fun x => measurable_bandField t x

theorem coarseC_of_nonpos {t : ℝ} (ht : t ≤ 0) (ω : Ω) : coarseC P W t ω = 0 := by
  ext x
  simp only [coarseC_apply, ConformalDimension.Chaos.bandField_of_nonpos ht, ContinuousMap.zero_apply]

/-! ## The fine field `X`, the fine fields `X^{<e^{-t}}` and their rescalings -/

/-- **The fine field `X`** of (3.2): `X := h − c₁`, `h = lgfReal P W`, `c₁ = coarsePt P W 1`. A random distribution
for every `ω`; `⟨X, φ⟩ = W(wnsFine 1 φ)` a.s. (`fieldX_ae`). -/
def fieldX [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d :=
  ConformalDimension.Field.lgfReal P W ω - ofCont (coarsePtC P W 1 ω)

/-- **The fine field below scale `e^{-t}`**: `X^{<e^{-t}} := X − X_t`. For `t ≤ 0` it is `X` (`fineX_of_nonpos`);
`⟨X^{<e^{-t}}, φ⟩ = W(wnsFine e^{-t} φ)` a.s. for `t ≥ 0` (`fineX_ae`). -/
def fineX [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (ω : Ω) : DistRd d :=
  fieldX P W ω - ofCont (coarseC P W t ω)

/-- **The rescaled fine field** `X'_{t,z} := X^{<r}(r · + z)`, `r = e^{-t}`. -/
def fineShift [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) : DistRd d :=
  affineComp (Real.exp (-t)) z (fineX P W t ω)

/-- **(F2)**: `X = X^{<e^{-t}} + X_t` for every `ω` and every `t`. -/
theorem fieldX_eq_addFun [NeZero d] (t : ℝ) (ω : Ω) :
    fieldX P W ω = addFun (fineX P W t ω) (coarseC P W t ω) := by
  rw [fineX, addFun, sub_add_cancel]

/-- **Scale recursion of the fine fields**: `X^{<e^{-s}} = X^{<e^{-t}} + (X_t − X_s)` for every `ω`. -/
theorem fineX_eq_addFun_fineX [NeZero d] (s t : ℝ) (ω : Ω) :
    fineX P W s ω = addFun (fineX P W t ω) (coarseC P W t ω - coarseC P W s ω) := by
  rw [fineX, fineX, addFun, HigherDimLQGMetric.ofCont_sub]
  abel

theorem fineX_of_nonpos [NeZero d] {t : ℝ} (ht : t ≤ 0) : fineX P W t = fieldX P W := by
  funext ω
  rw [fineX, coarseC_of_nonpos ht, HigherDimLQGMetric.ofCont_zero, sub_zero]

theorem fineX_zero [NeZero d] : fineX P W 0 = fieldX P W := fineX_of_nonpos le_rfl

theorem fineShift_zero [NeZero d] (z : Rd d) (ω : Ω) :
    fineShift P W 0 z ω = affineComp 1 z (fieldX P W ω) := by
  rw [fineShift, neg_zero, Real.exp_zero, fineX_zero]

theorem measurable_fieldX [NeZero d] (hW : IsWhiteNoise P W) : Measurable (fieldX P W) :=
  (ConformalDimension.Field.measurable_lgfReal hW).sub
    (HigherDimLQGMetric.Measurable.ofCont (measurable_coarsePtC 1))

theorem measurable_fineX [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) : Measurable (fineX P W t) :=
  (measurable_fieldX hW).sub (HigherDimLQGMetric.Measurable.ofCont (measurable_coarseC t))

theorem measurable_fineShift [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) :
    Measurable (fineShift P W t z) :=
  HigherDimLQGMetric.Measurable.affineComp (measurable_fineX hW t) _ z

end MinkowskiContent.Field
