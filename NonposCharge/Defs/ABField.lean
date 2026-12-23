import NonposCharge.Defs.Axioms

/-!
# The pinned field and its cutoffs (the paper, Section 1.1, page 2, and Section 2.1, page 5)

These definitions belong to the paper, not to the text. Differences from `Defs/Field.lean`:

* the paper pins by `(h, ϱ) = 0` for an ARBITRARY smooth compactly supported probability density `ϱ` (not radial, no condition on the
  support); the text pins by the average over the unit sphere. The sentence after Theorem B (page 4) admits the sphere too. Both
  are values of `Pinning d`, so one statement covers Theorems A, B and that sentence;
* the paper indexes cutoffs by `ε = 2^{-t} ↓ 0`; here `ε : ℝ` and `t = log₂(1/ε)` (`cutT`).

| paper | Lean |
|---|---|
| `K`, `W`, `k_u`, `H_t`, `X_0` (2.1) | the fields of `S : Setup K P`; `H_t = S.sharp t`, `X_0 = S.Hfine` |
| `b_u`, `G` (2.3) | `S.Gp pin`: `∫_1^∞ [k_u(x,·) - k_u(0,·)] dW` is `S.g`, and `G = g - (X_0 + g, ϱ)`. Since `∫ ϱ = 1`, `(X_0 + g, ϱ) = ∫_0^1 b_u dW + ∫_1^∞ [b_u - k_u(0,·)] dW`, so this is (2.3) |
| `h = X_0 + G` | `S.hp pin` |
| `h_t = H_t + G`, `ε = 2^{-t}` | `S.hcut pin ε` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- The ways to fix the additive constant of the field: `(h, ϱ) = 0` for a smooth compactly supported probability density `ϱ`
(page 2), or average zero for the normalized surface measure of the Euclidean unit sphere (page 4, after Theorem B). -/
inductive Pinning (d : ℕ) where
  | density (ϱ : Test d) (nonneg : ∀ x, 0 ≤ ϱ x) (mass : ∫ x, ϱ x = 1) : Pinning d
  | sphere : Pinning d

/-- The number which is subtracted: `(h, ϱ)`, or the average of `h` over the unit sphere. For the sphere this is a `limUnder`; the limit
exists almost surely for the fields used here (`Setup.ae_sphereLimit`). For a density it is the value of a distribution at a test
function and nothing is hidden. -/
def Pinning.value : Pinning d → Distribution d → ℝ
  | .density ϱ _ _, h => h ϱ
  | .sphere, h => sphereAvg h 1 0

theorem Pinning.measurable_value (pin : Pinning d) : Measurable pin.value := by
  cases pin with
  | density ϱ h0 h1 =>
    exact (measurable_pi_apply ϱ).comp (comap_measurable (fun (h : Distribution d) (φ : Test d) => h φ))
  | sphere => exact measurable_sphereAvg_left 1 0

/-- The time `t = log₂(1/ε)` of the cutoff `ε = 2^{-t}`. Only `0 < ε ≤ 1` is meaningful, and there `toNNReal` changes nothing
(`two_rpow_cutT`); all statements about cutoffs are limits `ε ↓ 0`. -/
def cutT (ε : ℝ) : ℝ≥0 := (Real.logb 2 (1 / ε)).toNNReal

theorem two_rpow_cutT {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : (2 : ℝ) ^ (-(cutT ε : ℝ)) = ε := by
  have h : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg one_lt_two ((one_le_div h0).2 h1)
  rw [cutT, Real.coe_toNNReal _ h, one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) h0]

theorem cutT_two_rpow (t : ℝ≥0) : cutT ((2 : ℝ) ^ (-(t : ℝ))) = t := by
  rw [cutT, one_div, ← Real.rpow_neg two_pos.le, neg_neg, Real.logb_rpow two_pos (by norm_num), Real.toNNReal_coe]

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(X_0 + g, ϱ)`, the constant that is subtracted from the unpinned field. -/
def pinConst (S : Setup K P) (pin : Pinning d) (ω : Ω) : ℝ := pin.value (fineCoarseSum S.Hfine S.g ω)

/-- The continuous correction `G` of (2.3), page 5. -/
def Gp (S : Setup K P) (pin : Pinning d) (ω : Ω) : C(Space d, ℝ) :=
  S.g ω - ContinuousMap.const (Space d) (S.pinConst pin ω)

/-- The pinned whole-space field `h = X_0 + G`, pages 2 and 5. -/
def hp (S : Setup K P) (pin : Pinning d) (ω : Ω) : Distribution d := addFun (S.Hfine ω) (S.Gp pin ω)

/-- `h_t = H_t + G` with `ε = 2^{-t}`: "retain the scales `u ≥ ε` and the full pinning constant", page 2. -/
def hcut (S : Setup K P) (pin : Pinning d) (ε : ℝ) (ω : Ω) : C(Space d, ℝ) := S.sharp (cutT ε) ω + S.Gp pin ω

/-- For the sphere these are the fields of `Defs/Field.lean`. -/
theorem hp_sphere (S : Setup K P) : S.hp .sphere = S.h := rfl

theorem hcut_sphere (S : Setup K P) (t : ℝ≥0) (ω : Ω) : S.hcut .sphere ((2 : ℝ) ^ (-(t : ℝ))) ω = S.ht t ω := by
  rw [hcut, cutT_two_rpow]; rfl

theorem hp_eq (S : Setup K P) (pin : Pinning d) (ω : Ω) :
    S.hp pin ω = addConst (fineCoarseSum S.Hfine S.g ω) (-S.pinConst pin ω) := by
  change S.Hfine ω + ofCont (S.g ω - ContinuousMap.const (Space d) (S.pinConst pin ω)) =
    S.Hfine ω + ofCont (S.g ω) + ofCont (ContinuousMap.const (Space d) (-S.pinConst pin ω))
  rw [add_assoc, ← ofCont_add]
  congr 2

/-- `(h, ϱ) = 0`, for every outcome. -/
theorem hp_density_apply (S : Setup K P) (ϱ : Test d) (h0 : ∀ x, 0 ≤ ϱ x) (h1 : ∫ x, ϱ x = 1) (ω : Ω) :
    S.hp (.density ϱ h0 h1) ω ϱ = 0 := by
  rw [hp_eq, addConst_apply, h1, mul_one]
  exact add_neg_cancel _

theorem measurable_fineCoarseSum (S : Setup K P) : Measurable (fineCoarseSum S.Hfine S.g) := S.isPrePinned.measurable

theorem measurable_pinConst (S : Setup K P) (pin : Pinning d) : Measurable (S.pinConst pin) :=
  pin.measurable_value.comp S.measurable_fineCoarseSum

theorem measurable_Gp (S : Setup K P) (pin : Pinning d) : Measurable (S.Gp pin) :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 S.measurable_g) x).sub (S.measurable_pinConst pin)

theorem measurable_hcut (S : Setup K P) (pin : Pinning d) (ε : ℝ) : Measurable (S.hcut pin ε) :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp (cutT ε))) x).add
      ((ContinuousMap.measurable_iff_eval.1 (S.measurable_Gp pin)) x)

theorem measurable_hp (S : Setup K P) (pin : Pinning d) : Measurable (S.hp pin) :=
  S.fine.measurable.add (Measurable.ofCont (S.measurable_Gp pin))

/-- `h` has the covariance (1.1) on test functions of integral zero, is centered and Gaussian there. -/
theorem isWholeSpaceLGF_hp (S : Setup K P) (pin : Pinning d) : IsWholeSpaceLGF (S.hp pin) P := by
  have hY := (sv01_8_unpinned_covariance S.whiteNoise S.isPrePinned)
  have he : ∀ (φ : TestRd0 d) (ω : Ω), S.hp pin ω φ.1 = fineCoarseSum S.Hfine S.g ω φ.1 := fun φ ω => by
    rw [hp_eq]; exact hY.2 (fun ω => -S.pinConst pin ω) φ ω
  refine ⟨S.measurable_hp pin, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · simpa only [he] using hY.1.gaussian
  · simpa only [he] using hY.1.centered φ
  · simpa only [he] using hY.1.covariance_eq φ ψ

/-- (1.1), page 2, written out. -/
theorem covariance_hp (S : Setup K P) (pin : Pinning d) (φ ψ : Test d) (hφ : ∫ x, φ x = 0) (hψ : ∫ x, ψ x = 0) :
    cov[fun ω => S.hp pin ω φ, fun ω => S.hp pin ω ψ; P] = ∫ x, ∫ y, φ x * Real.log (1 / ‖x - y‖) * ψ y := by
  rw [(S.isWholeSpaceLGF_hp pin).covariance_eq ⟨φ, hφ⟩ ⟨ψ, hψ⟩]
  simp only [logCovRd, one_div, Real.log_inv]

/-- The pinned field with density `ϱ` is a function of the sphere-pinned one. -/
theorem hp_density_eq (S : Setup K P) (ϱ : Test d) (h0 : ∀ x, 0 ≤ ϱ x) (h1 : ∫ x, ϱ x = 1) (ω : Ω) :
    S.hp (.density ϱ h0 h1) ω = addConst (S.h ω) (-(S.h ω ϱ)) := by
  rw [← S.hp_sphere, hp_eq S .sphere, hp_eq, addConst_apply, h1, mul_one]
  change fineCoarseSum S.Hfine S.g ω + ofCont _ = fineCoarseSum S.Hfine S.g ω + ofCont _ + ofCont _
  rw [add_assoc, ← ofCont_add]
  congr 2
  ext x
  change -(S.pinConst (.density ϱ h0 h1) ω) = -(S.pinConst .sphere ω) + -(fineCoarseSum S.Hfine S.g ω ϱ + -S.pinConst .sphere ω)
  change -(fineCoarseSum S.Hfine S.g ω ϱ) = _
  ring

/-- The law of the pinned field depends neither on the kernel `K` nor on the probability space, only on the pinning. -/
theorem map_hp_eq (hd : 3 ≤ d) (S : Setup K P) {K' : NoiseKernel d} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S' : Setup K' P') (pin : Pinning d) : P.map (S.hp pin) = P'.map (S'.hp pin) := by
  have := S.isProbabilityMeasure
  have := S'.isProbabilityMeasure
  have hs : P.map S.h = P'.map S'.h := by
    rw [wholeSpaceLaw_bridge ⟨d, hd⟩ P (S.isNormalizedLGF_h hd), wholeSpaceLaw_bridge ⟨d, hd⟩ P' (S'.isNormalizedLGF_h hd)]
  cases pin with
  | sphere => exact hs
  | density ϱ h0 h1 =>
    have hm : Measurable fun h : Distribution d => addConst h (-(h ϱ)) := by
      refine measurable_id.add (Measurable.ofCont (ContinuousMap.measurable_iff_eval.2 fun x => ?_))
      exact ((Pinning.density ϱ h0 h1).measurable_value).neg
    have e : ∀ {K : NoiseKernel d} {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
        S.hp (.density ϱ h0 h1) = (fun h : Distribution d => addConst h (-(h ϱ))) ∘ S.h :=
      fun S => funext fun ω => S.hp_density_eq ϱ h0 h1 ω
    have e' : S'.hp (.density ϱ h0 h1) = (fun h : Distribution d => addConst h (-(h ϱ))) ∘ S'.h :=
      funext fun ω => S'.hp_density_eq ϱ h0 h1 ω
    rw [e S, e', ← Measure.map_map hm (S.isNormalizedLGF_h hd).1.measurable,
      ← Measure.map_map hm (S'.isNormalizedLGF_h hd).1.measurable, hs]

/-- `h` itself is an admissible input. -/
theorem isLGFPlusCont_hp (S : Setup K P) (pin : Pinning d) : IsLGFPlusCont (S.hp pin) P :=
  ⟨S.measurable_hp pin, fun _ => 0, measurable_const, by simpa only [ofCont_zero, sub_zero] using S.isWholeSpaceLGF_hp pin⟩

end Setup

/-- Being a whole-space field modulo constants is a property of the law. -/
theorem isWholeSpaceLGF_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {h : Ω → Distribution d} {h' : Ω' → Distribution d} (hm : Measurable h) (hh' : IsWholeSpaceLGF h' P')
    (e : P.map h = P'.map h') : IsWholeSpaceLGF h P := by
  have hid : IsWholeSpaceLGF (id : Distribution d → Distribution d) (P.map h) := by
    rw [e]; exact hh'.map_id
  refine ⟨hm, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hF : Measurable fun g : Distribution d => I.restrict fun φ : TestRd0 d => g φ.1 :=
      measurable_pi_iff.2 fun _ => measurable_distOn_apply _
    refine ⟨(hF.comp hm).aemeasurable, ?_⟩
    have h1 : IsGaussian ((P.map h).map fun g : Distribution d => I.restrict fun φ : TestRd0 d => g φ.1) :=
      (hid.gaussian.hasGaussianLaw I).isGaussian_map
    rw [Measure.map_map hF hm] at h1
    exact h1
  · have h1 : ∫ g, g φ.1 ∂(P.map h) = 0 := hid.centered φ
    rw [integral_map hm.aemeasurable (measurable_distOn_apply φ.1).aestronglyMeasurable] at h1
    exact h1
  · have h1 : cov[fun g : Distribution d => g φ.1, fun g : Distribution d => g ψ.1; P.map h] = logCovRd φ.1 ψ.1 :=
      hid.covariance_eq φ ψ
    rw [covariance_map (measurable_distOn_apply φ.1).aestronglyMeasurable
      (measurable_distOn_apply ψ.1).aestronglyMeasurable hm.aemeasurable] at h1
    exact h1

/-- **Admissible inputs**, page 2: "An admissible field `g` is `h` plus a possibly dependent random continuous function." The reused
predicate `IsLGFPlusCont` says exactly this, for every pinning: `η = h' + f` with `h'` distributed as the pinned field `h`. -/
theorem admissible_iff (hd : 3 ≤ d) [NeZero d] {K : NoiseKernel d} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    (S : Setup K P₀) (pin : Pinning d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (η : Ω → Distribution d) :
    IsLGFPlusCont η P ↔ ∃ (h' : Ω → Distribution d) (f : Ω → C(Space d, ℝ)), Measurable h' ∧
      P.map h' = P₀.map (S.hp pin) ∧ Measurable f ∧ ∀ ω, η ω = addFun (h' ω) (f ω) := by
  have := S.isProbabilityMeasure
  cases pin with
  | sphere => exact isLGFPlusCont_iff hd S η
  | density ϱ h0 h1 =>
    have hval := (Pinning.density ϱ h0 h1).measurable_value
    have hm : Measurable fun h : Distribution d => addConst h (-(h ϱ)) :=
      measurable_id.add (Measurable.ofCont (ContinuousMap.measurable_iff_eval.2 fun x => hval.neg))
    have e : S.hp (.density ϱ h0 h1) = (fun h : Distribution d => addConst h (-(h ϱ))) ∘ S.h :=
      funext fun ω => S.hp_density_eq ϱ h0 h1 ω
    constructor
    · intro hη
      obtain ⟨h', f, hh', hlaw, hf, he⟩ := (isLGFPlusCont_iff hd S η).1 hη
      refine ⟨fun ω => addConst (h' ω) (-(h' ω ϱ)), fun ω => f ω + ContinuousMap.const _ (h' ω ϱ), hm.comp hh', ?_, ?_, fun ω => ?_⟩
      · rw [e, ← Measure.map_map hm (S.isNormalizedLGF_h hd).1.measurable, ← hlaw, Measure.map_map hm hh']; rfl
      · exact ContinuousMap.measurable_iff_eval.2 fun x =>
          ((ContinuousMap.measurable_iff_eval.1 hf) x).add (hval.comp hh')
      · rw [he ω]
        change h' ω + ofCont (f ω) = h' ω + ofCont _ + ofCont (f ω + _)
        rw [add_assoc, ← ofCont_add]
        congr 2
        ext x
        change f ω x = -(h' ω ϱ) + (f ω x + h' ω ϱ)
        ring
    · rintro ⟨h', f, hh', hlaw, hf, he⟩
      obtain rfl : η = fun ω => addFun (h' ω) (f ω) := funext he
      have hL' : IsWholeSpaceLGF h' P :=
        isWholeSpaceLGF_of_map_eq hh' (S.isWholeSpaceLGF_hp (.density ϱ h0 h1)) hlaw
      refine ⟨hh'.add (Measurable.ofCont hf), f, hf, ?_⟩
      simpa only [addFun, add_sub_cancel_right] using hL'

end NonposCharge
