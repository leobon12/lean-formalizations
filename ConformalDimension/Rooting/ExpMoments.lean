import ConformalDimension.Rooting.Joint

/-!
# Exponential moments of the joint rooted measure (blueprint C §C.7.3.1, step 3; packet PC4a item 1)

For a joint field `(h̄, Y)` (`IsJointField`), `L = Σ_{i ∈ J} a_i X_i` a finite linear combination of the joint coordinates
(`X = jProc h̄ Y`), `u = uJ c J a` its covariance density with `h̄`, `v = Var L` (`covNorm`) and a Borel set `D`:

* `IsJointField.lintegral_exp_mul_canonGMC`: `E[e^L µ(D)] = e^{v/2} ∫_D e^{αu} w_α`, by the tilt (Cameron–Martin,
  `lintegral_mul_tilt_dist`), the shift identity `canonGMC α (h̄ + u) = e^{αu} µ` (`ae_canonGMC_addFun`) and the first
  moment;
* `IsJointField.lintegral_exp_rootShift`: `∫_D w_α(x) E[e^{L(ζ + ι(x))}] dx = e^{v/2} ∫_D e^{αu} w_α`, because the rooting
  shift adds `α u(x)` to `L` and `E e^L = e^{v/2}` (`lintegral_exp_sum`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim
open HigherDimLFPP (Rd)
open QuantumZipper.CameronMartin (comb covShift covNorm tiltDensity covK)

variable {d : ℕ}

theorem tiltDensity_nonneg {Ω I : Type*} [MeasurableSpace Ω] (X : I → Ω → ℝ) (P : Measure Ω) (σ : I →₀ ℝ) (ω : Ω) :
    0 ≤ tiltDensity X P σ ω :=
  (Real.exp_pos _).le

/-- **The first moment on any probability space**, from `CanonFirstMoment`: `E ∫ f dΨ_α(h) = ∫ f w_α`. -/
theorem lintegral_lintegral_canonGMC_of_normalized (hd : 2 ≤ d) {α : ℝ} (hfm : CanonFirstMoment d α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {f : Rd d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂(canonGMC α (h ω)) ∂P = ∫⁻ x, f x * ENNReal.ofReal (gmcWeight d α x) := by
  have hm : Measurable fun g : DistRd d => ∫⁻ x, f x ∂(canonGMC α g) :=
    (Measure.measurable_lintegral hf).comp (measurable_canonGMC' α)
  rw [← lintegral_map hm hh.1.measurable, hh.map_eq_normLGFLaw hd]
  exact lintegral_lintegral_canonGMC hfm hf

section Exp

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {Y : S → Ω → ℝ}
  {c : S → C(Rd d, ℝ)}

/-- **The shift identity on `Ω`**: a.s. `canonGMC α (h + u) = e^{αu} canonGMC α h` for `u = uJ c J a`. -/
theorem IsJointField.ae_canonGMC_addFun (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α)
    [IsProbabilityMeasure P] (hJ : IsJointField P h Y c) (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ) :
    ∀ᵐ ω ∂P, canonGMC α (addFun (h ω) (uJ c J a)) = gmcAddFun α (h ω) (uJ c J a) := by
  have h1 := ae_canonGMC_addFun_of_ac hd hin (uJ c J a) (hJ.map_addFun_ac hd J a)
  rw [← hJ.normalized.map_eq_normLGFLaw hd] at h1
  exact ae_of_ae_map hJ.measurable_h.aemeasurable h1

theorem IsJointField.exp_sum_eq (hJ : IsJointField P h Y c) (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ)
    (ω : Ω) :
    Real.exp (∑ i ∈ J, a i * jProc h Y i ω) =
      tiltDensity (jProc h Y) P (dir J a) ω * Real.exp (covNorm (jProc h Y) P (dir J a) / 2) := by
  rw [tiltDensity, comb_dir hJ.gaussian, ← Real.exp_add, sub_add_cancel]

/-- `E e^L = e^{Var L/2}`. -/
theorem IsJointField.lintegral_exp_sum (hd : 2 ≤ d) [IsProbabilityMeasure P] (hJ : IsJointField P h Y c)
    (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ J, a i * jProc h Y i ω)) ∂P =
      ENNReal.ofReal (Real.exp (covNorm (jProc h Y) P (dir J a) / 2)) := by
  obtain ⟨hint, h1⟩ := QuantumZipper.CameronMartin.tiltDensity_integral hJ.gaussian hJ.measurable_jProc
    (hJ.integral_jProc hd) (dir J a)
  simp_rw [hJ.exp_sum_eq J a, ENNReal.ofReal_mul (tiltDensity_nonneg _ _ _ _)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => tiltDensity_nonneg _ _ _ ω), h1, ENNReal.ofReal_one, one_mul]

/-- **Step 3, left side**: `E[e^L µ(D)] = e^{Var L/2} ∫_D e^{αu} w_α`. -/
theorem IsJointField.lintegral_exp_mul_canonGMC (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) [IsProbabilityMeasure P] (hJ : IsJointField P h Y c) (J : Finset (TestRd d ⊕ S))
    (a : TestRd d ⊕ S → ℝ) {D : Set (Rd d)} (hD : MeasurableSet D) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ J, a i * jProc h Y i ω)) * canonGMC α (h ω) D ∂P =
      ENNReal.ofReal (Real.exp (covNorm (jProc h Y) P (dir J a) / 2)) *
        ∫⁻ x in D, ENNReal.ofReal (Real.exp (α * uJ c J a x)) * ENNReal.ofReal (gmcWeight d α x) := by
  set v := covNorm (jProc h Y) P (dir J a)
  set u := uJ c J a
  have e1 : ∀ ω, ENNReal.ofReal (Real.exp (∑ i ∈ J, a i * jProc h Y i ω)) * canonGMC α (h ω) D =
      canonGMC α (h ω) D * ENNReal.ofReal (tiltDensity (jProc h Y) P (dir J a) ω) *
        ENNReal.ofReal (Real.exp (v / 2)) := by
    intro ω
    rw [hJ.exp_sum_eq J a ω, ENNReal.ofReal_mul (tiltDensity_nonneg _ _ _ _)]
    ring
  simp_rw [e1]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  congr 1
  rw [hJ.lintegral_mul_tilt_dist hd J a (measurable_canonGMC_apply α hD)]
  have hmeas : Measurable fun x => D.indicator (fun x => ENNReal.ofReal (Real.exp (α * u x))) x :=
    (Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const.mul u.continuous.measurable))).indicator hD
  have h3 : ∫⁻ ω, canonGMC α (addFun (h ω) u) D ∂P =
      ∫⁻ ω, ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (Real.exp (α * u x))) x ∂(canonGMC α (h ω)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hJ.ae_canonGMC_addFun hd hin J a] with ω hω
    rw [hω, gmcAddFun, withDensity_apply _ hD, lintegral_indicator hD]
  rw [h3, lintegral_lintegral_canonGMC_of_normalized hd hfm hJ.normalized hmeas, ← lintegral_indicator hD]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ D <;> simp [indicator, hx]

/-- **Step 3, right side**: `∫_D w_α(x) E[e^{L(ζ + ι(x))}] dx = e^{Var L/2} ∫_D e^{αu} w_α`. -/
theorem IsJointField.lintegral_exp_rootShift (hd : 2 ≤ d) {α : ℝ} [IsProbabilityMeasure P]
    (hJ : IsJointField P h Y c) (J : Finset (TestRd d ⊕ S)) (a : TestRd d ⊕ S → ℝ) (D : Set (Rd d)) :
    ∫⁻ x in D, ENNReal.ofReal (gmcWeight d α x) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ J, a i * (jProc h Y i ω + α * jDens c i x))) ∂P =
      ENNReal.ofReal (Real.exp (covNorm (jProc h Y) P (dir J a) / 2)) *
        ∫⁻ x in D, ENNReal.ofReal (Real.exp (α * uJ c J a x)) * ENNReal.ofReal (gmcWeight d α x) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have e : ∀ ω, ENNReal.ofReal (Real.exp (∑ i ∈ J, a i * (jProc h Y i ω + α * jDens c i x))) =
      ENNReal.ofReal (Real.exp (∑ i ∈ J, a i * jProc h Y i ω)) * ENNReal.ofReal (Real.exp (α * uJ c J a x)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, uJ_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hJ.lintegral_exp_sum hd J a]
  ring

end Exp

end ConformalDimension.Rooting
