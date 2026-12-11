import LBMHigherDim.GMC.Path.Shift
import GMCTilings.GMC.Insertion

/-!
# The rooted measure: exponential moments (blueprint L1, proof of Prop L1.13 (4))

On the canonical space `Q = normLGFLaw d`, with `µ_g = Ψ_α(g)` (`canonGMC α g`), the weight `w_α` (`gmcWeight d α`) and the
insertion `α K(z, ·)` (GMCTilings' `Normalizer.insF α z`):
* `CanonFirstMoment d α`: `E µ_g(A) = ∫_A w_α` (Theorem L1.7 (iii); GMC2's `lintegral_canonGMC_apply` for `α² < d`, GMC1's
  `lintegral_canonGMC_apply_of_sq_lt_two_mul` for `α² < 2d`); `lintegral_lintegral_canonGMC` is its form for functions;
* `lintegral_exp_pairing`: `E e^{(g,m)} = e^{v/2}`, `v = ⟨m,m⟩_K`;
* **`lintegral_exp_mul_canonGMC`**: `E[e^{(g,m)} µ_g(D)] = ∫_D w_α(z) E[e^{(g + αK(z,·), m)}] dz` for every Borel `D` and test
  function `m` — the blueprint's display in the proof of (4), from Cameron–Martin (`IsCovField.lintegral_tilt_dist`), the shift
  identity `ae_canonGMC_addFun_kernelPotC` and the first moment.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **The first moment of the canonical map on the canonical space** (Theorem L1.7 (iii)): `E Ψ_α(g)(A) = ∫_A w_α`. -/
def CanonFirstMoment (d : ℕ) (α : ℝ) : Prop :=
  ∀ A : Set (Rd d), MeasurableSet A →
    ∫⁻ g, canonGMC α g A ∂(normLGFLaw d) = ∫⁻ x in A, ENNReal.ofReal (gmcWeight d α x)

/-- The first moment for functions: `E ∫ F dΨ_α(g) = ∫ F w_α`. -/
theorem lintegral_lintegral_canonGMC {α : ℝ} (hfm : CanonFirstMoment d α) {F : Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ∫⁻ x, F x ∂(canonGMC α g) ∂(normLGFLaw d) = ∫⁻ x, F x * ENNReal.ofReal (gmcWeight d α x) := by
  have hm := (measurable_canonGMC' (d := d) α).aemeasurable (μ := normLGFLaw d)
  have hb : (normLGFLaw d).bind (canonGMC α) = volume.withDensity fun x => ENNReal.ofReal (gmcWeight d α x) := by
    ext A hA
    rw [Measure.bind_apply hA hm, withDensity_apply _ hA, hfm A hA]
  rw [← Measure.lintegral_bind hm hF.aemeasurable, hb,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gmcWeight d α).ennreal_ofReal hF]
  exact lintegral_congr fun x => mul_comm _ _

/-- **The Gaussian exponential moment**: `E e^{(g,m)} = e^{⟨m,m⟩_K / 2}`. -/
theorem lintegral_exp_pairing (hd : 2 ≤ d) (m : TestRd d) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (g m)) ∂(normLGFLaw d) =
      ENNReal.ofReal (Real.exp (GMCTilings.covBil m m / 2)) := by
  have := (normLGFLaw_spec d hd).1
  have h1 := (isCovField_normLGFLaw hd).lintegral_tilt_dist hd m (G := fun _ => 1) measurable_const
  simp only [one_mul, id, lintegral_const, measure_univ, mul_one] at h1
  have e : ∀ g : DistRd d, ENNReal.ofReal (Real.exp (g m)) =
      ENNReal.ofReal (Real.exp (g m - GMCTilings.covBil m m / 2)) * ENNReal.ofReal (Real.exp (GMCTilings.covBil m m / 2)) := by
    intro g
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h1, one_mul]

/-- The insertion paired with `m`: `(αK(z,·), m) = α u_m(z)`. -/
theorem insF_apply_eq_kernelPotC (hd : 2 ≤ d) (α : ℝ) (z : Rd d) (m : TestRd d) :
    GMCTilings.Normalizer.insF α z m = α * kernelPotC d m z := by
  rw [GMCTilings.insF_apply hd, covLim_eq_kernelPot hd, kernelPotC_apply hd]

/-- `E e^{(g + αK(z,·), m)} = e^{α u_m(z)} e^{v/2}`. -/
theorem lintegral_exp_pairing_insF (hd : 2 ≤ d) (α : ℝ) (z : Rd d) (m : TestRd d) :
    ∫⁻ g, ENNReal.ofReal (Real.exp ((g + GMCTilings.Normalizer.insF α z) m)) ∂(normLGFLaw d) =
      ENNReal.ofReal (Real.exp (α * kernelPotC d m z)) * ENNReal.ofReal (Real.exp (GMCTilings.covBil m m / 2)) := by
  have e : ∀ g : DistRd d, ENNReal.ofReal (Real.exp ((g + GMCTilings.Normalizer.insF α z) m)) =
      ENNReal.ofReal (Real.exp (g m)) * ENNReal.ofReal (Real.exp (α * kernelPotC d m z)) := by
    intro g
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    show g m + GMCTilings.Normalizer.insF α z m = _
    rw [insF_apply_eq_kernelPotC hd]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_exp_pairing hd m, mul_comm]

/-- `g ↦ Ψ_α(g)(D)` is measurable. -/
theorem measurable_canonGMC_apply (α : ℝ) {D : Set (Rd d)} (hD : MeasurableSet D) :
    Measurable fun g : DistRd d => canonGMC α g D :=
  (Measure.measurable_coe hD).comp (measurable_canonGMC' α)

/-- **The exponential moments of the rooted measure** (proof of Prop L1.13 (4)):
`E[e^{(g,m)} µ_g(D)] = ∫_D w_α(z) E[e^{(g + αK(z,·), m)}] dz`. -/
theorem lintegral_exp_mul_canonGMC (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) (m : TestRd d) {D : Set (Rd d)} (hD : MeasurableSet D) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (g m)) * canonGMC α g D ∂(normLGFLaw d) =
      ∫⁻ z in D, ENNReal.ofReal (gmcWeight d α z) *
        ∫⁻ g, ENNReal.ofReal (Real.exp ((g + GMCTilings.Normalizer.insF α z) m)) ∂(normLGFLaw d) := by
  set v := GMCTilings.covBil m m
  set u := kernelPotC d m
  have hQ := isCovField_normLGFLaw hd
  -- the left side through the tilt
  have e1 : ∀ g : DistRd d, ENNReal.ofReal (Real.exp (g m)) * canonGMC α g D =
      canonGMC α g D * ENNReal.ofReal (Real.exp (g m - v / 2)) * ENNReal.ofReal (Real.exp (v / 2)) := by
    intro g
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel, mul_comm]
  simp_rw [e1]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have h2 := hQ.lintegral_tilt_dist hd m (measurable_canonGMC_apply α hD)
  simp only [id] at h2
  rw [h2]
  -- the shift identity and the first moment
  have h3 : ∫⁻ g, canonGMC α (addFun g u) D ∂(normLGFLaw d) =
      ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (Real.exp (α * u x))) x * ENNReal.ofReal (gmcWeight d α x) := by
    have hmeas : Measurable fun x => D.indicator (fun x => ENNReal.ofReal (Real.exp (α * u x))) x :=
      (Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const.mul u.continuous.measurable))).indicator hD
    rw [← lintegral_lintegral_canonGMC hfm hmeas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_canonGMC_addFun_kernelPotC hd hin m] with g hg
    rw [hg, gmcAddFun, withDensity_apply _ hD, lintegral_indicator hD]
  rw [h3, ← lintegral_indicator hD, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ D
  · simp only [indicator_of_mem hz]
    rw [lintegral_exp_pairing_insF hd α z m]
    ring
  · simp [indicator_of_notMem hz]

end LBMHigherDim
