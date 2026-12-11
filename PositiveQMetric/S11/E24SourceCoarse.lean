import PositiveQMetric.S11.EventTransfer
import PositiveQMetric.S11.NoiseKeepingSource
import PositiveQMetric.Prelim.E24Field

/-!
# The source coarse correction is Lemma 2.9's coarse object (S11 form)

Lemma 2.9's label systems (E-24's `E24LabelSystem`) carry, at each radius `r` and allowed cutoff
`η`, a probability measure `μ` (the mollifier) and a continuous version of the averaged coarse
increment `W(∫ k_{≥γr}(x-v, z-v) dμ(v))` (`E24IsCoarseIncrement`). This file identifies that object
on every white-noise realization with continuous coarse point versions:

* `mollLaw ρ ε`: the law with density `ρ_ε` (a `ProbabilityMeasure`);
* `inner_e24AveragedCoarse_mollLaw`: `⟪∫ k_c(x-v, z-v) ρ_ε(v) dv, g⟫ =
  ∫ (ρ_ε(x-y) - ρ_ε(z-y)) ⟪k_c(y), g⟫ dy` (`k_c = wnsPt K c`);
* `ae_integral_mollifier_diff_eq`: stochastic Fubini, `∫ (ρ_ε(x-·) - ρ_ε(z-·)) Y = W(…)` a.s.;
* `e24IsCoarseIncrement_mollified`: for any continuous field `F ω = Y(·, ω) - a ω` (an arbitrary
  pinning scalar `a`), `x ↦ (F ω ∗ ρ_ε)(x) - (F ω ∗ ρ_ε)(z)` is an `E24IsCoarseIncrement` at the
  split scale `c` and the law `mollLaw ρ ε`;
* `src_e24IsCoarseIncrement`: hence on the source model (S13's `srcCorr` at any split scale `c`) the
  mollified coarse correction, re-centred at `z`, is exactly Lemma 2.9's coarse object;
* `s11_events_addFun_osc`: S11's coarse transfer in E-24's oscillation form (the mollified
  correction varies by at most `M` on the band and the working set ⇒ events with `e^{2ξM} C₀`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.S11

variable {d : ℕ}

/-! ### Kernel identities -/

/-- E-24's coarse vector is the difference of the source point vectors. -/
theorem e24CoarseVector_eq_wnsPt_sub (K : NoiseKernel d) (c : Scale) (x z : Space d) :
    e24CoarseVector K c x z = KernelBand.wnsPt K c.1 x - KernelBand.wnsPt K c.1 z := by
  have hx := KernelBand.wnsPt_sub_origin K c x
  have hz := KernelBand.wnsPt_sub_origin K c z
  have h : KernelBand.wnsPt K c.1 x - KernelBand.wnsPt K c.1 z =
      coarseVector K c x - coarseVector K c z := by
    rw [← hx, ← hz]; abel
  rw [h, coarseVector_sub]
  rfl

theorem continuous_wnsPt_scale (K : NoiseKernel d) (c : Scale) :
    Continuous (KernelBand.wnsPt K c.1) := by
  have h2 : Continuous fun x : Rd d => e24CoarseVector K c x 0 := by
    have h := (e24_coarse_continuous K c).comp
      (continuous_id.prodMk (continuous_const (y := (0 : Rd d))))
    exact h
  have h3 := (continuous_const (y := KernelBand.wnsPt K c.1 0)).add h2
  refine h3.congr fun x => ?_
  have e := e24CoarseVector_eq_wnsPt_sub K c x 0
  simp only [Pi.add_apply]
  rw [e]
  abel

/-! ### The mollifier law -/

theorem continuous_mollifierAt (ρ : Mollifier d) (ε : Scale) : Continuous (mollifierAt ρ ε) :=
  continuous_const.mul (ρ.1.continuous.comp (continuous_const_smul _))

theorem mollifierAt_nonneg (ρ : Mollifier d) (ε : Scale) (v : Space d) :
    0 ≤ mollifierAt ρ ε v := by
  have h : 0 ≤ mollifierAt ρ ε (v - 0) := mollifierTest_nonneg ρ ε v 0
  rwa [sub_zero] at h

/-- `∫ ρ_ε(x-y) f(y) dy = ∫ ρ_ε(v) f(x-v) dv`. -/
theorem integral_mollifierTest_mul (ρ : Mollifier d) (ε : Scale) (x : Space d)
    (f : Space d → ℝ) :
    ∫ y, mollifierTest ρ ε x y * f y = ∫ v, mollifierAt ρ ε v * f (x - v) := by
  rw [← integral_sub_left_eq_self (fun y => mollifierTest ρ ε x y * f y) volume x]
  congr 1
  funext v
  change mollifierAt ρ ε (x - (x - v)) * f (x - v) = _
  rw [sub_sub_cancel]

theorem integral_mollifierAt (ρ : Mollifier d) (ε : Scale) : ∫ v, mollifierAt ρ ε v = 1 := by
  have h := integral_mollifierTest_mul ρ ε 0 (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, integral_mollifierTest]

theorem integrable_mollifierTest (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    Integrable (fun y => mollifierTest ρ ε x y) :=
  (mollifierTest ρ ε x).continuous.integrable_of_hasCompactSupport
    (mollifierTest ρ ε x).hasCompactSupport

theorem integrable_mollifierAt (ρ : Mollifier d) (ε : Scale) :
    Integrable (mollifierAt ρ ε) := by
  refine ((integrable_mollifierTest ρ ε 0).comp_sub_left (0 : Space d)).congr
    (ae_of_all _ fun v => ?_)
  change mollifierAt ρ ε (0 - (0 - v)) = mollifierAt ρ ε v
  rw [sub_sub_cancel]

/-- The measure with density `ρ_ε`. -/
def mollMeasure (ρ : Mollifier d) (ε : Scale) : Measure (Space d) :=
  volume.withDensity fun v => ENNReal.ofReal (mollifierAt ρ ε v)

instance instIsProbabilityMeasureMollMeasure (ρ : Mollifier d) (ε : Scale) :
    IsProbabilityMeasure (mollMeasure ρ ε) := by
  constructor
  rw [mollMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mollifierAt ρ ε)
      (ae_of_all _ (mollifierAt_nonneg ρ ε)), integral_mollifierAt, ENNReal.ofReal_one]

/-- The mollifier law `ρ_ε(v) dv`, as Lemma 2.9's mollifier measure. -/
def mollLaw (ρ : Mollifier d) (ε : Scale) : ProbabilityMeasure (Space d) :=
  ⟨mollMeasure ρ ε, inferInstance⟩

theorem integral_mollLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Mollifier d) (ε : Scale) (g : Space d → E) :
    ∫ v, g v ∂(mollLaw ρ ε : Measure (Space d)) = ∫ v, mollifierAt ρ ε v • g v := by
  change ∫ v, g v ∂(mollMeasure ρ ε) = _
  rw [mollMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun v => ENNReal.ofReal (mollifierAt ρ ε v))
    (continuous_mollifierAt ρ ε).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext v
  rw [ENNReal.toReal_ofReal (mollifierAt_nonneg ρ ε v)]

/-! ### The averaged coarse vector as a mollified point vector -/

/-- The pairing identity behind stochastic Fubini: the averaged coarse vector at the law
`ρ_ε(v) dv` is the `ρ_ε(x-·) - ρ_ε(z-·)`-average of the point vectors. -/
theorem inner_e24AveragedCoarse_mollLaw (K : NoiseKernel d) (c : Scale) (ρ : Mollifier d)
    (ε : Scale) (x z : Space d) (g : WN d) :
    ∫ y, (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * ⟪KernelBand.wnsPt K c.1 y, g⟫ =
      ⟪e24AveragedCoarse K c (mollLaw ρ ε) x z, g⟫ := by
  have hu : Continuous (KernelBand.wnsPt K c.1) := continuous_wnsPt_scale K c
  have hyint (w : Space d) :
      Integrable (fun y => mollifierTest ρ ε w y * ⟪KernelBand.wnsPt K c.1 y, g⟫) :=
    ((mollifierTest ρ ε w).continuous.mul (hu.inner continuous_const)).integrable_of_hasCompactSupport
      (mollifierTest ρ ε w).hasCompactSupport.mul_right
  have hvint (w : Space d) :
      Integrable (fun v => mollifierAt ρ ε v * ⟪KernelBand.wnsPt K c.1 (w - v), g⟫) := by
    refine ((hyint w).comp_sub_left w).congr (ae_of_all _ fun v => ?_)
    change mollifierAt ρ ε (w - (w - v)) * ⟪KernelBand.wnsPt K c.1 (w - v), g⟫ = _
    rw [sub_sub_cancel]
  rw [real_inner_comm g (e24AveragedCoarse K c (mollLaw ρ ε) x z), e24AveragedCoarse,
    ← integral_inner (e24_coarse_integrable_shift K c _ x z) g, integral_mollLaw]
  have hsplit : (fun y => (mollifierTest ρ ε x y - mollifierTest ρ ε z y) *
      ⟪KernelBand.wnsPt K c.1 y, g⟫) = fun y =>
        mollifierTest ρ ε x y * ⟪KernelBand.wnsPt K c.1 y, g⟫ -
          mollifierTest ρ ε z y * ⟪KernelBand.wnsPt K c.1 y, g⟫ :=
    funext fun y => sub_mul _ _ _
  rw [hsplit, integral_sub (hyint x) (hyint z), integral_mollifierTest_mul,
    integral_mollifierTest_mul, ← integral_sub (hvint x) (hvint z)]
  congr 1
  funext v
  rw [e24CoarseVector_eq_wnsPt_sub, inner_sub_right,
    real_inner_comm g (KernelBand.wnsPt K c.1 (x - v)),
    real_inner_comm g (KernelBand.wnsPt K c.1 (z - v)), smul_eq_mul, mul_sub]

/-- **Stochastic Fubini for the averaged coarse increment.** -/
theorem ae_integral_mollifier_diff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d) (c : Scale)
    {Y : Space d → Ω → ℝ} (hYc : ∀ ω, Continuous fun x => Y x ω)
    (hYm : ∀ x, Measurable (Y x)) (hYW : ∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K c.1 x))
    (ρ : Mollifier d) (ε : Scale) (x z : Space d) :
    (fun ω => ∫ y, (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * Y y ω) =ᵐ[P]
      W (e24AveragedCoarse K c (mollLaw ρ ε) x z) :=
  HigherDimLQGMetric.wns_ae_integral_mul_eq hW hYc hYm hYW (KernelBand.wnsPt_locally_bounded K c)
    ((mollifierTest ρ ε x).continuous.sub (mollifierTest ρ ε z).continuous)
    ((mollifierTest ρ ε x).hasCompactSupport.sub (mollifierTest ρ ε z).hasCompactSupport)
    (inner_e24AveragedCoarse_mollLaw K c ρ ε x z)

/-! ### Mollified corrections -/

theorem perturbationMollified_apply_integral (ρ : Mollifier d) (ε : Scale) (f : C(Space d, ℝ))
    (x : Space d) :
    perturbationMollified ρ ε f x = ∫ y, mollifierTest ρ ε x y * f y :=
  HigherDimLQGMetric.ofCont_apply f _

theorem integrable_mollifierTest_mul (ρ : Mollifier d) (ε : Scale) (x : Space d)
    (f : C(Space d, ℝ)) : Integrable (fun y => mollifierTest ρ ε x y * f y) :=
  ((mollifierTest ρ ε x).continuous.mul f.continuous).integrable_of_hasCompactSupport
    (mollifierTest ρ ε x).hasCompactSupport.mul_right

/-- The re-centred mollified correction is the integral against `ρ_ε(x-·) - ρ_ε(z-·)`, and an
additive constant (the pinning scalar) drops out. -/
theorem perturbationMollified_sub_eq (ρ : Mollifier d) (ε : Scale) (f : C(Space d, ℝ))
    (a : ℝ) (x z : Space d) :
    perturbationMollified ρ ε (f - ContinuousMap.const (Space d) a) x -
        perturbationMollified ρ ε (f - ContinuousMap.const (Space d) a) z =
      ∫ y, (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * f y := by
  rw [perturbationMollified_apply_integral, perturbationMollified_apply_integral,
    ← integral_sub (integrable_mollifierTest_mul ρ ε x _) (integrable_mollifierTest_mul ρ ε z _)]
  have hψ : Integrable (fun y => mollifierTest ρ ε x y - mollifierTest ρ ε z y) :=
    (integrable_mollifierTest ρ ε x).sub (integrable_mollifierTest ρ ε z)
  have hψf : Integrable (fun y => (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * f y) := by
    have h := (integrable_mollifierTest_mul ρ ε x f).sub (integrable_mollifierTest_mul ρ ε z f)
    refine h.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  have e : (fun y => mollifierTest ρ ε x y * (f - ContinuousMap.const (Space d) a) y -
      mollifierTest ρ ε z y * (f - ContinuousMap.const (Space d) a) y) =
      fun y => (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * f y -
        (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * a := by
    funext y
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    ring
  rw [e, integral_sub hψf (hψ.mul_const a), integral_mul_const,
    integral_sub (integrable_mollifierTest ρ ε x) (integrable_mollifierTest ρ ε z),
    integral_mollifierTest, integral_mollifierTest, sub_self, zero_mul, sub_zero]

/-- **Lemma 2.9's coarse object, realized.** On any white-noise realization with continuous
coarse point versions `Y` at the split scale `c`, and for any pinning scalar `a`, the mollified
correction `(Y - a) ∗ ρ_ε`, re-centred at `z`, is a continuous version of the averaged coarse
increment at the law `ρ_ε(v) dv`. -/
theorem e24IsCoarseIncrement_mollified {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d) (c : Scale)
    {Y : Space d → Ω → ℝ} (hYc : ∀ ω, Continuous fun x => Y x ω)
    (hYm : ∀ x, Measurable (Y x)) (hYW : ∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K c.1 x))
    (a : Ω → ℝ) (ρ : Mollifier d) (ε : Scale) (z : Space d) :
    E24IsCoarseIncrement P W K c (mollLaw ρ ε) z (fun x ω =>
      perturbationMollified ρ ε
          (⟨fun y => Y y ω, hYc ω⟩ - ContinuousMap.const (Space d) (a ω)) x -
        perturbationMollified ρ ε
          (⟨fun y => Y y ω, hYc ω⟩ - ContinuousMap.const (Space d) (a ω)) z) := by
  have heq : ∀ x ω,
      perturbationMollified ρ ε
          (⟨fun y => Y y ω, hYc ω⟩ - ContinuousMap.const (Space d) (a ω)) x -
        perturbationMollified ρ ε
          (⟨fun y => Y y ω, hYc ω⟩ - ContinuousMap.const (Space d) (a ω)) z =
      ∫ y, (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * Y y ω := fun x ω =>
    perturbationMollified_sub_eq ρ ε ⟨fun y => Y y ω, hYc ω⟩ (a ω) x z
  refine ⟨fun ω => (perturbationMollified ρ ε _).continuous.sub continuous_const,
    fun x => ?_, fun ω => sub_self _, fun x => ?_⟩
  · have hjm := HigherDimLQGMetric.measurable_Y₂ hYc hYm
    have hm : Measurable fun ω =>
        ∫ y, (mollifierTest ρ ε x y - mollifierTest ρ ε z y) * Y y ω :=
      ((((mollifierTest ρ ε x).continuous.sub
        (mollifierTest ρ ε z).continuous).measurable.comp measurable_snd).mul
          hjm).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
    convert hm using 1
    funext ω
    exact heq x ω
  · filter_upwards [ae_integral_mollifier_diff_eq hW K c hYc hYm hYW ρ ε x z] with ω hω
    exact (heq x ω).trans hω

/-! ### The source model -/

/-- **The source model's coarse object.** At every split scale `c`, every cutoff `ε` and every
centre `z`, S13's whole smooth correction `srcCorr` (pinning scalar included), mollified at `ε`
and re-centred at `z`, is Lemma 2.9's coarse object at the law `ρ_ε(v) dv`. -/
theorem src_e24IsCoarseIncrement (d : ℕ) [NeZero d] (c : Scale) (ρ : Mollifier d)
    (ε : Scale) (z : Space d) :
    E24IsCoarseIncrement srcP (srcW d) (srcKernel d) c (mollLaw ρ ε) z (fun x ω =>
      perturbationMollified ρ ε
          (S13.srcCorr (srcH d) (srcY d) (fun b ω => srcY_continuous d b ω) c ω) x -
        perturbationMollified ρ ε
          (S13.srcCorr (srcH d) (srcY d) (fun b ω => srcY_continuous d b ω) c ω) z) :=
  e24IsCoarseIncrement_mollified (srcW_spec d) (srcKernel d) c (srcY_continuous d c)
    (srcY_measurable d c) (srcY_ae d c) (fun ω => S13.srcPin (srcH d) ω) ρ ε z

/-! ### Coarse transfer in E-24's oscillation form -/

open Assembly in
/-- **Coarse transfer, oscillation form.** If the mollified correction varies by at most `M`
from its value at a point `z` on the band and on the working set (E-24's transfer hypothesis
`|coarse(·) - coarse(·)| ≤ M` with `coarse(z) = 0`), S11's events for `h` with constant `C₀` give
the events for `h + G` with constant `e^{2ξM} C₀`. -/
theorem s11_events_addFun_osc (p : Parameters) (ε : Scale) (h : Distribution p.d)
    (G : C(Space p.d, ℝ)) {inner outer : RationalCube p.d} {K : Set (Space p.d)}
    {F : Finset (Fin p.d → ℚ)} {C0 : ℝ≥0} {M : ℝ} (z : Space p.d)
    (hosc : ∀ x ∈ B_band inner outer ∪ K,
      |perturbationMollified p.ρ ε G x - perturbationMollified p.ρ ε G z| ≤ M)
    (hA : S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p ε h)) inner outer K F C0)
    (hC : S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p ε h)) inner outer K C0) :
    S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p ε (addFun h G))) inner outer K F
        (Real.toNNReal (Real.exp (p.ξ.1 * (2 * M))) * C0) ∧
      S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p ε (addFun h G))) inner outer K
        (Real.toNNReal (Real.exp (p.ξ.1 * (2 * M))) * C0) := by
  refine s11_events_addFun p ε h G (lo := perturbationMollified p.ρ ε G z - M) ?_ ?_ hA hC
  · intro x hx
    have := hosc x (Or.inl hx)
    linarith [neg_abs_le (perturbationMollified p.ρ ε G x - perturbationMollified p.ρ ε G z)]
  · intro x hx
    have := hosc x (Or.inr hx)
    linarith [le_abs_self (perturbationMollified p.ρ ε G x - perturbationMollified p.ρ ε G z)]

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.inner_e24AveragedCoarse_mollLaw
#print axioms PositiveQMetric.S11.e24IsCoarseIncrement_mollified
#print axioms PositiveQMetric.S11.src_e24IsCoarseIncrement
#print axioms PositiveQMetric.S11.s11_events_addFun_osc
