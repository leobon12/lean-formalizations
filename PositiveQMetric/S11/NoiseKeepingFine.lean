import PositiveQMetric.S11.NoiseKeepingIdentify

/-!
# Perturbed LFPP coordinates: measurability, the perturbation identity and fine-block locality

Tools for SV-12.16's fine blocks (Proposition 12.17, paper pp. 49–50).

* `measurable_mollify_ofCont_comp`: `ω ↦ (G_ω ∗ ρ_ε)(z)` is measurable for a measurable random
  continuous function `G`.
* `measurable_lfppDistanceIn_addFun`: `ω ↦ D^ε_{h_ω + G_ω}(x, y; V)` is measurable, jointly in a
  random distribution and a random continuous perturbation.
* `lfppDistanceIn_addFun_sub`: if `h = F + G` then `D^ε_{h + (g − G)} = D^ε_{F + g}`, with the
  same mollifier.
* `IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer`: the fine LFPP coordinate of `F + g`
  (deterministic continuous `g`) on an open subset of a working buffer is measurable for the
  buffer's fine noise σ-field, once `ε R_ρ < δ` (S12's locality, with a deterministic weight).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.S11

variable {d : ℕ}

theorem mollify_ofCont_apply (ρ : Mollifier d) (ε : Scale) (F : C(Space d, ℝ)) (z : Space d) :
    mollify ρ ε (ofCont F) z = ∫ y, mollifierTest ρ ε z y * F y :=
  HigherDimLQGMetric.ofCont_apply F _

theorem measurable_mollify_ofCont_comp {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → C(Space d, ℝ)} (hG : Measurable G) (ρ : Mollifier d) (ε : Scale) (z : Space d) :
    Measurable fun ω => mollify ρ ε (ofCont (G ω)) z := by
  simp_rw [mollify_ofCont_apply]
  have hev : Measurable fun p : C(Space d, ℝ) × Space d => p.1 p.2 :=
    (continuous_eval : Continuous fun p : C(Space d, ℝ) × Space d => p.1 p.2).measurable
  have hjoint : Measurable fun p : Ω × Space d => mollifierTest ρ ε z p.2 * G p.1 p.2 :=
    ((mollifierTest ρ ε z).contDiff.continuous.measurable.comp measurable_snd).mul
      (hev.comp ((hG.comp measurable_fst).prodMk measurable_snd))
  exact (hjoint.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Space d)))).measurable

/-- Joint measurability of perturbed LFPP intrinsic distances. -/
theorem measurable_lfppDistanceIn_addFun {Ω : Type*} [MeasurableSpace Ω]
    {hf : Ω → Distribution d} (hhf : Measurable hf) {G : Ω → C(Space d, ℝ)} (hG : Measurable G)
    (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) {V : Set (Space d)} (hV : IsOpen V) (x y : Space d) :
    Measurable fun ω => lfppDistanceIn ξ ρ ε (addFun (hf ω) (G ω)) V x y := by
  have hm : ∀ z ∈ V, Measurable fun ω => mollify ρ ε (addFun (hf ω) (G ω)) z := by
    intro z _
    simp_rw [mollify_addFun]
    exact ((measurable_mollify ρ ε).comp (hhf.prodMk measurable_const)).add
      (measurable_mollify_ofCont_comp hG ρ ε z)
  exact measurable_weightedDistanceIn_of_local_values
    (H := fun z ω => mollify ρ ε (addFun (hf ω) (G ω)) z)
    (fun ω => continuous_mollify ρ ε _) hV hm ξ x y

theorem mollify_ofCont_sub (ρ : Mollifier d) (ε : Scale) (f g : C(Space d, ℝ)) (z : Space d) :
    mollify ρ ε (ofCont (f - g)) z = mollify ρ ε (ofCont f) z - mollify ρ ε (ofCont g) z := by
  simp only [mollify_ofCont_apply, ContinuousMap.sub_apply, mul_sub]
  have hk := mollifierTest ρ ε z
  have hint : ∀ F : C(Space d, ℝ), Integrable fun y => mollifierTest ρ ε z y * F y := fun F =>
    ((mollifierTest ρ ε z).contDiff.continuous.mul F.continuous).integrable_of_hasCompactSupport
      (mollifierTest ρ ε z).hasCompactSupport.mul_right
  exact integral_sub (hint f) (hint g)

/-- **Perturbation identity.** If `h = F + G` then `D^ε_{h + (g − G)} = D^ε_{F + g}`. -/
theorem lfppDistanceIn_addFun_sub (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) {h F : Distribution d}
    {G : C(Space d, ℝ)} (hdec : h = addFun F G) (g : C(Space d, ℝ)) (V : Set (Space d))
    (x y : Space d) :
    lfppDistanceIn ξ ρ ε (addFun h (g - G)) V x y = lfppDistanceIn ξ ρ ε (addFun F g) V x y := by
  unfold lfppDistanceIn
  congr 1
  funext z
  rw [mollify_addFun, hdec, mollify_addFun, mollify_addFun, mollify_ofCont_sub]
  ring

/-- **Fine-block locality with a deterministic perturbation.** -/
theorem IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {s : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K s F)
    (ε : Scale) (ρ : Mollifier d) {R Rρ δ : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ)
    (hcut : ε.1 * Rρ < δ) {B V : Set (Space d)} (hV : IsOpen V) (hVB : V ⊆ B)
    (g : C(Space d, ℝ)) (ξ : ℝ) (x y : Space d) :
    Measurable[HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) B) s.1]
      (fun ω => lfppDistanceIn ξ ρ ε (addFun (F ω) g) V x y) := by
  have hm : ∀ z ∈ V, Measurable[HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) B) s.1]
      fun ω => mollify ρ ε (addFun (F ω) g) z := by
    intro z hz
    simp_rw [mollify_addFun]
    exact (hF.measurable_mollify_on_buffer ε ρ hR hRρ hcut (hVB hz)).add_const _
  exact @measurable_weightedDistanceIn_of_local_values d Ω
    (HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) B) s.1)
    (fun z ω => mollify ρ ε (addFun (F ω) g) z) (fun ω => continuous_mollify ρ ε _) V hV hm ξ x y

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.measurable_lfppDistanceIn_addFun
#print axioms PositiveQMetric.S11.lfppDistanceIn_addFun_sub
#print axioms PositiveQMetric.S11.IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer
