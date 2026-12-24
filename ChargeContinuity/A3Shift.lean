import ChargeContinuity.A3Defs

/-!
# `StA3` (a), (c): the density of the shifted field, and the bound for events

`f` continuous with a finite Cameron–Martin norm, `h` pinned on the unit sphere or by a density, the pin kept by `f` (`KeepsPin`).

* `exists_density`: `P.map (h + f) = (P.map h).withDensity exp(G - M²/2)`, `M = cmNorm f`, `G` a measurable function of the field, `G(h) ~ N(0,M²)`, `E[G(h) (h,φ)] = ∫ f φ`
* `ac`, `ac'`, `ae_shift_iff`: the two laws have the same null sets
* `event_bound`: **(c)** for null-measurable events; `counting`: the form for a finite family (`SkelRCount`, `StU3`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open HigherDimLQGMetric (IsCMBounded IsNormalizedLGF shiftNorm sphereAvg addConst addFun ofCont logNorm logCovRd TestRd0 TestRd)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A3

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distr d} {f : C(Space d, ℝ)} {M : ℝ}

theorem measurable_addF (f : C(Space d, ℝ)) : Measurable fun g : Distr d => addF g f := HigherDimLQGMetric.measurable_addFun_left f

theorem measurable_shiftNorm (f : C(Space d, ℝ)) : Measurable fun g : Distr d => (shiftNorm g f : Distr d) :=
  (HigherDimLQGMetric.measurable_addConst_left _).comp (HigherDimLQGMetric.measurable_addFun_left f)

theorem addF_neg (g : Distr d) (f : C(Space d, ℝ)) : addF (addF g f) (-f : C(Space d, ℝ)) = g := by
  change g + ofCont f + ofCont (-f) = g
  rw [add_assoc, ← HigherDimLQGMetric.ofCont_add, add_neg_cancel, HigherDimLQGMetric.ofCont_zero, add_zero]

/-- Cauchy and Schwarz: a variable with the covariances `∫ f φ` bounds the norm of `f` -/
theorem isCMBounded_of_cov {μ : Measure (Distr d)} [IsProbabilityMeasure μ] (hμ : HigherDimLQGMetric.IsWholeSpaceLGF id μ) {f : Space d → ℝ} {G : Distr d → ℝ} (hG : MemLp G 2 μ)
    (hc : ∀ φ : TestRd0 d, ∫ g, G g * g φ.1 ∂μ = ∫ x, f x * φ.1 x) : IsCMBounded (d := d) f √(∫ g, G g ^ 2 ∂μ) := fun φ => by
  have h1 : MemLp (fun g : Distr d => g φ.1) 2 μ := (hμ.gaussian.hasGaussianLaw_eval φ).memLp_two
  have h2 : ∫ g : Distr d, (g φ.1) ^ 2 ∂μ = logCovRd φ.1 φ.1 := by
    refine Eq.trans ?_ (hμ.covariance_eq φ φ)
    exact ((covariance_self h1.aemeasurable).trans (variance_of_integral_eq_zero h1.aemeasurable (hμ.centered φ))).symm
  rw [← hc φ, logNorm, ← h2]
  refine (abs_integral_le_integral_abs).trans ?_
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two (f := fun g => |G g|) (g := fun g : Distr d => |g φ.1|)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) (by simpa [Pi.abs_def] using hG.abs) (by simpa [Pi.abs_def] using h1.abs)
  simp only [abs_mul]
  simpa [Real.sqrt_eq_rpow] using h3

/-- **(a), the density as a function of the field.** -/
theorem exists_density (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) : ∃ G : Distr d → ℝ, Measurable G ∧
    P.map (fun ω => G (h ω)) = gaussianReal 0 (cmNorm f ^ 2).toNNReal ∧
    (∀ φ : TestRd0 d, ∫ ω, G (h ω) * h ω φ.1 ∂P = ∫ x, f x * φ.1 x) ∧
    P.map (fun ω => addF (h ω) f) = (P.map h).withDensity fun g => ENNReal.ofReal (Real.exp (G g - cmNorm f ^ 2 / 2)) := by
  obtain ⟨N, T, hN, hT, hNφ, hn, h1, h2⟩ := hk.transfer hd
  have hNh : Measurable fun ω => N (h ω) := hN.comp hk.measurable
  let μ : Measure (Distr d) := P.map fun ω => N (h ω)
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hNh MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ : IsNormalizedLGF id μ := hn.map_id
  obtain ⟨G, hG, h0, hle, hc, hgp, hmap, -⟩ := Lit.cameronMartin_density_of_bound hd hμ f (isCMBounded_cmNorm hf)
  have hgl : HasGaussianLaw G μ := hgp.hasGaussianLaw_eval (Sum.inl ())
  -- the variance is the square of the norm
  have hv : ∫ g, G g ^ 2 ∂μ = cmNorm f ^ 2 := by
    refine le_antisymm hle ?_
    have h3 := cmNorm_le (Real.sqrt_nonneg _) (isCMBounded_of_cov hμ.1 hgl.memLp_two hc)
    calc cmNorm f ^ 2 ≤ √(∫ g, G g ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (cmNorm_nonneg _) h3 2
      _ = _ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [hv] at hmap
  refine ⟨fun g => G (N g), hG.comp hN, ?_, fun φ => ?_, ?_⟩
  · have h3 : P.map (fun ω => G (N (h ω))) = μ.map G := (Measure.map_map hG hNh).symm
    rw [h3, hgl.map_eq_gaussianReal, h0, variance_of_integral_eq_zero hG.aemeasurable h0, hv]
  · have h3 : ∫ g, G g * g φ.1 ∂μ = ∫ ω, G (N (h ω)) * N (h ω) φ.1 ∂P :=
      integral_map hNh.aemeasurable (hG.mul (HigherDimLQGMetric.measurable_distOn_apply φ.1)).aestronglyMeasurable
    rw [← hc φ, h3]; simp only [hNφ]
  · have hD : Measurable fun g : Distr d => ENNReal.ofReal (Real.exp (G g - cmNorm f ^ 2 / 2)) := by fun_prop
    ext A hA
    have e1 : P.map (fun ω => addF (h ω) f) = (μ.map fun g => (shiftNorm g f : Distr d)).map T := by
      rw [Measure.map_map hT (measurable_shiftNorm f), Measure.map_map (hT.comp (measurable_shiftNorm f)) hNh]
      exact (Measure.map_congr h2).symm
    rw [e1, hmap, Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
      setLIntegral_map (hT hA) hD hNh, setLIntegral_map hA (f := fun g => ENNReal.ofReal (Real.exp (G (N g) - cmNorm f ^ 2 / 2))) (hD.comp hN) hk.measurable]
    refine setLIntegral_congr ?_
    filter_upwards [h1] with ω hω
    change (T (N (h ω)) ∈ A) = (h ω ∈ A)
    rw [hω]

/-- **(a)** `P.map (h + f) ≪ P.map h` -/
theorem ac (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) : P.map (fun ω => addF (h ω) f) ≪ P.map h := by
  obtain ⟨G, -, -, -, h1⟩ := exists_density hd hk hf
  rw [h1]; exact withDensity_absolutelyContinuous _ _

/-- **(a)** `P.map h ≪ P.map (h + f)` -/
theorem ac' (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) : P.map h ≪ P.map (fun ω => addF (h ω) f) := by
  obtain ⟨G, hG, -, -, h1⟩ := exists_density hd hk hf
  rw [h1]
  exact withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun g => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

omit [IsProbabilityMeasure P] in
theorem ae_map_iff_null {g : Ω → Distr d} (hg : Measurable g) {p : Distr d → Prop} (hp : NullMeasurableSet {g | p g} (P.map g)) : (∀ᵐ x ∂P.map g, p x) ↔ ∀ᵐ ω ∂P, p (g ω) := by
  rw [ae_iff, ae_iff, show {x | ¬p x} = {x | p x}ᶜ from rfl, Measure.map_apply₀ hg.aemeasurable hp.compl]; rfl

/-- **What holds almost surely for `h`, holds almost surely for `h + f`**, and conversely, for every property which is null-measurable for the law of `h`. -/
theorem ae_shift_iff (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) {p : Distr d → Prop} (hp : NullMeasurableSet {g | p g} (P.map h)) :
    (∀ᵐ ω ∂P, p (addF (h ω) f)) ↔ ∀ᵐ ω ∂P, p (h ω) := by
  rw [← ae_map_iff_null (g := fun ω => addF (h ω) f) ((measurable_addF f).comp hk.measurable) (hp.mono_ac (ac hd hk hf)), ← ae_map_iff_null hk.measurable hp]
  exact ⟨fun h => (ac' hd hk hf).ae_le h, fun h => (ac hd hk hf).ae_le h⟩

/-- the direction from the law to `h + f` for a property which need not be measurable -/
theorem ae_shift_of_law (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) {p : Distr d → Prop} (hp : ∀ᵐ g ∂P.map h, p g) : ∀ᵐ ω ∂P, p (addF (h ω) f) :=
  ae_of_ae_map ((measurable_addF f).comp hk.measurable).aemeasurable ((ac hd hk hf).ae_le hp)

/-- `{h + f ∈ A}` is null-measurable if `A` is so for the law of `h` -/
theorem nullMeasurableSet_shift (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) {A : Set (Distr d)} (hA : NullMeasurableSet A (P.map h)) : NullMeasurableSet {ω | addF (h ω) f ∈ A} P :=
  (hA.mono_ac (ac hd hk hf)).preimage (((measurable_addF f).comp hk.measurable).quasiMeasurePreserving P)

theorem isCMBounded_neg' (hf : IsCMBounded (d := d) f M) : IsCMBounded (d := d) (-f : C(Space d, ℝ)) M := isCMBounded_neg hf

/-- **(c)** `P(h ∈ A) ≤ exp(ζM²/(2(1-ζ))) P(h - f ∈ A)^ζ`, `A` null-measurable for the law of `h`. -/
theorem event_bound (hd : 2 ≤ d) (hk : KeepsPin h P f) (hf : IsCMBounded (d := d) f M) {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) {A : Set (Distr d)} (hA : NullMeasurableSet A (P.map h)) :
    P {ω | h ω ∈ A} ≤ ENNReal.ofReal (Real.exp (ζ * M ^ 2 / (2 * (1 - ζ)))) * P {ω | addF (h ω) (-f : C(Space d, ℝ)) ∈ A} ^ ζ := by
  obtain ⟨N, T, hN, hT, hNφ, hn, h2, h3⟩ := hk.neg.transfer hd
  have hNh : Measurable fun ω => N (h ω) := hN.comp hk.measurable
  have e : P.map h = (P.map fun ω => N (h ω)).map T := by
    rw [Measure.map_map hT hNh]; exact (Measure.map_congr h2).symm
  have hA' : NullMeasurableSet (T ⁻¹' A) (P.map fun ω => N (h ω)) := by
    rw [e] at hA; exact hA.preimage (hT.quasiMeasurePreserving _)
  have h4 := Lit.cameronMartin_completed_event_bound_of_bound hd hn (-f) (isCMBounded_neg' hf) h0 h1 _ hA'
  have e1 : P {ω | N (h ω) ∈ T ⁻¹' A} = P {ω | h ω ∈ A} := measure_congr (by
    filter_upwards [h2] with ω hω
    change (T (N (h ω)) ∈ A) = (h ω ∈ A); rw [hω])
  have e2 : P {ω | shiftNorm (N (h ω)) (-f) ∈ T ⁻¹' A} = P {ω | addF (h ω) (-f : C(Space d, ℝ)) ∈ A} := measure_congr (by
    filter_upwards [h3] with ω hω
    change (T (shiftNorm (N (h ω)) (-f)) ∈ A) = (addF (h ω) (-f : C(Space d, ℝ)) ∈ A); rw [hω])
  rwa [e1, e2] at h4

end ChargeContinuity.A3
