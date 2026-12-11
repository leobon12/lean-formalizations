import PositiveQMetric.Field.FineLocal
import PositiveQMetric.Field.LFPP
import PositiveQMetric.S12.LocalArrayLocality

/-!
# Literal fine-field mollification inside compact working buffers

SV-12.16, Proposition 12.17, text lines 2627–2643. The cutoff condition
`ε Rρ < δ` is the extra support margin of the source. The assertions retain
the complete supported-L² noise σ-field and the actual fine distribution.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace PositiveQMetric

/-- The mollified fine-field vector at a point of a working set is supported
in the literal source footprint `(0,s) × thickening (R*s+δ) K`. -/
theorem fine_mollifierVector_supported {d : ℕ} [NeZero d]
    (K : NoiseKernel d) (s ε : Scale) (ρ : Mollifier d) {R Rρ δ : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ)
    (hcut : ε.1 * Rρ < δ) {B : Set (Space d)} {x : Space d} (hx : x ∈ B) :
    fineVector K s (mollifierTest ρ ε x) ∈
      HigherDimLQGMetric.wnsNoiseSpace (thickening (R * s.1 + δ) B) s.1 := by
  have htest : tsupport (mollifierTest ρ ε x : Space d → ℝ) ⊆ thickening δ B := by
    intro y hy
    exact mem_thickening_iff.mpr ⟨x, hx,
      (mollifierTest_tsupport_subset_closedBall ρ ε x hRρ hy).trans_lt hcut⟩
  have hsub : noiseNeighborhood (thickening δ B) (R * s.1) ⊆ thickening (R * s.1 + δ) B := by
    rintro y ⟨z, hz, hzy⟩
    obtain ⟨b, hb, hzb⟩ := mem_thickening_iff.mp hz
    refine mem_thickening_iff.mpr ⟨b, hb, ?_⟩
    have hyz : dist y z < R * s.1 := by rw [dist_eq_norm, norm_sub_rev]; exact hzy
    calc dist y b ≤ dist y z + dist z b := dist_triangle _ _ _
      _ < R * s.1 + δ := add_lt_add hyz hzb
  have hsupp := fineVector_localized K s hR (mollifierTest ρ ε x) htest
  simp only [HigherDimLQGMetric.wnsNoiseSpace, Set.mem_ofPred_eq] at hsupp ⊢
  filter_upwards [hsupp] with p hp hpn
  apply hp
  rintro ⟨ht, hz⟩
  exact hpn ⟨ht, hsub hz⟩

/-- The actual convolution of every fine version on the working buffer is
measurable in its complete fine-noise restriction. No global field
measurability in the noise is presumed. -/
theorem IsFineVersion.measurable_mollify_on_buffer {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {s : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K s F)
    (ε : Scale) (ρ : Mollifier d) {R Rρ δ : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ)
    (hcut : ε.1 * Rρ < δ) {B : Set (Space d)} {x : Space d} (hx : x ∈ B) :
    Measurable[HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) B) s.1]
      (fun ω => mollify ρ ε (F ω) x) :=
  HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    ((HigherDimLQGMetric.measurable_distOn_apply _).comp hF.measurable)
    (fine_mollifierVector_supported K s ε ρ hR hRρ hcut hx)
    (hF.ae_pairing _)

/-- Local version of the standard LFPP path-measurability lemma: values
outside the prescribed path constraint are immaterial. -/
theorem measurable_lfppLength_of_local_values {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {H : Space d → Ω → ℝ}
    (hc : ∀ ω, Continuous fun z => H z ω) {V : Set (Space d)}
    (hm : ∀ z ∈ V, Measurable (H z)) {γ : ℝ → Space d}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγV : MapsTo γ (Icc 0 1) V) (ξ : ℝ) :
    Measurable fun ω => HigherDimLFPP.lfppLength ξ (fun z => H z ω) γ := by
  let γ' : ℝ → Space d := fun t => γ (projIcc (0 : ℝ) 1 zero_le_one t)
  have hγ' : Continuous γ' :=
    hγ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc _ _ _ t).2
  have hγ'V (t : ℝ) : γ' t ∈ V := hγV (projIcc _ _ _ t).2
  have hH : Measurable (Function.uncurry (fun t ω => H (γ' t) ω)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (hc ω).comp hγ') (fun t => hm _ (hγ'V t))
  have heq (ω : Ω) : HigherDimLFPP.lfppLength ξ (fun z => H z ω) γ =
      ∫ t in Ioc (0 : ℝ) 1, Real.exp (ξ * H (γ' t) ω) * ‖deriv γ t‖ := by
    rw [HigherDimLFPP.lfppLength, intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [γ', projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
  simp_rw [heq]
  have hF : StronglyMeasurable (fun p : Ω × ℝ =>
      Real.exp (ξ * H (γ' p.2) p.1) * ‖deriv γ p.2‖) :=
    (((hH.comp measurable_swap).const_mul ξ).exp.mul
      ((measurable_deriv γ).comp measurable_snd).norm).stronglyMeasurable
  exact (hF.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))).measurable

/-- The literal extended LFPP path infimum is measurable from field values
inside the open constraint, including the empty and disconnected cases. -/
theorem measurable_weightedDistanceIn_of_local_values {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {H : Space d → Ω → ℝ}
    (hc : ∀ ω, Continuous fun z => H z ω) {V : Set (Space d)} (hV : IsOpen V)
    (hm : ∀ z ∈ V, Measurable (H z)) (ξ : ℝ) (x y : Space d) :
    Measurable fun ω => weightedDistanceIn ξ (fun z => H z ω) V x y := by
  by_cases hj : HigherDimLFPP.PcwJoined V x y
  · have heq : (fun ω => weightedDistanceIn ξ (fun z => H z ω) V x y) =
        fun ω => ENNReal.ofReal (⨅ q : {q : HigherDimLFPP.RatPolyIdx d //
          MapsTo (HigherDimLFPP.ratPoly x y q) (Icc 0 1) V},
          HigherDimLFPP.lfppLength ξ (fun z => H z ω)
            (HigherDimLFPP.ratPoly x y q.1)) := by
      funext ω
      rw [weightedDistanceIn_eq_ofReal ξ (hc ω) hj,
        HigherDimLFPP.lfppDistOn_eq_iInf_ratPoly hV (hc ω) x y]
    rw [heq]
    apply Measurable.ennreal_ofReal
    apply Measurable.iInf
    intro q
    exact measurable_lfppLength_of_local_values hc hm
      (HigherDimLFPP.isPcwC1Path_ratPoly x y q.1).continuousOn q.2 ξ
  · have heq : (fun ω => weightedDistanceIn ξ (fun z => H z ω) V x y) =
        fun _ => ∞ := funext fun _ => weightedDistanceIn_eq_top ξ _ hj
    rw [heq]
    exact measurable_const

/-- Entire actual fine LFPP coordinates constrained to the working buffer
are measurable in that buffer's complete fine noise. -/
theorem IsFineVersion.measurable_lfppDistanceIn_on_buffer {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {s : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K s F)
    (ε : Scale) (ρ : Mollifier d) {R Rρ δ : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ)
    (hcut : ε.1 * Rρ < δ) {B V : Set (Space d)} (hV : IsOpen V) (hVB : V ⊆ B)
    (ξ : ℝ) (x y : Space d) :
    Measurable[HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) B) s.1]
      (fun ω => lfppDistanceIn ξ ρ ε (F ω) V x y) := by
  exact @measurable_weightedDistanceIn_of_local_values d Ω
    (HigherDimLQGMetric.wnsSigma P W (thickening (R * s.1 + δ) B) s.1)
    (fun z ω => mollify ρ ε (F ω) z) (fun ω => continuous_mollify ρ ε (F ω)) V hV
    (fun z hz => hF.measurable_mollify_on_buffer ε ρ hR hRρ hcut (hVB hz)) ξ x y

end PositiveQMetric

#print axioms PositiveQMetric.fine_mollifierVector_supported
#print axioms PositiveQMetric.IsFineVersion.measurable_mollify_on_buffer
#print axioms PositiveQMetric.IsFineVersion.measurable_lfppDistanceIn_on_buffer
