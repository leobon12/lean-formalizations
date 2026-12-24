import AlmostSureLFPP.DirCrit
import AlmostSureLFPP.NzrFinite

/-!
# J20, second part: the almost sure convergence through all real `ε` is a statement on the law

`a_ε` is an arbitrary positive function, and "for all real `ε`" is an uncountable intersection. `T_ε(A,B)` is upper semicontinuous in `ε` (not continuous: near-minimal paths may leave all bounded sets). Therefore
* the lower part `CL` of the criterion is a countable condition for every `a` (`{g < q}` is open);
* the upper part `CU` is one if `a` is upper semicontinuous (`{g ≥ q}` is closed, and the open set of the `ε` in question is `σ`-compact).
On one realization with convergence, `a` can be replaced by its upper semicontinuous envelope `b`: `b/a → 1` (`env_le`). So the convergence for `a` is equivalent to `CL a ∧ CU b`, a null-measurable event (`nullMeas_event`), and `conv_map` transfers it to the law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-! ### Upper semicontinuity in the field -/

theorem isOpen_dist_lt (ψ : ℝ) (p : Space d × Space d) (q : ℝ≥0∞) : IsOpen {φ : C(Space d, ℝ) | lfppDist ψ φ p < q} := by
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨⟨γ, hγ1, hγ2⟩, hγ⟩ := iInf_lt_iff.1 (show (⨅ P : {P : ℝ → Space d // HigherDimLQGMetric.IsPiecewiseC1Path P p.1 p.2 ∧ MapsTo P (Icc 0 1) univ}, HigherDimLQGMetric.lfppLen ψ φ P.1) < q from hφ)
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ1.continuousOn
  generalize hKdef : γ '' Icc 0 1 = K at hK
  have h1 : weightedDistanceIn ψ φ K p.1 p.2 < q := lt_of_le_of_lt (iInf_le _ ⟨γ, hγ1, hKdef ▸ mapsTo_image _ _⟩) hγ
  have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp η) * weightedDistanceIn ψ φ K p.1 p.2) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp 0) * weightedDistanceIn ψ φ K p.1 p.2)) :=
    ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (.inr h1.ne_top)
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h2
  have h0 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hη'⟩ := (h0.and (h2.eventually (gt_mem_nhds h1))).exists
  have h3 := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 φ)) K hK) (η / (|ψ| + 1)) (by positivity)
  filter_upwards [h3] with g hg
  have h7 : lfppDist ψ g p ≤ weightedDistanceIn ψ g K p.1 p.2 := le_iInf fun P => iInf_le_of_le ⟨P.1, P.2.1, mapsTo_univ _ _⟩ le_rfl
  refine lt_of_le_of_lt (h7.trans (Nzr.weightedDistanceIn_le_mul (g := φ) (U := K) (fun z hz => ?_) _ _)) hη'
  have h4 := (hg z hz).le
  rw [Real.dist_eq, le_div_iff₀ (by positivity)] at h4
  have h5 : ψ * g z - ψ * φ z ≤ |ψ| * |φ z - g z| := by rw [← mul_sub, abs_sub_comm, ← abs_mul]; exact le_abs_self _
  have h6 : 0 ≤ |φ z - g z| := abs_nonneg _
  simp only [id] at h4
  nlinarith

/-- `{φ : T_φ(A,B) < q}` is open for locally uniform convergence -/
theorem isOpen_setDist_lt (ψ : ℝ) (A B : Set (Space d)) (q : ℝ≥0∞) : IsOpen {φ : C(Space d, ℝ) | setDist (lfppDist ψ φ) A B < q} := by
  have h : {φ : C(Space d, ℝ) | setDist (lfppDist ψ φ) A B < q} = ⋃ p ∈ A ×ˢ B, {φ : C(Space d, ℝ) | lfppDist ψ φ p < q} := by
    ext φ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨p, h1, h2, h3⟩ := exists_of_setDist_lt h
      exact mem_iUnion₂.2 ⟨p, ⟨h1, h2⟩, h3⟩
    · obtain ⟨p, hp, h3⟩ := mem_iUnion₂.1 h
      exact lt_of_le_of_lt (setDist_le_apply _ hp.1 hp.2) h3
  rw [h]
  exact isOpen_biUnion fun p _ => isOpen_dist_lt ψ p q

/-! ### Uncountably many `ε` -/

section Hit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Scale → Ω → C(Space d, ℝ)}

/-- `Φ_ε ∈ O` for some `ε ∈ A`: a countable condition for open `O` and every `A` -/
theorem nullMeas_open (hX : ∀ ε, AEMeasurable (Φ ε) μ) (hc : ∀ᵐ ω ∂μ, Continuous fun ε => Φ ε ω) (A : Set Scale) {O : Set C(Space d, ℝ)} (hO : IsOpen O) :
    NullMeasurableSet {ω | ∃ ε ∈ A, Φ ε ω ∈ O} μ := by
  obtain ⟨t, hts, htc, hst⟩ := (IsSeparable.of_separableSpace A).exists_countable_dense_subset
  have h1 : NullMeasurableSet (⋃ ε ∈ t, Φ ε ⁻¹' O) μ := NullMeasurableSet.biUnion htc fun ε _ => (hX ε).nullMeasurableSet_preimage hO.measurableSet
  refine h1.congr ?_
  filter_upwards [hc] with ω hω
  refine propext ⟨fun h => ?_, fun ⟨ε, hε, h⟩ => ?_⟩
  · obtain ⟨ε, hε, h⟩ := mem_iUnion₂.1 h
    exact ⟨ε, hts hε, h⟩
  · obtain ⟨ε', h1, h2⟩ := mem_closure_iff.1 (hst hε) _ (hO.preimage hω) h
    exact mem_iUnion₂.2 ⟨ε', h2, h1⟩

/-- `Φ_ε ∈ C` for some `ε ∈ K`: a countable condition for closed `C` and compact `K` -/
theorem nullMeas_compact (hX : ∀ ε, AEMeasurable (Φ ε) μ) (hc : ∀ᵐ ω ∂μ, Continuous fun ε => Φ ε ω) {K : Set Scale} (hK : IsCompact K) {C : Set C(Space d, ℝ)} (hC : IsClosed C) :
    NullMeasurableSet {ω | ∃ ε ∈ K, Φ ε ω ∈ C} μ := by
  let _ : MetricSpace C(Space d, ℝ) := metrizableSpaceMetric _
  have h1 : ∀ n : ℕ, NullMeasurableSet {ω | ∃ ε ∈ K, Φ ε ω ∈ {φ | Metric.infEDist φ C < ((n : ℝ≥0∞) + 1)⁻¹}} μ := fun n =>
    nullMeas_open hX hc K (isOpen_lt Metric.continuous_infEDist continuous_const)
  refine (NullMeasurableSet.iInter h1).congr ?_
  filter_upwards [hc] with ω hω
  refine propext ⟨fun h => ?_, fun ⟨ε, hε, h⟩ => mem_iInter.2 fun n => ⟨ε, hε, ?_⟩⟩
  · have hne : K.Nonempty := let ⟨ε, hε, _⟩ := mem_iInter.1 h 0; ⟨ε, hε⟩
    obtain ⟨ε, hε, hm⟩ := hK.exists_isMinOn hne (Metric.continuous_infEDist (s := C) |>.comp hω).continuousOn
    refine ⟨ε, hε, ?_⟩
    have h2 : Metric.infEDist (Φ ε ω) C = 0 := by
      have h4 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine le_antisymm (ge_of_tendsto' h4 fun n => ?_) bot_le
      obtain ⟨ε', hε', h3⟩ := mem_iInter.1 h n
      have h5 := (hm hε').trans (le_of_lt h3)
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using h5
    rw [← hC.closure_eq]; exact Metric.mem_closure_iff_infEDist_zero.2 h2
  · rw [Metric.infEDist_zero_of_mem h]
    simp

instance : LocallyCompactSpace Scale := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace

/-- the same for closed `C` and open `A` -/
theorem nullMeas_closed (hX : ∀ ε, AEMeasurable (Φ ε) μ) (hc : ∀ᵐ ω ∂μ, Continuous fun ε => Φ ε ω) {A : Set Scale} (hA : IsOpen A) {C : Set C(Space d, ℝ)} (hC : IsClosed C) :
    NullMeasurableSet {ω | ∃ ε ∈ A, Φ ε ω ∈ C} μ := by
  have : LocallyCompactSpace A := hA.locallyCompactSpace
  obtain ⟨K, hK, hKA⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace A)
  have h : {ω | ∃ ε ∈ A, Φ ε ω ∈ C} = ⋃ n, {ω | ∃ ε ∈ K n, Φ ε ω ∈ C} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨ε, hε, h⟩
      rw [← hKA] at hε
      obtain ⟨n, hn⟩ := mem_iUnion.1 hε
      exact ⟨n, ε, hn, h⟩
    · rintro ⟨n, ε, hε, h⟩
      exact ⟨ε, by rw [← hKA]; exact mem_iUnion.2 ⟨n, hε⟩, h⟩
  rw [h]
  exact NullMeasurableSet.iUnion fun n => nullMeas_compact hX hc (hK n) hC

/-! ### The event -/

/-- the `ε < 1/(m+1)` -/
def lo (m : ℕ) : Set Scale := {ε | ε.1 < 1 / ((m : ℝ) + 1)}

theorem isOpen_lo (m : ℕ) : IsOpen (lo m) := isOpen_lt continuous_subtype_val continuous_const

theorem eventually_iff_lo {p : Scale → Prop} : (∀ᶠ ε in Assembly.smallScales, p ε) ↔ ∃ m, ∀ ε ∈ lo m, p ε := by
  unfold Assembly.smallScales
  rw [eventually_comap]
  constructor
  · intro h
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine ⟨m, fun ε hε => h1 (y := ε.1) ?_ ε rfl⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ε.2]
    exact lt_trans hε hm
  · rintro ⟨m, h⟩
    refine Metric.eventually_nhds_iff.2 ⟨1 / ((m : ℝ) + 1), by positivity, fun {y} hy ε hε => h ε ?_⟩
    subst hε
    rw [Real.dist_eq, sub_zero, abs_of_pos ε.2] at hy
    exact hy

theorem nullMeas_low (hX : ∀ ε, AEMeasurable (Φ ε) μ) (hc : ∀ᵐ ω ∂μ, Continuous fun ε => Φ ε ω) (ψ : ℝ) (A B : Set (Space d)) (t : Scale → ℝ≥0∞) :
    NullMeasurableSet {ω | ∀ᶠ ε in Assembly.smallScales, t ε ≤ setDist (lfppDist ψ (Φ ε ω)) A B} μ := by
  have h : {ω | ∀ᶠ ε in Assembly.smallScales, t ε ≤ setDist (lfppDist ψ (Φ ε ω)) A B} =
      ⋃ m, (⋃ q : ℚ, {ω | ∃ ε ∈ lo m ∩ {ε | ENNReal.ofReal q < t ε}, Φ ε ω ∈ {φ : C(Space d, ℝ) | setDist (lfppDist ψ φ) A B < ENNReal.ofReal q}})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, eventually_iff_lo, mem_iUnion, mem_compl_iff, not_exists, not_and, mem_inter_iff, and_imp]
    refine exists_congr fun m => ⟨fun h q ε hε hq hlt => ?_, fun h ε hε => ?_⟩
    · exact absurd (hlt.trans hq) (not_lt.2 (h ε hε))
    · by_contra hcon
      obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hcon)
      exact h q ε hε h2 h1
  rw [h]
  exact NullMeasurableSet.iUnion fun m => (NullMeasurableSet.iUnion fun q => nullMeas_open hX hc _ (isOpen_setDist_lt ψ A B _)).compl

theorem nullMeas_up (hX : ∀ ε, AEMeasurable (Φ ε) μ) (hc : ∀ᵐ ω ∂μ, Continuous fun ε => Φ ε ω) (ψ : ℝ) (A B : Set (Space d)) {t : Scale → ℝ≥0∞} (ht : ∀ q : ℝ≥0∞, IsOpen {ε | t ε < q}) :
    NullMeasurableSet {ω | ∀ᶠ ε in Assembly.smallScales, setDist (lfppDist ψ (Φ ε ω)) A B ≤ t ε} μ := by
  have h : {ω | ∀ᶠ ε in Assembly.smallScales, setDist (lfppDist ψ (Φ ε ω)) A B ≤ t ε} =
      ⋃ m, (⋃ q : ℚ, {ω | ∃ ε ∈ lo m ∩ {ε | t ε < ENNReal.ofReal q}, Φ ε ω ∈ {φ : C(Space d, ℝ) | setDist (lfppDist ψ φ) A B < ENNReal.ofReal q}ᶜ})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, eventually_iff_lo, mem_iUnion, mem_compl_iff, not_exists, not_and, mem_inter_iff, and_imp, not_not]
    refine exists_congr fun m => ⟨fun h q ε hε hq => (h ε hε).trans_lt hq, fun h ε hε => ?_⟩
    by_contra hcon
    obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hcon)
    exact absurd (h q ε hε h1) (not_lt.2 h2.le)
  rw [h]
  exact NullMeasurableSet.iUnion fun m => (NullMeasurableSet.iUnion fun q => nullMeas_closed hX hc ((isOpen_lo m).inter (ht _)) (isOpen_setDist_lt ψ A B _).isClosed_compl).compl

end Hit

end AlmostSureLFPP.Dir
