import Mathlib

/-!
# Transfer of joint laws

Two sequences `(H, E_n)` and `(H', E'_n)`: `E_n` and `E'_n` have the same law, and the coordinates of `H` and `H'` are limits in probability of the same functions `r_n` of `E_n` and `E'_n`. Then
`P(H ∈ S, E_n ∈ T_n) - P'(H' ∈ S, E'_n ∈ T_n) → 0` for all measurable `S`, `T_n` (`transfer_sets`), and closeness of `(A(H'), L_n(E'_n))` to a closed set of a compact space passes to `(A(H), L_n(E_n))` (`transfer_near`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Upc

section
variable {ι : Type} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Type} [MeasurableSpace E]

theorem tendstoInMeasure_vec {s : Finset ι} {f : ℕ → Ω → ι → ℝ} {F : Ω → ι → ℝ} (h : ∀ i, TendstoInMeasure P (fun n ω => f n ω i) atTop fun ω => F ω i) :
    TendstoInMeasure P (fun n ω (i : s) => f n ω i) atTop fun ω i => F ω i := by
  intro ε hε
  have h1 : Tendsto (fun n => ∑ i ∈ s, P {ω | ε ≤ edist (f n ω i) (F ω i)}) atTop (𝓝 0) := by simpa using tendsto_finsetSum s fun i _ => h i ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le _ _)
  simp only [mem_ofPred_eq, edist_pi_def] at hω
  by_contra hno
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hno
  exact absurd hω (not_le.2 ((Finset.sup_lt_iff hε).2 fun i _ => hno i i.2))

/-- bounded continuous functions of the limits -/
theorem tendsto_test [IsProbabilityMeasure P] {s : Finset ι} {f : ℕ → Ω → ι → ℝ} {F : Ω → ι → ℝ} (hf : ∀ n, Measurable (f n)) (hF : Measurable F) (h : ∀ i, TendstoInMeasure P (fun n ω => f n ω i) atTop fun ω => F ω i)
    (g : (s → ℝ) →ᵇ ℝ) : Tendsto (fun n => ∫ ω, |g (fun i => f n ω i) - g (fun i => F ω i)| ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : TendstoInMeasure P (fun n ω (i : s) => f (ns n) ω i) atTop fun ω i => F ω i := fun ε hε => (tendstoInMeasure_vec h ε hε).comp hns
  obtain ⟨ms, -, hms⟩ := h1.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hr : ∀ q : Ω → ι → ℝ, Measurable q → Measurable fun ω (i : s) => q ω i := fun q hq => measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ι)).comp hq
  rw [← integral_zero Ω ℝ]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ + ‖g‖) (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) (hms.mono fun ω hω => ?_)
  · exact ((g.continuous.measurable.comp (hr _ (hf _))).sub (g.continuous.measurable.comp (hr _ hF))).norm.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
  · have h2 := (((g.continuous.tendsto _).comp hω).sub_const (g fun i => F ω i)).abs
    simpa using h2

end

variable {ι : Type} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {E : Type} [MeasurableSpace E]

/-- one side of the approximation by functions of `E_n` -/
theorem approx_side {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → ℝ} (hH : Measurable H) {e : Ω → E} (he : Measurable e) {s : Finset ι} {S : Set (s → ℝ)} (hS : MeasurableSet S)
    (g : (s → ℝ) →ᵇ ℝ) {ρ : E → ι → ℝ} (hρ : Measurable ρ) {T : Set E} (hT : MeasurableSet T) :
    |P.real {ω | (fun i : s => H ω i) ∈ S ∧ e ω ∈ T} - ∫ ω, T.indicator (fun x => g fun i => ρ x i) (e ω) ∂P| ≤
      (∫ x, |S.indicator (fun _ => (1 : ℝ)) x - g x| ∂(P.map fun ω (i : s) => H ω i)) + ∫ ω, |g (fun i => ρ (e ω) i) - g (fun i => H ω i)| ∂P := by
  have hr : Measurable fun ω (i : s) => H ω i := measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ι)).comp hH
  have hr' : Measurable fun ω (i : s) => ρ (e ω) i := measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ι)).comp (hρ.comp he)
  have hm : MeasurableSet {ω | (fun i : s => H ω i) ∈ S ∧ e ω ∈ T} := (hr hS).inter (he hT)
  have hgb : ∀ q : Ω → s → ℝ, Measurable q → Integrable (fun ω => g (q ω)) P := fun q hq =>
    Integrable.of_bound (g.continuous.measurable.comp hq).aestronglyMeasurable ‖g‖ (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
  have hi1 : Integrable (fun ω => S.indicator (fun _ => (1 : ℝ)) (fun i : s => H ω i)) P :=
    Integrable.of_bound ((measurable_const.indicator hS).comp hr).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      simp only [indicator]; split_ifs <;> simp)
  have hgT : ∀ q : Ω → s → ℝ, Measurable q → Integrable (fun ω => (e ⁻¹' T).indicator (fun ω => g (q ω)) ω) P := fun q hq => (hgb q hq).indicator (he hT)
  have e1 : P.real {ω | (fun i : s => H ω i) ∈ S ∧ e ω ∈ T} = ∫ ω, (e ⁻¹' T).indicator (fun ω => S.indicator (fun _ => (1 : ℝ)) (fun i : s => H ω i)) ω ∂P := by
    rw [← integral_indicator_one hm]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h1 : e ω ∈ T <;> by_cases h2 : (fun i : s => H ω i) ∈ S <;> simp [indicator, h1, h2]
  have e2 : ∫ ω, T.indicator (fun x => g fun i => ρ x i) (e ω) ∂P = ∫ ω, (e ⁻¹' T).indicator (fun ω => g fun i => ρ (e ω) i) ω ∂P := rfl
  rw [e1, e2, ← integral_sub (hi1.indicator (he hT)) (hgT _ hr')]
  have hmg : Measurable fun x : s → ℝ => |S.indicator (fun _ => (1 : ℝ)) x - g x| := ((measurable_const.indicator hS).sub g.continuous.measurable).norm
  have hA : Integrable (fun ω => |S.indicator (fun _ => (1 : ℝ)) (fun i : s => H ω i) - g fun i => H ω i|) P := (hi1.sub (hgb _ hr)).abs
  have hB : Integrable (fun ω => |(g fun i => ρ (e ω) i) - g fun i => H ω i|) P := ((hgb _ hr').sub (hgb _ hr)).abs
  rw [integral_map hr.aemeasurable hmg.aestronglyMeasurable, ← integral_add hA hB]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi1.indicator (he hT)).sub (hgT _ hr')).abs (hA.add hB) fun ω => ?_)
  by_cases h1 : e ω ∈ T
  · simp only [indicator, mem_preimage, h1, ite_true]
    refine (abs_sub_le _ (g fun i => H ω i) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)
  · simp only [indicator, mem_preimage, h1, ite_false, sub_zero, abs_zero]
    positivity

/-- **transfer of the joint law, for sets** -/
theorem transfer_sets {H : Ω → ι → ℝ} {H' : Ω' → ι → ℝ} (hH : Measurable H) (hH' : Measurable H') {e : ℕ → Ω → E} {e' : ℕ → Ω' → E} (he : ∀ n, Measurable (e n)) (he' : ∀ n, Measurable (e' n))
    (hlaw : ∀ᶠ n in atTop, P.map (e n) = P'.map (e' n)) {r : ℕ → E → ι → ℝ} (hr : ∀ n, Measurable (r n)) (hc : ∀ i, TendstoInMeasure P (fun n ω => r n (e n ω) i) atTop fun ω => H ω i)
    (hc' : ∀ i, TendstoInMeasure P' (fun n ω => r n (e' n ω) i) atTop fun ω => H' ω i) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    ∀ T : ℕ → Set E, (∀ n, MeasurableSet (T n)) → Tendsto (fun n => P.real {ω | H ω ∈ S ∧ e n ω ∈ T n} - P'.real {ω | H' ω ∈ S ∧ e' n ω ∈ T n}) atTop (𝓝 0) := by
  have hET : ∀ T : ℕ → Set E, (∀ n, MeasurableSet (T n)) → ∀ᶠ n in atTop, P.real {ω | e n ω ∈ T n} = P'.real {ω | e' n ω ∈ T n} := fun T hT => hlaw.mono fun n hn => by
    have h1 := congrArg (fun μ : Measure E => μ.real (T n)) hn
    simp only [map_measureReal_apply (he n) (hT n), map_measureReal_apply (he' n) (hT n)] at h1
    exact h1
  induction S, hS using MeasurableSpace.induction_on_inter (s := measurableCylinders fun _ : ι => ℝ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
  | empty => intro T _; simp
  | basic S hS =>
    intro T hT
    obtain ⟨s, S₀, hS₀, rfl⟩ := (mem_measurableCylinders _).1 hS
    have hq : Measurable fun ω (i : s) => H ω i := measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ι)).comp hH
    have hq' : Measurable fun ω (i : s) => H' ω i := measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ι)).comp hH'
    set μ : Measure (s → ℝ) := P.map fun ω (i : s) => H ω i with hμ
    set μ' : Measure (s → ℝ) := P'.map fun ω (i : s) => H' ω i with hμ'
    have : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.map_apply hq MeasurableSet.univ]; simp⟩
    have : IsProbabilityMeasure μ' := ⟨by rw [hμ', Measure.map_apply hq' MeasurableSet.univ]; simp⟩
    rw [Metric.tendsto_atTop]
    intro η hη
    have hI : Integrable (S₀.indicator fun _ => (1 : ℝ)) (μ + μ') := (integrable_const _).indicator hS₀
    obtain ⟨g, hg, hgi⟩ := hI.exists_boundedContinuous_integral_sub_le (ε := η / 4) (by positivity)
    have hgm : Integrable (fun x => |S₀.indicator (fun _ => (1 : ℝ)) x - g x|) (μ + μ') := (hI.sub hgi).abs
    have hg1 : (∫ x, |S₀.indicator (fun _ => (1 : ℝ)) x - g x| ∂μ) + ∫ x, |S₀.indicator (fun _ => (1 : ℝ)) x - g x| ∂μ' ≤ η / 4 := by
      rw [← integral_add_measure hgm.left_of_add_measure hgm.right_of_add_measure]
      exact hg
    have h1 := tendsto_test (fun n => (hr n).comp (he n)) hH hc g
    have h2 := tendsto_test (fun n => (hr n).comp (he' n)) hH' hc' g
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((h1.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity)))).and hlaw)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3⟩ := hN n hn
    have b1 := approx_side (P := P) hH (he n) hS₀ g (hr n) (hT n)
    have b2 := approx_side (P := P') hH' (he' n) hS₀ g (hr n) (hT n)
    have hmT : Measurable ((T n).indicator fun x => g fun i : s => r n x i) := (g.continuous.measurable.comp (measurable_pi_iff.2 fun i : s => (measurable_pi_apply (i : ι)).comp (hr n))).indicator (hT n)
    have b3 : ∫ ω, (T n).indicator (fun x => g fun i : s => r n x i) (e n ω) ∂P = ∫ ω, (T n).indicator (fun x => g fun i : s => r n x i) (e' n ω) ∂P' := by
      rw [← integral_map (he n).aemeasurable hmT.aestronglyMeasurable, ← integral_map (he' n).aemeasurable hmT.aestronglyMeasurable, a3]
    have c1 : {ω | H ω ∈ cylinder s S₀ ∧ e n ω ∈ T n} = {ω | (fun i : s => H ω i) ∈ S₀ ∧ e n ω ∈ T n} := rfl
    have c2 : {ω | H' ω ∈ cylinder s S₀ ∧ e' n ω ∈ T n} = {ω | (fun i : s => H' ω i) ∈ S₀ ∧ e' n ω ∈ T n} := rfl
    rw [Real.dist_eq, sub_zero, c1, c2]
    rw [b3] at b1
    simp only [Function.comp] at a1 a2
    rw [abs_le] at b1 b2
    rw [abs_lt]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  | compl S hS ih =>
    intro T hT
    refine ((ih T hT).neg.congr' ((hET T hT).mono fun n hn => ?_)).trans (by simp)
    have h1 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → ℝ} (_ : Measurable H) {e : Ω → E}, P.real {ω | H ω ∈ Sᶜ ∧ e ω ∈ T n} = P.real {ω | e ω ∈ T n} - P.real {ω | H ω ∈ S ∧ e ω ∈ T n} := by
      intro Ω _ P _ H hH e
      have h2 := measureReal_inter_add_sdiff (μ := P) (s := {ω | e ω ∈ T n}) (hH hS)
      have e1 : {ω | e ω ∈ T n} ∩ H ⁻¹' S = {ω | H ω ∈ S ∧ e ω ∈ T n} := by ext ω; exact and_comm
      have e2 : {ω | e ω ∈ T n} \ H ⁻¹' S = {ω | H ω ∈ Sᶜ ∧ e ω ∈ T n} := by ext ω; exact and_comm
      rw [e1, e2] at h2
      linarith
    rw [h1 hH, h1 hH', hn]
    ring
  | iUnion f hd hf ih =>
    intro T hT
    -- finite unions
    have hfin : ∀ J : ℕ, Tendsto (fun n => P.real {ω | H ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e n ω ∈ T n} - P'.real {ω | H' ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e' n ω ∈ T n}) atTop (𝓝 0) := fun J => by
      have h1 := tendsto_finsetSum (Finset.range J) fun j _ => ih j T hT
      simp only [Finset.sum_const_zero] at h1
      refine h1.congr fun n => ?_
      have h2 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → ℝ} (_ : Measurable H) {e : Ω → E} (_ : Measurable e), P.real {ω | H ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e ω ∈ T n} = ∑ j ∈ Finset.range J, P.real {ω | H ω ∈ f j ∧ e ω ∈ T n} := by
        intro Ω _ P _ H hH e he
        rw [← measureReal_biUnion_finset]
        · congr 1; ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range]; aesop
        · intro i _ j _ hij
          exact disjoint_left.2 fun ω h h' => disjoint_left.1 (hd hij) h.1 h'.1
        · exact fun j _ => (hH (hf j)).inter (he (hT n))
      rw [h2 hH (he n), h2 hH' (he' n), Finset.sum_sub_distrib]
    -- the tails
    have htail : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → ℝ} (_ : Measurable H), Tendsto (fun J => P.real (H ⁻¹' ((⋃ j, f j) \ ⋃ j ∈ Finset.range J, f j))) atTop (𝓝 0) := by
      intro Ω _ P _ H hH
      have h1 : Antitone fun J => H ⁻¹' ((⋃ j, f j) \ ⋃ j ∈ Finset.range J, f j) := fun J J' hJ => preimage_mono (sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun j hj => Finset.range_mono hJ hj))
      have h2 := tendsto_measure_iInter_atTop (μ := P) (fun J => ((hH ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun j _ => hf j)))).nullMeasurableSet) h1 ⟨0, measure_ne_top _ _⟩
      have h3 : ⋂ J, H ⁻¹' ((⋃ j, f j) \ ⋃ j ∈ Finset.range J, f j) = ∅ := by
        ext ω
        simp only [mem_iInter, mem_preimage, Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists, mem_empty_iff_false, iff_false, not_forall]
        by_cases h : ∃ j, H ω ∈ f j
        · obtain ⟨j, hj⟩ := h
          exact ⟨j + 1, fun h' => h'.2 j (Nat.lt_succ_self j) hj⟩
        · exact ⟨0, fun h' => h h'.1⟩
      rw [h3, measure_empty] at h2
      have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
      rw [ENNReal.toReal_zero] at h4
      exact h4
    have hdiff : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → ℝ} (_ : Measurable H) (e : Ω → E) (n J : ℕ),
        |P.real {ω | H ω ∈ (⋃ j, f j) ∧ e ω ∈ T n} - P.real {ω | H ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e ω ∈ T n}| ≤ P.real (H ⁻¹' ((⋃ j, f j) \ ⋃ j ∈ Finset.range J, f j)) := by
      intro Ω _ P _ H hH e n J
      have hsub : {ω | H ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e ω ∈ T n} ⊆ {ω | H ω ∈ (⋃ j, f j) ∧ e ω ∈ T n} := fun ω h => ⟨iUnion₂_subset_iUnion _ _ h.1, h.2⟩
      rw [abs_of_nonneg (sub_nonneg.2 (measureReal_mono hsub))]
      have h1 : {ω | H ω ∈ (⋃ j, f j) ∧ e ω ∈ T n} ⊆ {ω | H ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e ω ∈ T n} ∪ H ⁻¹' ((⋃ j, f j) \ ⋃ j ∈ Finset.range J, f j) := fun ω h => by
        by_cases h' : H ω ∈ ⋃ j ∈ Finset.range J, f j
        · exact .inl ⟨h', h.2⟩
        · exact .inr ⟨h.1, h'⟩
      linarith [measureReal_mono (μ := P) h1, measureReal_union_le (μ := P) {ω | H ω ∈ (⋃ j ∈ Finset.range J, f j) ∧ e ω ∈ T n} (H ⁻¹' ((⋃ j, f j) \ ⋃ j ∈ Finset.range J, f j))]
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨J, hJ1, hJ2⟩ := (((htail (P := P) hH).eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).and ((htail (P := P') hH').eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity)))).exists
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hfin J) (η / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have a1 := hN n hn
    have a2 := hdiff (P := P) hH (e n) n J
    have a3 := hdiff (P := P') hH' (e' n) n J
    rw [Real.dist_eq, sub_zero] at a1 ⊢
    rw [abs_le] at a2 a3
    rw [abs_lt] at a1 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **transfer of closeness to a closed set** -/
theorem transfer_near {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [CompactSpace B] [RegularSpace A] [RegularSpace B] [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    {H : Ω → ι → ℝ} {H' : Ω' → ι → ℝ} (hH : Measurable H) (hH' : Measurable H') {e : ℕ → Ω → E} {e' : ℕ → Ω' → E} (he : ∀ n, Measurable (e n)) (he' : ∀ n, Measurable (e' n))
    (hlaw : ∀ᶠ n in atTop, P.map (e n) = P'.map (e' n)) {r : ℕ → E → ι → ℝ} (hr : ∀ n, Measurable (r n)) (hc : ∀ i, TendstoInMeasure P (fun n ω => r n (e n ω) i) atTop fun ω => H ω i)
    (hc' : ∀ i, TendstoInMeasure P' (fun n ω => r n (e' n ω) i) atTop fun ω => H' ω i) {a : (ι → ℝ) → A} (ha : Measurable a) {b : ℕ → E → B} (hb : ∀ n, Measurable (b n)) {K : Set (A × B)} (hK : IsClosed K)
    (h : ∀ U : Set (A × B), IsOpen U → K ⊆ U → Tendsto (fun n => P' {ω | (a (H' ω), b n (e' n ω)) ∉ U}) atTop (𝓝 0)) :
    ∀ U : Set (A × B), IsOpen U → K ⊆ U → Tendsto (fun n => P {ω | (a (H ω), b n (e n ω)) ∉ U}) atTop (𝓝 0) := by
  intro U hU hKU
  have hloc : ∀ z ∈ Uᶜ, ∃ C : Set A × Set B, IsClosed C.1 ∧ IsClosed C.2 ∧ C.1 ×ˢ C.2 ∈ 𝓝 z ∧ C.1 ×ˢ C.2 ⊆ Kᶜ := fun z hz => by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hK.isOpen_compl.mem_nhds fun h' => hz (hKU h'))
    obtain ⟨C, hC, hC1, hC2⟩ := exists_mem_nhds_isClosed_subset hu
    obtain ⟨D, hD, hD1, hD2⟩ := exists_mem_nhds_isClosed_subset hv
    exact ⟨(C, D), hC1, hD1, prod_mem_nhds hC hD, (prod_mono hC2 hD2).trans huv⟩
  choose! C hC1 hC2 hC3 hC4 using hloc
  obtain ⟨t, ht, hcov⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover (fun z => (C z).1 ×ˢ (C z).2) hC3
  have key : ∀ z ∈ t, Tendsto (fun n => P.real {ω | a (H ω) ∈ (C z).1 ∧ b n (e n ω) ∈ (C z).2}) atTop (𝓝 0) := fun z hz => by
    have hz' := ht z hz
    have h1 := transfer_sets hH hH' he he' hlaw hr hc hc' (S := a ⁻¹' (C z).1) (ha (hC1 z hz').measurableSet) (fun n => b n ⁻¹' (C z).2) fun n => hb n (hC2 z hz').measurableSet
    have h2 := h ((C z).1 ×ˢ (C z).2)ᶜ ((hC1 z hz').prod (hC2 z hz')).isOpen_compl fun p hp hp' => hC4 z hz' hp' hp
    have h3 : Tendsto (fun n => P'.real {ω | H' ω ∈ a ⁻¹' (C z).1 ∧ e' n ω ∈ b n ⁻¹' (C z).2}) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
      rw [ENNReal.toReal_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, mem_compl_iff, not_not]
      rfl
    have h4 := h1.add h3
    simpa using h4
  have hs := tendsto_finsetSum t key
  simp only [Finset.sum_const_zero] at hs
  have hs' := ENNReal.tendsto_ofReal hs
  rw [ENNReal.ofReal_zero] at hs'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs' (fun _ => zero_le) fun n => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  rw [Finset.sum_congr rfl fun z _ => ofReal_measureReal]
  refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le _ _)
  obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hcov hω)
  exact mem_iUnion₂.2 ⟨z, hz, hz'⟩

end AlmostSureLFPP.Upc
