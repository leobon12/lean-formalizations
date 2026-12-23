import NonposCharge.Proofs.S12LocC

/-!
# Theorem 12.10 (`thm:global`), first part: tools for convergence in probability

* `tendsto_of_outcomes`: `Z_n → 0` in probability, if up to small probability every sequence of good indices has, for one outcome, a further sequence along which `Z → 0`.
* `measurable_infDist`: the distance of a point to a compact set which depends on a parameter in a closed way is a Borel function.
* `tendsto_infDist_of_law`: if `(W,X_n)` converges in law to `(W,X)` and `X ∈ C(W)` almost surely, then the distance of `X_n` to `C(W)` tends to `0` in probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.Glo12

theorem tendsto_of_outcomes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ n, AEMeasurable (Z n) P)
    (h0 : ∀ n ω, 0 ≤ Z n ω)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ G : ℕ → Set Ω, (∀ n, P (G n)ᶜ ≤ δ) ∧ ∀ᵐ ω ∂P, ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, ω ∈ G (φ n)) →
      ∃ ψ : ℕ → ℕ, Tendsto (fun n => Z (φ (ψ n)) ω) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ Z n ω}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨G, hG, hω⟩ := h (δ / 2) (ENNReal.half_pos hδ.ne')
  let B : ℕ → Set Ω := fun n => toMeasurable P (G n)ᶜ
  let V : ℕ → Ω → ℝ := fun n => (B n)ᶜ.indicator (Z n)
  have hV : ∀ n, AEMeasurable (V n) P := fun n => (hZ n).indicator (measurableSet_toMeasurable _ _).compl
  have hV0 : ∀ n ω, 0 ≤ V n ω := fun n ω => indicator_nonneg (fun ω _ => h0 n ω) ω
  have h1 : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 0) := by
    filter_upwards [hω] with ω hω
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hV0 n ω), fun a ha => ?_⟩
    by_contra hcon
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have h2 : ∀ n, ω ∉ B (φ n) := fun n hn => hφ' n (by
      change (B (φ n))ᶜ.indicator (Z (φ n)) ω < a
      rwa [indicator_of_notMem (not_not_intro hn)])
    obtain ⟨ψ, hψ⟩ := hω φ hφ fun n => by_contra fun hn => h2 n (subset_toMeasurable _ _ hn)
    obtain ⟨n, hn⟩ := (hψ.eventually (gt_mem_nhds ha)).exists
    refine hφ' (ψ n) ?_
    change (B (φ (ψ n)))ᶜ.indicator (Z (φ (ψ n))) ω < a
    rwa [indicator_of_mem (h2 (ψ n) : ω ∈ (B (φ (ψ n)))ᶜ)]
  have h3 := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : ℝ)) (fun n => (hV n).aestronglyMeasurable) h1
  have h4 := h3 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h4 (δ / 2) (ENNReal.half_pos hδ.ne')] with n hn
  have h5 : {ω | ε ≤ Z n ω} ⊆ {ω | ENNReal.ofReal ε ≤ edist (V n ω) 0} ∪ B n := fun ω hω => by
    by_cases hB : ω ∈ B n
    · exact Or.inr hB
    · refine Or.inl ?_
      change ENNReal.ofReal ε ≤ edist ((B n)ᶜ.indicator (Z n) ω) 0
      rw [indicator_of_mem (hB : ω ∈ (B n)ᶜ), edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (h0 n ω)]
      exact ENNReal.ofReal_le_ofReal hω
  calc P {ω | ε ≤ Z n ω} ≤ P {ω | ENNReal.ofReal ε ≤ edist (V n ω) 0} + P (B n) := (measure_mono h5).trans (measure_union_le _ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add hn ((measure_toMeasurable _).trans_le (hG n))
    _ = δ := ENNReal.add_halves δ

section Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The distance of `x` to the compact set `C a` is a lower semicontinuous function of `(a,x)`. -/
theorem lsc_infDist {A : Set X} {C : X → Set X} (hne : ∀ a ∈ A, (C a).Nonempty) (hC : ∀ a ∈ A, IsCompact (C a))
    (hcl : ∀ (a : ℕ → X) (a₀ : X) (y : ℕ → X) (y₀ : X), (∀ k, a k ∈ A) → a₀ ∈ A → (∀ k, y k ∈ C (a k)) → Tendsto a atTop (𝓝 a₀) →
      Tendsto y atTop (𝓝 y₀) → y₀ ∈ C a₀) : LowerSemicontinuous fun p : A × X => Metric.infDist p.2 (C p.1) := by
  rintro ⟨a₀, x₀⟩ c hc
  by_contra hcon
  obtain ⟨p, hp, hpc⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have h1 : ∀ k, ∃ y ∈ C (p k).1, Metric.infDist (p k).2 (C (p k).1) = dist (p k).2 y := fun k =>
    (hC _ (p k).1.2).exists_infDist_eq_dist (hne _ (p k).1.2) _
  choose y hy hyd using h1
  obtain ⟨y₀, φ, hφ, hy₀⟩ := CompactSpace.tendsto_subseq y
  have h2 : Tendsto (fun k => ((p (φ k)).1 : X)) atTop (𝓝 a₀) :=
    (continuous_subtype_val.tendsto a₀).comp ((continuous_fst.tendsto _).comp (hp.comp hφ.tendsto_atTop))
  have h3 : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp (hp.comp hφ.tendsto_atTop)
  have h4 := hcl _ a₀ _ y₀ (fun k => (p (φ k)).1.2) a₀.2 (fun k => hy (φ k)) h2 hy₀
  have h5 : dist x₀ y₀ ≤ c := le_of_tendsto' (h3.dist hy₀) fun k => (hyd (φ k)).symm.trans_le (not_lt.1 (hpc (φ k)))
  exact absurd (hc.trans_le ((Metric.infDist_le_dist_of_mem h4).trans h5)) (lt_irrefl _)

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_infDist {A : Set X} {C : X → Set X} (hne : ∀ a ∈ A, (C a).Nonempty) (hC : ∀ a ∈ A, IsCompact (C a))
    (hcl : ∀ (a : ℕ → X) (a₀ : X) (y : ℕ → X) (y₀ : X), (∀ k, a k ∈ A) → a₀ ∈ A → (∀ k, y k ∈ C (a k)) → Tendsto a atTop (𝓝 a₀) →
      Tendsto y atTop (𝓝 y₀) → y₀ ∈ C a₀) {Y : Type*} [MeasurableSpace Y] {a x : Y → X} (ha : Measurable a) (hx : Measurable x)
    (haA : ∀ y, a y ∈ A) : Measurable fun y => Metric.infDist (x y) (C (a y)) := by
  have := S10Lim.secondCountable_of_compact X
  have h1 : Measurable fun p : A × X => Metric.infDist p.2 (C p.1) := (lsc_infDist hne hC hcl).measurable
  have h2 : Measurable (codRestrict a A haA) := ha.subtype_mk
  exact h1.comp (f := fun y => (codRestrict a A haA y, x y)) (h2.prodMk hx)

theorem aemeasurable_infDist {A : Set X} {C : X → Set X} (hne : ∀ a ∈ A, (C a).Nonempty) (hC : ∀ a ∈ A, IsCompact (C a))
    (hcl : ∀ (a : ℕ → X) (a₀ : X) (y : ℕ → X) (y₀ : X), (∀ k, a k ∈ A) → a₀ ∈ A → (∀ k, y k ∈ C (a k)) → Tendsto a atTop (𝓝 a₀) →
      Tendsto y atTop (𝓝 y₀) → y₀ ∈ C a₀) {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a x : Y → X} (ha : AEMeasurable a μ) (hx : AEMeasurable x μ)
    (haA : ∀ y, a y ∈ A) : AEMeasurable (fun y => Metric.infDist (x y) (C (a y))) μ := by
  have := S10Lim.secondCountable_of_compact X
  have h1 : Measurable fun p : A × X => Metric.infDist p.2 (C p.1) := (lsc_infDist hne hC hcl).measurable
  have h2 : AEMeasurable (codRestrict a A haA) μ := ha.subtype_mk
  exact h1.comp_aemeasurable (f := fun y => (codRestrict a A haA y, x y)) (h2.prodMk hx)

/-- A continuous function which is at least `1` on the ball `B(c,ε)` and `0` outside of `B(c,2ε)`. -/
def bump (ε : ℝ) (c : X) : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun x => max 0 (2 - dist x c / ε), by fun_prop⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem bump_apply (ε : ℝ) (c x : X) : bump ε c x = max 0 (2 - dist x c / ε) := rfl

variable {d : ℕ}

/-- The indicator of `{dist(c, C(w)) ≥ 2ε}`. -/
def far (C : Noise d → Set X) (ε : ℝ) (c : X) : Noise d → ℝ := {w | 2 * ε ≤ Metric.infDist c (C w)}.indicator fun _ => 1

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem far_nonneg (C : Noise d → Set X) (ε : ℝ) (c : X) (w : Noise d) : 0 ≤ far C ε c w := indicator_nonneg (fun _ _ => zero_le_one) w

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem abs_far_le (C : Noise d → Set X) (ε : ℝ) (c : X) (w : Noise d) : |far C ε c w| ≤ 1 := by
  rw [abs_of_nonneg (far_nonneg C ε c w), far, indicator_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem measurable_far {C : Noise d → Set X} (hC : ∀ c : X, Measurable fun w => Metric.infDist c (C w)) (ε : ℝ) (c : X) : Measurable (far C ε c) :=
  measurable_const.indicator (measurableSet_le measurable_const (hC c))

omit [MeasurableSpace X] [BorelSpace X] in
theorem far_mul_bump {C : Noise d → Set X} {ε : ℝ} (hε : 0 < ε) (c : X) {w : Noise d} {x : X} (hx : x ∈ C w) : far C ε c w * bump ε c x = 0 := by
  by_cases h1 : 2 * ε ≤ Metric.infDist c (C w)
  · have h2 : 2 * ε ≤ dist x c := by rw [dist_comm]; exact h1.trans (Metric.infDist_le_dist_of_mem hx)
    rw [bump_apply, max_eq_left (by rw [sub_nonpos, le_div_iff₀ hε]; exact h2), mul_zero]
  · rw [far, indicator_of_notMem (show w ∉ {w | 2 * ε ≤ Metric.infDist c (C w)} from h1), zero_mul]

omit [MeasurableSpace X] [BorelSpace X] in
/-- If `x` is far from `C(w)`, then every center near `x` is far from `C(w)`. -/
theorem one_le_far_mul_bump {C : Noise d → Set X} {ε : ℝ} (hε : 0 < ε) {c x : X} (hc : dist x c < ε) {w : Noise d} (hx : 3 * ε ≤ Metric.infDist x (C w)) :
    1 ≤ far C ε c w * bump ε c x := by
  have h2 : 2 * ε ≤ Metric.infDist c (C w) := by
    have h3 : Metric.infDist x (C w) ≤ Metric.infDist c (C w) + dist x c := Metric.infDist_le_infDist_add_dist
    linarith
  rw [far, indicator_of_mem (show w ∈ {w | 2 * ε ≤ Metric.infDist c (C w)} from h2), one_mul, bump_apply]
  refine le_max_of_le_right ?_
  have h4 : dist x c / ε ≤ 1 := (div_le_one hε).2 hc.le
  linarith

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem tendsto_far (S : Setup K P) {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n))
    {ν : NoiseLaw d X} (h : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {C : Noise d → Set X}
    (hCm : ∀ c : X, Measurable fun w => Metric.infDist c (C w)) (hν : ∀ᵐ p ∂ν.toMeasure, p.2 ∈ C p.1) {ε : ℝ} (hε : 0 < ε) (c : X) :
    Tendsto (fun n => ∫ ω, far C ε c (fun v => S.W v ω) * bump ε c (f n ω) ∂P) atTop (𝓝 0) := by
  obtain ⟨u, N, hc⟩ := S10Lim.exists_isCoded S
  have h1 := Loc12.tendsto_stable hc (fun n => S10Lim.lawWith_mem S (hf n)) h (measurable_far hCm ε c) (abs_far_le C ε c) (bump ε c)
  have h2 : ∫ p, far C ε c p.1 * bump ε c p.2 ∂ν.toMeasure = 0 := integral_eq_zero_of_ae (hν.mono fun p hp => far_mul_bump hε c hp)
  rw [h2] at h1
  have hm : Measurable fun p : Noise d × X => far C ε c p.1 * bump ε c p.2 :=
    ((measurable_far hCm ε c).comp measurable_fst).mul ((bump ε c).continuous.measurable.comp measurable_snd)
  exact h1.congr fun n => integral_map ((S10Lim.measurable_noise S).prodMk (hf n)).aemeasurable hm.aestronglyMeasurable

theorem integrable_far (S : Setup K P) {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {C : Noise d → Set X}
    (hCm : ∀ c : X, Measurable fun w => Metric.infDist c (C w)) (ε : ℝ) (c : X) (n : ℕ) :
    Integrable (fun ω => far C ε c (fun v => S.W v ω) * bump ε c (f n ω)) P := by
  have := S.isProbabilityMeasure
  have hm : Measurable fun ω => far C ε c (fun v => S.W v ω) * bump ε c (f n ω) :=
    ((measurable_far hCm ε c).comp (S10Lim.measurable_noise S)).mul ((bump ε c).continuous.measurable.comp (hf n))
  refine Integrable.of_bound hm.aestronglyMeasurable (1 * ‖bump ε c‖) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (abs_far_le C ε c _) ((bump ε c).norm_coe_le_norm _) (norm_nonneg _) zero_le_one

theorem tendsto_infDist_of_law (S : Setup K P) {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n))
    {ν : NoiseLaw d X} (h : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {C : Noise d → Set X}
    (hCm : ∀ c : X, Measurable fun w => Metric.infDist c (C w)) (hν : ∀ᵐ p ∂ν.toMeasure, p.2 ∈ C p.1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | 3 * ε ≤ Metric.infDist (f n ω) (C fun v => S.W v ω)}) atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_univ (X := X)).finite_cover_balls hε
  let F : X → ℕ → Ω → ℝ := fun c n ω => far C ε c (fun v => S.W v ω) * bump ε c (f n ω)
  have hF0 : ∀ c n ω, 0 ≤ F c n ω := fun c n ω => mul_nonneg (far_nonneg C ε c _) (le_max_left _ _)
  have hint : ∀ c n, Integrable (F c n) P := fun c n => integrable_far S hf hCm ε c n
  have hsum : Tendsto (fun n => ∑ c ∈ ht.toFinset, ∫ ω, F c n ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (f := fun c n => ∫ ω, F c n ω ∂P) (a := fun _ => 0) ht.toFinset fun c _ => tendsto_far S hf h hCm hν hε c
    rwa [Finset.sum_const_zero] at h1
  have hle : ∀ n, P {ω | 3 * ε ≤ Metric.infDist (f n ω) (C fun v => S.W v ω)} ≤ ENNReal.ofReal (∑ c ∈ ht.toFinset, ∫ ω, F c n ω ∂P) := fun n => by
    rw [← integral_finsetSum _ fun c _ => hint c n]
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => ∑ c ∈ ht.toFinset, F c n ω)
      (Eventually.of_forall fun ω => Finset.sum_nonneg fun c _ => hF0 c n ω) (integrable_finsetSum _ fun c _ => hint c n) 1
    rw [one_mul] at h1
    refine le_trans (measure_mono fun ω hω => ?_) ((ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal h1))
    obtain ⟨c, hct, hcx⟩ := mem_iUnion₂.1 (hcov (mem_univ (f n ω)))
    exact (one_le_far_mul_bump hε hcx hω).trans
      (Finset.single_le_sum (f := fun c => F c n ω) (fun c _ => hF0 c n ω) (ht.mem_toFinset.2 hct))
  have h7 := ENNReal.tendsto_ofReal hsum
  rw [ENNReal.ofReal_zero] at h7
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => bot_le) hle

end Metric

/-! ### A metric for a given topology -/

section Compatible

variable {X : Type*} [t : TopologicalSpace X] [CompactSpace X]

theorem tendsto_infDist_compatible (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t) {x : ℕ → X} {x₀ : X} {C : Set X}
    (hx : Tendsto x atTop (𝓝 x₀)) (h₀ : x₀ ∈ C) : Tendsto (fun n => @Metric.infDist X m.toPseudoMetricSpace (x n) C) atTop (𝓝 0) := by
  subst hm
  have h := ((Metric.continuous_infDist_pt C).tendsto x₀).comp hx
  rwa [Metric.infDist_zero_of_mem h₀] at h

theorem aemeasurable_infDist_compatible [MeasurableSpace X] [BorelSpace X] (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    {A : Set X} {C : X → Set X} (hne : ∀ a ∈ A, (C a).Nonempty) (hC : ∀ a ∈ A, IsCompact (C a))
    (hcl : ∀ (a : ℕ → X) (a₀ : X) (y : ℕ → X) (y₀ : X), (∀ k, a k ∈ A) → a₀ ∈ A → (∀ k, y k ∈ C (a k)) → Tendsto a atTop (𝓝 a₀) →
      Tendsto y atTop (𝓝 y₀) → y₀ ∈ C a₀) {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a x : Y → X} (ha : AEMeasurable a μ) (hx : AEMeasurable x μ)
    (haA : ∀ y, a y ∈ A) : AEMeasurable (fun y => @Metric.infDist X m.toPseudoMetricSpace (x y) (C (a y))) μ := by
  subst hm
  exact aemeasurable_infDist hne hC hcl ha hx haA

end Compatible

end NonposCharge.Proofs.Glo12
