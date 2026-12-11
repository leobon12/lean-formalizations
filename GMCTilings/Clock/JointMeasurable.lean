import GMCTilings.Clock.Anchors

/-!
# The LBM as a Borel function of the field and the path (T5 Lemma 6.F, first sentence; (g))

`measurable_lbmPath_gmc`: `(f, w) ↦ lbmPath (gmc β f) w` is measurable, with no exceptional set. The junk branches of `clock` and of `timeChangedPath` are both Borel conditions:

* the dyadic limit exists iff the approximations are uniformly Cauchy on bounded sets of rational times (`exists_tendstoLocallyUniformly_iff`);
* `t ↦ w(inf {s : F s > t})` is right-continuous for `F` monotone and continuous (`tendsto_invPath_right`), so its continuity is the uniform continuity on rational times (`continuous_iff_ucRat`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-! ### Uniform Cauchy on rational times -/

/-- The approximations are uniformly Cauchy on bounded sets of rational times. -/
def CauchyRat (a : ℕ → ℝ≥0 → ℝ) : Prop :=
  ∀ n m : ℕ, ∃ K : ℕ, ∀ j k q, K ≤ j → K ≤ k → (0 : ℚ) ≤ q → q ≤ (n : ℚ) →
    |a j (q : ℝ).toNNReal - a k (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1)

/-- A real time up to `n` is a limit of rational times up to `n`. -/
theorem exists_seq_rat_tendsto {t : ℝ≥0} {n : ℕ} (ht : t ≤ (n : ℝ≥0)) :
    ∃ q : ℕ → ℚ, (∀ i, 0 ≤ q i ∧ q i ≤ (n : ℚ)) ∧ Tendsto (fun i => ((q i : ℝ)).toNNReal) atTop (𝓝 t) := by
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  have h0 := t.coe_nonneg
  have hex : ∀ i : ℕ, ∃ q : ℚ, 0 ≤ q ∧ q ≤ (n : ℚ) ∧ |(q : ℝ) - t| ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have hi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    rcases ht'.eq_or_lt with h | h
    · exact ⟨n, by positivity, le_rfl, by rw [h]; simp; positivity⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < min (n : ℝ) (t + 1 / ((i : ℝ) + 1)) from lt_min h (by linarith))
      refine ⟨q, ?_, ?_, ?_⟩
      · have : (0 : ℝ) ≤ q := h0.trans hq1.le
        exact_mod_cast this
      · have : (q : ℝ) ≤ n := hq2.le.trans (min_le_left _ _)
        exact_mod_cast this
      · rw [abs_of_nonneg (by linarith)]
        have := hq2.le.trans (min_le_right _ _)
        linarith
  choose q hq0 hq1 hq2 using hex
  refine ⟨q, fun i => ⟨hq0 i, hq1 i⟩, ?_⟩
  have hR : Tendsto (fun i => (q i : ℝ)) atTop (𝓝 (t : ℝ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.dist_eq]
    exact hq2 i
  have := continuous_real_toNNReal.tendsto (t : ℝ) |>.comp hR
  simpa [Function.comp_def] using this

/-- **The existence of the dyadic limit is a condition on rational times.** -/
theorem exists_tendstoLocallyUniformly_iff {a : ℕ → ℝ≥0 → ℝ} (ha : ∀ k, Continuous (a k)) :
    (∃ F : ℝ≥0 → ℝ, TendstoLocallyUniformly a F atTop) ↔ CauchyRat a := by
  constructor
  · rintro ⟨F, hF⟩ n m
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hF
    have hK := hF (Set.Icc 0 (n : ℝ≥0)) isCompact_Icc
    rw [Metric.tendstoUniformlyOn_iff] at hK
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
    obtain ⟨K, hK'⟩ := eventually_atTop.1 (hK _ hpos)
    refine ⟨K, fun j k q hj hk hq0 hqn => ?_⟩
    have hqm : (q : ℝ).toNNReal ∈ Set.Icc 0 (n : ℝ≥0) := by
      refine ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ?_⟩
      push_cast
      exact_mod_cast hqn
    have h1 := hK' j hj _ hqm
    have h2 := hK' k hk _ hqm
    rw [Real.dist_eq] at h1 h2
    have := abs_sub_le (a j (q : ℝ).toNNReal) (F (q : ℝ).toNNReal) (a k (q : ℝ).toNNReal)
    rw [abs_sub_comm (a j (q : ℝ).toNNReal) (F (q : ℝ).toNNReal)] at this
    linarith
  · intro hC
    -- the bound for all real times
    have hall : ∀ n m : ℕ, ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) → |a j t - a k t| ≤ 1 / ((m : ℝ) + 1) := by
      intro n m
      obtain ⟨K, hK⟩ := hC n m
      refine ⟨K, fun j k hj hk t ht => ?_⟩
      obtain ⟨q, hq, hqt⟩ := exists_seq_rat_tendsto ht
      have hlim : Tendsto (fun i => |a j (q i : ℝ).toNNReal - a k (q i : ℝ).toNNReal|) atTop (𝓝 |a j t - a k t|) :=
        (((ha j).tendsto t).comp hqt |>.sub (((ha k).tendsto t).comp hqt)).abs
      exact le_of_tendsto' hlim fun i => hK j k _ hj hk (hq i).1 (hq i).2
    have hsmall : ∀ η : ℝ, 0 < η → ∃ m : ℕ, 1 / ((m : ℝ) + 1) < η := fun η hη => exists_nat_one_div_lt hη
    have hcauchy : ∀ t, CauchySeq fun k => a k t := by
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      rw [Metric.cauchySeq_iff]
      intro η hη
      obtain ⟨m, hm⟩ := hsmall η hη
      obtain ⟨K, hK⟩ := hall n m
      refine ⟨K, fun j hj k hk => ?_⟩
      rw [Real.dist_eq]
      exact (hK j k hj hk t hn).trans_lt hm
    choose F hF using fun t => cauchySeq_tendsto_of_complete (hcauchy t)
    refine ⟨F, ?_⟩
    rw [Metric.tendstoLocallyUniformly_iff]
    intro η hη x₀
    obtain ⟨n, hn⟩ := exists_nat_gt x₀
    obtain ⟨m, hm⟩ := hsmall η hη
    obtain ⟨K, hK⟩ := hall n m
    refine ⟨Set.Iio (n : ℝ≥0), Iio_mem_nhds hn, ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk t ht
    have hle : |a k t - F t| ≤ 1 / ((m : ℝ) + 1) := by
      have hlim : Tendsto (fun j => |a k t - a j t|) atTop (𝓝 |a k t - F t|) := (tendsto_const_nhds.sub (hF t)).abs
      exact le_of_tendsto hlim ((eventually_ge_atTop K).mono fun j hj => hK k j hk hj t (le_of_lt ht))
    rw [Real.dist_eq, abs_sub_comm]
    exact hle.trans_lt hm

/-! ### The inverse of a monotone continuous clock -/

/-- `inf {s : F s > t}`. -/
noncomputable def invF (F : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ := ⨅ s ∈ {s : ℝ≥0 | t < F s}, (s : ℝ≥0∞)

/-- `t ↦ w(inf {s : F s > t})`. -/
noncomputable def invPath (F : ℝ≥0 → ℝ≥0) (w : BrownianPath d) (t : ℝ≥0) : Euc d := w (invF F t).toNNReal

theorem invF_le {F : ℝ≥0 → ℝ≥0} {t s : ℝ≥0} (h : t < F s) : invF F t ≤ s :=
  iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ {s : ℝ≥0 | t < F s}) => (s : ℝ≥0∞)) s h

theorem invF_mono {F : ℝ≥0 → ℝ≥0} {t t' : ℝ≥0} (h : t ≤ t') : invF F t ≤ invF F t' :=
  le_iInf₂ fun s hs => invF_le (lt_of_le_of_lt h hs)

theorem exists_of_invF_lt {F : ℝ≥0 → ℝ≥0} {t : ℝ≥0} {a : ℝ≥0∞} (h : invF F t < a) : ∃ s : ℝ≥0, t < F s ∧ (s : ℝ≥0∞) < a := by
  simp only [invF, iInf_lt_iff] at h
  obtain ⟨s, hs, hsa⟩ := h
  exact ⟨s, hs, hsa⟩

/-- **The right-continuity of the inverse, read along a path.** -/
theorem tendsto_invPath_right (F : ℝ≥0 → ℝ≥0) (w : BrownianPath d) (t : ℝ≥0) :
    Tendsto (invPath F w) (𝓝[>] t) (𝓝 (invPath F w t)) := by
  by_cases htop : invF F t = ⊤
  · -- no time beyond the level: the path is constant to the right
    have hconst : ∀ t' : ℝ≥0, t < t' → invF F t' = ⊤ := fun t' ht' =>
      top_unique (htop.symm.le.trans (invF_mono ht'.le))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    unfold invPath
    rw [htop, hconst t' ht']
  · have hs₀c : (((invF F t).toNNReal : ℝ≥0) : ℝ≥0∞) = invF F t := ENNReal.coe_toNNReal htop
    have hev : ∀ s : ℝ≥0, t < F s → ∀ᶠ t' in 𝓝[>] t, invF F t' ≤ s := by
      intro s hs
      have : ∀ᶠ t' in 𝓝[>] t, t' < F s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
      filter_upwards [this] with t' ht'
      exact invF_le ht'
    have hinv : Tendsto (fun t' => (invF F t').toNNReal) (𝓝[>] t) (𝓝 (invF F t).toNNReal) := by
      rw [tendsto_order]
      constructor
      · intro a ha
        obtain ⟨s₁, hs₁, -⟩ := exists_of_invF_lt (lt_top_iff_ne_top.2 htop)
        filter_upwards [self_mem_nhdsWithin, hev s₁ hs₁] with t' ht' hle
        refine lt_of_lt_of_le ha ?_
        have hne : invF F t' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
        rw [← ENNReal.coe_le_coe, hs₀c, ENNReal.coe_toNNReal hne]
        exact invF_mono (le_of_lt ht')
      · intro a ha
        have hlt : invF F t < a := by
          rw [← hs₀c]
          exact ENNReal.coe_lt_coe.2 ha
        obtain ⟨s, hs, hsa⟩ := exists_of_invF_lt hlt
        filter_upwards [hev s hs] with t' hle
        have hne : invF F t' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hne]
        exact hle.trans_lt hsa
    exact (w.continuous.tendsto _).comp hinv

/-- Uniform continuity on bounded sets of rational times. -/
def UCRat (G : ℝ≥0 → Euc d) : Prop :=
  ∀ n m : ℕ, ∃ j : ℕ, ∀ q q' : ℚ, (0 : ℚ) ≤ q → (0 : ℚ) ≤ q' → q ≤ (n : ℚ) → q' ≤ (n : ℚ) → |((q : ℝ) - q')| < 1 / ((j : ℝ) + 1) →
    dist (G (q : ℝ).toNNReal) (G (q' : ℝ).toNNReal) ≤ 1 / ((m : ℝ) + 1)

/-- **For a right-continuous function, continuity is a condition on rational times.** -/
theorem continuous_iff_ucRat {G : ℝ≥0 → Euc d} (hG : ∀ t, Tendsto G (𝓝[>] t) (𝓝 (G t))) : Continuous G ↔ UCRat G := by
  constructor
  · intro hc n m
    have hK : UniformContinuousOn G (Set.Icc 0 (n : ℝ≥0)) := isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hK
    obtain ⟨δ, hδ, hb⟩ := hK (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    refine ⟨j, fun q q' h0 h0' hn hn' hq => ?_⟩
    have hmem : ∀ r : ℚ, (0 : ℚ) ≤ r → r ≤ (n : ℚ) → (r : ℝ).toNNReal ∈ Set.Icc 0 (n : ℝ≥0) := fun r _ hr =>
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 (by push_cast; exact_mod_cast hr)⟩
    refine (hb _ (hmem q h0 hn) _ (hmem q' h0' hn') ?_).le
    rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast h0), Real.coe_toNNReal _ (by exact_mod_cast h0'), ]
    exact hq.trans hj
  · intro hU
    rw [Metric.continuous_iff]
    intro t₀ η hη
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 3 by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ : ℝ) + 2)
    obtain ⟨j, hj⟩ := hU n m
    have hj0 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    set κ : ℝ := min 1 (1 / ((j : ℝ) + 1) / 3) with hκ
    have hκ0 : 0 < κ := lt_min one_pos (by positivity)
    have hκ1 : κ ≤ 1 := min_le_left _ _
    have hκ3 : 3 * κ ≤ 1 / ((j : ℝ) + 1) := by
      have := min_le_right 1 (1 / ((j : ℝ) + 1) / 3)
      rw [← hκ] at this
      linarith
    -- a rational time right after `t`, where `G` is close to its value
    have hrat : ∀ t : ℝ≥0, ∃ q : ℚ, (t : ℝ) < q ∧ (q : ℝ) < t + κ ∧ dist (G (q : ℝ).toNNReal) (G t) < 1 / ((m : ℝ) + 1) := by
      intro t
      have h1 : ∀ᶠ t' in 𝓝[>] t, dist (G t') (G t) < 1 / ((m : ℝ) + 1) :=
        Metric.tendsto_nhds.1 (hG t) _ (by positivity)
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
      have hu' : (t : ℝ) < u := by exact_mod_cast (mem_Ioi.1 hu)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < min (u : ℝ) (t + κ) from lt_min hu' (by linarith))
      refine ⟨q, hq1, hq2.trans_le (min_le_right _ _), ?_⟩
      have hq0 : (0 : ℝ) ≤ q := t.coe_nonneg.trans hq1.le
      refine hsub ⟨?_, ?_⟩
      · rw [Real.lt_toNNReal_iff_coe_lt]
        exact hq1
      · rw [Real.toNNReal_lt_iff_lt_coe hq0]
        exact hq2.trans_le (min_le_left _ _)
    refine ⟨κ, hκ0, fun t ht => ?_⟩
    rw [NNReal.dist_eq] at ht
    obtain ⟨q, hq1, hq2, hq3⟩ := hrat t
    obtain ⟨q₀, hq₀1, hq₀2, hq₀3⟩ := hrat t₀
    have hq0 : (0 : ℝ) ≤ q := t.coe_nonneg.trans hq1.le
    have hq₀0 : (0 : ℝ) ≤ q₀ := t₀.coe_nonneg.trans hq₀1.le
    have habs := abs_lt.1 ht
    have hnR : (t₀ : ℝ) + 2 < n := hn
    have hqn : q ≤ (n : ℚ) := by
      have : (q : ℝ) ≤ n := by linarith [habs.2]
      exact_mod_cast this
    have hq₀n : q₀ ≤ (n : ℚ) := by
      have : (q₀ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hclose : |((q : ℝ) - q₀)| < 1 / ((j : ℝ) + 1) := by
      rw [abs_lt]
      constructor <;> linarith [habs.1, habs.2]
    have hmid := hj q q₀ (by exact_mod_cast hq0) (by exact_mod_cast hq₀0) hqn hq₀n hclose
    have htri : dist (G t) (G t₀) ≤ dist (G t) (G (q : ℝ).toNNReal) + dist (G (q : ℝ).toNNReal) (G (q₀ : ℝ).toNNReal) +
        dist (G (q₀ : ℝ).toNNReal) (G t₀) := dist_triangle4 _ _ _ _
    rw [dist_comm (G t) (G (q : ℝ).toNNReal)] at htri
    linarith

/-! ### The clock of the GMC of a field -/

section Gmc

variable (β : ℝ)

/-- Carathéodory's lemma, for an abstract function. -/
theorem measurable_uncurry_swap {F X : Type*} [MeasurableSpace F] [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {g : F → X → ℝ} (hc : ∀ f, Continuous (g f)) (hm : ∀ x, Measurable fun f => g f x) :
    Measurable fun p : F × X => g p.1 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : X) (f : F) => g f x) hc hm
  exact h.comp measurable_swap

/-- `(ν_f * ρ_ε)(x)`. -/
noncomputable def gDens (ε : ℝ) (f : DistRd d) (x : Euc d) : ℝ := mollDens (gmc β f) ε x

theorem continuous_gDens {ε : ℝ} (hε : 0 < ε) (f : DistRd d) : Continuous (gDens (d := d) β ε f) := by
  haveI : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := isLocallyFiniteMeasure_gmc β f
  exact continuous_mollDens _ hε

theorem measurable_gDens_left {ε : ℝ} (x : Euc d) : Measurable fun f : DistRd d => gDens β ε f x :=
  measurable_integral_gmc β (mollTest ε x).continuous (mollTest ε x).hasCompactSupport

theorem measurable_gDens {ε : ℝ} (hε : 0 < ε) : Measurable fun p : DistRd d × Euc d => gDens β ε p.1 p.2 :=
  measurable_uncurry_swap (fun f => continuous_gDens β hε f) (fun x => measurable_gDens_left β x)

theorem measurable_comp_toNNReal {Y : Type*} [MeasurableSpace Y] {Z : Y → BrownianPath d} {T : Y → ℝ} (hZ : Measurable Z) (hT : Measurable T) :
    Measurable fun y => Z y (T y).toNNReal :=
  Measurable.comp (g := fun p : ℝ × BrownianPath d => p.2 p.1.toNNReal) (f := fun y => (T y, Z y)) measurable_eval_toNNReal (hT.prodMk hZ)

/-- The clock approximation, in terms of `gDens`. -/
theorem clockApprox_gmc_eq (ε : ℝ) (f : DistRd d) (w : BrownianPath d) (t : ℝ≥0) :
    clockApprox (gmc β f) ε w t = ∫ u in Set.Ioc (0 : ℝ) t, gDens β ε f (w u.toNNReal) := by
  rw [clockApprox_eq_timeIntegral, timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
  rfl

theorem measurable_clockApprox_gmc {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Measurable fun p : DistRd d × BrownianPath d => clockApprox (gmc β p.1) ε p.2 t := by
  have h1 : Measurable fun r : (DistRd d × BrownianPath d) × ℝ => r.1.2 r.2.toNNReal :=
    measurable_comp_toNNReal (Z := fun r : (DistRd d × BrownianPath d) × ℝ => r.1.2) (T := fun r => r.2)
      (measurable_snd.comp measurable_fst) measurable_snd
  have hf : Measurable fun r : (DistRd d × BrownianPath d) × ℝ => gDens β ε r.1.1 (r.1.2 r.2.toNNReal) :=
    Measurable.comp (g := fun p : DistRd d × Euc d => gDens β ε p.1 p.2)
      (f := fun r : (DistRd d × BrownianPath d) × ℝ => (r.1.1, r.1.2 r.2.toNNReal)) (measurable_gDens β hε)
      ((measurable_fst.comp measurable_fst).prodMk h1)
  have h2 : Measurable fun p : DistRd d × BrownianPath d =>
      ∫ u in Set.Ioc (0 : ℝ) t, gDens β ε p.1 (p.2 u.toNNReal) :=
    (hf.stronglyMeasurable.integral_prod_right').measurable
  have e : (fun p : DistRd d × BrownianPath d => clockApprox (gmc β p.1) ε p.2 t) =
      fun p => ∫ u in Set.Ioc (0 : ℝ) t, gDens β ε p.1 (p.2 u.toNNReal) := funext fun p => clockApprox_gmc_eq β ε p.1 p.2 t
  rw [e]
  exact h2

/-- A measurable implication with a constant premise. -/
theorem measurableSet_imp_const {α : Type*} [MeasurableSpace α] (c : Prop) {S : Set α} (hS : MeasurableSet S) : MeasurableSet {a | c → a ∈ S} := by
  by_cases hc : c
  · simpa [hc] using hS
  · have : {a | c → a ∈ S} = univ := by
      ext a
      simp [hc]
    rw [this]
    exact MeasurableSet.univ

/-- `Λ[ν_f]`, jointly in the field and the path. -/
def clockExistsSet (d : ℕ) : Set (DistRd d × BrownianPath d) := {p | ClockExists (gmc β p.1) p.2}

theorem clockExists_iff (f : DistRd d) (w : BrownianPath d) :
    ClockExists (gmc β f) w ↔ CauchyRat fun (k : ℕ) t => clockApprox (gmc β f) ((1 / 2) ^ k) w t := by
  haveI : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := isLocallyFiniteMeasure_gmc β f
  exact exists_tendstoLocallyUniformly_iff fun k => continuous_clockApprox _ (dyadic_pos k) w

/-- **`Λ[ν]` is Borel** (T5 Lemma 6.F(g)). -/
theorem measurableSet_clockExistsSet : MeasurableSet (clockExistsSet β d) := by
  have e : clockExistsSet β d = ⋂ n : ℕ, ⋂ m : ℕ, ⋃ K : ℕ, ⋂ j : ℕ, ⋂ k : ℕ, ⋂ q : ℚ,
      {p : DistRd d × BrownianPath d | (K ≤ j ∧ K ≤ k ∧ (0 : ℚ) ≤ q ∧ q ≤ (n : ℚ)) →
        p ∈ {p : DistRd d × BrownianPath d | |clockApprox (gmc β p.1) ((1 / 2) ^ j) p.2 (q : ℝ).toNNReal -
          clockApprox (gmc β p.1) ((1 / 2) ^ k) p.2 (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1)}} := by
    ext p
    simp only [clockExistsSet, mem_setOf_eq, clockExists_iff, CauchyRat, mem_iInter, mem_iUnion]
    constructor
    · intro h n m
      obtain ⟨K, hK⟩ := h n m
      exact ⟨K, fun j k q hc => hK j k q hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
    · intro h n m
      obtain ⟨K, hK⟩ := h n m
      exact ⟨K, fun j k q h1 h2 h3 h4 => hK j k q ⟨h1, h2, h3, h4⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun K => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun q => measurableSet_imp_const _ ?_
  have hm : Measurable fun p : DistRd d × BrownianPath d => |clockApprox (gmc β p.1) ((1 / 2) ^ j) p.2 (q : ℝ).toNNReal -
      clockApprox (gmc β p.1) ((1 / 2) ^ k) p.2 (q : ℝ).toNNReal| :=
    ((measurable_clockApprox_gmc β (dyadic_pos j) _).sub (measurable_clockApprox_gmc β (dyadic_pos k) _)).abs
  exact measurableSet_le hm measurable_const

/-- The clock is `0` off `Λ[ν]`. -/
theorem clock_of_not_clockExists {ν : Measure (Euc d)} {w : BrownianPath d} (h : ¬ ClockExists ν w) (t : ℝ≥0) : clock ν w t = 0 := by
  unfold clock
  exact dif_neg h

/-- The clock, with no junk: a measurable function of the field and the path. -/
theorem measurable_clock_gmc (t : ℝ≥0) : Measurable fun p : DistRd d × BrownianPath d => clock (gmc β p.1) p.2 t := by
  have hLS : Measurable fun p : DistRd d × BrownianPath d => clockLS (gmc β p.1) p.2 t :=
    ENNReal.measurable_toNNReal.comp (Measurable.limsup fun k => (measurable_clockApprox_gmc β (dyadic_pos k) t).ennreal_ofReal)
  have hind := hLS.indicator (measurableSet_clockExistsSet β (d := d))
  have e : (fun p : DistRd d × BrownianPath d => clock (gmc β p.1) p.2 t) =
      (clockExistsSet β d).indicator fun p => clockLS (gmc β p.1) p.2 t := by
    funext p
    haveI : IsLocallyFiniteMeasure (gmc β p.1 : Measure (Euc d)) := isLocallyFiniteMeasure_gmc β p.1
    by_cases hp : p ∈ clockExistsSet β d
    · rw [indicator_of_mem hp]
      exact ClockExists.clock_eq_clockLS hp t
    · rw [indicator_of_notMem hp]
      exact clock_of_not_clockExists hp t
  rw [e]
  exact hind

theorem continuous_clock_gmc (f : DistRd d) (w : BrownianPath d) : Continuous (clock (gmc β f) w) := by
  haveI : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := isLocallyFiniteMeasure_gmc β f
  by_cases h : ClockExists (gmc β f) w
  · exact h.continuous
  · have : clock (gmc β f) w = fun _ => 0 := funext (clock_of_not_clockExists h)
    rw [this]
    exact continuous_const

/-- The inverse of the clock along the dense times. -/
noncomputable def invJ (p : DistRd d × BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  open Classical in
  ⨅ i, if t < clock (gmc β p.1) p.2 (denseT i) then ((denseT i : ℝ≥0) : ℝ≥0∞) else ⊤

theorem measurable_invJ (t : ℝ≥0) : Measurable fun p : DistRd d × BrownianPath d => invJ β p t := by
  classical
  refine Measurable.iInf fun i => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_clock_gmc β _)) measurable_const measurable_const

theorem invJ_eq (f : DistRd d) (w : BrownianPath d) (t : ℝ≥0) : invJ β (f, w) t = invF (clock (gmc β f) w) t := by
  classical
  have h := denseInverse_eq_inverseTime (A := clock (gmc β f)) (D := univ) (f := w) (continuous_clock_gmc β f w) t
  rw [denseInverse, inverseTime, pathExitTime_univ, min_top_right, min_top_right] at h
  exact h

/-- The time-changed path, as a measurable function. -/
theorem measurable_invPath (t : ℝ≥0) : Measurable fun p : DistRd d × BrownianPath d => invPath (clock (gmc β p.1) p.2) p.2 t := by
  have hc : Continuous fun q : BrownianPath d × ℝ≥0 => q.1 q.2 := continuous_eval
  have h1 : Measurable fun p : DistRd d × BrownianPath d => (invJ β p t).toNNReal := ENNReal.measurable_toNNReal.comp (measurable_invJ β t)
  have h2 := hc.measurable.comp (measurable_snd.prodMk h1)
  have e : (fun p : DistRd d × BrownianPath d => invPath (clock (gmc β p.1) p.2) p.2 t) = fun p => p.2 (invJ β p t).toNNReal := by
    funext p
    unfold invPath
    rw [← invJ_eq β p.1 p.2 t]
  rw [e]
  exact h2

/-- The set of pairs with a continuous time change. -/
def ucSet (d : ℕ) : Set (DistRd d × BrownianPath d) := {p | UCRat (invPath (clock (gmc β p.1) p.2) p.2)}

theorem measurableSet_ucSet : MeasurableSet (ucSet β d) := by
  have e : ucSet β d = ⋂ n : ℕ, ⋂ m : ℕ, ⋃ j : ℕ, ⋂ q : ℚ, ⋂ q' : ℚ,
      {p : DistRd d × BrownianPath d | ((0 : ℚ) ≤ q ∧ (0 : ℚ) ≤ q' ∧ q ≤ (n : ℚ) ∧ q' ≤ (n : ℚ) ∧ |((q : ℝ) - q')| < 1 / ((j : ℝ) + 1)) →
        p ∈ {p : DistRd d × BrownianPath d | dist (invPath (clock (gmc β p.1) p.2) p.2 (q : ℝ).toNNReal)
          (invPath (clock (gmc β p.1) p.2) p.2 (q' : ℝ).toNNReal) ≤ 1 / ((m : ℝ) + 1)}} := by
    ext p
    simp only [ucSet, mem_setOf_eq, UCRat, mem_iInter, mem_iUnion]
    constructor
    · intro h n m
      obtain ⟨j, hj⟩ := h n m
      exact ⟨j, fun q q' hc => hj q q' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2⟩
    · intro h n m
      obtain ⟨j, hj⟩ := h n m
      exact ⟨j, fun q q' h1 h2 h3 h4 h5 => hj q q' ⟨h1, h2, h3, h4, h5⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun q' => measurableSet_imp_const _ ?_
  exact measurableSet_le ((measurable_invPath β _).dist (measurable_invPath β _)) measurable_const

theorem lbmPath_gmc_apply (f : DistRd d) (w : BrownianPath d) (t : ℝ≥0) :
    (lbmPath (gmc β f) w).path t = open Classical in
      if (f, w) ∈ ucSet β d then invPath (clock (gmc β f) w) w t else w 0 := by
  classical
  have hfun : (fun t : ℝ≥0 => w (inverseTime univ (clock (gmc β f)) w t).toNNReal) = invPath (clock (gmc β f) w) w := by
    funext t
    unfold invPath
    rw [inverseTime, pathExitTime_univ, min_top_right]
    rfl
  have hiff : (f, w) ∈ ucSet β d ↔ Continuous fun t : ℝ≥0 => w (inverseTime univ (clock (gmc β f)) w t).toNNReal := by
    rw [hfun]
    exact (continuous_iff_ucRat (tendsto_invPath_right _ w)).symm
  show (timeChangedPath univ (clock (gmc β f)) w) t = _
  unfold timeChangedPath
  by_cases h : (f, w) ∈ ucSet β d
  · rw [dif_pos (hiff.1 h), if_pos h]
    exact congrFun hfun t
  · rw [dif_neg (fun hc => h (hiff.2 hc)), if_neg h]
    rfl

/-- **The LBM is a Borel function of the field and the path** (T5 Lemma 6.F). This is the form in which GST-W6 (`Environment.LBMInput.measurable_lbmPath`) and GST-W10 (`MeasurableLBMInput`) use it. -/
theorem measurable_lbmPath_gmc : Measurable fun p : DistRd d × BrownianPath d => lbmPath (gmc β p.1) p.2 := by
  classical
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  have h0 : Measurable fun p : DistRd d × BrownianPath d => p.2 0 := (continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_snd
  have h1 : Measurable fun p : DistRd d × BrownianPath d => if p ∈ ucSet β d then invPath (clock (gmc β p.1) p.2) p.2 t else p.2 0 :=
    Measurable.ite (measurableSet_ucSet β (d := d)) (measurable_invPath β t) h0
  have e : (fun p : DistRd d × BrownianPath d => (lbmPath (gmc β p.1) p.2).path t) =
      fun p => if p ∈ ucSet β d then invPath (clock (gmc β p.1) p.2) p.2 t else p.2 0 := by
    funext p
    exact lbmPath_gmc_apply β p.1 p.2 t
  rw [e]
  exact h1

end Gmc

end GMCTilings
