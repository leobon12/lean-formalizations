import ParameterizedWalk.Tiling.DecayMeasure

/-!
# The decay bound (9.1) and its kernel integrals (Paper Lemmas 9.1, 9.6)

Blueprint W5 Convention 9.0(e): a measure `σ` on `ℝ^d` satisfies (9.1) with constants `(A, δ)` if
`σ(B_r(z)) ≤ A r^{d-δ}` for all `z ∈ ℝ^d` and `r > 0` (`HasDecayBound σ δ A`).

* `HasDecayBound.of_decayCondition` (**Lemma 9.1**, Remark 9.1.A): the frozen decay condition (1.14) on `D`
  (`DecayCondition D μ δ C`, radii `< 1`, centres in `D`) gives (9.1) for `μ|_S`, `S ⊆ D` bounded, with
  `A = 2^{d-δ} max(C, μ(S))`;
* `HasDecayBound.measure_closedBall_le`, `HasDecayBound.measure_singleton` (no atoms, Lemma 9.6);
* `HasDecayBound.mono`, `.add`, `.withDensity`, `.restrict`: stability under the operations used by
  Cor 9.7.A (`σ = ν - uμ` on a ball).
The kernel integrals (9.10), (9.11) of Lemma 9.6 are in `DecayIntegral.lean`.
-/

open MeasureTheory Metric Filter Set Function
open scoped Topology NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Blueprint (9.1) (Convention 9.0(e)): `σ(B_r(z)) ≤ A r^{d-δ}` for all `z ∈ ℝ^d` and `r > 0`. -/
def HasDecayBound (σ : Measure (Euc d)) (δ A : ℝ) : Prop :=
  ∀ z : Euc d, ∀ r : ℝ, 0 < r → σ (ball z r) ≤ ENNReal.ofReal (A * r ^ ((d : ℝ) - δ))

namespace HasDecayBound

variable {σ ρ : Measure (Euc d)} {δ A B : ℝ} {K : Set (Euc d)}

theorem mono (h : HasDecayBound σ δ A) (hρ : ρ ≤ σ) : HasDecayBound ρ δ A :=
  fun z r hr => (hρ _).trans (h z r hr)

theorem restrict (h : HasDecayBound σ δ A) (s : Set (Euc d)) : HasDecayBound (σ.restrict s) δ A :=
  h.mono Measure.restrict_le_self

theorem add (h : HasDecayBound σ δ A) (h' : HasDecayBound ρ δ B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    HasDecayBound (σ + ρ) δ (A + B) := by
  intro z r hr
  rw [Measure.add_apply]
  have hp : 0 ≤ r ^ ((d : ℝ) - δ) := Real.rpow_nonneg hr.le _
  calc σ (ball z r) + ρ (ball z r) ≤ ENNReal.ofReal (A * r ^ ((d : ℝ) - δ)) +
        ENNReal.ofReal (B * r ^ ((d : ℝ) - δ)) := add_le_add (h z r hr) (h' z r hr)
    _ = ENNReal.ofReal ((A + B) * r ^ ((d : ℝ) - δ)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hA hp) (mul_nonneg hB hp), add_mul]

theorem mono_const (h : HasDecayBound σ δ A) (hAB : A ≤ B) : HasDecayBound σ δ B :=
  fun z r hr => (h z r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg hr.le _)))

/-- A density bounded by `M ≥ 0` on a measurable set `K` multiplies the decay constant of `μ|_K` by `M`. -/
theorem withDensity_restrict (h : HasDecayBound (σ.restrict K) δ A)
    {f : Euc d → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ K, f x ≤ ENNReal.ofReal M) :
    HasDecayBound ((σ.restrict K).withDensity f) δ (M * A) := by
  intro z r hr
  rw [withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
  calc ∫⁻ x in ball z r ∩ K, f x ∂σ ≤ ∫⁻ _ in ball z r ∩ K, ENNReal.ofReal M ∂σ :=
        setLIntegral_mono measurable_const fun x hx => hf x hx.2
    _ = ENNReal.ofReal M * σ (ball z r ∩ K) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal M * (σ.restrict K) (ball z r) := by
        rw [Measure.restrict_apply measurableSet_ball]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (A * r ^ ((d : ℝ) - δ)) := by gcongr; exact h z r hr
    _ = ENNReal.ofReal (M * A * r ^ ((d : ℝ) - δ)) := by
        rw [← ENNReal.ofReal_mul hM, mul_assoc]

/-- A density bounded by `M ≥ 0` multiplies the decay constant by `M`. -/
theorem withDensity (h : HasDecayBound σ δ A) {f : Euc d → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ ENNReal.ofReal M) : HasDecayBound (σ.withDensity f) δ (M * A) := by
  intro z r hr
  rw [withDensity_apply _ measurableSet_ball]
  calc ∫⁻ x in ball z r, f x ∂σ ≤ ∫⁻ _ in ball z r, ENNReal.ofReal M ∂σ := lintegral_mono hf
    _ = ENNReal.ofReal M * σ (ball z r) := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (A * r ^ ((d : ℝ) - δ)) := by gcongr; exact h z r hr
    _ = ENNReal.ofReal (M * A * r ^ ((d : ℝ) - δ)) := by
        rw [← ENNReal.ofReal_mul hM, mul_assoc]

/-- (9.1) for closed balls (continuity from above). -/
theorem measure_closedBall_le (h : HasDecayBound σ δ A) (z : Euc d) {r : ℝ} (hr : 0 < r) :
    σ (closedBall z r) ≤ ENNReal.ofReal (A * r ^ ((d : ℝ) - δ)) := by
  set s : ℕ → Set (Euc d) := fun n => ball z (r + 1 / (n + 1)) with hs
  have hanti : Antitone s := fun m n hmn => ball_subset_ball (by
    have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith)
  have hinter : (⋂ n, s n) = closedBall z r := by
    ext y
    simp only [mem_iInter, hs, mem_ball, mem_closedBall]
    constructor
    · intro hy
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      linarith [hy n]
    · intro hy n
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  have hfin : ∃ n, σ (s n) ≠ ⊤ := ⟨0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (h z _ (by positivity))⟩
  have hlim := tendsto_measure_iInter_atTop (fun n => measurableSet_ball.nullMeasurableSet) hanti hfin
  rw [hinter] at hlim
  have hcont : Tendsto (fun n : ℕ => ENNReal.ofReal (A * (r + 1 / (n + 1)) ^ ((d : ℝ) - δ))) atTop
      (𝓝 (ENNReal.ofReal (A * r ^ ((d : ℝ) - δ)))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.const_mul A ?_)
    have h1 : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact (Real.continuousAt_rpow_const r _ (Or.inl hr.ne')).tendsto.comp h1
  exact le_of_tendsto_of_tendsto' hlim hcont fun n => h z _ (by positivity)

/-- Measures with (9.1) have no atoms (Lemma 9.6). -/
theorem measure_singleton (h : HasDecayBound σ δ A) (hs : 0 < (d : ℝ) - δ) (z : Euc d) :
    σ {z} = 0 := by
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (A * r ^ ((d : ℝ) - δ))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (A * 0 ^ ((d : ℝ) - δ)))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.const_mul A ?_)
    exact ((Real.continuousAt_rpow_const 0 _ (Or.inr hs.le)).tendsto).mono_left nhdsWithin_le_nhds
  rw [Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] at hlim
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.2 (mem_ball_self hr))).trans (h z r hr)

/-- **Lemma 9.1** (Remark 9.1.A). If `μ` satisfies the decay condition (1.14) on `D` and `S ⊆ D` is bounded,
then `μ|_S` satisfies (9.1) with `A = 2^{d-δ} max(C, μ(S))`. -/
theorem of_decayCondition {D S : Set (Euc d)} {μ : Measure (Euc d)} {C : ℝ}
    (h : DecayCondition D μ δ C) (hd : 1 ≤ d) (hSD : S ⊆ D) (hSb : Bornology.IsBounded S) :
    HasDecayBound (μ.restrict S) δ (2 ^ ((d : ℝ) - δ) * max C (μ S).toReal) := by
  have hs : 0 ≤ (d : ℝ) - δ := (h.exponent_pos hd).le
  have hS : DecayCondition S μ δ C :=
    ⟨h.1, h.2.1, h.2.2.1, fun z hz r hr0 hr1 => h.2.2.2 z (hSD hz) r hr0 hr1⟩
  have hSfin : μ S ≠ ⊤ := (measure_lt_top_of_isBounded hS hSb).ne
  intro z r hr
  rw [Measure.restrict_apply measurableSet_ball]
  have hpow : (2 * r) ^ ((d : ℝ) - δ) = 2 ^ ((d : ℝ) - δ) * r ^ ((d : ℝ) - δ) :=
    Real.mul_rpow (by norm_num) hr.le
  have h2 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) - δ) := Real.rpow_nonneg (by norm_num) _
  have hr' : 0 ≤ r ^ ((d : ℝ) - δ) := Real.rpow_nonneg hr.le _
  rcases (ball z r ∩ S).eq_empty_or_nonempty with he | ⟨y, hyB, hyS⟩
  · rw [he, measure_empty]; exact bot_le
  have hsub : ball z r ⊆ ball y (2 * r) := by
    intro w hw
    rw [mem_ball] at hw hyB ⊢
    linarith [dist_triangle w z y, dist_comm y z]
  by_cases h2r : 2 * r < 1
  · calc μ (ball z r ∩ S) ≤ μ (ball y (2 * r)) := measure_mono (inter_subset_left.trans hsub)
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ ((d : ℝ) - δ)) :=
          hS.2.2.2 y hyS (2 * r) (by positivity) h2r
      _ ≤ ENNReal.ofReal (2 ^ ((d : ℝ) - δ) * max C (μ S).toReal * r ^ ((d : ℝ) - δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpow]
          have : C ≤ max C (μ S).toReal := le_max_left _ _
          nlinarith [mul_nonneg h2 hr']
  · push Not at h2r
    have hge : 1 ≤ (2 * r) ^ ((d : ℝ) - δ) := Real.one_le_rpow h2r hs
    calc μ (ball z r ∩ S) ≤ μ S := measure_mono inter_subset_right
      _ = ENNReal.ofReal (μ S).toReal := (ENNReal.ofReal_toReal hSfin).symm
      _ ≤ ENNReal.ofReal (2 ^ ((d : ℝ) - δ) * max C (μ S).toReal * r ^ ((d : ℝ) - δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (μ S).toReal ≤ max C (μ S).toReal := le_max_right _ _
          have h0 : 0 ≤ (μ S).toReal := ENNReal.toReal_nonneg
          calc (μ S).toReal ≤ (μ S).toReal * (2 * r) ^ ((d : ℝ) - δ) := le_mul_of_one_le_right h0 hge
            _ ≤ max C (μ S).toReal * (2 * r) ^ ((d : ℝ) - δ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 ^ ((d : ℝ) - δ) * max C (μ S).toReal * r ^ ((d : ℝ) - δ) := by rw [hpow]; ring

/-- Measures with (9.1) are finite on bounded sets. -/
theorem measure_lt_top_of_isBounded (h : HasDecayBound σ δ A) {s : Set (Euc d)}
    (hs : Bornology.IsBounded s) : σ s < ⊤ := by
  obtain ⟨R, hR⟩ := hs.subset_ball (0 : Euc d)
  have hR' : s ⊆ ball 0 (max R 1) := hR.trans (ball_subset_ball (le_max_left _ _))
  exact (measure_mono hR').trans_lt ((h 0 _ (by positivity)).trans_lt ENNReal.ofReal_lt_top)

end HasDecayBound

/-- Remark 9.1.A: the decay condition (1.14) with exponent `δ₀` implies it with any `δ ∈ [δ₀, 1)`
(radii are `< 1`). -/
theorem decayCondition_of_le {D : Set (Euc d)} {μ : Measure (Euc d)} {δ₀ δ C : ℝ}
    (h : DecayCondition D μ δ₀ C) (hd : 1 ≤ d) (hδ : δ₀ ≤ δ) (hδ1 : δ < 1) :
    DecayCondition D μ δ C := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨h.1.trans hδ, hδ1, h.2.2.1, fun z hz r hr0 hr1 => (h.2.2.2 z hz r hr0 hr1).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h.2.2.1.le)
  exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1.le (by linarith) (by linarith)

end ParameterizedWalk
