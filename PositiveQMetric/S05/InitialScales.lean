import PositiveQMetric.S05.Inputs

/-!
# Initial relative scales are uniformly sublinear

SV-05.12, the omitted-scale assertion in Lemma 5.4, paper text lines
1327–1331 (PDF p. 25). For every `a > 0` there are measurable events of
probability tending to one on which, simultaneously for every center `z` of
the predetermined target mesh (cardinality `≤ C 2^{dm}`), every `x` in its
target cell and every relative depth `j < C₀`, `|H_(m+j)(x) - H_m(z)| ≤ a m`.

The per-cell Gaussian supremum bound (bounded mean, bounded variance
parameter) is the §2 input `CellOscillationTailInput`; the union bound over
`O(2^{dm})` cells and `C₀` depths gives `P(I_mᶜ) ≤ C exp(C' m - c a² m²)`.
The conclusion does not involve `n`, so it holds uniformly for `n ≥ m + C₀`,
and it applies to path-selected centers since it is simultaneous over the
whole mesh.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace PositiveQMetric

/-- The bad event of SV-05.12 at depth `m` and slope `a`. -/
def initialScaleBad {d : ℕ} {Ω : Type*} (H : ℕ → Space d → Ω → ℝ)
    (mesh : ℕ → Finset (Space d)) (T : ℕ → Space d → Set (Space d)) (C0 : ℕ)
    (a : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ z ∈ mesh m, ∃ j < C0, ∃ x ∈ T m z, a * m < |H (m + j) x ω - H m z ω|}

/-- The explicit union bound `P(I_mᶜ) ≤ #mesh · C₀ · 2 exp(-(am-A)²/(2σ²))`. -/
theorem initialScaleBad_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H : ℕ → Space d → Ω → ℝ} {mesh : ℕ → Finset (Space d)}
    {T : ℕ → Space d → Set (Space d)} {C0 : ℕ} {A σ : ℝ}
    (htail : ∀ m : ℕ, ∀ z ∈ mesh m, ∀ j < C0, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ T m z, A + u < |H (m + j) x ω - H m z ω|} ≤
        2 * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
    {a : ℝ} {m : ℕ} (ham : A ≤ a * m) :
    P.real (initialScaleBad H mesh T C0 a m) ≤
      (mesh m).card * C0 * (2 * Real.exp (-(a * m - A) ^ 2 / (2 * σ ^ 2))) := by
  have hset : initialScaleBad H mesh T C0 a m ⊆ ⋃ z ∈ mesh m, ⋃ j ∈ Finset.range C0,
      {ω | ∃ x ∈ T m z, A + (a * m - A) < |H (m + j) x ω - H m z ω|} := by
    intro ω hω
    obtain ⟨z, hz, j, hj, x, hx, hlt⟩ := hω
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_range]
    exact ⟨z, hz, j, hj, x, hx, by linarith⟩
  calc P.real (initialScaleBad H mesh T C0 a m)
      ≤ P.real (⋃ z ∈ mesh m, ⋃ j ∈ Finset.range C0,
          {ω | ∃ x ∈ T m z, A + (a * m - A) < |H (m + j) x ω - H m z ω|}) :=
        measureReal_mono hset (measure_ne_top P _)
    _ ≤ ∑ z ∈ mesh m, P.real (⋃ j ∈ Finset.range C0,
          {ω | ∃ x ∈ T m z, A + (a * m - A) < |H (m + j) x ω - H m z ω|}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ z ∈ mesh m, ∑ j ∈ Finset.range C0,
          P.real {ω | ∃ x ∈ T m z, A + (a * m - A) < |H (m + j) x ω - H m z ω|} :=
        Finset.sum_le_sum fun z _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ z ∈ mesh m, ∑ j ∈ Finset.range C0, 2 * Real.exp (-(a * m - A) ^ 2 / (2 * σ ^ 2)) :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j hj =>
          htail m z hz j (Finset.mem_range.mp hj) _ (by linarith)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **SV-05.12.** For every `a > 0` and every probability tolerance there is
`M` such that for all `m ≥ M` a measurable event of probability at least
`1 - tolerance` carries the simultaneous bound
`|H_(m+j)(x) - H_m(z)| ≤ a m` for all mesh centers `z`, all `x ∈ T m z`, and
all `j < C₀`. -/
theorem initial_barrier_scales_sublinear {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Space d → Ω → ℝ}
    {mesh : ℕ → Finset (Space d)} {T : ℕ → Space d → Set (Space d)} {C0 : ℕ}
    (hcell : CellOscillationTailInput P H mesh T C0) {Cm : ℝ}
    (hmesh : ∀ m : ℕ, ((mesh m).card : ℝ) ≤ Cm * (2 : ℝ) ^ (d * m)) {a : ℝ} (ha : 0 < a) :
    ∀ probError > 0, ∃ M : ℕ, ∀ m ≥ M, ∃ E : Set Ω, MeasurableSet E ∧
      1 - probError ≤ P.real E ∧ ∀ ω ∈ E, ∀ z ∈ mesh m, ∀ x ∈ T m z, ∀ j < C0,
        |H (m + j) x ω - H m z ω| ≤ a * m := by
  intro pe hpe
  obtain ⟨A, σ, hA, hσ, htail⟩ := hcell
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := max Cm 0 * C0 * 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- eventually `K e^{-m} ≤ pe`
  have hlim : Tendsto (fun m : ℕ => K * Real.exp (-(m : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul K
    simpa only [mul_zero, Function.comp_def] using h
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlim.eventually_le_const hpe)
  set M₀ : ℕ := ⌈2 * A / a + 8 * σ ^ 2 * ((d : ℝ) * Real.log 2 + 1) / a ^ 2⌉₊
  refine ⟨max M₀ M₁, fun m hm => ?_⟩
  have hm0 : (M₀ : ℝ) ≤ m := by exact_mod_cast le_of_max_le_left hm
  have hceil := Nat.le_ceil (2 * A / a + 8 * σ ^ 2 * ((d : ℝ) * Real.log 2 + 1) / a ^ 2)
  have h1 : 2 * A / a ≤ m := by
    have : 0 ≤ 8 * σ ^ 2 * ((d : ℝ) * Real.log 2 + 1) / a ^ 2 := by positivity
    linarith
  have h2 : 8 * σ ^ 2 * ((d : ℝ) * Real.log 2 + 1) / a ^ 2 ≤ m := by
    have : 0 ≤ 2 * A / a := by positivity
    linarith
  have ham : 2 * A ≤ a * m := by
    have := (div_le_iff₀ ha).mp h1; linarith
  have ham' : A ≤ a * m := by linarith
  -- the exponent is at most `-m`
  have hexp : (d : ℝ) * m * Real.log 2 - (a * m - A) ^ 2 / (2 * σ ^ 2) ≤ -(m : ℝ) := by
    have hsq : (a * m) ^ 2 / 4 ≤ (a * m - A) ^ 2 := by nlinarith
    have hq : ((d : ℝ) * Real.log 2 + 1) * m ≤ (a * m) ^ 2 / (8 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 2)).mp h2
      have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have : (a * m) ^ 2 / (8 * σ ^ 2) ≤ (a * m - A) ^ 2 / (2 * σ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg σ]
    nlinarith
  set Bad := initialScaleBad H mesh T C0 a m
  have hbad : P.real Bad ≤ pe := by
    refine (initialScaleBad_le htail ham').trans ?_
    have hcard : ((mesh m).card : ℝ) ≤ max Cm 0 * Real.exp ((d : ℝ) * m * Real.log 2) := by
      refine (hmesh m).trans ?_
      rw [show (d : ℝ) * m * Real.log 2 = ((d * m : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc ((mesh m).card : ℝ) * C0 * (2 * Real.exp (-(a * m - A) ^ 2 / (2 * σ ^ 2)))
        ≤ max Cm 0 * Real.exp ((d : ℝ) * m * Real.log 2) * C0 *
            (2 * Real.exp (-(a * m - A) ^ 2 / (2 * σ ^ 2))) := by gcongr
      _ = K * Real.exp ((d : ℝ) * m * Real.log 2 - (a * m - A) ^ 2 / (2 * σ ^ 2)) := by
          rw [hK, show (d : ℝ) * m * Real.log 2 - (a * m - A) ^ 2 / (2 * σ ^ 2) =
            (d : ℝ) * m * Real.log 2 + (-(a * m - A) ^ 2 / (2 * σ ^ 2)) by ring, Real.exp_add]
          ring
      _ ≤ K * Real.exp (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK0
      _ ≤ pe := hM₁ m (le_of_max_le_right hm)
  refine ⟨(toMeasurable P Bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _)]
    have : P.real (toMeasurable P Bad) = P.real Bad := by
      simp only [measureReal_def, measure_toMeasurable]
    linarith
  · intro ω hω z hz x hx j hj
    by_contra hlt
    push Not at hlt
    exact hω (subset_toMeasurable P Bad ⟨z, hz, j, hj, x, hx, hlt⟩)

end PositiveQMetric

#print axioms PositiveQMetric.initialScaleBad_le
#print axioms PositiveQMetric.initial_barrier_scales_sublinear
