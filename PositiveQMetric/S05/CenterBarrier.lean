import PositiveQMetric.S05.Inputs
import PositiveQMetric.S05.Barrier
import GaussianLQG.Probability.Gaussian

/-!
# Deterministic-center value and drifted barrier bounds

SV-05.14, the probability step in the proof of Lemma 5.5, paper text lines
1339–1343 (PDF p. 25). Only Gaussian point tails are used: no independence
between the events, no Brownian realization, reflection principle or
optional stopping. The constants depend only on `α`; spatial stationarity is
built into the inputs (they hold for every deterministic center `z`), so the
bounds are uniform in `z`, `m ≥ 1` and `n ≥ m`. The field laws are the named
§2 inputs `CenterPointLawInput` and `CenterBandLawInput`.

These bounds must not be unioned over the `O(2^{dm})` mesh centers (see the
blueprint); the mesh-uniform estimate is SV-05.12.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- One-sided Chernoff bound for a centred Gaussian of variance `v > 0`. -/
theorem gaussian_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (hv : 0 < (v : ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ Y ω} ≤ Real.exp (-u ^ 2 / (2 * v)) := by
  have h := measure_ge_le_exp_mul_mgf (X := Y) (μ := P) (t := u / v) u
    (div_nonneg hu hv.le) (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hY _)
  rw [mgf_gaussianReal hY, ← Real.exp_add] at h
  refine h.trans (le_of_eq (congrArg Real.exp ?_))
  field_simp
  ring

/-- The lower tail, by the same Chernoff argument with a negative parameter. -/
theorem gaussian_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (hv : 0 < (v : ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | Y ω ≤ -u} ≤ Real.exp (-u ^ 2 / (2 * v)) := by
  have h := measure_le_le_exp_mul_mgf (X := Y) (μ := P) (t := -(u / v)) (-u)
    (by have := div_nonneg hu hv.le; linarith)
    (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hY _)
  rw [mgf_gaussianReal hY, ← Real.exp_add] at h
  refine h.trans (le_of_eq (congrArg Real.exp ?_))
  field_simp
  ring

/-- Two-sided Gaussian tail. -/
theorem gaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (hv : 0 < (v : ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |Y ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * v)) := by
  have hsub : {ω | u ≤ |Y ω|} ⊆ {ω | u ≤ Y ω} ∪ {ω | Y ω ≤ -u} := by
    intro ω hω
    rcases le_abs'.1 (show u ≤ |Y ω| from hω) with h | h
    · exact Or.inr h
    · exact Or.inl h
  calc
    _ ≤ P.real ({ω | u ≤ Y ω} ∪ {ω | Y ω ≤ -u}) := measureReal_mono hsub
    _ ≤ P.real {ω | u ≤ Y ω} + P.real {ω | Y ω ≤ -u} := measureReal_union_le _ _
    _ ≤ _ := by linarith [gaussian_upper_tail hY hv hu, gaussian_lower_tail hY hv hu]

/-- **SV-05.14, first bound.** `P[|H_m(z)| > a m] ≤ 2 exp(-a² m/(2 log 2))`,
for every deterministic `z` and every `m ≥ 1`. -/
theorem center_value_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Space d → Ω → ℝ}
    (hH : CenterPointLawInput P H) (z : Space d) {m : ℕ} (hm : 1 ≤ m)
    {a : ℝ} (ha : 0 < a) :
    P.real {ω | a * m < |H m z ω|} ≤ 2 * Real.exp (-a ^ 2 * m / (2 * Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hv : (((Real.toNNReal ((m : ℝ) * Real.log 2)) : ℝ≥0) : ℝ) = m * Real.log 2 :=
    Real.coe_toNNReal _ (by positivity)
  have h := gaussian_abs_tail (hH z m) (by rw [hv]; positivity)
    (by positivity : (0 : ℝ) ≤ a * m)
  rw [hv] at h
  refine (measureReal_mono fun ω (hω : a * m < |H m z ω|) => hω.le).trans
    (h.trans (le_of_eq ?_))
  congr 2
  field_simp

/-- The constant `C_α = 2·2^{-α²/2}/(1-2^{-α²/2})` of SV-05.14. -/
def centerBarrierConst (alpha : ℝ) : ℝ :=
  2 * Real.exp (-(alpha ^ 2 * Real.log 2) / 2) /
    (1 - Real.exp (-(alpha ^ 2 * Real.log 2) / 2))

theorem centerBarrierConst_pos {alpha : ℝ} (halpha : 0 < alpha) :
    0 < centerBarrierConst alpha := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr1 : Real.exp (-(alpha ^ 2 * Real.log 2) / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by have : 0 < alpha ^ 2 * Real.log 2 := (by positivity); linarith)
  unfold centerBarrierConst
  apply div_pos (by positivity) (by linarith)

/-- **SV-05.14, second bound (all depths).** For every deterministic `z`,
every `m`, `α > 0` and `u > 0`,
`P[∃ j ≥ 0, H_(m+j)(z) - H_m(z) - α j log 2 > u] ≤ C_α e^{-α u}`. -/
theorem center_barrier_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Space d → Ω → ℝ}
    (hH : CenterBandLawInput P H) (z : Space d) (m : ℕ)
    {alpha : ℝ} (halpha : 0 < alpha) {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∃ j : ℕ, u < H (m + j) z ω - H m z ω - alpha * j * Real.log 2} ≤
      centerBarrierConst alpha * Real.exp (-alpha * u) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set r := Real.exp (-(alpha ^ 2 * Real.log 2) / 2) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (by have : 0 < alpha ^ 2 * Real.log 2 := (by positivity); linarith)
  let A : ℕ → Set Ω := fun j =>
    {ω | u < H (m + j) z ω - H m z ω - alpha * j * Real.log 2}
  have hset : {ω | ∃ j : ℕ, u < H (m + j) z ω - H m z ω - alpha * j * Real.log 2} =
      ⋃ j : ℕ, A (j + 1) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, A]
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp at hj; linarith
      | succ j => exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j + 1, hj⟩
  -- each term
  have hterm (j : ℕ) : P.real (A (j + 1)) ≤ Real.exp (-alpha * u) * r ^ (j + 1) := by
    set v : ℝ := ((j + 1 : ℕ) : ℝ) * Real.log 2 with hvdef
    have hvpos : 0 < v := by positivity
    have hv : (((Real.toNNReal v) : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hvpos.le
    have h := gaussian_upper_tail (hH z m (j + 1)) (by rw [hv]; exact hvpos)
      (by positivity : (0 : ℝ) ≤ u + alpha * v)
    rw [hv] at h
    have hsub : A (j + 1) ⊆ {ω | u + alpha * v ≤ H (m + (j + 1)) z ω - H m z ω} := by
      intro ω hω
      simp only [A, mem_ofPred_eq] at hω
      change u + alpha * v ≤ H (m + (j + 1)) z ω - H m z ω
      rw [hvdef]
      linarith
    refine (measureReal_mono hsub).trans (h.trans ?_)
    have hpow : r ^ (j + 1) = Real.exp (-(alpha ^ 2 * v) / 2) := by
      rw [hr, ← Real.exp_nat_mul, hvdef]
      congr 1
      push_cast
      ring
    rw [hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have key : alpha * u + alpha ^ 2 * v / 2 ≤ (u + alpha * v) ^ 2 / (2 * v) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg u, hvpos]
    have e1 : -((u + alpha * v) ^ 2) / (2 * v) = -((u + alpha * v) ^ 2 / (2 * v)) := by ring
    rw [e1]
    linarith
  -- countable union
  have hsum : Summable (fun j : ℕ => Real.exp (-alpha * u) * r ^ (j + 1)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left (Real.exp (-alpha * u) * r)).congr
      fun j => by ring
  have htsum : ∑' j : ℕ, Real.exp (-alpha * u) * r ^ (j + 1) =
      Real.exp (-alpha * u) * r / (1 - r) := by
    rw [show (fun j : ℕ => Real.exp (-alpha * u) * r ^ (j + 1)) =
        fun j : ℕ => (Real.exp (-alpha * u) * r) * r ^ j from funext fun j => by ring,
      tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
  have hENN : P (⋃ j : ℕ, A (j + 1)) ≤
      ENNReal.ofReal (Real.exp (-alpha * u) * r / (1 - r)) := by
    calc
      P (⋃ j : ℕ, A (j + 1)) ≤ ∑' j : ℕ, P (A (j + 1)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-alpha * u) * r ^ (j + 1)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← ofReal_measureReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (hterm j)
      _ = ENNReal.ofReal (∑' j : ℕ, Real.exp (-alpha * u) * r ^ (j + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
      _ = _ := by rw [htsum]
  rw [hset]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  have h1r' : 0 < 1 - r := by linarith
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans ?_
  unfold centerBarrierConst
  rw [← hr]
  have h1r : 0 < 1 - r := by linarith
  rw [div_mul_eq_mul_div, mul_comm (Real.exp (-alpha * u)) r]
  apply div_le_div_of_nonneg_right _ h1r.le
  nlinarith [Real.exp_pos (-alpha * u)]

/-- **SV-05.14, second bound (finite barrier at the center).** The literal
barrier `Z_(m,n,z)(z)` of SV-05.10 exceeds `u > 0` with probability at most
`C_α e^{-α u}`, uniformly in the deterministic `z` and in `n`. -/
theorem center_barrier_value_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Space d → Ω → ℝ}
    (hH : CenterBandLawInput P H) (z : Space d) (m n : ℕ)
    {alpha : ℝ} (halpha : 0 < alpha) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u < barrier alpha m n (fun k x => H k x ω) z z} ≤
      centerBarrierConst alpha * Real.exp (-alpha * u) := by
  refine (measureReal_mono ?_).trans (center_barrier_tail hH z m halpha hu)
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hno
  push Not at hno
  have hle : barrier alpha m n (fun k x => H k x ω) z z ≤ u :=
    (barrier_le_iff alpha m n (fun k x => H k x ω) z z hu.le).mpr fun j _ => by
      linarith [hno j]
  linarith

/-- **SV-05.14, linear thresholds.** With `u = a m`, both quantities are
`o_P(m)` uniformly over deterministic centers and cutoffs `n ≥ m`. -/
theorem center_bounds_linear_threshold {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Space d → Ω → ℝ}
    (hpt : CenterPointLawInput P H) (hband : CenterBandLawInput P H)
    {alpha : ℝ} (halpha : 0 < alpha) {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ z : Space d,
      P.real {ω | a * m < |H m z ω|} ≤ ε ∧
      P.real {ω | ∃ j : ℕ, a * m < H (m + j) z ω - H m z ω - alpha * j * Real.log 2} ≤ ε := by
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Tendsto (fun m : ℕ => 2 * Real.exp (-a ^ 2 * m / (2 * Real.log 2))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun m : ℕ => a ^ 2 / (2 * Real.log 2) * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul 2
    simp only [mul_zero] at this
    refine this.congr fun m => ?_
    simp only [Function.comp_apply]
    congr 2
    ring
  have h2 : Tendsto (fun m : ℕ => centerBarrierConst alpha * Real.exp (-alpha * (a * m)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun m : ℕ => alpha * a * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul (centerBarrierConst alpha)
    simp only [mul_zero] at this
    refine this.congr fun m => ?_
    simp only [Function.comp_apply]
    congr 2
    ring
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (h1.eventually_le_const hε)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (h2.eventually_le_const hε)
  refine ⟨max 1 (max M₁ M₂), fun m hm z => ⟨?_, ?_⟩⟩
  · exact (center_value_tail hpt z (le_of_max_le_left hm) ha).trans
      (hM₁ m (le_trans (le_max_left _ _) (le_of_max_le_right hm)))
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_left hm
    exact (center_barrier_tail hband z m halpha (by positivity)).trans
      (hM₂ m (le_trans (le_max_right _ _) (le_of_max_le_right hm)))

end PositiveQMetric

#print axioms PositiveQMetric.gaussian_upper_tail
#print axioms PositiveQMetric.center_value_tail
#print axioms PositiveQMetric.center_barrier_tail
#print axioms PositiveQMetric.center_barrier_value_tail
#print axioms PositiveQMetric.center_bounds_linear_threshold
