import ThickPoints.MgKolm
import ThickPoints.SkelRT7

/-!
# Step H6: the quantitative Kolmogorov bound at a small mesh, part 2: the grid

`stH6 : RT7.StH6`, from the bound for one cell in `MgKolm.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open PositiveQMetric (Space)
open scoped ENNReal NNReal

namespace ThickPoints.Mg.Kol
open ThickPoints.He

variable {k q : ℕ}

/-- **H6, general form.** -/
theorem grid_bound (hk : 1 ≤ k) (hkq : k < q) {E Ω : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {F : Space k → Ω → E} {M : ℝ≥0}
    (hm : ∀ v ∈ cube (d := k) 1, Measurable (F v)) (hc : ∀ᵐ ω ∂P, ContinuousOn (fun v => F v ω) (cube (d := k) 1))
    (hF : ∀ v ∈ cube (d := k) 1, ∀ v' ∈ cube (d := k) 1, ∫⁻ ω, edist (F v ω) (F v' ω) ^ q ∂P ≤ M * edist v v' ^ q)
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ≥0} (hs : s ≠ 0) :
    P {ω | ∃ v ∈ cube (d := k) 1, ∃ v₀ ∈ grid k n, (∀ i, |v i - v₀ i| ≤ 2 / n) ∧ (s : ℝ≥0∞) < edist (F v ω) (F v₀ ω)} ≤
      kolC k q * ((2 ^ (k + q) * M / ((n : ℝ≥0) ^ (q - k) * s ^ q) : ℝ≥0) : ℝ≥0∞) := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsub : {ω | ∃ v ∈ cube (d := k) 1, ∃ v₀ ∈ grid k n, (∀ i, |v i - v₀ i| ≤ 2 / n) ∧ (s : ℝ≥0∞) < edist (F v ω) (F v₀ ω)} ⊆
      ⋃ v₀ ∈ grid k n, {ω | ∃ v ∈ cube (d := k) 1, (∀ i, |v i - v₀ i| ≤ ((2 / (n : ℝ≥0) : ℝ≥0) : ℝ)) ∧ (s : ℝ≥0∞) < edist (F v ω) (F v₀ ω)} := by
    rintro ω ⟨v, hv, v₀, hv₀, h1, h2⟩
    refine mem_iUnion₂.2 ⟨v₀, hv₀, v, hv, fun i => ?_, h2⟩
    simpa using h1 i
  refine (measure_mono hsub).trans ((measure_grid_le fun v₀ hv₀ => cell_bound hk hkq hm hc hF (grid_subset_cube hn hv₀) (div_ne_zero two_ne_zero hn') hs).trans ?_)
  have e : ((n + 1 : ℕ) : ℝ≥0∞) ^ k * (kolC k q * ((M : ℝ≥0∞) * ((2 / (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ q) / (s : ℝ≥0∞) ^ q) =
      kolC k q * (((((n + 1 : ℕ) : ℝ≥0) ^ k * (2 / (n : ℝ≥0)) ^ q) * (M / s ^ q) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero _ hs), ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.coe_natCast]
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  refine mul_le_mul_right (ENNReal.coe_le_coe.2 ?_) _
  calc _ ≤ 2 ^ (k + q) / (n : ℝ≥0) ^ (q - k) * (M / s ^ q) := by gcongr; exact count_le hn hkq
    _ = _ := by rw [div_mul_div_comm]

/-- The constant of H6 as a real number. -/
def kolR (k q : ℕ) : ℝ := 2 ^ (k + q) * (kolC k q).toReal + 1

theorem kolR_pos : 0 < kolR k q := by unfold kolR; positivity

/-- **H6, with real constants**, for values in a separable normed space; `P` is any measure. -/
theorem grid_bound_real (hk : 1 ≤ k) (hkq : k < q) {E Ω : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {F : Space k → Ω → E} {B : ℝ}
    (hm : ∀ v ∈ cube (d := k) 1, Measurable (F v)) (hc : ∀ᵐ ω ∂P, ContinuousOn (fun v => F v ω) (cube (d := k) 1))
    (hF : ∀ v ∈ cube (d := k) 1, ∀ v' ∈ cube (d := k) 1, ∫⁻ ω, ENNReal.ofReal (‖F v ω - F v' ω‖ ^ q) ∂P ≤ ENNReal.ofReal (B * ‖v - v'‖ ^ q))
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    P {ω | ∃ v ∈ cube (d := k) 1, ∃ v₀ ∈ grid k n, (∀ i, |v i - v₀ i| ≤ 2 / n) ∧ s < ‖F v ω - F v₀ ω‖} ≤
      ENNReal.ofReal (kolR k q * B / ((n : ℝ) ^ (q - k) * s ^ q)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hF' : ∀ v ∈ cube (d := k) 1, ∀ v' ∈ cube (d := k) 1, ∫⁻ ω, edist (F v ω) (F v' ω) ^ q ∂P ≤ B.toNNReal * edist v v' ^ q := by
    intro v hv v' hv'
    have := hF v hv v' hv'
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (norm_nonneg _)] at this
    have e : ∀ ω, edist (F v ω) (F v' ω) ^ q = ENNReal.ofReal (‖F v ω - F v' ω‖ ^ q) := fun ω => by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [e]
    rw [edist_dist, dist_eq_norm]
    exact this
  have h := grid_bound hk hkq hm hc hF' hn (s := s.toNNReal) (by simpa using hs)
  refine (measure_mono ?_).trans (h.trans ?_)
  · rintro ω ⟨v, hv, v₀, hv₀, h1, h2⟩
    refine ⟨v, hv, v₀, hv₀, h1, ?_⟩
    rw [edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans h2)).2 h2
  · have hB : B ≤ (B.toNNReal : ℝ) := Real.le_coe_toNNReal B
    rcases le_or_gt B 0 with hB0 | hB0
    · simp [Real.toNNReal_of_nonpos hB0]
    rw [← ENNReal.ofReal_toReal (kolC_lt_top hk hkq).ne, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [Real.coe_toNNReal _ hB0.le, Real.coe_toNNReal _ hs.le, mul_div_assoc', ← mul_assoc, kolR]
    gcongr
    nlinarith [ENNReal.toReal_nonneg (a := kolC k q)]

/-- **H6**, the statement of `SkelRT7.lean`. -/
theorem stH6 : RT7.StH6 := by
  intro k q hk hkq
  refine ⟨kolR k q, kolR_pos.le, fun d Ω _ P _ F B _ hm hc hF n s hn hs => ?_⟩
  have h := grid_bound_real (P := P) (F := F) (B := B) hk hkq (fun v _ => hm v) (Filter.Eventually.of_forall hc) hF hn hs
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · intro ω hω
    by_contra hc'
    refine hω fun v hv => ?_
    obtain ⟨v₀, hg, hd⟩ := He.exists_grid_near hn hv
    exact ⟨v₀, hg, hd, not_lt.1 fun hlt => hc' ⟨v, hv, v₀, hg, hd, hlt⟩⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ) ^ ((k : ℝ) - q) = ((n : ℝ) ^ (q - k))⁻¹ := by
      rw [← Real.rpow_natCast, Nat.cast_sub hkq.le, ← Real.rpow_neg hn'.le, neg_sub]
    rw [e]
    field_simp

end ThickPoints.Mg.Kol
