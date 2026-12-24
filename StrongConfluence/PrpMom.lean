import StrongConfluence.GbdMain
import StrongConfluence.NoiDefs
import NonposCharge.Proofs.S05MtaNum

/-!
# The short cut, part 2: the random level and the moments

* `osc S ρ N k ω = sup_{cbox 0 N} |H_{2^{-k}} - ⟨h,ρ⟩| + |h_1(0) - ⟨h,ρ⟩|`; `le_osc`: `H_{2^{-k}}(x) ≤ h_1(0) + osc`.
* `osc_tail`: from the tail of the oscillation; `osc_moment`: `E e^{s·osc_k} ≤ C e^{Ck}`.
* `W A ξ … k ω = A e^{Ak + ξ osc_k}`, the majorant of the cost of the route after division by `s_1(0)`.
* **`moment_random_level`**: `E W_{max(M₀,m)}^p ≤ C e^{Cm}`, by Cauchy–Schwarz with the tail of `M₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Gbd
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Prp

/-! ### Exponential moments from a tail -/

theorem exp_moment {c C s : ℝ} (hc : 0 < c) (hC : 0 < C) (hs : 0 ≤ s) : ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (k : ℕ), Measurable X →
    (∀ u : ℝ, 0 ≤ u → P {ω | u < X ω} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / (k + 1)))) → ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω)) ∂P ≤ ENNReal.ofReal (C' * Real.exp (C' * k)) := by
  have hgeo : Summable fun n : ℕ => Real.exp (-(n : ℝ)) := Real.summable_exp_neg_nat
  set G : ℝ := ∑' n : ℕ, Real.exp (-(n : ℝ)) with hG
  have hG0 : 0 ≤ G := tsum_nonneg fun _ => (Real.exp_pos _).le
  set B : ℝ := (s + 1) ^ 2 / (4 * c) with hB
  have hB0 : 0 < B := by positivity
  set E : ℝ := C * Real.exp (s + B) * G with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨1 + E + (C + B), by positivity, fun {Ω _} P _ X k hX htail => ?_⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hm : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) < X ω} := fun n => measurableSet_lt measurable_const hX
  have h1 : ∀ ω, ENNReal.ofReal (Real.exp (s * X ω)) ≤ 1 + ∑' n : ℕ, ({ω | (n : ℝ) < X ω}.indicator (fun _ => ENNReal.ofReal (Real.exp (s * (n + 1))))) ω := fun ω => by
    rcases le_or_gt (X ω) 0 with h0 | h0
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs h0))
    · have a1 := Nat.ceil_pos.2 h0
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero a1.ne'
      have a2 : (n : ℝ) < X ω := Nat.lt_ceil.1 (by omega)
      have a3 : X ω ≤ n + 1 := by have := Nat.le_ceil (X ω); rw [hn] at this; push_cast at this; exact this
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
      rw [indicator_of_mem (show ω ∈ {ω | (n : ℝ) < X ω} from a2)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left a3 hs))
  have h2 : ∀ n : ℕ, ∫⁻ ω, ({ω | (n : ℝ) < X ω}.indicator (fun _ => ENNReal.ofReal (Real.exp (s * (n + 1))))) ω ∂P ≤ ENNReal.ofReal (C * Real.exp (s + B) * Real.exp ((C + B) * k) * Real.exp (-(n : ℝ))) := fun n => by
    rw [lintegral_indicator_const (hm n)]
    refine (mul_le_mul_right (htail n n.cast_nonneg) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (s * (n + 1)) * (C * Real.exp (C * k - c * (n : ℝ) ^ 2 / (k + 1))) = C * Real.exp (s * (n + 1) + (C * k - c * (n : ℝ) ^ 2 / (k + 1))) := by rw [Real.exp_add]; ring
    have e2 : C * Real.exp (s + B) * Real.exp ((C + B) * k) * Real.exp (-(n : ℝ)) = C * Real.exp (s + B + (C + B) * k + -(n : ℝ)) := by rw [Real.exp_add (s + B + (C + B) * k), Real.exp_add (s + B)]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have e3 : B * (k + 1) - (s + 1) * n + c * (n : ℝ) ^ 2 / (k + 1) = ((s + 1) * (k + 1) - 2 * c * n) ^ 2 / (4 * c * (k + 1)) := by rw [hB]; field_simp; ring
    have e4 : 0 ≤ ((s + 1) * (k + 1) - 2 * c * n) ^ 2 / (4 * c * (k + 1)) := by positivity
    rw [← e3] at e4
    linarith
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum fun n => (measurable_const.indicator (hm n)).aemeasurable]
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum h2)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hgeo.mul_left _), tsum_mul_left, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1 : ℝ) ≤ Real.exp ((C + B) * k) := Real.one_le_exp (by positivity)
  have h4 : Real.exp ((C + B) * k) ≤ Real.exp ((1 + E + (C + B)) * k) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) k.cast_nonneg)
  calc 1 + C * Real.exp (s + B) * Real.exp ((C + B) * k) * G = 1 + E * Real.exp ((C + B) * k) := by rw [hE]; ring
    _ ≤ (1 + E) * Real.exp ((C + B) * k) := by nlinarith
    _ ≤ (1 + E + (C + B)) * Real.exp ((1 + E + (C + B)) * k) := mul_le_mul (by linarith) h4 (Real.exp_pos _).le (by positivity)

/-! ### The oscillation of the cutoffs -/

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

instance compactCube (N : ℕ) : CompactSpace (cbox (0 : Space d) N) := isCompact_iff_compactSpace.1 (Nrm.isCompact_cbox _ _)

def osc (S : Setup K P) (ρ : PinDensity (Space d)) (N k : ℕ) (ω : Ω) : ℝ :=
  ‖(Hpin S ρ (2⁻¹ ^ k) ω).restrict (cbox (0 : Space d) N)‖ + |avg (pinned S ρ ω) 1 0|

theorem measurable_osc (S : Setup K P) (ρ : PinDensity (Space d)) (N k : ℕ) : Measurable (osc S ρ N k) := by
  have h1 : Measurable (Hpin S ρ (2⁻¹ ^ k)) := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    simp only [Hpin_apply]
    exact ((ContinuousMap.measurable_iff_eval.1 (measurable_H S _)) x).sub ((HigherDimLQGMetric.measurable_distOn_apply _).comp (measurable_field S))
  have h2 : Continuous fun f : C(Space d, ℝ) => ‖f.restrict (cbox (0 : Space d) N)‖ := continuous_norm.comp (ContinuousMap.continuous_restrict _)
  have h3 : Measurable fun ω => avg (pinned S ρ ω) 1 0 := by
    simp only [avg_pinned S ρ one_pos]
    exact ((measurable_avg _ _).comp (measurable_field S)).sub ((HigherDimLQGMetric.measurable_distOn_apply _).comp (measurable_field S))
  exact (h2.measurable.comp h1).add (continuous_abs.measurable.comp h3)

theorem osc_nonneg (S : Setup K P) (ρ : PinDensity (Space d)) (N k : ℕ) (ω : Ω) : 0 ≤ osc S ρ N k ω := add_nonneg (norm_nonneg _) (abs_nonneg _)

theorem le_osc (S : Setup K P) (ρ : PinDensity (Space d)) {N : ℕ} (k : ℕ) (ω : Ω) {x : Space d} (hx : x ∈ cbox (0 : Space d) N) : H S (2⁻¹ ^ k) ω x ≤ avg (field S ω) 1 0 + osc S ρ N k ω := by
  have h1 := (le_abs_self _).trans (((Hpin S ρ (2⁻¹ ^ k) ω).restrict (cbox (0 : Space d) N)).norm_coe_le_norm ⟨x, hx⟩)
  have h2 := neg_abs_le (avg (pinned S ρ ω) 1 0)
  rw [avg_pinned S ρ one_pos] at h2
  rw [ContinuousMap.restrict_apply, Hpin_apply] at h1
  rw [osc, avg_pinned S ρ one_pos]
  linarith

theorem osc_tail (K : NoiseKernel d) (ρ : PinDensity (Space d)) (N : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | u < osc S ρ N k ω} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / (k + 1))) := by
  obtain ⟨c, C, hc, hC, h⟩ := sup_tail K ρ N
  refine ⟨c / 4, 2 * C, by positivity, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have h1 := h S k (u / 2) (by positivity)
  have h2 := h S 0 (u / 2) (by positivity)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  refine (measure_mono (t := {ω | ∃ x ∈ cbox (0 : Space d) N, u / 2 < |Hpin S ρ (2⁻¹ ^ k) ω x| + |avg (pinned S ρ ω) (2⁻¹ ^ k) x|} ∪
    {ω | ∃ x ∈ cbox (0 : Space d) N, u / 2 < |Hpin S ρ (2⁻¹ ^ 0) ω x| + |avg (pinned S ρ ω) (2⁻¹ ^ 0) x|}) fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
    obtain ⟨a1, a2⟩ := hn
    have b1 : ‖(Hpin S ρ (2⁻¹ ^ k) ω).restrict (cbox (0 : Space d) N)‖ ≤ u / 2 := (ContinuousMap.norm_le _ (by positivity)).2 fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (a1 x x.2)
    have b2 := (le_add_of_nonneg_left (abs_nonneg _)).trans (a2 0 fun i => by simp)
    rw [pow_zero] at b2
    have b3 : u < osc S ρ N k ω := hω
    rw [osc] at b3; linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∀ x : ℝ, c * (u / 2) ^ 2 / x = c / 4 * u ^ 2 / x := fun x => by ring
    have q : c / 4 * u ^ 2 / (k + 1) ≤ c / 4 * u ^ 2 := div_le_self (by positivity) (by linarith)
    have q1 : Real.exp (C * k - c * (u / 2) ^ 2 / (k + 1)) ≤ Real.exp (2 * C * k - c / 4 * u ^ 2 / (k + 1)) := Real.exp_le_exp.2 (by rw [e]; nlinarith)
    have q2 : Real.exp (C * (0 : ℕ) - c * (u / 2) ^ 2 / ((0 : ℕ) + 1)) ≤ Real.exp (2 * C * k - c / 4 * u ^ 2 / (k + 1)) := Real.exp_le_exp.2 (by
      rw [e]; push_cast; rw [zero_add, div_one, mul_zero]; nlinarith [mul_nonneg hC.le hk])
    nlinarith

/-! ### The random level -/

/-- the majorant of the lattice route, divided by `s_1(0)` -/
def W (A ξ : ℝ) (S : Setup K P) (ρ : PinDensity (Space d)) (N k : ℕ) (ω : Ω) : ℝ := A * Real.exp (A * k + ξ * osc S ρ N k ω)

theorem measurable_W (A ξ : ℝ) (S : Setup K P) (ρ : PinDensity (Space d)) (N k : ℕ) : Measurable (W A ξ S ρ N k) :=
  (Real.measurable_exp.comp (((measurable_osc S ρ N k).const_mul ξ).const_add _)).const_mul A

theorem measurable_W_level (A ξ : ℝ) (S : Setup K P) (ρ : PinDensity (Space d)) (N : ℕ) {M : Ω → ℕ} (hM : Measurable M) : Measurable fun ω => W A ξ S ρ N (M ω) ω := by
  have h : Measurable fun x : Ω × ℕ => W A ξ S ρ N x.2 x.1 := measurable_from_prod_countable_left fun k => measurable_W A ξ S ρ N k
  exact h.comp (measurable_id.prodMk hM)

theorem W_pos {A : ℝ} (hA : 0 < A) (ξ : ℝ) (S : Setup K P) (ρ : PinDensity (Space d)) (N k : ℕ) (ω : Ω) : 0 < W A ξ S ρ N k ω := mul_pos hA (Real.exp_pos _)

theorem W_moment (K : NoiseKernel d) (ρ : PinDensity (Space d)) (N : ℕ) {A ξ p : ℝ} (hA : 0 < A) (hξ : 0 ≤ ξ) (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
    ∫⁻ ω, ENNReal.ofReal (W A ξ S ρ N k ω) ^ p ∂P ≤ ENNReal.ofReal (C * Real.exp (C * k)) := by
  obtain ⟨c, C, hc, hC, h⟩ := osc_tail K ρ N
  obtain ⟨C', hC', h'⟩ := exp_moment hc hC (mul_nonneg hp hξ)
  have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
  refine ⟨A ^ p * C' + (p * A + C'), by positivity, fun {Ω _ P} S k => ?_⟩
  have := S.isProbabilityMeasure
  have e : ∀ ω, ENNReal.ofReal (W A ξ S ρ N k ω) ^ p = ENNReal.ofReal (A ^ p * Real.exp (p * A * k)) * ENNReal.ofReal (Real.exp (p * ξ * osc S ρ N k ω)) := fun ω => by
    rw [ENNReal.ofReal_rpow_of_nonneg (W_pos hA ξ S ρ N k ω).le hp, ← ENNReal.ofReal_mul (by positivity), W, Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    congr 3; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h' P _ k (measurable_osc S ρ N k) fun u hu => h S k u hu) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : A ^ p * Real.exp (p * A * k) * (C' * Real.exp (C' * k)) = A ^ p * C' * Real.exp ((p * A + C') * k) := by rw [add_mul, Real.exp_add]; ring
  rw [e2]
  have hq : 0 ≤ p * A + C' := by positivity
  have hq2 : 0 ≤ A ^ p * C' := by positivity
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) k.cast_nonneg)) (Real.exp_pos _).le (by positivity)

/-- Cauchy–Schwarz on an event -/
theorem lintegral_indicator_le_sqrt {f : Ω → ℝ≥0∞} (hf : Measurable f) {s : Set Ω} (hs : MeasurableSet s) : ∫⁻ ω, s.indicator f ω ∂P ≤ P s ^ (1 / 2 : ℝ) * (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.two_two) (f := s.indicator fun _ => 1) (g := f) (measurable_const.indicator hs).aemeasurable hf.aemeasurable
  have e1 : ∀ ω, (s.indicator (fun _ => (1 : ℝ≥0∞)) * f) ω = s.indicator f ω := fun ω => by
    by_cases hω : ω ∈ s <;> simp [hω]
  have e2 : ∀ ω, s.indicator (fun _ => (1 : ℝ≥0∞)) ω ^ (2 : ℝ) = s.indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    by_cases hω : ω ∈ s <;> simp [hω]
  simp only [e1, e2] at h
  rwa [lintegral_indicator_const hs, one_mul] at h

theorem moment_random_level (K : NoiseKernel d) (ρ : PinDensity (Space d)) (N : ℕ) {A ξ p c₀ C₀ : ℝ} (hA : 0 < A) (hξ : 0 ≤ ξ) (hp : 0 ≤ p) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (M₀ : Ω → ℕ), Measurable M₀ →
      (∀ m : ℕ, P {ω | m < M₀ ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))) → ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (W A ξ S ρ N (max (M₀ ω) m) ω) ^ p ∂P ≤ ENNReal.ofReal (C * Real.exp (C * m)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := W_moment K ρ N hA hξ hp
  obtain ⟨C₂, hC₂, h₂⟩ := W_moment K ρ N hA hξ (p := p * 2) (by positivity)
  set B : ℝ := √C₀ * √C₂ with hB
  have hsum := NonposCharge.Proofs.summable_exp_log (half_pos hc₀) B (C₂ / 2)
  set T : ℝ := ∑' n : ℕ, Real.exp (C₂ / 2 * (n + 1)) * (B * Real.exp (-(c₀ / 2) * (n : ℝ) ^ 2 / Real.log (n + 2))) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => by positivity
  refine ⟨C₁ + T, by positivity, fun {Ω _ P} S M₀ hM₀ htail m => ?_⟩
  set f : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (W A ξ S ρ N k ω) ^ p with hf
  have hfm : ∀ k, Measurable (f k) := fun k => (measurable_W A ξ S ρ N k).ennreal_ofReal.pow_const p
  have hs : ∀ n : ℕ, MeasurableSet {ω | n < M₀ ω} := fun n => measurableSet_lt measurable_const hM₀
  have a1 : ∀ ω, f (max (M₀ ω) m) ω ≤ f m ω + ∑' n : ℕ, {ω | n < M₀ ω}.indicator (f (n + 1)) ω := fun ω => by
    rcases le_or_gt (M₀ ω) m with h | h
    · rw [max_eq_right h]; exact le_self_add
    · rw [max_eq_left h.le]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
      rw [indicator_of_mem (show ω ∈ {ω | n < M₀ ω} from by rw [mem_ofPred_eq, hn]; exact Nat.lt_succ_self n), hn]
  have a2 : ∀ n : ℕ, ∫⁻ ω, {ω | n < M₀ ω}.indicator (f (n + 1)) ω ∂P ≤ ENNReal.ofReal (Real.exp (C₂ / 2 * (n + 1)) * (B * Real.exp (-(c₀ / 2) * (n : ℝ) ^ 2 / Real.log (n + 2)))) := fun n => by
    have b1 : ∫⁻ ω, f (n + 1) ω ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (C₂ * Real.exp (C₂ * ((n + 1 : ℕ) : ℝ))) := by
      simp only [hf, ← ENNReal.rpow_mul]; exact h₂ S (n + 1)
    refine (lintegral_indicator_le_sqrt (hfm _) (hs n)).trans ((mul_le_mul' (ENNReal.rpow_le_rpow (htail n) (by norm_num)) (ENNReal.rpow_le_rpow b1 (by norm_num))).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hC₀.le (Real.exp_pos _).le, Real.mul_rpow hC₂.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hB]
    have e1 : -c₀ * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2) * (1 / 2) = -(c₀ / 2) * (n : ℝ) ^ 2 / Real.log (n + 2) := by ring
    have e2 : C₂ * ((n + 1 : ℕ) : ℝ) * (1 / 2) = C₂ / 2 * (n + 1) := by push_cast; ring
    rw [e1, e2]; congr 1; ring
  refine (lintegral_mono a1).trans ?_
  rw [lintegral_add_left (hfm m), lintegral_tsum fun n => ((hfm _).indicator (hs n)).aemeasurable]
  refine (add_le_add (h₁ S m) (ENNReal.tsum_le_tsum a2)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum, ← ENNReal.ofReal_add (by positivity) hT0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1 : ℝ) ≤ Real.exp ((C₁ + T) * m) := Real.one_le_exp (by positivity)
  have h4 : Real.exp (C₁ * m) ≤ Real.exp ((C₁ + T) * m) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) m.cast_nonneg)
  have h5 := mul_le_mul_of_nonneg_left h4 hC₁.le
  have h6 := mul_le_mul_of_nonneg_left h3 hT0
  rw [add_mul]; linarith

end StrongConfluence.Prp
