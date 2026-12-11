import PositiveQMetric.S08.MomentSelection
import Mathlib.Tactic

/-!+# The good-core budget at the first successful depth

SV-08.8, proof of (8.2), paper text lines 1711–1719. The first depth
`m=L` uses probability at most one; every later depth uses the tail at
`m-1`. The envelope is defined on every outcome before this calculation.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- A selected budget restricted to a finite set of depths. -/
def finiteSelectedArmBudget {Ω : Type*} (S : Finset ℕ) (M : Ω → ℕ)
    (Z : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  if M ω ∈ S then Z (M ω) ω else 0

theorem finiteSelectedArmBudget_eq_sum {Ω : Type*} (S : Finset ℕ)
    (M : Ω → ℕ) (Z : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    finiteSelectedArmBudget S M Z ω =
      ∑ m ∈ S, {ω | M ω = m}.indicator (Z m) ω := by
  classical
  by_cases h : M ω ∈ S
  · rw [finiteSelectedArmBudget, ite_eq_left h]
    symm
    rw [Finset.sum_eq_single (M ω)]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
    · exact fun hn => (hn h).elim
  · rw [finiteSelectedArmBudget, ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    have hne : M ω ≠ m := by intro he; exact h (he ▸ hm)
    simp [hne]

theorem measurable_finiteSelectedArmBudget {Ω : Type*} [MeasurableSpace Ω]
    (S : Finset ℕ) {M : Ω → ℕ} (hM : Measurable M) {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ m, Measurable (Z m)) : Measurable (finiteSelectedArmBudget S M Z) := by
  classical
  have heq : finiteSelectedArmBudget S M Z =
      fun ω => ∑ m ∈ S, {ω | M ω = m}.indicator (Z m) ω :=
    funext (finiteSelectedArmBudget_eq_sum S M Z)
  rw [heq]
  exact Finset.measurable_fun_sum S fun m _ =>
    (hZ m).indicator (measurableSet_eq_fun hM measurable_const)

/-- Disjoint depth events split a positive moment exactly. -/
theorem lintegral_finiteSelectedArmBudget_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ℕ) {M : Ω → ℕ} (hM : Measurable M)
    {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ m, AEMeasurable (Z m) μ)
    {q : ℝ} (hq : 0 < q) :
    (∫⁻ ω, finiteSelectedArmBudget S M Z ω ^ q ∂μ) =
      ∑ m ∈ S, ∫⁻ ω, {ω | M ω = m}.indicator (fun ω => Z m ω ^ q) ω ∂μ := by
  have hpow (ω : Ω) : finiteSelectedArmBudget S M Z ω ^ q =
      finiteSelectedArmBudget S M (fun m ω => Z m ω ^ q) ω := by
    classical
    by_cases h : M ω ∈ S <;>
      simp [finiteSelectedArmBudget, h, ENNReal.zero_rpow_of_pos hq]
  simp_rw [hpow, finiteSelectedArmBudget_eq_sum]
  apply lintegral_finsetSum'
  intro m _
  exact (hZ m |>.pow_const q).indicator (measurableSet_eq_fun hM measurable_const)

/-- SV-08.8's quantitative random-depth estimate. The constants depend on the
fixed deterministic-depth moment rate and the depth-tail constants, uniformly
in `N,L`, the envelope, and its dependence on the selected depth. -/
theorem moment_goodCore_at_firstDepth
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A D c q : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 1 ≤ L →
      ∀ (M : Ω → ℕ) (Z : ℕ → Ω → ℝ≥0∞), Measurable M →
        (∀ m, AEMeasurable (Z m) μ) →
        (∀ m ∈ Finset.Icc L N, (∫⁻ ω, Z m ω ^ (2 * q) ∂μ) ≤
          ENNReal.ofReal (Real.exp (A * (m + 1)))) →
        (∀ m, L ≤ m → μ {ω | m < M ω} ≤
          ENNReal.ofReal (Real.exp (D - c * armDepthRate m))) →
        (∫⁻ ω, finiteSelectedArmBudget (Finset.Icc L N) M Z ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (C * L)) := by
  let W : ℕ → ℝ := fun m => Real.exp
    ((A * (m + 1) + (D - c * armDepthRate (m - 1))) / 2)
  have hW : Summable W := by
    apply (summable_nat_add_iff 1).mp
    have h := (summable_armDepth_weight (A := A / 2)
      (by linarith : 0 < c / 2)).mul_left (Real.exp ((D + 2 * A) / 2))
    apply h.congr
    intro m
    dsimp [W]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← Real.exp_add]
    congr 1
    ring
  let K := ∑' m, W m
  have hW0 (m : ℕ) : 0 ≤ W m := Real.exp_nonneg _
  have hK : 0 ≤ K := tsum_nonneg hW0
  obtain ⟨C, hC, hbound⟩ := exp_linear_add_const_le (A := A / 2) (by linarith) hK
  refine ⟨C, hC, fun N L hL M Z hM hZ hm ht => ?_⟩
  let e := ENNReal.ofReal (Real.exp (A * (L + 1) / 2))
  have hterm (m : ℕ) (hmS : m ∈ Finset.Icc L N) :
      (∫⁻ ω, {ω | M ω = m}.indicator (fun ω => Z m ω ^ q) ω ∂μ) ≤
        (if m = L then e else 0) + ENNReal.ofReal (W m) := by
    by_cases h : m = L
    · subst m
      have hp : μ {ω | M ω = L} ≤ ENNReal.ofReal (Real.exp 0) := by
        simpa using (measure_mono (subset_univ {ω | M ω = L}) :
          μ {ω | M ω = L} ≤ μ univ)
      have hcs := indicator_moment_le_exp_of_moment_and_tail μ
        (measurableSet_eq_fun hM measurable_const) (hZ L) q (A * (L + 1)) 0 (hm L hmS) hp
      have he : (∫⁻ ω, {ω | M ω = L}.indicator (fun ω => Z L ω ^ q) ω ∂μ) ≤ e := by
        simpa [e] using hcs
      simpa using he.trans (le_add_of_nonneg_right (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (W L)))
    · have hLm : L < m := by have := (Finset.mem_Icc.mp hmS).1; omega
      have hsub : {ω | M ω = m} ⊆ {ω | m - 1 < M ω} := by
        intro ω hω
        change M ω = m at hω
        change m - 1 < M ω
        omega
      have hp := (measure_mono hsub).trans (ht (m - 1) (by omega))
      have hcs := indicator_moment_le_exp_of_moment_and_tail μ
        (measurableSet_eq_fun hM measurable_const) (hZ m) q (A * (m + 1))
        (D - c * armDepthRate (m - 1)) (hm m hmS) hp
      simpa [h, W] using hcs
  rw [lintegral_finiteSelectedArmBudget_rpow μ _ hM hZ hq]
  calc
    _ ≤ ∑ m ∈ Finset.Icc L N, ((if m = L then e else 0) + ENNReal.ofReal (W m)) :=
      Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc L N, if m = L then e else 0) +
        ∑ m ∈ Finset.Icc L N, ENNReal.ofReal (W m) := Finset.sum_add_distrib
    _ ≤ e + ENNReal.ofReal K := by
      apply add_le_add
      · by_cases hLN : L ≤ N
        · simp [hLN]
        · simp [Finset.Icc_eq_empty_of_lt (show N < L by omega)]
      · rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hW0 m)]
        exact ENNReal.ofReal_le_ofReal (hW.sum_le_tsum _ (fun _ _ => hW0 _))
    _ = ENNReal.ofReal (Real.exp ((A / 2) * (L + 1)) + K) := by
      dsimp [e]
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) hK]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (Real.exp (C * L)) := ENNReal.ofReal_le_ofReal (hbound L hL)

end PositiveQMetric

#print axioms PositiveQMetric.moment_goodCore_at_firstDepth
