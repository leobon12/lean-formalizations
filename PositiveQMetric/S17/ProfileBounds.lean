import PositiveQMetric.Metric.Weighted
import SupercriticalConformalCovariance.BiLip.WeylCmp
import Mathlib.Topology.Algebra.Order.Field

/-!
# Quantitative stability under perturbing a signed profile

SV-17.19; Lemma 13.26, paper p. 75, text lines 4000–4008. The sign convention
is the source convention `w_f = exp(-ξ f)`: positive profiles discount lengths.
These estimates concern the actual extended weighted lengths and constrained
weighted distances, including infinite costs and empty competitor families.
The final lemmas choose a positive common tolerance for finitely many explicit
strict scalar reserves and for the larger original-arm cutoff.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLQGMetric

namespace PositiveQMetric

/-- A uniform pointwise error bound, independent of the metrics. -/
def UniformProfileError {α : Type*} (f g : α → ℝ) (t : ℝ) : Prop :=
  ∀ x, |g x - f x| < t

lemma UniformProfileError.symm {α : Type*} {f g : α → ℝ} {t : ℝ}
    (h : UniformProfileError f g t) : UniformProfileError g f t := by
  intro x
  simpa only [abs_sub_comm] using h x

/-- The lower and upper exponential factors for the source's negative Weyl sign. -/
theorem profileWeight_bounds {α : Type*} {f g : α → ℝ} {ξ t : ℝ}
    (hξ : 0 ≤ ξ) (h : UniformProfileError f g t) (x : α) :
    Real.exp (-ξ * t) * Real.exp (-ξ * f x) ≤ Real.exp (-ξ * g x) ∧
      Real.exp (-ξ * g x) ≤ Real.exp (ξ * t) * Real.exp (-ξ * f x) := by
  have he := abs_lt.mp (h x)
  constructor
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt he.2) hξ])
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt he.1) hξ])

namespace ExtMetric
variable {α : Type*}

/-- Homogeneity in a strictly positive finite weight factor, reused from the
existing generic arclength calculus. -/
theorem weightedLen_const_mul (D : ExtMetric α) (w : α → ℝ)
    (P : ℝ → α) (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    D.weightedLen (fun x => c * w x) P a b =
      ENNReal.ofReal c * D.weightedLen w P a b :=
  SupercriticalConformalCovariance.BiLip.weightedLength_const_mul _ _ _ _ hc

/-- Homogeneity for the actual constrained weighted infimum. Positivity also
handles an empty path family correctly. -/
theorem weightedDistOn_const_mul (D : ExtMetric α) (w : α → ℝ)
    (U : Set α) (p : α × α) {c : ℝ} (hc : 0 < c) :
    D.weightedDistOn (fun x => c * w x) U p =
      ENNReal.ofReal c * D.weightedDistOn w U p := by
  have hc₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  unfold weightedDistOn weylDistOn
  simp only [ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top]
  refine iInf_congr fun P => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => ?_
  exact SupercriticalConformalCovariance.BiLip.weightedLength_const_mul _ _ _ _ hc

/-- SV-17.19: every weighted path length changes by factors between
`exp(-ξt)` and `exp(ξt)`. No finiteness or continuity restriction is needed. -/
theorem weightedLen_profile_bounds (D : ExtMetric α) {f g : α → ℝ} {ξ t : ℝ}
    (hξ : 0 ≤ ξ) (h : UniformProfileError f g t) (P : ℝ → α) (a b : ℝ) :
    ENNReal.ofReal (Real.exp (-ξ * t)) *
        D.weightedLen (fun x => Real.exp (-ξ * f x)) P a b ≤
      D.weightedLen (fun x => Real.exp (-ξ * g x)) P a b ∧
    D.weightedLen (fun x => Real.exp (-ξ * g x)) P a b ≤
      ENNReal.ofReal (Real.exp (ξ * t)) *
        D.weightedLen (fun x => Real.exp (-ξ * f x)) P a b := by
  rw [← D.weightedLen_const_mul _ _ _ _ (Real.exp_pos _),
    ← D.weightedLen_const_mul _ _ _ _ (Real.exp_pos _)]
  constructor
  · exact weightedLength_mono_weight fun s _ => (profileWeight_bounds hξ h (P s)).1
  · exact weightedLength_mono_weight fun s _ => (profileWeight_bounds hξ h (P s)).2

/-- The same factors hold for actual weighted internal costs, for any constraint
set, including compact constraints and unreachable endpoint pairs. -/
theorem weightedDistOn_profile_bounds (D : ExtMetric α) {f g : α → ℝ} {ξ t : ℝ}
    (hξ : 0 ≤ ξ) (h : UniformProfileError f g t) (U : Set α) (p : α × α) :
    ENNReal.ofReal (Real.exp (-ξ * t)) *
        D.weightedDistOn (fun x => Real.exp (-ξ * f x)) U p ≤
      D.weightedDistOn (fun x => Real.exp (-ξ * g x)) U p ∧
    D.weightedDistOn (fun x => Real.exp (-ξ * g x)) U p ≤
      ENNReal.ofReal (Real.exp (ξ * t)) *
        D.weightedDistOn (fun x => Real.exp (-ξ * f x)) U p := by
  rw [← D.weightedDistOn_const_mul _ _ _ (Real.exp_pos _),
    ← D.weightedDistOn_const_mul _ _ _ (Real.exp_pos _)]
  constructor
  · exact D.weightedDistOn_mono_weight U
      (fun x _ => (profileWeight_bounds hξ h x).1) p
  · exact D.weightedDistOn_mono_weight U
      (fun x _ => (profileWeight_bounds hξ h x).2) p

end ExtMetric

/-- The division-free version of shortcut-ratio perturbation. It applies also
when a denominator is infinite: two factors `exp(ξt)` give `exp(2ξt)`. -/
theorem profileShortcutRatio_bound {ξ t : ℝ} {a b a' b' r : ℝ≥0∞}
    (ha : a' ≤ ENNReal.ofReal (Real.exp (ξ * t)) * a)
    (hb : b ≤ ENNReal.ofReal (Real.exp (ξ * t)) * b') (hr : a ≤ r * b) :
    a' ≤ ENNReal.ofReal (Real.exp (2 * ξ * t)) * r * b' := by
  calc a' ≤ ENNReal.ofReal (Real.exp (ξ * t)) * a := ha
    _ ≤ ENNReal.ofReal (Real.exp (ξ * t)) * (r * b) := mul_le_mul' le_rfl hr
    _ ≤ ENNReal.ofReal (Real.exp (ξ * t)) *
        (r * (ENNReal.ofReal (Real.exp (ξ * t)) * b')) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)
    _ = ENNReal.ofReal (Real.exp (2 * ξ * t)) * r * b' := by
      rw [show 2 * ξ * t = ξ * t + ξ * t by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ring

/-- Strict shortcut inequalities remain strict after the same explicit
correction. The exponential factor is finite and nonzero. -/
theorem profileShortcutRatio_strict {ξ t : ℝ} {a b a' b' r : ℝ≥0∞}
    (ha : a' ≤ ENNReal.ofReal (Real.exp (ξ * t)) * a)
    (hb : b ≤ ENNReal.ofReal (Real.exp (ξ * t)) * b') (hr : a < r * b) :
    a' < ENNReal.ofReal (Real.exp (2 * ξ * t)) * r * b' := by
  have hc₀ : ENNReal.ofReal (Real.exp (ξ * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  calc a' ≤ ENNReal.ofReal (Real.exp (ξ * t)) * a := ha
    _ < ENNReal.ofReal (Real.exp (ξ * t)) * (r * b) :=
      by simpa only [mul_comm] using
        ENNReal.mul_lt_mul_left hc₀ ENNReal.ofReal_ne_top hr
    _ ≤ ENNReal.ofReal (Real.exp (2 * ξ * t)) * r * b' :=
      profileShortcutRatio_bound le_rfl hb le_rfl

/-- A common tolerance for finitely many literal strict scalar inequalities.
The functions are the explicit cost and reserve formulas; they are not defined
by validity of a wall contract. -/
theorem exists_finiteStrictReserve_tolerance {ι : Type*} [Finite ι]
    (cost reserve : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousAt (cost i) 0) (hr : ∀ i, ContinuousAt (reserve i) 0)
    (hstrict : ∀ i, cost i 0 < reserve i 0) :
    ∃ t > 0, ∀ u, |u| < t → ∀ i, cost i u < reserve i u := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, cost i u < reserve i u := by
    rw [eventually_all]
    intro i
    exact (hc i).eventually_lt (hr i) (hstrict i)
  obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨t, ht, fun u hu => hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hu

/-- In particular all finitely many exponential corrections stay within their
fixed strict reserves for a single positive profile tolerance. -/
theorem exists_expPerturbationTolerance {ι : Type*} [Finite ι]
    (k a b : ι → ℝ) (h : ∀ i, a i < b i) :
    ∃ t > 0, ∀ u, |u| < t → ∀ i, Real.exp (k i * u) * a i < b i := by
  apply exists_finiteStrictReserve_tolerance
    (fun i u => Real.exp (k i * u) * a i) (fun i _ => b i)
  · intro i; fun_prop
  · intro i; fun_prop
  · simpa using h

/-- Choose the profile error before constructing the charts, so the corrected
original-arm cutoff still lies strictly below the prescribed larger `T`. -/
theorem exists_largerArmCutoff_tolerance {ξ C A lam T : ℝ}
    (h : C * A / lam < T) :
    ∃ t > 0, ∀ u, |u| < t → Real.exp (ξ * u) * C * A / lam < T := by
  have hcont : ContinuousAt (fun u : ℝ => Real.exp (ξ * u) * C * A / lam) 0 := by
    fun_prop
  have hev := hcont.eventually_lt continuousAt_const (by simpa using h)
  obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨t, ht, fun u hu => hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hu

end PositiveQMetric

#print axioms PositiveQMetric.ExtMetric.weightedLen_profile_bounds
#print axioms PositiveQMetric.ExtMetric.weightedDistOn_profile_bounds
#print axioms PositiveQMetric.profileShortcutRatio_strict
#print axioms PositiveQMetric.exists_finiteStrictReserve_tolerance
#print axioms PositiveQMetric.exists_expPerturbationTolerance
#print axioms PositiveQMetric.exists_largerArmCutoff_tolerance
