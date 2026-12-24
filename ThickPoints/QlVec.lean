import ThickPoints.QlFlat
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # M14, part 2: translated vectors, decay of their inner products -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Module
open PositiveQMetric
open ThickPoints.Qg
open scoped RealInnerProductSpace

namespace ThickPoints.Ql

variable {d m : ℕ}

/-! ### Translation -/

/-- `J` moved by `x` in the space variable. -/
def shift (J : ℝ × Space d → ℝ) (x : Space d) (p : ℝ × Space d) : ℝ := J (p.1, p.2 - x)

theorem measurePreserving_shift (x : Space d) : MeasurePreserving (fun p : ℝ × Space d => (p.1, p.2 - x)) volume volume :=
  (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume x)

theorem memLp_shift {J : ℝ × Space d → ℝ} (h : MemLp J 2 volume) (x : Space d) : MemLp (shift J x) 2 volume :=
  h.comp_measurePreserving (measurePreserving_shift x)

/-- The translation as a continuous map which depends continuously on `x`. -/
def tmap (d : ℕ) : C(Space d, C(ℝ × Space d, ℝ × Space d)) :=
  ContinuousMap.curry ⟨fun q : Space d × (ℝ × Space d) => (q.2.1, q.2.2 - q.1), by fun_prop⟩

theorem continuous_vec_shift {J : ℝ × Space d → ℝ} (h : MemLp J 2 volume) : Continuous fun x : Space d => vec (shift J x) := by
  have e : (fun x : Space d => vec (shift J x)) = fun x : Space d => Lp.compMeasurePreserving (tmap d x) (measurePreserving_shift x) (h.toLp J) := by
    funext x
    rw [vec, dite_eq_left (memLp_shift h x)]
    rfl
  rw [e]
  exact Continuous.compMeasurePreservingLp continuous_const (tmap d).continuous measurePreserving_shift ENNReal.ofNat_ne_top

/-! ### The weight `(1 + |z|)^(-N)` -/

/-- `(1 + |z|)^(-N)`. -/
def Q (N : ℕ) {E : Type*} [Norm E] (z : E) : ℝ := ((1 + ‖z‖) ^ N)⁻¹

section weight
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem Q_pos (z : E) : 0 < Q N z := by unfold Q; positivity

theorem Q_le_one (z : E) : Q N z ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg z]))

theorem continuous_Q : Continuous (Q N : E → ℝ) := by
  unfold Q
  exact Continuous.inv₀ (by fun_prop) fun z => by positivity

theorem Q_mul_le (z v v' : E) : Q N (z - v) * Q N (z - v') ≤ Q N (v - v') := by
  unfold Q
  rw [← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ N)
  have h : ‖v - v'‖ ≤ ‖z - v‖ + ‖z - v'‖ := by
    rw [show v - v' = (z - v') - (z - v) by abel, add_comm]; exact norm_sub_le _ _
  nlinarith [mul_nonneg (norm_nonneg (z - v)) (norm_nonneg (z - v'))]

theorem integrable_Q [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (h : finrank ℝ E < N) : Integrable (Q N : E → ℝ) μ := by
  refine (integrable_one_add_norm (μ := μ) (E := E) (r := N) (by exact_mod_cast h)).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Q]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end weight

/-! ### Functions with decay -/

/-- `|J(s,z)| ≤ D (1 + |z|)^(-2N)` for `s ∈ (r,1)`, `J = 0` for other `s`. -/
structure Dec (N : ℕ) (r D : ℝ) (J : ℝ × Space d → ℝ) : Prop where
  meas : Measurable J
  nonneg : 0 ≤ D
  bound : ∀ p, |J p| ≤ (Ioo r 1).indicator (fun _ => D) p.1 * Q N p.2 ^ 2

variable {N : ℕ} {r D D' : ℝ} {J J' : ℝ × Space d → ℝ}

/-- The integral of the majorant. -/
def mass (N : ℕ) (r : ℝ) (d : ℕ) : ℝ := ∫ p : ℝ × Space d, (Ioo r 1).indicator (fun _ => (1 : ℝ)) p.1 * Q N p.2

theorem integrable_mass (hN : d < N) : Integrable (fun p : ℝ × Space d => (Ioo r 1).indicator (fun _ => (1 : ℝ)) p.1 * Q N p.2) volume := by
  have h1 : Integrable ((Ioo r 1).indicator fun _ => (1 : ℝ)) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  exact h1.mul_prod (integrable_Q volume (by simpa using hN))

theorem Dec.shift_le (h : Dec N r D J) (x : Space d) (p : ℝ × Space d) : |shift J x p| ≤ (Ioo r 1).indicator (fun _ => D) p.1 * Q N (p.2 - x) ^ 2 := h.bound _

theorem Dec.mul_le (h : Dec N r D J) (h' : Dec N r D' J') (x x' : Space d) (p : ℝ × Space d) :
    |shift J x p * shift J' x' p| ≤ D * D' * Q N (x - x') * ((Ioo r 1).indicator (fun _ => (1 : ℝ)) p.1 * Q N (p.2 - x)) := by
  have h1 := h.shift_le x p
  have h2 := h'.shift_le x' p
  rw [abs_mul]
  by_cases hp : p.1 ∈ Ioo r 1
  · simp only [indicator_of_mem hp] at h1 h2 ⊢
    have h3 := Q_mul_le (N := N) p.2 x x'
    have a1 := Q_pos (N := N) (p.2 - x)
    have a2 := Q_pos (N := N) (p.2 - x')
    have a3 := Q_le_one (N := N) (p.2 - x')
    calc |shift J x p| * |shift J' x' p| ≤ (D * Q N (p.2 - x) ^ 2) * (D' * Q N (p.2 - x') ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg h.nonneg (sq_nonneg _))
      _ = D * D' * ((Q N (p.2 - x) * Q N (p.2 - x')) * (Q N (p.2 - x) * Q N (p.2 - x'))) := by ring
      _ ≤ D * D' * (Q N (x - x') * (Q N (p.2 - x) * 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.nonneg h'.nonneg)
          exact mul_le_mul h3 (mul_le_mul_of_nonneg_left a3 a1.le) (by positivity) (Q_pos _).le
      _ = _ := by ring
  · simp only [indicator_of_notMem hp, zero_mul] at h1 h2 ⊢
    rw [le_antisymm h1 (abs_nonneg _)]; simp

theorem Dec.memLp (hN : d < N) (h : Dec N r D J) : MemLp J 2 volume := by
  rw [memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable]
  refine ((integrable_mass (r := r) hN).const_mul (D * D * Q N ((0 : Space d) - 0))).mono' (h.meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have h1 := h.mul_le h 0 0 p
  simp only [shift, sub_zero] at h1
  rw [Real.norm_eq_abs, sq]
  simpa only [sub_zero] using h1

theorem Dec.inner_le (hN : d < N) (h : Dec N r D J) (h' : Dec N r D' J') (x x' : Space d) :
    |⟪vec (shift J x), vec (shift J' x')⟫| ≤ D * D' * mass N r d * Q N (x - x') := by
  have m1 := memLp_shift (h.memLp hN) x
  have m2 := memLp_shift (h'.memLp hN) x'
  have hi := (measurePreserving_shift x).integrable_comp_of_integrable (integrable_mass (d := d) (r := r) hN)
  have he := (measurePreserving_shift x).integral_comp' (f := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subRight x)) (g := fun p : ℝ × Space d => (Ioo r 1).indicator (fun _ => (1 : ℝ)) p.1 * Q N p.2)
  rw [inner_eq_integral (coeFn_vec m1) (coeFn_vec m2)]
  calc |∫ p, shift J x p * shift J' x' p| ≤ ∫ p, |shift J x p * shift J' x' p| := abs_integral_le_integral_abs
    _ ≤ ∫ p : ℝ × Space d, D * D' * Q N (x - x') * ((Ioo r 1).indicator (fun _ => (1 : ℝ)) p.1 * Q N (p.2 - x)) :=
        integral_mono (m1.integrable_mul m2).abs (hi.const_mul _) fun p => h.mul_le h' x x' p
    _ = D * D' * Q N (x - x') * mass N r d := by rw [integral_const_mul]; exact congrArg _ he
    _ = _ := by ring

end ThickPoints.Ql
