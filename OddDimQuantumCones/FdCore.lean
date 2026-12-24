import Mathlib

/-!
# Finite differences of iterated primitives

`IsPrim F f`: `f` is locally integrable and `F y - F x = ∫_x^y f`. For a chain `F 0, …, F m` in which each function is a
primitive of the next one, the `j`-th forward difference of `F 0` with step `r` is bounded in `L²` by `r^j` times the
`L²` norm of `F j` (`lintegral_sq_iter_le`), and it is `≥ c r^m (x + m r)^{-1/2}` near `0` if `F m x ≥ c x^{-1/2}` there
(`iter_fwdDiff_ge`), so its square integral is at least of order `r^{2m} log (1/r)` (`integral_sq_iter_ge`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Fd

/-- `F` is a primitive of the locally integrable function `f`. -/
def IsPrim (F f : ℝ → ℝ) : Prop :=
  LocallyIntegrable f ∧ ∀ x y : ℝ, F y - F x = ∫ t in x..y, f t

namespace IsPrim

variable {F f : ℝ → ℝ}

lemma ii (h : IsPrim F f) (x y : ℝ) : IntervalIntegrable f volume x y :=
  (h.1.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

lemma fwdDiff_eq (h : IsPrim F f) (r x : ℝ) : fwdDiff r F x = ∫ t in x..(x + r), f t := h.2 _ _

lemma shift_ii (h : IsPrim F f) (r x y : ℝ) : IntervalIntegrable (fun t => f (t + r)) volume x y := by
  simpa using (h.ii (x + r) (y + r)).comp_add_right r

lemma fwdDiff (h : IsPrim F f) (r : ℝ) : IsPrim (fwdDiff r F) (fwdDiff r f) := by
  refine ⟨?_, fun x y => ?_⟩
  · have h1 : LocallyIntegrable (fun t => f (t + r)) := by
      rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨a, ha⟩ := hK.bddBelow
      obtain ⟨b, hb⟩ := hK.bddAbove
      have h2 := h.shift_ii r (min a b) (max a b)
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (min_le_max)] at h2
      exact h2.mono_set fun x hx => ⟨(min_le_left _ _).trans (ha hx), (hb hx).trans (le_max_right _ _)⟩
    exact h1.sub h.1
  · unfold _root_.fwdDiff
    rw [intervalIntegral.integral_sub (h.shift_ii r x y) (h.ii x y),
      intervalIntegral.integral_comp_add_right (fun t => f t) r, ← h.2, ← h.2]
    ring

lemma iter (h : IsPrim F f) (r : ℝ) (n : ℕ) : IsPrim ((_root_.fwdDiff r)^[n] F) ((_root_.fwdDiff r)^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.fwdDiff r

/-- Cauchy–Schwarz on one step. -/
lemma sq_fwdDiff_le (h : IsPrim F f) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ENNReal.ofReal ((_root_.fwdDiff r F x) ^ 2) ≤
      ENNReal.ofReal r * ∫⁻ s in Ioc 0 r, ENNReal.ofReal (f (x + s) ^ 2) := by
  have hm : AEMeasurable f := h.1.aestronglyMeasurable.aemeasurable
  have hms : AEMeasurable (fun s => f (x + s)) :=
    hm.comp_quasiMeasurePreserving (measurePreserving_add_left volume x).quasiMeasurePreserving
  have e : _root_.fwdDiff r F x = ∫ s in Ioc 0 r, f (x + s) := by
    rw [h.fwdDiff_eq, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_comp_add_left (fun t => f t) x, add_zero]
  have h1 : ENNReal.ofReal |_root_.fwdDiff r F x| ≤ ∫⁻ s in Ioc 0 r, ENNReal.ofReal |f (x + s)| := by
    rw [e, ← Real.norm_eq_abs]
    refine (ofReal_norm _).le.trans ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_))
    refine lintegral_congr fun s => ?_
    rw [← Real.norm_eq_abs, ofReal_norm]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 r)) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun s => ENNReal.ofReal |f (x + s)|) aemeasurable_const
    (hms.restrict.norm.ennreal_ofReal)
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero] at h2
  have h3 := h1.trans h2
  calc ENNReal.ofReal ((_root_.fwdDiff r F x) ^ 2) = (ENNReal.ofReal |_root_.fwdDiff r F x|) ^ 2 := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ (ENNReal.ofReal r ^ (1 / 2 : ℝ) * (∫⁻ s in Ioc 0 r, ENNReal.ofReal |f (x + s)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = ENNReal.ofReal r * ∫⁻ s in Ioc 0 r, ENNReal.ofReal |f (x + s)| ^ (2 : ℝ) := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
    _ = _ := by
        congr 1
        refine lintegral_congr fun s => ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `∫ |Δ_r F|² ≤ r² ∫ |f|²`. -/
lemma lintegral_sq_fwdDiff_le (h : IsPrim F f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal ((_root_.fwdDiff r F x) ^ 2) ≤
      ENNReal.ofReal (r ^ 2) * ∫⁻ x, ENNReal.ofReal (f x ^ 2) := by
  have hm : AEMeasurable f := h.1.aestronglyMeasurable.aemeasurable
  have hg : AEMeasurable (fun x => ENNReal.ofReal (f x ^ 2)) := (hm.pow_const 2).ennreal_ofReal
  have hjoint : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 + p.2) ^ 2))
      (volume.prod (volume.restrict (Ioc 0 r))) :=
    hg.comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_add volume volume).mono_left
        (Measure.AbsolutelyContinuous.rfl.prod Measure.absolutelyContinuous_restrict))
  calc ∫⁻ x, ENNReal.ofReal ((_root_.fwdDiff r F x) ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal r * ∫⁻ s in Ioc 0 r, ENNReal.ofReal (f (x + s) ^ 2) :=
        lintegral_mono fun x => h.sq_fwdDiff_le hr x
    _ = ENNReal.ofReal r * ∫⁻ x, ∫⁻ s in Ioc 0 r, ENNReal.ofReal (f (x + s) ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal r * ∫⁻ s in Ioc 0 r, ∫⁻ x, ENNReal.ofReal (f (x + s) ^ 2) := by
        rw [lintegral_lintegral_swap hjoint]
    _ = ENNReal.ofReal r * ∫⁻ _ in Ioc 0 r, ∫⁻ x, ENNReal.ofReal (f x ^ 2) := by
        congr 1
        refine lintegral_congr fun s => ?_
        exact lintegral_add_right_eq_self (fun x => ENNReal.ofReal (f x ^ 2)) s
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, sq, ENNReal.ofReal_mul hr.le]
        ring

end IsPrim

/-- **Upper bound along a chain.** -/
theorem lintegral_sq_iter_le {F : ℕ → ℝ → ℝ} {m : ℕ} (hF : ∀ i < m, IsPrim (F i) (F (i + 1))) {r : ℝ} (hr : 0 < r)
    (p n i : ℕ) (h : i + n ≤ m) :
    ∫⁻ x, ENNReal.ofReal (((fwdDiff r)^[n + p] (F i) x) ^ 2) ≤
      ENNReal.ofReal (r ^ (2 * n)) * ∫⁻ x, ENNReal.ofReal (((fwdDiff r)^[p] (F (i + n)) x) ^ 2) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h1 := ((hF i (by omega)).iter r (n + p)).lintegral_sq_fwdDiff_le hr
    rw [← Function.iterate_succ_apply' (fwdDiff r)] at h1
    have h2 := ih (i + 1) (by omega)
    rw [show n + 1 + p = (n + p).succ by omega, show i + (n + 1) = i + 1 + n by omega]
    refine h1.trans ((mul_le_mul_right h2 _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring

/-- **Pointwise lower bound along a chain.** -/
theorem iter_fwdDiff_ge {F : ℕ → ℝ → ℝ} {m : ℕ} (hF : ∀ i < m, IsPrim (F i) (F (i + 1))) {c u₀ r : ℝ} (hc : 0 < c)
    (hr : 0 < r) (hlow : ∀ x ∈ Ioc 0 u₀, c * x ^ (-(1 / 2 : ℝ)) ≤ F m x) (n i : ℕ) (h : i + n = m)
    {x : ℝ} (hx : 0 < x) (hxu : x + n * r ≤ u₀) :
    c * r ^ n * (x + n * r) ^ (-(1 / 2 : ℝ)) ≤ (fwdDiff r)^[n] (F i) x := by
  induction n generalizing i x with
  | zero =>
    obtain rfl : i = m := by omega
    simpa using hlow x ⟨hx, by simpa using hxu⟩
  | succ n ih =>
    have hP := (hF i (by omega)).iter r n
    rw [Function.iterate_succ_apply', hP.fwdDiff_eq]
    push_cast at hxu ⊢
    have hle : ∀ y ∈ Icc x (x + r), c * r ^ n * (x + (n + 1) * r) ^ (-(1 / 2 : ℝ)) ≤
        (fwdDiff r)^[n] (F (i + 1)) y := by
      intro y hy
      have hy0 : 0 < y := hx.trans_le hy.1
      refine le_trans ?_ (ih (i + 1) (by omega) hy0 (by linarith [hy.2]))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hy.2]) (by norm_num)
    have h1 := intervalIntegral.integral_mono_on (a := x) (b := x + r) (by linarith)
      intervalIntegrable_const (hP.ii _ _) hle
    rw [intervalIntegral.integral_const] at h1
    refine le_trans (le_of_eq ?_) h1
    simp only [add_sub_cancel_left, smul_eq_mul]
    ring

/-- **Lower bound of the square integral.** -/
theorem integral_sq_iter_ge {F : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hF : ∀ i < m, IsPrim (F i) (F (i + 1))) {c u₀ r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hru : m * r ≤ u₀ * r ^ (1 / 2 : ℝ))
    (hru' : m * r < u₀) (hlow : ∀ x ∈ Ioc 0 u₀, c * x ^ (-(1 / 2 : ℝ)) ≤ F m x)
    (hint : Integrable fun x => ((fwdDiff r)^[m] (F 0) x) ^ 2) :
    c ^ 2 / 2 * (r ^ (2 * m) * Real.log (1 / r)) ≤ ∫ x, ((fwdDiff r)^[m] (F 0) x) ^ 2 := by
  have hmr : 0 < m * r := by positivity
  have hle : (0 : ℝ) ≤ u₀ - m * r := by linarith
  have h1 : ∫ x in (0 : ℝ)..(u₀ - m * r), c ^ 2 * r ^ (2 * m) * (x + m * r)⁻¹ ≤
      ∫ x in (0 : ℝ)..(u₀ - m * r), ((fwdDiff r)^[m] (F 0) x) ^ 2 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hle ?_ hint.intervalIntegrable ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)
      rw [uIcc_of_le hle] at hx
      have := hx.1
      positivity
    · intro x hx
      have hx0 := hx.1
      have h2 := iter_fwdDiff_ge hF hc hr hlow m 0 (by omega) hx0 (by linarith [hx.2])
      have hs : 0 < x + m * r := by positivity
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h2 2)
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((x + m * r) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hs.le]
      norm_num [Real.rpow_neg_one]
      rw [← pow_mul, mul_comm m 2]
      simp
  have h3 : ∫ x in (0 : ℝ)..(u₀ - m * r), c ^ 2 * r ^ (2 * m) * (x + m * r)⁻¹ =
      c ^ 2 * r ^ (2 * m) * Real.log (u₀ / (m * r)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹) (m * r), integral_inv_of_pos (by linarith) (by linarith)]
    simp
  have h4 : ∫ x in (0 : ℝ)..(u₀ - m * r), ((fwdDiff r)^[m] (F 0) x) ^ 2 ≤ ∫ x, ((fwdDiff r)^[m] (F 0) x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _)
  have h5 : 1 / 2 * Real.log (1 / r) ≤ Real.log (u₀ / (m * r)) := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [one_div r, Real.inv_rpow hr.le, le_div_iff₀ hmr]
    have h6 : 0 < r ^ (1 / 2 : ℝ) := by positivity
    rw [inv_mul_le_iff₀ h6]
    linarith
  have h7 : 0 ≤ c ^ 2 * r ^ (2 * m) := by positivity
  calc c ^ 2 / 2 * (r ^ (2 * m) * Real.log (1 / r)) = c ^ 2 * r ^ (2 * m) * (1 / 2 * Real.log (1 / r)) := by ring
    _ ≤ c ^ 2 * r ^ (2 * m) * Real.log (u₀ / (m * r)) := mul_le_mul_of_nonneg_left h5 h7
    _ ≤ _ := by rw [← h3]; exact h1.trans h4

end OddDimQuantumCones.Fd
