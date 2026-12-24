import GMCTilings.Field.MovingAverage

/-!
# Kernels with an inverse square-root singularity

`SqrtKernel k k' C` collects the properties of the kernel `k = q_d^{(m-1)}`, `d = 2m + 1`, which the proof of Theorem 7.1 uses:
`|k(x)| ≤ C x^{-1/2}` and `|k'(x)| ≤ C x^{-3/2}` on `(0, 2]`, and exponential decay of both. We derive integrability against
polynomially growing functions and the bounds for the increments `k (v + h) - k v`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Hk

/-- A differentiable kernel `k` on `(0, ∞)` with an inverse square-root singularity at `0` and exponential decay, with the
corresponding bounds for its derivative `k'`. -/
structure SqrtKernel (k k' : ℝ → ℝ) (C : ℝ) : Prop where
  deriv : ∀ x, 0 < x → HasDerivAt k (k' x) x
  near : ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2) : ℝ)
  near' : ∀ x, 0 < x → x ≤ 2 → |k' x| ≤ C * x ^ (-(3 / 2) : ℝ)
  far : ∀ x, 1 ≤ x → |k x| ≤ C * Real.exp (-2 * x)
  far' : ∀ x, 1 ≤ x → |k' x| ≤ C * Real.exp (-2 * x)

/-- The dominating function `u^{-1/2} e^{-u}`. -/
def dom (u : ℝ) : ℝ := u ^ (-(1 / 2) : ℝ) * Real.exp (-u)

lemma integrableOn_dom : IntegrableOn dom (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := 1)
    (by norm_num) one_pos one_pos
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [dom]

lemma dom_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ dom u := by unfold dom; positivity

lemma integral_dom_nonneg : 0 ≤ ∫ u in Ioi (0 : ℝ), dom u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu => dom_nonneg hu

/-- Polynomials against the exponential. -/
lemma one_add_pow_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ N ≤ (N.factorial : ℝ) * Real.exp 1 * Real.exp u := by
  have h := Real.pow_div_factorial_le_exp (1 + u) (by linarith) N
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h
  linarith

namespace SqrtKernel

variable {k k' : ℝ → ℝ} {C : ℝ}

lemma nonneg (hk : SqrtKernel k k' C) : 0 ≤ C := by
  have h := (abs_nonneg _).trans (hk.near 1 one_pos one_le_two)
  simpa using h

lemma continuousOn (hk : SqrtKernel k k' C) : ContinuousOn k (Ioi 0) :=
  fun x hx => (hk.deriv x hx).continuousAt.continuousWithinAt

lemma aestronglyMeasurable (hk : SqrtKernel k k' C) :
    AEStronglyMeasurable k (volume.restrict (Ioi 0)) :=
  hk.continuousOn.aestronglyMeasurable measurableSet_Ioi

/-- Domination of `|k u| (1 + u)^N` by a multiple of `u^{-1/2} e^{-u}`. -/
lemma exists_dom (hk : SqrtKernel k k' C) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, 0 < u → |k u| * (1 + u) ^ N ≤ M * dom u := by
  have hC := hk.nonneg
  refine ⟨C * 2 ^ N * Real.exp 1 + C * (((N + 1).factorial : ℝ) * Real.exp 1), by positivity, ?_⟩
  intro u hu
  have hd := dom_nonneg hu
  rcases le_total u 1 with h1 | h1
  · have a1 : (1 + u) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have a2 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-u) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have a3 : 0 ≤ u ^ (-(1 / 2) : ℝ) := by positivity
    calc |k u| * (1 + u) ^ N ≤ (C * u ^ (-(1 / 2) : ℝ)) * 2 ^ N :=
          mul_le_mul (hk.near u hu (by linarith)) a1 (by positivity) (by positivity)
      _ ≤ (C * u ^ (-(1 / 2) : ℝ)) * 2 ^ N * (Real.exp 1 * Real.exp (-u)) :=
          le_mul_of_one_le_right (by positivity) a2
      _ = C * 2 ^ N * Real.exp 1 * dom u := by unfold dom; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          have : 0 ≤ C * (((N + 1).factorial : ℝ) * Real.exp 1) := by positivity
          linarith
  · have b1 := one_add_pow_le (N + 1) hu.le
    have b2 : (1 : ℝ) ≤ u ^ (-(1 / 2) : ℝ) * (1 + u) := by
      have h3 : u ^ (1 / 2 : ℝ) ≤ u := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      have h4 : u ^ (-(1 / 2) : ℝ) * u ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hu]; simp
      calc (1 : ℝ) = u ^ (-(1 / 2) : ℝ) * u ^ (1 / 2 : ℝ) := h4.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b3 : (1 + u) ^ N ≤ u ^ (-(1 / 2) : ℝ) * (1 + u) ^ (N + 1) := by
      rw [pow_succ]
      calc (1 + u) ^ N ≤ (1 + u) ^ N * (u ^ (-(1 / 2) : ℝ) * (1 + u)) :=
            le_mul_of_one_le_right (by positivity) b2
        _ = _ := by ring
    have b4 : Real.exp (-2 * u) * Real.exp u = Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    calc |k u| * (1 + u) ^ N
        ≤ (C * Real.exp (-2 * u)) * (u ^ (-(1 / 2) : ℝ) *
            (((N + 1).factorial : ℝ) * Real.exp 1 * Real.exp u)) :=
          mul_le_mul (hk.far u h1) (b3.trans (mul_le_mul_of_nonneg_left b1 (by positivity)))
            (by positivity) (by positivity)
      _ = C * (((N + 1).factorial : ℝ) * Real.exp 1) *
            (u ^ (-(1 / 2) : ℝ) * (Real.exp (-2 * u) * Real.exp u)) := by ring
      _ = C * (((N + 1).factorial : ℝ) * Real.exp 1) * dom u := by rw [b4]; rfl
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          have : 0 ≤ C * 2 ^ N * Real.exp 1 := by positivity
          linarith

/-- Integrability of the kernel against a continuous function of polynomial growth on `(0, ∞)`. -/
lemma integrableOn_mul (hk : SqrtKernel k k' C) {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} {N : ℕ}
    (hB : ∀ u, 0 < u → |g u| ≤ B * (1 + u) ^ N) : IntegrableOn (fun u => k u * g u) (Ioi 0) := by
  obtain ⟨M, hM0, hM⟩ := hk.exists_dom N
  refine Integrable.mono' (integrableOn_dom.const_mul (|B| * M))
    (hk.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 0 < u) => ?_)
  have h0 : (0 : ℝ) ≤ (1 + u) ^ N := by positivity
  rw [Real.norm_eq_abs, abs_mul]
  calc |k u| * |g u| ≤ |k u| * (|B| * (1 + u) ^ N) :=
        mul_le_mul_of_nonneg_left ((hB u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self B) h0))
          (abs_nonneg _)
    _ = |B| * (|k u| * (1 + u) ^ N) := by ring
    _ ≤ |B| * (M * dom u) := mul_le_mul_of_nonneg_left (hM u hu) (abs_nonneg _)
    _ = _ := by ring

/-- The corresponding bound for the integral, uniform in the function. -/
lemma exists_integral_le (hk : SqrtKernel k k' C) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : ℝ → ℝ) (B : ℝ), 0 ≤ B → (∀ u, 0 < u → |g u| ≤ B * (1 + u) ^ N) →
      |∫ u in Ioi (0 : ℝ), k u * g u| ≤ M * B := by
  obtain ⟨M, hM0, hM⟩ := hk.exists_dom N
  refine ⟨M * ∫ u in Ioi (0 : ℝ), dom u, mul_nonneg hM0 integral_dom_nonneg, fun g B hB0 hB => ?_⟩
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun u => k u * g u) (integrableOn_dom.const_mul (B * M))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 0 < u) => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |k u| * |g u| ≤ |k u| * (B * (1 + u) ^ N) :=
            mul_le_mul_of_nonneg_left (hB u hu) (abs_nonneg _)
        _ = B * (|k u| * (1 + u) ^ N) := by ring
        _ ≤ B * (M * dom u) := mul_le_mul_of_nonneg_left (hM u hu) hB0
        _ = _ := by ring))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  linarith

/-- Mean value theorem on `[v, v + h]`. -/
lemma abs_incr_le (hk : SqrtKernel k k' C) {v h D : ℝ} (hv : 0 < v) (hh : 0 ≤ h)
    (hD : ∀ x ∈ Icc v (v + h), |k' x| ≤ D) : |k (v + h) - k v| ≤ D * h := by
  have h1 := (convex_Icc v (v + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := k) (f' := k')
    (C := D) (fun x hx => (hk.deriv x (hv.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hD x hx)
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  simpa [Real.norm_eq_abs, abs_of_nonneg hh] using h1

lemma abs_incr_le_near (hk : SqrtKernel k k' C) {v h : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hh : 0 ≤ h)
    (hh1 : h ≤ 1) : |k (v + h) - k v| ≤ 2 * C * v ^ (-(1 / 2) : ℝ) := by
  have h1 := hk.near (v + h) (by linarith) (by linarith)
  have h2 := hk.near v hv (by linarith)
  have h3 : (v + h) ^ (-(1 / 2) : ℝ) ≤ v ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hv (by linarith) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h3 hk.nonneg
  have h5 := abs_sub (k (v + h)) (k v)
  linarith

lemma abs_incr_le_mid (hk : SqrtKernel k k' C) {v h : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hh : 0 ≤ h)
    (hh1 : h ≤ 1) : |k (v + h) - k v| ≤ C * v ^ (-(3 / 2) : ℝ) * h :=
  hk.abs_incr_le hv hh fun x hx => (hk.near' x (hv.trans_le hx.1) (by linarith [hx.2])).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv hx.1 (by norm_num)) hk.nonneg)

lemma abs_incr_le_far (hk : SqrtKernel k k' C) {v h : ℝ} (hv1 : 1 ≤ v) (hh : 0 ≤ h) :
    |k (v + h) - k v| ≤ C * Real.exp (-2 * v) * h :=
  hk.abs_incr_le (by linarith) hh fun x hx => (hk.far' x (hv1.trans hx.1)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hx.1])) hk.nonneg)

end SqrtKernel

end OddDimQuantumCones.Hk
