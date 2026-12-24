import OddDimQuantumCones.HkHolder

/-!
# The fractional Hölder lemma: final statements

`holder_kernelConv` is the estimate for one Hölder exponent; `holder_kernelConv_all` is the form used for
Theorem 7.1 (every exponent `α < 1`), and `holder_kernelIncr_all` the same for `∫ k(u) (ω(t-u) - ω(-u)) du` (the form of `Sd`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology GMCTilings

namespace OddDimQuantumCones.Hk

variable {k k' : ℝ → ℝ} {C : ℝ} {ω : ℝ → ℝ}

/-- Assembling a `SqrtKernel` from bounds with separate constants. -/
lemma exists_sqrtKernel (hd : ∀ x, 0 < x → HasDerivAt k (k' x) x)
    (h1 : ∃ C, ∀ x, 0 < x → x ≤ 2 → |k x| ≤ C * x ^ (-(1 / 2) : ℝ))
    (h2 : ∃ C, ∀ x, 0 < x → x ≤ 2 → |k' x| ≤ C * x ^ (-(3 / 2) : ℝ))
    (h3 : ∃ C, ∀ x, 1 ≤ x → |k x| ≤ C * Real.exp (-2 * x))
    (h4 : ∃ C, ∀ x, 1 ≤ x → |k' x| ≤ C * Real.exp (-2 * x)) : ∃ C, SqrtKernel k k' C := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  obtain ⟨C₃, h3⟩ := h3
  obtain ⟨C₄, h4⟩ := h4
  have e1 : C₁ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_left _ _).trans (le_max_left _ _)
  have e2 : C₂ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_right _ _).trans (le_max_left _ _)
  have e3 : C₃ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_left _ _).trans (le_max_right _ _)
  have e4 : C₄ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨_, hd,
    fun x hx hx2 => (h1 x hx hx2).trans (mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg hx.le _)),
    fun x hx hx2 => (h2 x hx hx2).trans (mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg hx.le _)),
    fun x hx => (h3 x hx).trans (mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le),
    fun x hx => (h4 x hx).trans (mul_le_mul_of_nonneg_right e4 (Real.exp_pos _).le)⟩

/-- The integral defining the convolution converges. -/
lemma integrableOn_kernel_path (hk : SqrtKernel k k' C) (hc : Continuous ω) (hp : PolyGrowth ω)
    (t : ℝ) : IntegrableOn (fun u => k u * ω (t - u)) (Ioi 0) := by
  obtain ⟨D, N, hD⟩ := hp.exists_bound_shift t
  exact hk.integrableOn_mul (hc.comp (by fun_prop)) hD

lemma integral_sub_path (hk : SqrtKernel k k' C) (hc : Continuous ω) (hp : PolyGrowth ω) (s t : ℝ) :
    ∫ u in Ioi (0 : ℝ), k u * (ω (t - u) - ω (s - u)) =
      (∫ u in Ioi (0 : ℝ), k u * ω (t - u)) - ∫ u in Ioi (0 : ℝ), k u * ω (s - u) := by
  rw [← integral_sub (integrableOn_kernel_path hk hc hp t) (integrableOn_kernel_path hk hc hp s)]
  simp only [mul_sub]

/-- Polynomial growth, uniformly for base points in `[-T, T]`. -/
lemma poly_shift {D T s v : ℝ} {N : ℕ} (hD0 : 0 ≤ D) (hD : ∀ t, |ω t| ≤ D * (1 + |t|) ^ N)
    (hs : |s| ≤ T) : |ω (s - v)| ≤ D * (1 + T) ^ N * (1 + |v|) ^ N := by
  have hT : 0 ≤ T := (abs_nonneg _).trans hs
  refine (hD _).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hD0
  have h1 := abs_sub s v
  nlinarith [mul_nonneg hT (abs_nonneg v)]

/-- **Fractional Hölder lemma.** If `k` is a `SqrtKernel` and `ω` is continuous with polynomial growth and `δ`-Hölder on
`[-T-2, T+2]`, `0 < δ < 1/2`, then the convolution with `k` is `(δ + 1/2)`-Hölder on `[-T, T]`. -/
theorem holder_kernelConv (hk : SqrtKernel k k' C) (hc : Continuous ω) (hp : PolyGrowth ω) {T δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hH : ∃ A : ℝ, ∀ s ∈ Icc (-T - 2) (T + 2), ∀ t ∈ Icc (-T - 2) (T + 2),
      |ω s - ω t| ≤ A * |s - t| ^ δ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |∫ u in Ioi (0 : ℝ), k u * (ω (t - u) - ω (s - u))| ≤ C' * |t - s| ^ (δ + 1 / 2) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, fun s hs => absurd (hs.1.trans hs.2) (by linarith)⟩
  obtain ⟨A₀, hA₀⟩ := hH
  obtain ⟨D, N, hD⟩ := hp
  have hC := hk.nonneg
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  obtain ⟨M, hM0, hM⟩ := hk.exists_integral_le N
  set A : ℝ := |A₀|
  set B : ℝ := 2 * (D * (1 + T) ^ N)
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := by positivity
  have hδ2 : 0 < 1 / 2 - δ := by linarith [hδ.2]
  set K : ℝ := 6 * C * A + C * A / (1 / 2 - δ) + C * B * ((N.factorial : ℝ) * Real.exp 1)
  have hK : 0 ≤ K := by positivity
  -- the case `s < t`
  have key : ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, s < t →
      |∫ u in Ioi (0 : ℝ), k u * (ω (t - u) - ω (s - u))| ≤
        (K + M * B) * |t - s| ^ (δ + 1 / 2) := by
    intro s hs t ht hst
    have hsT : |s| ≤ T := abs_le.2 hs
    have htT : |t| ≤ T := abs_le.2 ht
    have hh : 0 < t - s := by linarith
    rw [abs_of_pos hh]
    have hpos : 0 ≤ (t - s) ^ (δ + 1 / 2) := by positivity
    rcases le_total (t - s) 1 with h1 | h1
    · have h := core_le hk (G := fun v => ω (s - v) - ω s)
        ((hc.comp (by fun_prop)).sub continuous_const) (N := N) hA hB hδ.1 hδ.2 hh h1
        (fun v hv => by
          have hv' := abs_le.1 hv
          have h2 := hA₀ (s - v) ⟨by linarith [hs.1], by linarith [hs.2]⟩ s
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [show s - v - s = -v by ring, abs_neg] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (fun v => by
          have h2 := poly_shift (v := v) hD0 hD hsT
          have h3 := poly_shift (v := 0) hD0 hD hsT
          have h4 : (1 : ℝ) ≤ (1 + |v|) ^ N := one_le_pow₀ (by linarith [abs_nonneg v])
          have h5 : 0 ≤ D * (1 + T) ^ N := by positivity
          have h6 := abs_sub (ω (s - v)) (ω s)
          simp only [sub_zero, abs_zero, add_zero, one_pow, mul_one] at h3
          have h7 := le_mul_of_one_le_right h5 h4
          simp only [B]
          linarith)
      have he : ∫ u in Ioi (0 : ℝ), k u * (ω (t - u) - ω (s - u)) =
          ∫ u in Ioi (0 : ℝ), k u * ((fun v => ω (s - v) - ω s) (u - (t - s)) -
            (fun v => ω (s - v) - ω s) u) := by
        congr 1
        ext u
        simp only [show s - (u - (t - s)) = t - u by ring]
        ring
      rw [he]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hpos)
      have : 0 ≤ M * B := by positivity
      linarith
    · have h := hM (fun u => ω (t - u) - ω (s - u)) B hB fun u hu => by
        have h2 := poly_shift (v := u) hD0 hD hsT
        have h3 := poly_shift (v := u) hD0 hD htT
        rw [abs_of_pos hu] at h2 h3
        have h6 := abs_sub (ω (t - u)) (ω (s - u))
        simp only [B]
        linarith
      have h8 : 1 ≤ (t - s) ^ (δ + 1 / 2) := Real.one_le_rpow h1 (by linarith [hδ.1])
      have h9 : 0 ≤ M * B := by positivity
      calc _ ≤ M * B := h
        _ ≤ K + M * B := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h8
  refine ⟨K + M * B, by positivity, fun s hs t ht => ?_⟩
  rcases lt_trichotomy s t with h | h | h
  · exact key s hs t ht h
  · subst h
    simp only [sub_self, mul_zero, integral_zero, abs_zero]
    positivity
  · have h2 := key t ht s hs h
    have e : ∫ u in Ioi (0 : ℝ), k u * (ω (t - u) - ω (s - u)) =
        -∫ u in Ioi (0 : ℝ), k u * (ω (s - u) - ω (t - u)) := by
      rw [← integral_neg]
      congr 1
      ext u
      ring
    rw [e, abs_neg, abs_sub_comm t s]
    exact h2

/-- Lowering a Hölder exponent on `[-T, T]`. -/
lemma holder_lower {F : ℝ → ℝ} {T α β C' : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hC' : 0 ≤ C')
    (h : ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |F s - F t| ≤ C' * |s - t| ^ β) :
    ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |F s - F t| ≤ C' * (2 * T) ^ (β - α) * |s - t| ^ α := by
  intro s hs t ht
  refine (h s hs t ht).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC'
  have h1 : |s - t| ≤ 2 * T :=
    abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rcases eq_or_lt_of_le (abs_nonneg (s - t)) with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hα.ne', mul_zero]
  · calc |s - t| ^ β = |s - t| ^ (β - α) * |s - t| ^ α := by
          rw [← Real.rpow_add h0]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h0.le h1 (by linarith)) (by positivity)

/-- **Every exponent `α < 1`**, for a path which is locally `δ`-Hölder for all `δ < 1/2` (the conclusion of
`LBMHigherDim.IsBMPath.ae_holder'`). -/
theorem holder_kernelConv_all (hk : SqrtKernel k k' C) (hc : Continuous ω) (hp : PolyGrowth ω)
    (hH : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ A : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |ω s - ω t| ≤ A * |s - t| ^ δ) :
    ∀ α ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C' : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |(∫ u in Ioi (0 : ℝ), k u * ω (s - u)) - ∫ u in Ioi (0 : ℝ), k u * ω (t - u)| ≤
        C' * |s - t| ^ α := by
  intro α hα T
  -- `δ = α / 2 ∈ (0, 1/2)` and `α ≤ δ + 1/2`
  have hδ : α / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨A, hA⟩ := hH (α / 2) hδ (T + 2)
  obtain ⟨C', hC'0, hC'⟩ := holder_kernelConv hk hc hp (T := T) hδ
    ⟨A, by rw [show -T - 2 = -(T + 2) by ring]; exact hA⟩
  refine ⟨_, holder_lower (F := fun t => ∫ u in Ioi (0 : ℝ), k u * ω (t - u)) hα.1
    (show α ≤ α / 2 + 1 / 2 by linarith [hα.2]) hC'0 fun s hs t ht => ?_⟩
  have h := hC' t ht s hs
  rwa [integral_sub_path hk hc hp t s] at h

/-- The same for `t ↦ ∫ k(u) (ω(t-u) - ω(-u)) du`, the form of `GMCTilings.Sd`. -/
theorem holder_kernelIncr_all (hk : SqrtKernel k k' C) (hc : Continuous ω) (hp : PolyGrowth ω)
    (hH : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ A : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |ω s - ω t| ≤ A * |s - t| ^ δ) :
    ∀ α ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C' : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |(∫ u in Ioi (0 : ℝ), k u * (ω (s - u) - ω (-u))) -
          ∫ u in Ioi (0 : ℝ), k u * (ω (t - u) - ω (-u))| ≤ C' * |s - t| ^ α := by
  intro α hα T
  obtain ⟨C', hC'⟩ := holder_kernelConv_all hk hc hp hH α hα T
  refine ⟨C', fun s hs t ht => ?_⟩
  have e : ∀ r : ℝ, ∫ u in Ioi (0 : ℝ), k u * (ω (r - u) - ω (-u)) =
      (∫ u in Ioi (0 : ℝ), k u * ω (r - u)) - ∫ u in Ioi (0 : ℝ), k u * ω (0 - u) := fun r => by
    simpa only [zero_sub] using integral_sub_path hk hc hp 0 r
  rw [e s, e t, sub_sub_sub_cancel_right]
  exact hC' s hs t ht

/-- The hypotheses are satisfiable: `k(x) = x^{-1/2} e^{-2x}` is a `SqrtKernel`. -/
theorem sqrtKernel_example :
    SqrtKernel (fun x => x ^ (-(1 / 2) : ℝ) * Real.exp (-2 * x))
      (fun x => -(1 / 2) * x ^ (-(3 / 2) : ℝ) * Real.exp (-2 * x) +
        x ^ (-(1 / 2) : ℝ) * (Real.exp (-2 * x) * -2)) 5 := by
  have hb : ∀ x : ℝ, 0 < x → |-(1 / 2) * x ^ (-(3 / 2) : ℝ) * Real.exp (-2 * x) +
        x ^ (-(1 / 2) : ℝ) * (Real.exp (-2 * x) * -2)| =
      (1 / 2 + 2 * x) * x ^ (-(3 / 2) : ℝ) * Real.exp (-2 * x) := fun x hx => by
    have h1 : x ^ (-(1 / 2) : ℝ) = x * x ^ (-(3 / 2) : ℝ) := by
      rw [show (-(1 / 2) : ℝ) = 1 + -(3 / 2) by norm_num, Real.rpow_add hx, Real.rpow_one]
    rw [h1, show -(1 / 2) * x ^ (-(3 / 2) : ℝ) * Real.exp (-2 * x) +
        x * x ^ (-(3 / 2) : ℝ) * (Real.exp (-2 * x) * -2) =
      -((1 / 2 + 2 * x) * x ^ (-(3 / 2) : ℝ) * Real.exp (-2 * x)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  refine ⟨fun x hx => ?_, fun x hx _ => ?_, fun x hx hx2 => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2)) (Or.inl hx.ne')
    rw [show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num] at h1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * x) * -2) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
    exact h1.mul h2
  · have h0 : 0 ≤ x ^ (-(1 / 2) : ℝ) := by positivity
    have h1 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have h0 : 0 ≤ x ^ (-(3 / 2) : ℝ) := by positivity
    have h1 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hb x hx]
    calc _ ≤ (1 / 2 + 2 * x) * x ^ (-(3 / 2) : ℝ) := mul_le_of_le_one_right (by positivity) h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h0
  · have h0 : 0 < x := by linarith
    have h1 : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have h0 : 0 < x := by linarith
    have h1 : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have h2 : x ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have h3 : x * x ^ (-(3 / 2) : ℝ) = x ^ (-(1 / 2) : ℝ) := by
      rw [show (-(1 / 2) : ℝ) = 1 + -(3 / 2) by norm_num, Real.rpow_add h0, Real.rpow_one]
    rw [hb x h0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc _ = 1 / 2 * x ^ (-(3 / 2) : ℝ) + 2 * (x * x ^ (-(3 / 2) : ℝ)) := by ring
      _ ≤ 5 := by rw [h3]; linarith

end OddDimQuantumCones.Hk
