import OddDimQuantumCones.HkKernel

/-!
# The fractional Hölder lemma

Convolution with a kernel of size `x^{-1/2}` at `0` raises the Hölder exponent of a path by `1/2`. The statement is
deterministic; it replaces the use of the Kolmogorov–Chentsov theorem in the proof of Theorem 7.1.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology GMCTilings

namespace OddDimQuantumCones.Hk

variable {k k' : ℝ → ℝ} {C : ℝ}

/-- The splitting: `∫ k(u) (G(u-h) - G(u)) du = ∫_0^h k(u) G(u-h) du + ∫_0^∞ (k(v+h) - k(v)) G(v) dv`. -/
lemma integral_split {G : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (i1 : IntegrableOn (fun u => k u * G (u - h)) (Ioi 0))
    (i2 : IntegrableOn (fun u => k u * G u) (Ioi 0)) :
    IntegrableOn (fun v => (k (v + h) - k v) * G v) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), k u * (G (u - h) - G u) =
      (∫ u in Ioc 0 h, k u * G (u - h)) + ∫ v in Ioi (0 : ℝ), (k (v + h) - k v) * G v := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) h
  have hpre : (fun v : ℝ => v + h) ⁻¹' Ioi h = Ioi 0 := by ext v; simp
  have i1h : IntegrableOn (fun u => k u * G (u - h)) (Ioi h) := i1.mono_set (Ioi_subset_Ioi hh)
  have j1 : IntegrableOn (fun v => k (v + h) * G v) (Ioi 0) := by
    have := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight h)
      (f := fun u => k u * G (u - h)) (s := Ioi h)).2 i1h
    rw [hpre] at this
    simpa [Function.comp_def] using this
  have e1 : ∫ v in Ioi (0 : ℝ), k (v + h) * G v = ∫ u in Ioi h, k u * G (u - h) := by
    have := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight h)
      (fun u => k u * G (u - h)) (Ioi h)
    rw [hpre] at this
    simpa using this
  have e2 : (fun v => (k (v + h) - k v) * G v) = fun v => k (v + h) * G v - k v * G v := by
    ext v; ring
  have e3 : (fun u => k u * (G (u - h) - G u)) = fun u => k u * G (u - h) - k u * G u := by
    ext v; ring
  refine ⟨by rw [e2]; exact j1.sub i2, ?_⟩
  rw [e2, e3, integral_sub i1 i2, integral_sub j1 i2, e1, ← Ioc_union_Ioi_eq_Ioi hh,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (i1.mono_set Ioc_subset_Ioi_self) i1h]
  ring

/-- The first piece, `∫_0^h`. -/
lemma piece_first (hk : SqrtKernel k k' C) {G : ℝ → ℝ} {A δ h : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hG : ∀ v, |v| ≤ 1 → |G v| ≤ A * |v| ^ δ) :
    |∫ u in Ioc 0 h, k u * G (u - h)| ≤ 2 * C * A * h ^ (δ + 1 / 2) := by
  have hC := hk.nonneg
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) (Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hval : ∫ u in Ioc 0 h, u ^ (-(1 / 2) : ℝ) = 2 * h ^ (1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hh.le, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc 0 h))
    (f := fun u => k u * G (u - h)) (hint.const_mul (C * A * h ^ δ))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => by
      have hu0 : 0 < u := hu.1
      have a0 : |u - h| ≤ h := abs_le.2 ⟨by linarith, by linarith [hu.2]⟩
      have a1 := hG (u - h) (a0.trans hh1)
      have a2 : |u - h| ^ δ ≤ h ^ δ := Real.rpow_le_rpow (abs_nonneg _) a0 hδ.le
      rw [Real.norm_eq_abs, abs_mul]
      calc |k u| * |G (u - h)| ≤ (C * u ^ (-(1 / 2) : ℝ)) * (A * h ^ δ) :=
            mul_le_mul (hk.near u hu0 (by linarith [hu.2]))
              (a1.trans (mul_le_mul_of_nonneg_left a2 hA)) (abs_nonneg _) (by positivity)
        _ = _ := by ring))
  rw [Real.norm_eq_abs, integral_const_mul, hval] at hb
  rw [Real.rpow_add hh]
  linarith

/-- The second piece on `(0, h]`. -/
lemma piece_near (hk : SqrtKernel k k' C) {G : ℝ → ℝ} {A δ h : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hG : ∀ v, |v| ≤ 1 → |G v| ≤ A * |v| ^ δ) :
    |∫ v in Ioc 0 h, (k (v + h) - k v) * G v| ≤ 4 * C * A * h ^ (δ + 1 / 2) := by
  have hC := hk.nonneg
  have hint : IntegrableOn (fun u : ℝ => u ^ (δ - 1 / 2)) (Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hval : ∫ u in Ioc 0 h, u ^ (δ - 1 / 2) = h ^ (δ + 1 / 2) / (δ + 1 / 2) := by
    rw [← intervalIntegral.integral_of_le hh.le, integral_rpow (Or.inl (by linarith)),
      show δ - 1 / 2 + 1 = δ + 1 / 2 by ring, Real.zero_rpow (by linarith), sub_zero]
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc 0 h))
    (f := fun v => (k (v + h) - k v) * G v) (hint.const_mul (2 * C * A))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv => by
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := hv.2.trans hh1
      have a1 := hG v (by rwa [abs_of_pos hv0])
      rw [abs_of_pos hv0] at a1
      rw [Real.norm_eq_abs, abs_mul]
      calc |k (v + h) - k v| * |G v| ≤ (2 * C * v ^ (-(1 / 2) : ℝ)) * (A * v ^ δ) :=
            mul_le_mul (hk.abs_incr_le_near hv0 hv1 hh.le hh1) a1 (abs_nonneg _) (by positivity)
        _ = 2 * C * A * (v ^ δ * v ^ (-(1 / 2) : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hv0]; ring_nf))
  rw [Real.norm_eq_abs, integral_const_mul, hval] at hb
  refine hb.trans ?_
  have h0 : 0 ≤ h ^ (δ + 1 / 2) := by positivity
  have h2 : h ^ (δ + 1 / 2) / (δ + 1 / 2) ≤ 2 * h ^ (δ + 1 / 2) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc _ ≤ 2 * C * A * (2 * h ^ (δ + 1 / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The second piece on `(h, 1]`; here `δ < 1/2` is used. -/
lemma piece_mid (hk : SqrtKernel k k' C) {G : ℝ → ℝ} {A δ h : ℝ} (hA : 0 ≤ A) (hδ' : δ < 1 / 2)
    (hh : 0 < h) (hh1 : h ≤ 1) (hG : ∀ v, |v| ≤ 1 → |G v| ≤ A * |v| ^ δ) :
    |∫ v in Ioc h 1, (k (v + h) - k v) * G v| ≤ C * A / (1 / 2 - δ) * h ^ (δ + 1 / 2) := by
  have hC := hk.nonneg
  have hint : IntegrableOn (fun u : ℝ => u ^ (δ - 3 / 2)) (Ioi h) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hh
  have hval : ∫ u in Ioi h, u ^ (δ - 3 / 2) = h ^ (δ - 1 / 2) / (1 / 2 - δ) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hh, show δ - 3 / 2 + 1 = -(1 / 2 - δ) by ring,
      neg_div_neg_eq, neg_sub]
  have hmono : ∫ u in Ioc h 1, u ^ (δ - 3 / 2) ≤ h ^ (δ - 1 / 2) / (1 / 2 - δ) := by
    rw [← hval]
    refine setIntegral_mono_set hint ?_ Ioc_subset_Ioi_self.eventuallyLE
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu =>
      Real.rpow_nonneg (hh.trans hu).le _)
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc h 1))
    (f := fun v => (k (v + h) - k v) * G v)
    ((hint.mono_set Ioc_subset_Ioi_self).const_mul (C * A * h))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv => by
      have hv0 : 0 < v := hh.trans hv.1
      have a1 := hG v (by rw [abs_of_pos hv0]; exact hv.2)
      rw [abs_of_pos hv0] at a1
      rw [Real.norm_eq_abs, abs_mul]
      calc |k (v + h) - k v| * |G v| ≤ (C * v ^ (-(3 / 2) : ℝ) * h) * (A * v ^ δ) :=
            mul_le_mul (hk.abs_incr_le_mid hv0 hv.2 hh.le hh1) a1 (abs_nonneg _) (by positivity)
        _ = C * A * h * (v ^ δ * v ^ (-(3 / 2) : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hv0]; ring_nf))
  rw [Real.norm_eq_abs, integral_const_mul] at hb
  have hp : h * h ^ (δ - 1 / 2) = h ^ (δ + 1 / 2) := by
    rw [show δ + 1 / 2 = 1 + (δ - 1 / 2) by ring, Real.rpow_add hh, Real.rpow_one]
  calc _ ≤ C * A * h * (h ^ (δ - 1 / 2) / (1 / 2 - δ)) :=
        hb.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    _ = C * A / (1 / 2 - δ) * (h * h ^ (δ - 1 / 2)) := by ring
    _ = _ := by rw [hp]

/-- The second piece on `(1, ∞)`. -/
lemma piece_far (hk : SqrtKernel k k' C) {G : ℝ → ℝ} {B h : ℝ} {N : ℕ} (hB : 0 ≤ B)
    (hh : 0 < h) (hG : ∀ v, |G v| ≤ B * (1 + |v|) ^ N) :
    |∫ v in Ioi (1 : ℝ), (k (v + h) - k v) * G v| ≤
      C * B * ((N.factorial : ℝ) * Real.exp 1) * h := by
  have hC := hk.nonneg
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 1) := integrableOn_exp_neg_Ioi 1
  have hval : ∫ u in Ioi (1 : ℝ), Real.exp (-u) ≤ 1 := by
    rw [integral_exp_neg_Ioi]; exact Real.exp_le_one_iff.2 (by norm_num)
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (1 : ℝ)))
    (f := fun v => (k (v + h) - k v) * G v)
    (hint.const_mul (C * B * ((N.factorial : ℝ) * Real.exp 1) * h))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v (hv : 1 < v) => by
      have hv0 : 0 < v := one_pos.trans hv
      have a1 := hG v
      rw [abs_of_pos hv0] at a1
      have a2 := mul_le_mul_of_nonneg_left (one_add_pow_le N hv0.le) hB
      have a3 : Real.exp (-2 * v) * Real.exp v = Real.exp (-v) := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.norm_eq_abs, abs_mul]
      calc |k (v + h) - k v| * |G v| ≤ (C * Real.exp (-2 * v) * h) *
              (B * ((N.factorial : ℝ) * Real.exp 1 * Real.exp v)) :=
            mul_le_mul (hk.abs_incr_le_far hv.le hh.le) (a1.trans a2) (abs_nonneg _) (by positivity)
        _ = C * B * ((N.factorial : ℝ) * Real.exp 1) * h * (Real.exp (-2 * v) * Real.exp v) := by
            ring
        _ = _ := by rw [a3]))
  rw [Real.norm_eq_abs, integral_const_mul] at hb
  exact hb.trans (mul_le_of_le_one_right (by positivity) hval)

/-- **The core estimate**, for `0 < h ≤ 1`, with an explicit constant (uniform in the function `G`). -/
theorem core_le (hk : SqrtKernel k k' C) {G : ℝ → ℝ} (hGc : Continuous G) {A B δ h : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hh : 0 < h) (hh1 : h ≤ 1)
    (hG : ∀ v, |v| ≤ 1 → |G v| ≤ A * |v| ^ δ) (hG' : ∀ v, |G v| ≤ B * (1 + |v|) ^ N) :
    |∫ u in Ioi (0 : ℝ), k u * (G (u - h) - G u)| ≤
      (6 * C * A + C * A / (1 / 2 - δ) + C * B * ((N.factorial : ℝ) * Real.exp 1)) *
        h ^ (δ + 1 / 2) := by
  have hC := hk.nonneg
  have i2 : IntegrableOn (fun u => k u * G u) (Ioi 0) := hk.integrableOn_mul hGc (B := B) (N := N)
    fun u hu => by simpa [abs_of_pos hu] using hG' u
  have i1 : IntegrableOn (fun u => k u * G (u - h)) (Ioi 0) :=
    hk.integrableOn_mul (g := fun u => G (u - h)) (hGc.comp (by fun_prop))
      (B := B * 2 ^ N) (N := N) fun u hu => by
        refine (hG' _).trans ?_
        rw [mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hB
        have : |u - h| ≤ u + h := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
  obtain ⟨j, e⟩ := integral_split hh.le i1 i2
  have e2 : ∫ v in Ioi (0 : ℝ), (k (v + h) - k v) * G v =
      (∫ v in Ioc 0 h, (k (v + h) - k v) * G v) + (∫ v in Ioc h 1, (k (v + h) - k v) * G v) +
        ∫ v in Ioi (1 : ℝ), (k (v + h) - k v) * G v := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (j.mono_set Ioc_subset_Ioi_self)
        (j.mono_set fun x hx => hh.trans hx.1), Ioc_union_Ioc_eq_Ioc hh.le hh1,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (j.mono_set Ioc_subset_Ioi_self) (j.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have p1 := piece_first hk hA hδ hh hh1 hG
  have p2 := piece_near hk hA hδ hh hh1 hG
  have p3 := piece_mid hk hA hδ' hh hh1 hG
  have p4 := piece_far hk hB hh hG'
  have p5 : h ≤ h ^ (δ + 1 / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh hh1 (show δ + 1 / 2 ≤ 1 by linarith)
  have p6 := mul_le_mul_of_nonneg_left p5
    (show 0 ≤ C * B * ((N.factorial : ℝ) * Real.exp 1) by positivity)
  rw [e, e2]
  refine (abs_add_le _ _).trans ?_
  have q1 := abs_add_le ((∫ v in Ioc 0 h, (k (v + h) - k v) * G v) +
    ∫ v in Ioc h 1, (k (v + h) - k v) * G v) (∫ v in Ioi (1 : ℝ), (k (v + h) - k v) * G v)
  have q2 := abs_add_le (∫ v in Ioc 0 h, (k (v + h) - k v) * G v)
    (∫ v in Ioc h 1, (k (v + h) - k v) * G v)
  linarith

end OddDimQuantumCones.Hk
