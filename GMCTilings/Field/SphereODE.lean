import GMCTilings.Field.SphereStein

/-!
# The linear ODE of the sphere-average variance (the analytic half of (I1), field side)

`Φ(τ) = τ + 2 c_d - 2 ∫ F₁(e^{-τ} u) dσ(u)` is the variance of `h_{e^{-τ}}(0) - h_1(0)`
(`HigherDimLQGMetric.IsWholeSpaceLGF.variance_sphereAvg_sub_eq`). With `r = e^{-t}`, `X = u_{i}`, `D = 1 + r² - 2rX`, for `t > 0`:
`Φ'(t) = Ψ(t) := E[(1-r²)/D]` and `sinh t · Ψ'(t) = (d-2) (cosh t · Ψ(t) - sinh t)`, by Stein's identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Radiality of the potential -/

lemma sphPot_isometry (hd : 1 ≤ d) (L : Rd d ≃ₗᵢ[ℝ] Rd d) (x : Rd d) :
    sphPot d (L x) = sphPot d x := by
  show ∫ y, -Real.log ‖L x - y‖ ∂(unitSphereProb d) = ∫ y, -Real.log ‖x - y‖ ∂(unitSphereProb d)
  rw [← integral_comp_isometry hd L (fun y => -Real.log ‖L x - y‖)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← map_sub, L.norm_map]

/-- `F₁` is radial. -/
lemma sphPot_eq_of_norm_eq (hd : 1 ≤ d) {x y : Rd d} (h : ‖x‖ = ‖y‖) :
    sphPot d x = sphPot d y := by
  have hr := Submodule.reflection_sub h
  rw [← hr]
  exact (sphPot_isometry hd _ x).symm

lemma norm_smul_coordE {r : ℝ} (hr : 0 ≤ r) (i : Fin d) : ‖r • coordE i‖ = r := by
  rw [norm_smul, norm_coordE, mul_one, Real.norm_of_nonneg hr]

lemma integral_sphPot_smul (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) (i : Fin d) :
    ∫ u, sphPot d (r • u) ∂(unitSphereProb d) = sphPot d (r • coordE i) := by
  have := isProbabilityMeasure_unitSphereProb hd
  have : ∀ᵐ u ∂(unitSphereProb d), sphPot d (r • u) = sphPot d (r • coordE i) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    refine sphPot_eq_of_norm_eq hd ?_
    rw [norm_smul_coordE hr, norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
  rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]

lemma sphEnergy_eq (hd : 1 ≤ d) (i : Fin d) : sphEnergy d = sphPot d (coordE i) := by
  have := integral_sphPot_smul hd (r := 1) zero_le_one i
  simpa [sphEnergy] using this

/-! ### Reduction to a coordinate -/

/-- `D = 1 + r² - 2 r x`. -/
noncomputable def Dr (r x : ℝ) : ℝ := 1 + r ^ 2 - 2 * r * x

lemma measurable_Dr (r : ℝ) : Measurable (Dr r) := by unfold Dr; fun_prop

lemma Dr_lower {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Icc (-1 : ℝ) 1) : (1 - r) ^ 2 ≤ Dr r x := by
  unfold Dr; nlinarith [hx.2]

lemma ae_coord_mem_Icc (i : Fin d) : ∀ᵐ u ∂(unitSphereProb d), u i ∈ Icc (-1 : ℝ) 1 := by
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
  have := abs_real_inner_le_norm (coordE i) u
  rw [inner_coordE, norm_coordE, hu, one_mul] at this
  exact abs_le.1 this

lemma norm_sub_sq_coord {r : ℝ} (i : Fin d) {y : Rd d} (hy : ‖y‖ = 1) :
    ‖r • coordE i - y‖ ^ 2 = Dr r (y i) := by
  rw [norm_sub_sq_real, norm_smul, norm_coordE, hy, inner_smul_left, inner_coordE]
  simp only [mul_one, Real.norm_eq_abs, sq_abs, conj_trivial, one_pow, Dr]
  ring

lemma sphPot_smul_coord (i : Fin d) (r : ℝ) :
    sphPot d (r • coordE i) = -(1 / 2) * ∫ y, Real.log (Dr r (y i)) ∂(unitSphereProb d) := by
  rw [← integral_const_mul]
  show ∫ y, -Real.log ‖r • coordE i - y‖ ∂(unitSphereProb d) = _
  refine integral_congr_ae ?_
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with y hy
  rw [← norm_sub_sq_coord i hy, Real.log_pow]
  push_cast
  ring

/-- Integrability of a bounded function of a coordinate. -/
lemma integrable_coord (hd : 1 ≤ d) (i : Fin d) {F : ℝ → ℝ} (hm : Measurable F) {C : ℝ}
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |F x| ≤ C) :
    Integrable (fun u : Rd d => F (u i)) (unitSphereProb d) := by
  have := isProbabilityMeasure_unitSphereProb hd
  refine Integrable.mono' (integrable_const C) (hm.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_coord_mem_Icc i] with u hu using hb _ hu

/-- Differentiation under the sphere integral. -/
lemma hasDerivAt_integral_coord (hd : 1 ≤ d) (i : Fin d) {G G' : ℝ → ℝ → ℝ} {t₀ a C : ℝ}
    (ht : a < t₀) (hGm : ∀ t, Measurable (G t)) (hGm' : ∀ t, Measurable (G' t))
    (hc : ContinuousOn (G t₀) (Icc (-1) 1)) (hb : ∀ t, a < t → ∀ x ∈ Icc (-1 : ℝ) 1, |G' t x| ≤ C)
    (hder : ∀ t, a < t → ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => G t x) (G' t x) t) :
    HasDerivAt (fun t => ∫ u : Rd d, G t (u i) ∂(unitSphereProb d))
      (∫ u : Rd d, G' t₀ (u i) ∂(unitSphereProb d)) t₀ := by
  have := isProbabilityMeasure_unitSphereProb hd
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hmc : Measurable fun u : Rd d => u i := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitSphereProb d)
    (F := fun t u => G t (u i)) (F' := fun t u => G' t (u i)) (x₀ := t₀) (s := Ioi a)
    (bound := fun _ => C) (Ioi_mem_nhds ht)
    (Eventually.of_forall fun t => ((hGm t).comp hmc).aestronglyMeasurable)
    (integrable_coord hd i (hGm t₀) fun x hx => hC₀ x hx)
    ((hGm' t₀).comp hmc).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_coord_mem_Icc i] with u hu t ht'
    exact hb t ht' _ hu
  · filter_upwards [ae_coord_mem_Icc i] with u hu t ht'
    exact hder t ht' _ hu

/-! ### The Stein relation for `1/D` -/

/-- `P(r) = E[1/D]`. -/
noncomputable def sphP (d : ℕ) (i : Fin d) (r : ℝ) : ℝ := ∫ u : Rd d, (Dr r (u i))⁻¹ ∂(unitSphereProb d)

/-- `P₂(r) = E[1/D²]`. -/
noncomputable def sphP2 (d : ℕ) (i : Fin d) (r : ℝ) : ℝ :=
  ∫ u : Rd d, ((Dr r (u i))⁻¹) ^ 2 ∂(unitSphereProb d)

lemma Dr_pos {r x : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < Dr r x :=
  lt_of_lt_of_le (by have : 0 < 1 - r := by linarith
                     positivity) (Dr_lower hr hx)

lemma inv_Dr_le {r x : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (Dr r x)⁻¹ ≤ ((1 - r) ^ 2)⁻¹ := by
  have : 0 < 1 - r := by linarith
  exact inv_anti₀ (by positivity) (Dr_lower hr hx)

/-- The Stein relation: `(d-1)((1+r²)P - 1) = -1 + 2(1+r²)P - (1-r²)²P₂`. -/
lemma stein_Dr (i : Fin d) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ((d : ℝ) - 1) * ((1 + r ^ 2) * sphP d i r - 1) =
      -1 + 2 * (1 + r ^ 2) * sphP d i r - (1 - r ^ 2) ^ 2 * sphP2 d i r := by
  have hd : 1 ≤ d := i.pos
  have := isProbabilityMeasure_unitSphereProb hd
  set δ : ℝ := ((1 - r) ^ 2)⁻¹ with hδ
  have hδ0 : 0 < δ := by
    have : 0 < 1 - r := by linarith
    positivity
  have hb1 : ∀ x ∈ Icc (-1 : ℝ) 1, |(Dr r x)⁻¹| ≤ δ := fun x hx => by
    rw [abs_of_pos (inv_pos.2 (Dr_pos hr.le hr1 hx))]; exact inv_Dr_le hr.le hr1 hx
  have hb2 : ∀ x ∈ Icc (-1 : ℝ) 1, |((Dr r x)⁻¹) ^ 2| ≤ δ ^ 2 := fun x hx => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 x hx) 2
  have hm1 : Measurable fun x => (Dr r x)⁻¹ := (measurable_Dr r).inv
  have hm2 : Measurable fun x => ((Dr r x)⁻¹) ^ 2 := hm1.pow_const 2
  have iP := integrable_coord hd i hm1 hb1
  have iP2 := integrable_coord hd i hm2 hb2
  -- Stein with `g = 1/D`, `g' = 2r/D²`
  have hS := stein_coord (d := d) i (g := fun x => (Dr r x)⁻¹)
    (g' := fun x => 2 * r * ((Dr r x)⁻¹) ^ 2) hm1 (hm2.const_mul _)
    (C := δ + 2 * r * δ ^ 2)
    (fun x hx => (hb1 x hx).trans (by nlinarith [sq_nonneg δ]))
    (fun x hx => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
      have := mul_le_mul_of_nonneg_left (hb2 x hx) (by positivity : 0 ≤ 2 * r)
      linarith)
    (fun x hx => by
      have hD : HasDerivAt (Dr r) (-(2 * r)) x := by
        unfold Dr
        have := ((hasDerivAt_id x).const_mul (2 * r)).const_sub (1 + r ^ 2)
        simpa using this
      have hne := (Dr_pos hr.le hr1 hx).ne'
      have h2 : HasDerivAt (fun x => (Dr r x)⁻¹) (-(-(2 * r)) / (Dr r x) ^ 2) x := hD.fun_inv hne
      refine h2.congr_deriv ?_
      field_simp)
  have e1 : ∫ u : Rd d, u i * (Dr r (u i))⁻¹ ∂(unitSphereProb d) =
      ((1 + r ^ 2) * sphP d i r - 1) / (2 * r) := by
    have : ∀ᵐ u : Rd d ∂(unitSphereProb d), u i * (Dr r (u i))⁻¹ =
        ((1 + r ^ 2) / (2 * r)) * (Dr r (u i))⁻¹ - 1 / (2 * r) := by
      filter_upwards [ae_coord_mem_Icc i] with u hu
      have hne := (Dr_pos hr.le hr1 hu).ne'
      field_simp
      unfold Dr
      ring
    rw [integral_congr_ae this, integral_sub (iP.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    unfold sphP
    field_simp
  have e2 : ∫ u : Rd d, (1 - u i ^ 2) * (2 * r * ((Dr r (u i))⁻¹) ^ 2) ∂(unitSphereProb d) =
      (-1 + 2 * (1 + r ^ 2) * sphP d i r - (1 - r ^ 2) ^ 2 * sphP2 d i r) / (2 * r) := by
    have : ∀ᵐ u : Rd d ∂(unitSphereProb d), (1 - u i ^ 2) * (2 * r * ((Dr r (u i))⁻¹) ^ 2) =
        (2 * (1 + r ^ 2) / (2 * r)) * (Dr r (u i))⁻¹ - ((1 - r ^ 2) ^ 2 / (2 * r)) * ((Dr r (u i))⁻¹) ^ 2
          - 1 / (2 * r) := by
      filter_upwards [ae_coord_mem_Icc i] with u hu
      have hne := (Dr_pos hr.le hr1 hu).ne'
      field_simp
      unfold Dr
      ring
    have i3 : Integrable (fun u : Rd d => (2 * (1 + r ^ 2) / (2 * r)) * (Dr r (u i))⁻¹ -
        ((1 - r ^ 2) ^ 2 / (2 * r)) * ((Dr r (u i))⁻¹) ^ 2) (unitSphereProb d) :=
      (iP.const_mul _).sub (iP2.const_mul _)
    rw [integral_congr_ae this, integral_sub i3 (integrable_const _),
      integral_sub (iP.const_mul _) (iP2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    unfold sphP sphP2
    field_simp
    ring
  rw [e1, e2] at hS
  have h2r : (2 * r) ≠ 0 := by positivity
  field_simp at hS
  linarith

/-! ### The field side of the ODE -/

/-- `Ψ_F(t) = E[(1-r²)/D]`, `r = e^{-t}`. -/
noncomputable def psiF (d : ℕ) (i : Fin d) (t : ℝ) : ℝ :=
  ∫ u : Rd d, (1 - Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) (u i))⁻¹ ∂(unitSphereProb d)

lemma exp_neg_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-t) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

lemma hasDerivAt_exp_neg (t : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
  have := (hasDerivAt_neg t).exp
  simpa using this

lemma hasDerivAt_Dr_exp (t x : ℝ) : HasDerivAt (fun t => Dr (Real.exp (-t)) x)
    (-2 * Real.exp (-t) ^ 2 + 2 * Real.exp (-t) * x) t := by
  unfold Dr
  have h := hasDerivAt_exp_neg t
  have : HasDerivAt (fun t => 1 + Real.exp (-t) ^ 2 - 2 * Real.exp (-t) * x) _ t :=
    ((h.fun_pow 2).const_add 1).fun_sub ((h.const_mul 2).mul_const x)
  refine this.congr_deriv ?_
  push_cast
  ring

/-- The uniform bound on `1/D` for `t > a > 0`. -/
lemma inv_Dr_exp_le {a t x : ℝ} (ha : 0 < a) (ht : a < t) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (Dr (Real.exp (-t)) x)⁻¹ ≤ ((1 - Real.exp (-a)) ^ 2)⁻¹ := by
  have h1 : Real.exp (-t) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  have h2 := exp_neg_lt_one ha
  have h3 := Real.exp_pos (-t)
  have h4 := Dr_lower h3.le hx
  have h5 : 0 < 1 - Real.exp (-a) := by linarith
  have h6 : (1 - Real.exp (-a)) ^ 2 ≤ (1 - Real.exp (-t)) ^ 2 :=
    pow_le_pow_left₀ h5.le (by linarith) 2
  exact inv_anti₀ (by positivity) (h6.trans h4)

lemma Dr_exp_pos {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < Dr (Real.exp (-t)) x :=
  Dr_pos (Real.exp_pos _).le (exp_neg_lt_one ht) hx

/-- `d/dt ∫ log D = ∫ (-2r² + 2rx)/D`. -/
lemma hasDerivAt_integral_log (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => ∫ u : Rd d, Real.log (Dr (Real.exp (-t)) (u i)) ∂(unitSphereProb d))
      (∫ u : Rd d, (-2 * Real.exp (-t) ^ 2 + 2 * Real.exp (-t) * u i) * (Dr (Real.exp (-t)) (u i))⁻¹
        ∂(unitSphereProb d)) t := by
  have hd : 1 ≤ d := i.pos
  refine hasDerivAt_integral_coord hd i (a := t / 2)
    (G := fun t x => Real.log (Dr (Real.exp (-t)) x))
    (G' := fun t x => (-2 * Real.exp (-t) ^ 2 + 2 * Real.exp (-t) * x) * (Dr (Real.exp (-t)) x)⁻¹)
    (C := 4 * ((1 - Real.exp (-(t / 2))) ^ 2)⁻¹) (by linarith)
    (fun t => (measurable_Dr _).log)
    (fun t => (by fun_prop : Measurable fun x : ℝ => -2 * Real.exp (-t) ^ 2 + 2 * Real.exp (-t) * x).mul
      (measurable_Dr _).inv) ?_ ?_ ?_
  · refine ContinuousOn.log ?_ fun x hx => (Dr_exp_pos ht hx).ne'
    unfold Dr; fun_prop
  · intro s hs x hx
    have hs0 : 0 < s := by linarith
    have h1 := inv_Dr_exp_le (by linarith : 0 < t / 2) hs hx
    have h2 := Dr_exp_pos hs0 hx
    have hr := exp_neg_lt_one hs0
    have hr0 := Real.exp_pos (-s)
    rw [abs_mul, abs_of_pos (inv_pos.2 h2)]
    have hbd : |(-2 * Real.exp (-s) ^ 2 + 2 * Real.exp (-s) * x)| ≤ 4 := by
      have hx1 := hx.1
      have hx2 := hx.2
      rw [abs_le]; constructor <;> nlinarith
    exact mul_le_mul hbd h1 (inv_pos.2 h2).le (by norm_num)
  · intro s hs x hx
    have hs0 : 0 < s := by linarith
    have := (hasDerivAt_Dr_exp s x).log (Dr_exp_pos hs0 hx).ne'
    simpa only [div_eq_mul_inv] using this

/-- `d/dt [(1-r²)/D]` integrated, and the Stein relation. -/
lemma hasDerivAt_psiF (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (psiF d i)
      (∫ u : Rd d, (1 + Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) (u i))⁻¹ -
        (1 - Real.exp (-t) ^ 2) ^ 2 * ((Dr (Real.exp (-t)) (u i))⁻¹) ^ 2 ∂(unitSphereProb d)) t := by
  have hd : 1 ≤ d := i.pos
  refine hasDerivAt_integral_coord hd i (a := t / 2)
    (G := fun t x => (1 - Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) x)⁻¹)
    (G' := fun t x => (1 + Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) x)⁻¹ -
        (1 - Real.exp (-t) ^ 2) ^ 2 * ((Dr (Real.exp (-t)) x)⁻¹) ^ 2)
    (C := 2 * ((1 - Real.exp (-(t / 2))) ^ 2)⁻¹ + (((1 - Real.exp (-(t / 2))) ^ 2)⁻¹) ^ 2)
    (by linarith)
    (fun t => (measurable_Dr _).inv.const_mul _)
    (fun t => ((measurable_Dr _).inv.const_mul _).sub (((measurable_Dr _).inv.pow_const 2).const_mul _))
    ?_ ?_ ?_
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun x hx => (Dr_exp_pos ht hx).ne')
    unfold Dr; fun_prop
  · intro s hs x hx
    have hs0 : 0 < s := by linarith
    have h1 := inv_Dr_exp_le (by linarith : 0 < t / 2) hs hx
    have h2 := Dr_exp_pos hs0 hx
    have hr := exp_neg_lt_one hs0
    have hr0 := Real.exp_pos (-s)
    set r := Real.exp (-s)
    set J := (Dr r x)⁻¹
    set K := ((1 - Real.exp (-(t / 2))) ^ 2)⁻¹
    have hJ : 0 < J := inv_pos.2 h2
    have h3 : (1 + r ^ 2) * J ≤ 2 * K := mul_le_mul (by nlinarith) h1 hJ.le (by norm_num)
    have h4 : (1 - r ^ 2) ^ 2 * J ^ 2 ≤ K ^ 2 := by
      have h5 : (1 - r ^ 2) ^ 2 ≤ 1 :=
        pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg r])
      have h6 : J ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hJ.le h1 2
      calc (1 - r ^ 2) ^ 2 * J ^ 2 ≤ 1 * K ^ 2 :=
            mul_le_mul h5 h6 (by positivity) zero_le_one
        _ = K ^ 2 := one_mul _
    have h7 : 0 ≤ (1 + r ^ 2) * J := by positivity
    have h8 : 0 ≤ (1 - r ^ 2) ^ 2 * J ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg K]
  · intro s hs x hx
    have hs0 : 0 < s := by linarith
    have hne := (Dr_exp_pos hs0 hx).ne'
    have hr := hasDerivAt_exp_neg s
    have h1 : HasDerivAt (fun t => 1 - Real.exp (-t) ^ 2) (2 * Real.exp (-s) ^ 2) s := by
      have := (hr.fun_pow 2).const_sub 1
      refine this.congr_deriv ?_
      push_cast
      ring
    have h2 := (hasDerivAt_Dr_exp s x).fun_inv hne
    have h3 : HasDerivAt (fun t => (1 - Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) x)⁻¹) _ s :=
      h1.fun_mul h2
    refine h3.congr_deriv ?_
    set r := Real.exp (-s)
    field_simp
    unfold Dr
    ring

/-- `Ψ_F' = (d-2)((1+r²) P - 1)`. -/
lemma psiF_deriv_eq (i : Fin d) {t : ℝ} (ht : 0 < t) :
    (∫ u : Rd d, (1 + Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) (u i))⁻¹ -
      (1 - Real.exp (-t) ^ 2) ^ 2 * ((Dr (Real.exp (-t)) (u i))⁻¹) ^ 2 ∂(unitSphereProb d)) =
      ((d : ℝ) - 2) * ((1 + Real.exp (-t) ^ 2) * sphP d i (Real.exp (-t)) - 1) := by
  have hd : 1 ≤ d := i.pos
  have hr := exp_neg_lt_one ht
  have hr0 := Real.exp_pos (-t)
  set r := Real.exp (-t)
  have hS := stein_Dr i hr0 hr
  have hδ : 0 < 1 - r := by linarith
  have hb1 : ∀ x ∈ Icc (-1 : ℝ) 1, |(Dr r x)⁻¹| ≤ ((1 - r) ^ 2)⁻¹ := fun x hx => by
    rw [abs_of_pos (inv_pos.2 (Dr_pos hr0.le hr hx))]; exact inv_Dr_le hr0.le hr hx
  have hb2 : ∀ x ∈ Icc (-1 : ℝ) 1, |((Dr r x)⁻¹) ^ 2| ≤ (((1 - r) ^ 2)⁻¹) ^ 2 := fun x hx => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 x hx) 2
  have iP := integrable_coord hd i (F := fun x => (Dr r x)⁻¹) (measurable_Dr r).inv hb1
  have iP2 := integrable_coord hd i (F := fun x => ((Dr r x)⁻¹) ^ 2)
    ((measurable_Dr r).inv.pow_const 2) hb2
  rw [integral_sub (iP.const_mul _) (iP2.const_mul _), integral_const_mul, integral_const_mul]
  change (1 + r ^ 2) * sphP d i r - (1 - r ^ 2) ^ 2 * sphP2 d i r = _
  linarith

lemma psiF_eq (i : Fin d) (t : ℝ) :
    psiF d i t = (1 - Real.exp (-t) ^ 2) * sphP d i (Real.exp (-t)) := by
  unfold psiF sphP
  rw [integral_const_mul]

/-- **The ODE of the field side**. -/
lemma psiF_ode (i : Fin d) {t : ℝ} (ht : 0 < t) :
    Real.sinh t * (((d : ℝ) - 2) * ((1 + Real.exp (-t) ^ 2) * sphP d i (Real.exp (-t)) - 1)) =
      ((d : ℝ) - 2) * (Real.cosh t * psiF d i t - Real.sinh t) := by
  rw [psiF_eq, Real.sinh_eq, Real.cosh_eq]
  have hr0 := Real.exp_pos (-t)
  have e : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [e]
  set r := Real.exp (-t)
  field_simp

lemma abs_psiF_le (i : Fin d) {t : ℝ} (ht : 1 < t) :
    |psiF d i t| ≤ ((1 - Real.exp (-1)) ^ 2)⁻¹ := by
  have hd : 1 ≤ d := i.pos
  have := isProbabilityMeasure_unitSphereProb hd
  have hbd : ∀ᵐ u : Rd d ∂(unitSphereProb d),
      ‖(1 - Real.exp (-t) ^ 2) * (Dr (Real.exp (-t)) (u i))⁻¹‖ ≤ ((1 - Real.exp (-1)) ^ 2)⁻¹ := by
    filter_upwards [ae_coord_mem_Icc i] with u hu
    have ht0 : 0 < t := by linarith
    have h1 := inv_Dr_exp_le one_pos ht hu
    have h2 := Dr_exp_pos ht0 hu
    have hr := exp_neg_lt_one ht0
    have hr0 := Real.exp_pos (-t)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2)]
    have h3 : |1 - Real.exp (-t) ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 * ((1 - Real.exp (-1)) ^ 2)⁻¹ := mul_le_mul h3 h1 (inv_pos.2 h2).le zero_le_one
      _ = _ := one_mul _
  have := norm_integral_le_of_norm_le_const hbd
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

end GMCTilings
