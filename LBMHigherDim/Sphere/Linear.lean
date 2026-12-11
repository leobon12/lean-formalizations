import LBMHigherDim.Sphere.Pathwise
import GMCTilings.Forgetting.Past
import Mathlib

/-!
# The linear equation (2.3), pathwise (blueprint L4, Lemmas L4.10′, L4.11(c),(d))

* `scalar_ode`, `vector_ode`: a continuous solution of `E_b − E_a = ∫_a^b A E` on `[t₀, ∞)` is `E_b = e^{(b−a)A} E_a`
  (diagonalization of `A`, then the scalar equation `f′ = −λ f` by the mean value theorem);
* `langevin_unique` (Lemma L4.11(d)): two solutions driven by the same path differ by `e^{(t−s)A}(Y_s − Ξ♭_s)`;
* `xiFlat_add_sub_exp` (Lemma L4.11(c)): `Ξ♭(ω)_{t+r} − e^{rA} Ξ♭(ω)_t = Ξ♭(θ_t ω)_r`, a function of the future increments
  (`futAt t ω`, GMCTilings) only;
* `xiFlat_pathShift` (stationarity) and `xiFlat_pastAt` (past dependence); `measurable_xiFlat'` (Lemma L4.10′(a)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

/-! ### Uniqueness for the linear equation -/

section ODE

/-- The scalar linear equation on `[t₀, ∞)`. -/
theorem scalar_ode {f : ℝ → ℝ} (hf : Continuous f) {μ t₀ : ℝ}
    (h : ∀ a b, t₀ ≤ a → a ≤ b → f b - f a = ∫ u in a..b, μ * f u) :
    ∀ a b, t₀ ≤ a → a ≤ b → f b = Real.exp (μ * (b - a)) * f a := by
  have hderiv : ∀ u, t₀ < u → HasDerivAt f (μ * f u) u := fun u hu => by
    have hF : HasDerivAt (fun v => f t₀ + ∫ w in t₀..v, μ * f w) (μ * f u) u :=
      ((continuous_const.mul hf).integral_hasStrictDerivAt t₀ u).hasDerivAt.const_add _
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have := h t₀ v le_rfl (le_of_lt hv)
    linarith
  set g : ℝ → ℝ := fun u => Real.exp (-μ * u) * f u
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have hg' : ∀ u, t₀ < u → HasDerivAt g 0 u := fun u hu => by
    have h1 := (((hasDerivAt_id u).const_mul (-μ)).exp).mul (hderiv u hu)
    simp only [id, mul_one] at h1
    exact h1.congr_deriv (by ring)
  intro a b ha hab
  have hgab : g b = g a := by
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt hgc.continuousOn
        (fun x hx => hg' x (lt_of_le_of_lt ha hx.1))
      have : g b - g a = 0 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp at hξe; linarith
      linarith
  simp only [g] at hgab
  have e1 : f b = Real.exp (μ * b) * (Real.exp (-μ * b) * f b) := by
    rw [← mul_assoc, ← Real.exp_add, show μ * b + -μ * b = 0 by ring, Real.exp_zero, one_mul]
  rw [e1, hgab, ← mul_assoc, ← Real.exp_add]
  ring_nf

variable {d : ℕ}

theorem inv_vanD_mul_matA (hd : Even d) (hd4 : 4 ≤ d) :
    (vanD d)⁻¹ * matA d = diagonal (fun i : Fin (cD d) => -lamD i) * (vanD d)⁻¹ := by
  rw [matA_eq_conj hd hd4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul_vanD, Matrix.one_mul]

/-- The vector linear equation on `[t₀, ∞)`: `E_b = e^{(b−a)A} E_a`. -/
theorem vector_ode (hd : Even d) (hd4 : 4 ≤ d) {E : ℝ → Fin (cD d) → ℝ} (hE : Continuous E) {t₀ : ℝ}
    (h : ∀ a b, t₀ ≤ a → a ≤ b → ∀ i, E b i - E a i = ∫ u in a..b, (matA d *ᵥ E u) i) :
    ∀ a b, t₀ ≤ a → a ≤ b → E b = NormedSpace.exp ((b - a) • matA d) *ᵥ E a := by
  set F : ℝ → Fin (cD d) → ℝ := fun u => (vanD d)⁻¹ *ᵥ E u
  have hFc : Continuous F := Continuous.matrix_mulVec continuous_const hE
  have hAE : ∀ i, Continuous fun u => (matA d *ᵥ E u) i := fun i =>
    (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const hE)
  have hF : ∀ k, ∀ a b, t₀ ≤ a → a ≤ b → F b k - F a k = ∫ u in a..b, -lamD k * F u k := by
    intro k a b ha hab
    have e1 : F b k - F a k = ∑ i, (vanD d)⁻¹ k i * (E b i - E a i) := by
      simp only [F, mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ u, -lamD k * F u k = ∑ i, (vanD d)⁻¹ k i * (matA d *ᵥ E u) i := fun u => by
      have := congrArg (fun M => (M *ᵥ E u) k) (inv_vanD_mul_matA hd hd4)
      simp only [← mulVec_mulVec] at this
      rw [show (∑ i, (vanD d)⁻¹ k i * (matA d *ᵥ E u) i) = ((vanD d)⁻¹ *ᵥ (matA d *ᵥ E u)) k from rfl, this,
        mulVec_diagonal]
    rw [e1]
    simp_rw [h a b ha hab, e2]
    rw [intervalIntegral.integral_finsetSum fun i _ => ((hAE i).const_mul _).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm
  intro a b ha hab
  have hFb : ∀ k, F b k = Real.exp (-lamD k * (b - a)) * F a k := fun k =>
    scalar_ode ((continuous_apply k).comp hFc) (hF k) a b ha hab
  have hEb : E b = vanD d *ᵥ F b := by simp [F, mulVec_mulVec, vanD_mul_inv]
  rw [hEb, exp_smul_matA hd hd4, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext k
  rw [hFb k, mulVec_diagonal]

end ODE

/-! ### Uniqueness and the Markov identity for `Ξ♭` -/

section Markov

variable {d : ℕ}

/-- `u ↦ e^{uA} y` solves the homogeneous equation: `(e^{bA} y − e^{aA} y)_i = ∫_a^b (A e^{uA} y)_i du`. -/
theorem exp_smul_matA_sub (hd : Even d) (hd4 : 4 ≤ d) (y : Fin (cD d) → ℝ) (a b : ℝ) (i : Fin (cD d)) :
    (NormedSpace.exp (b • matA d) *ᵥ y) i - (NormedSpace.exp (a • matA d) *ᵥ y) i =
      ∫ u in a..b, (matA d *ᵥ (NormedSpace.exp (u • matA d) *ᵥ y)) i := by
  simp_rw [exp_smul_matA_mulVec hd hd4, matA_mulVec_expSum hd hd4]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_expSum _ _ u)
    ((continuous_expSum _ _).intervalIntegrable _ _)]

theorem continuous_exp_smul_matA_mulVec (hd : Even d) (hd4 : 4 ≤ d) (y : Fin (cD d) → ℝ) :
    Continuous fun u : ℝ => NormedSpace.exp (u • matA d) *ᵥ y := by
  simp_rw [exp_smul_matA_mulVec hd hd4]
  exact continuous_pi fun j => continuous_expSum _ _

/-- **Lemma L4.11(d)**: a continuous solution `Y` of (2.3) driven by `ω` satisfies
`Y_t − Ξ♭(ω)_t = e^{(t−s)A}(Y_s − Ξ♭(ω)_s)` for `s ≤ t`. -/
theorem langevin_unique (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω)
    {Y : ℝ → Fin (cD d) → ℝ} (hY : Continuous Y) (hL : SolvesLangevin d Y ω) {s t : ℝ} (hst : s ≤ t) :
    Y t - xiFlat d ω t = NormedSpace.exp ((t - s) • matA d) *ᵥ (Y s - xiFlat d ω s) := by
  have hX := continuous_xiFlat hd hd4 h
  refine vector_ode hd hd4 (E := fun u => Y u - xiFlat d ω u) (hY.sub hX) (t₀ := s) (fun a b _ hab i => ?_)
    s t le_rfl hst
  have h1 := hL a b hab i
  have h2 := xiFlat_sub hd hd4 h a b i
  have hi1 : IntervalIntegrable (fun u => (matA d *ᵥ Y u) i) volume a b :=
    ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const hY)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => (matA d *ᵥ xiFlat d ω u) i) volume a b :=
    ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const hX)).intervalIntegrable _ _
  simp only [Pi.sub_apply, mulVec_sub]
  rw [intervalIntegral.integral_sub hi1 hi2]
  linarith

/-- `Ξ♭(θ_r ω)_t = Ξ♭(ω)_{t+r}` (stationarity, Lemma L4.11(a)). -/
theorem xiFlat_pathShift (d : ℕ) (ω : C(ℝ, ℝ)) (r t : ℝ) :
    xiFlat d (GMCTilings.pathShift r ω) t = xiFlat d ω (t + r) := by
  unfold xiFlat
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [GMCTilings.pathShift, ContinuousMap.coe_mk]
  congr 1
  rw [show r + (t - u) = t + r - u by ring, add_comm r t]
  ring

/-- The past path `s ↦ ω(min s t) − ω(t)`. -/
def pastAt (t : ℝ) (ω : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun s => ω (min s t) - ω t, by fun_prop⟩

theorem measurable_pastAt (t : ℝ) : Measurable (pastAt t) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

/-- `Ξ♭(ω)_u` depends only on the past increments: `Ξ♭(ω)_u = Ξ♭(pastAt t ω)_u` for `u ≤ t` (Lemma L4.10′(c)). -/
theorem xiFlat_pastAt (d : ℕ) (ω : C(ℝ, ℝ)) {t u : ℝ} (hu : u ≤ t) : xiFlat d (pastAt t ω) u = xiFlat d ω u := by
  unfold xiFlat
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  simp only [pastAt, ContinuousMap.coe_mk, min_eq_left hu, min_eq_left (by linarith : u - v ≤ t)]
  congr 1; ring

theorem xiFlat_futAt_zero (d : ℕ) (ω : C(ℝ, ℝ)) (t : ℝ) : xiFlat d (GMCTilings.Forgetting.futAt t ω) 0 = 0 := by
  unfold xiFlat
  rw [← integral_zero ℝ (Fin (cD d) → ℝ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  simp only [GMCTilings.Forgetting.futAt, ContinuousMap.coe_mk, zero_sub, max_eq_right (neg_nonpos.2 hv0.le),
    max_self, add_zero, sub_self, zero_smul]

/-- **Lemma L4.11(c)** (the Markov identity): `Ξ♭(ω)_{t+r} − e^{rA} Ξ♭(ω)_t = Ξ♭(θ_t ω)_r` for `r ≥ 0`, where
`θ_t ω = futAt t ω` are the increments after `t`. -/
theorem xiFlat_add_sub_exp (hd : Even d) (hd4 : 4 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    xiFlat d ω (t + r) - NormedSpace.exp (r • matA d) *ᵥ xiFlat d ω t =
      xiFlat d (GMCTilings.Forgetting.futAt t ω) r := by
  set y := GMCTilings.Forgetting.futAt t ω
  have hy : GMCTilings.PolyGrowth y := GMCTilings.Forgetting.polyGrowth_futAt h t
  have hX := continuous_xiFlat hd hd4 h
  have hXy := continuous_xiFlat hd hd4 hy
  set E : ℝ → Fin (cD d) → ℝ := fun u =>
    xiFlat d ω (t + u) - NormedSpace.exp (u • matA d) *ᵥ xiFlat d ω t - xiFlat d y u
  have hEc : Continuous E := ((hX.comp (continuous_const.add continuous_id)).sub
    (continuous_exp_smul_matA_mulVec hd hd4 _)).sub hXy
  have hE0 : E 0 = 0 := by
    simp only [E, add_zero, zero_smul, NormedSpace.exp_zero, one_mulVec, sub_self, xiFlat_futAt_zero, y]
  have hEq := vector_ode hd hd4 hEc (t₀ := 0) (fun a b ha hab i => ?_) 0 r le_rfl hr
  · rw [hE0, mulVec_zero] at hEq
    have := congrArg (fun F => F + xiFlat d y r) hEq
    simp only [E, sub_add_cancel, zero_add] at this
    exact this
  · have h1 := xiFlat_sub hd hd4 h (t + a) (t + b) i
    have h2 := exp_smul_matA_sub hd hd4 (xiFlat d ω t) a b i
    have h3 := xiFlat_sub hd hd4 hy a b i
    have hyab : y b - y a = ω (t + b) - ω (t + a) := by
      simp only [y, GMCTilings.Forgetting.futAt, ContinuousMap.coe_mk, max_eq_left ha,
        max_eq_left (ha.trans hab)]; ring
    rw [hyab] at h3
    have hc1 : Continuous fun u => (matA d *ᵥ xiFlat d ω (t + u)) i :=
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const (hX.comp (continuous_const.add continuous_id)))
    have hc2 : Continuous fun u => (matA d *ᵥ (NormedSpace.exp (u • matA d) *ᵥ xiFlat d ω t)) i :=
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const (continuous_exp_smul_matA_mulVec hd hd4 _))
    have hc3 : Continuous fun u => (matA d *ᵥ xiFlat d y u) i :=
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const hXy)
    have hshift : ∫ u in (t + a)..(t + b), (matA d *ᵥ xiFlat d ω u) i =
        ∫ u in a..b, (matA d *ᵥ xiFlat d ω (t + u)) i := by
      rw [intervalIntegral.integral_comp_add_left (fun u => (matA d *ᵥ xiFlat d ω u) i) t]
    rw [hshift] at h1
    simp only [E, Pi.sub_apply, mulVec_sub]
    have hi12 : IntervalIntegrable (fun u => (matA d *ᵥ xiFlat d ω (t + u)) i -
        (matA d *ᵥ (NormedSpace.exp (u • matA d) *ᵥ xiFlat d ω t)) i) volume a b :=
      (hc1.sub hc2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi12 (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    linarith

end Markov

/-! ### Measurability of `Ξ♭` (Lemma L4.10′(a)) -/

section Meas

variable {d : ℕ}

theorem continuous_exp_smul_matrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun u : ℝ => NormedSpace.exp (u • M) := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- `(t, ω) ↦ Ξ♭(ω)_t` is Borel (every `d`; the integrand is continuous in `(t, ω, u)`). -/
theorem measurable_uncurry_xiFlat (d : ℕ) : Measurable (fun p : ℝ × C(ℝ, ℝ) => xiFlat d p.2 p.1) := by
  have hcont : Continuous fun q : (ℝ × C(ℝ, ℝ)) × ℝ =>
      (q.1.2 (q.1.1 - q.2) - q.1.2 q.1.1) • (matA d * NormedSpace.exp (q.2 • matA d)) *ᵥ vecB d := by
    have he : Continuous fun q : (ℝ × C(ℝ, ℝ)) × ℝ => q.1.2 (q.1.1 - q.2) :=
      (continuous_eval (X := ℝ) (Y := ℝ) (F := C(ℝ, ℝ))).comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).sub continuous_snd))
    have he' : Continuous fun q : (ℝ × C(ℝ, ℝ)) × ℝ => q.1.2 q.1.1 :=
      (continuous_eval (X := ℝ) (Y := ℝ) (F := C(ℝ, ℝ))).comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst))
    have hv : Continuous fun q : (ℝ × C(ℝ, ℝ)) × ℝ => (matA d * NormedSpace.exp (q.2 • matA d)) *ᵥ vecB d :=
      Continuous.matrix_mulVec (continuous_const.matrix_mul
        ((continuous_exp_smul_matrix _ (matA d)).comp continuous_snd)) continuous_const
    exact (he.sub he').smul hv
  exact (hcont.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- **Lemma L4.10′(a),(c)** (prototype `measurable_xiFlat`, `Prototype/Sphere.lean`): `(t, ω) ↦ Ξ♭(ω)_t` is Borel, and
`Ξ♭(ω)_t` depends only on the past increments `β^t(ω)`. -/
theorem measurable_xiFlat' (d : ℕ) :
    Measurable (fun p : ℝ × C(ℝ, ℝ) => xiFlat d p.2 p.1) ∧
    ∀ (ω ω' : C(ℝ, ℝ)) (t : ℝ), (∀ u, 0 ≤ u → ω (t - u) - ω t = ω' (t - u) - ω' t) →
      xiFlat d ω t = xiFlat d ω' t := by
  refine ⟨measurable_uncurry_xiFlat d, fun ω ω' t h => ?_⟩
  unfold xiFlat
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [h u (le_of_lt hu)]

theorem measurable_xiFlat_apply (d : ℕ) (t : ℝ) : Measurable fun ω : C(ℝ, ℝ) => xiFlat d ω t :=
  (measurable_uncurry_xiFlat d).comp (measurable_const.prodMk measurable_id)

end Meas

end LBMHigherDim
