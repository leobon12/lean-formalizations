import NonposCharge.Defs.S08
import HigherDimLQGMetric.Gauss.GaussianHolderApprox
import LQGDimension.Gaussian.Concentration

/-!
# Lemma 8.3 (`lem:hyper`), and the joint law behind the semigroup identities

* `gaussLaw`: if `a² + b² = 1`, `c = a²`, `c² + s² = 1`, then `(aX+bY, aX+bY')` and `(X, cX+sY)` have the same law.
  This one identity contains the semigroup property and the symmetry of the Ornstein-Uhlenbeck semigroup.
* `gAvg a b F x = ∫ F(ax+by) γ(dy)`: the averages `P_u`, for functions with values in a vector space.
* `integral_inner_gAvg`: `∫ ⟪P F, P G⟫ dγ = ∫∫ ⟪F(x), G(cx+sy)⟫`.
* `gaussian_hypercontractivity`: the target.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

section Law
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The map `(x,y,y') ↦ (ax+by, ax+by')`. -/
def lawT (a b : ℝ) : E × (E × E) →L[ℝ] E × E :=
  (a • ContinuousLinearMap.fst ℝ E (E × E) +
    b • (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).prod
  (a • ContinuousLinearMap.fst ℝ E (E × E) +
    b • (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)))

/-- The map `(x,y) ↦ (x, cx+sy)`. -/
def lawS (c s : ℝ) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E E).prod
    (c • ContinuousLinearMap.fst ℝ E E + s • ContinuousLinearMap.snd ℝ E E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lawT_apply (a b : ℝ) (p : E × (E × E)) :
    lawT a b p = (a • p.1 + b • p.2.1, a • p.1 + b • p.2.2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lawS_apply (c s : ℝ) (q : E × E) : lawS c s q = (q.1, c • q.1 + s • q.2) := rfl

/-- The two pairs have the same law. -/
theorem gaussLaw {a b c s : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hc : c = a ^ 2) (hs : c ^ 2 + s ^ 2 = 1) :
    ((stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))).map (lawT a b) =
      ((stdGaussian E).prod (stdGaussian E)).map (lawS c s) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_map, charFunDual_prod, charFunDual_prod, charFunDual_prod]
  simp only [charFunDual_stdGaussian, ← Complex.exp_add]
  set v := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E E)) with hv
  set w := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inr ℝ E E)) with hw
  have hL1 : ∀ x : E, L (x, 0) = ⟪v, x⟫ := fun x => by
    rw [hv, InnerProductSpace.toDual_symm_apply]; rfl
  have hL2 : ∀ x : E, L (0, x) = ⟪w, x⟫ := fun x => by
    rw [hw, InnerProductSpace.toDual_symm_apply]; rfl
  have hL : ∀ x y : E, L (x, y) = ⟪v, x⟫ + ⟪w, y⟫ := fun x y => by
    rw [← hL1, ← hL2, ← map_add]; simp
  have key : ∀ (M : StrongDual ℝ E) (z : E), (∀ x, M x = ⟪z, x⟫) → ‖M‖ = ‖z‖ := fun M z h => by
    have : M = innerSL ℝ z := by ext x; simp [h]
    rw [this, innerSL_apply_norm]
  rw [key _ (a • (v + w)) fun x => ?_, key _ (b • v) fun x => ?_, key _ (b • w) fun x => ?_,
    key _ (v + c • w) fun x => ?_, key _ (s • w) fun x => ?_]
  · have h1 := norm_add_sq_real v w
    have h2 := norm_add_sq_real v (c • w)
    simp only [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    have h : ‖a • (v + w)‖ ^ 2 + (‖b • v‖ ^ 2 + ‖b • w‖ ^ 2) = ‖v + c • w‖ ^ 2 + ‖s • w‖ ^ 2 := by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [h1, h2]
      have hb : b ^ 2 = 1 - c := by rw [hc]; linarith
      have hs' : s ^ 2 = 1 - c ^ 2 := by linarith
      rw [hb, hs', ← hc]; ring
    congr 1
    have h' : ((‖a • (v + w)‖ : ℂ)) ^ 2 + ((‖b • v‖ : ℂ) ^ 2 + (‖b • w‖ : ℂ) ^ 2) =
        (‖v + c • w‖ : ℂ) ^ 2 + (‖s • w‖ : ℂ) ^ 2 := by exact_mod_cast h
    linear_combination (-1 / 2 : ℂ) * h'
  · change L (0, c • 0 + s • x) = _
    rw [hL]; simp [real_inner_smul_left, real_inner_smul_right]
  · change L (x, c • x + s • 0) = _
    rw [hL]; simp [real_inner_smul_left, real_inner_smul_right, inner_add_left]
  · change L (a • (0 : E) + b • (0 : E), a • (0 : E) + b • x) = _
    rw [hL]; simp [real_inner_smul_left, real_inner_smul_right]
  · change L (a • (0 : E) + b • x, a • (0 : E) + b • (0 : E)) = _
    rw [hL]; simp [real_inner_smul_left, real_inner_smul_right]
  · change L (a • x + b • (0 : E), a • x + b • (0 : E)) = _
    rw [hL]; simp [real_inner_smul_left, real_inner_smul_right, inner_add_left]

theorem integral_gaussLaw {a b c s : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hc : c = a ^ 2) (hs : c ^ 2 + s ^ 2 = 1)
    {Φ : E × E → ℝ} (hΦ : Measurable Φ) :
    ∫ p, Φ (a • p.1 + b • p.2.1, a • p.1 + b • p.2.2)
        ∂((stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))) =
      ∫ q, Φ (q.1, c • q.1 + s • q.2) ∂((stdGaussian E).prod (stdGaussian E)) := by
  have h1 := integral_map (lawT a b).continuous.aemeasurable (f := Φ)
    (μ := (stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))) hΦ.aestronglyMeasurable
  have h2 := integral_map (lawS c s).continuous.aemeasurable (f := Φ)
    (μ := (stdGaussian E).prod (stdGaussian E)) hΦ.aestronglyMeasurable
  simp only [lawT_apply, lawS_apply] at h1 h2
  rw [← h1, ← h2, gaussLaw hab hc hs]

/-- `∫ F(ax+by) γ(dy)`. -/
def gAvg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (a b : ℝ) (F : E → H) (x : E) : H :=
  ∫ y, F (a • x + b • y) ∂(stdGaussian E)

section Avg
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem integrable_gAvg_integrand {F : E → H} (hF : Measurable F) {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) (a b : ℝ) (x : E) :
    Integrable (fun y => F (a • x + b • y)) (stdGaussian E) :=
  Integrable.of_bound (hF.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun _ => hb _)

omit [BorelSpace E] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem norm_gAvg_le {F : E → H} {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) (a b : ℝ) (x : E) : ‖gAvg a b F x‖ ≤ C := by
  simpa [gAvg] using norm_integral_le_of_norm_le_const (μ := stdGaussian E) (ae_of_all _ fun y => hb (a • x + b • y))

/-- Joint measurability of the averages in the parameters and the point. -/
theorem measurable_gAvg {T : Type*} [MeasurableSpace T] {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b)
    {F : E → H} (hF : Measurable F) : Measurable fun q : T × E => gAvg (a q.1) (b q.1) F q.2 := by
  have h : StronglyMeasurable fun z : (T × E) × E => F (a z.1.1 • z.1.2 + b z.1.1 • z.2) :=
    (hF.comp (by fun_prop)).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem measurable_gAvg' (a b : ℝ) {F : E → H} (hF : Measurable F) : Measurable (gAvg a b F) :=
  (measurable_gAvg (T := Unit) (a := fun _ => a) (b := fun _ => b) measurable_const measurable_const hF).comp
    (measurable_const.prodMk measurable_id : Measurable fun x : E => ((), x))

/-- `∫ ⟪P F, P G⟫ dγ = ∫∫ ⟪F(x), G(cx+sy)⟫`: symmetry and semigroup property in one formula. -/
theorem integral_inner_gAvg {a b c s : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hc : c = a ^ 2) (hs : c ^ 2 + s ^ 2 = 1)
    {F G : E → H} (hF : Measurable F) (hG : Measurable G) {C D : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C) (hGb : ∀ x, ‖G x‖ ≤ D) :
    ∫ x, ⟪gAvg a b F x, gAvg a b G x⟫ ∂(stdGaussian E) =
      ∫ q, ⟪F q.1, G (c • q.1 + s • q.2)⟫ ∂((stdGaussian E).prod (stdGaussian E)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hFb 0)
  have hm : Measurable fun q : E × E => ⟪F q.1, G q.2⟫ := (hF.comp measurable_fst).inner (hG.comp measurable_snd)
  rw [← integral_gaussLaw hab hc hs hm]
  have hbd : ∀ z w, ‖⟪F z, G w⟫‖ ≤ C * D := fun z w =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hFb _) (hGb _) (norm_nonneg _) hC)
  have i1 : Integrable (fun p : E × (E × E) => ⟪F (a • p.1 + b • p.2.1), G (a • p.1 + b • p.2.2)⟫)
      ((stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))) :=
    Integrable.of_bound (C := C * D) ((hF.comp (by fun_prop)).inner (hG.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun p => hbd _ _)
  have i2 : ∀ x, Integrable (fun p : E × E => ⟪F (a • x + b • p.1), G (a • x + b • p.2)⟫)
      ((stdGaussian E).prod (stdGaussian E)) := fun x =>
    Integrable.of_bound (C := C * D) ((hF.comp (by fun_prop)).inner (hG.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun p => hbd _ _)
  dsimp only
  rw [integral_prod _ i1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_prod _ (i2 x)]
  have h1 : ∀ y, ∫ y', ⟪F (a • x + b • y), G (a • x + b • y')⟫ ∂(stdGaussian E) =
      ⟪gAvg a b G x, F (a • x + b • y)⟫ := fun y => by
    rw [integral_inner (integrable_gAvg_integrand hG hGb a b x), real_inner_comm]; rfl
  dsimp only
  simp_rw [h1]
  rw [integral_inner (integrable_gAvg_integrand hF hFb a b x), real_inner_comm]; rfl

end Avg

/-- The case `0 ≤ f ≤ 1` of hypercontractivity, from the geometric Gaussian Hölder inequality. -/
theorem hyper_unit {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {f : E → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, gAvg a b f x ^ 2 ∂(stdGaussian E) ≤
      ((∫ x, f x ^ (1 + a ^ 2) ∂(stdGaussian E)) ^ (1 + a ^ 2)⁻¹) ^ 2 := by
  set c := a ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg b]
  set s := √(1 - c ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs : c ^ 2 + s ^ 2 = 1 := by linarith
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x
  have e1 := integral_inner_gAvg hab hc hs hf hf hfb hfb
  let V := WithLp 2 (E × E)
  let U : (i : Fin 2) → V →L[ℝ] E := fun i =>
    if i = 0 then WithLp.fstL 2 ℝ E E else c • WithLp.fstL 2 ℝ E E + s • WithLp.sndL 2 ℝ E E
  have U0 : ∀ z : V, U 0 z = z.fst := fun z => rfl
  have U1 : ∀ z : V, U 1 z = c • z.fst + s • z.snd := fun z => rfl
  have hU : ∀ i, (U i).comp (ContinuousLinearMap.adjoint (U i)) = ContinuousLinearMap.id ℝ E := by
    intro i
    ext1 x
    refine ext_inner_right ℝ fun y => ?_
    fin_cases i
    · have h : ContinuousLinearMap.adjoint (U 0) x = WithLp.toLp 2 (x, 0) := by
        refine ext_inner_right ℝ fun z => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, U0, WithLp.prod_inner_apply]; simp
      change ⟪U 0 (ContinuousLinearMap.adjoint (U 0) x), y⟫ = ⟪x, y⟫
      rw [h, U0]; rfl
    · have h : ContinuousLinearMap.adjoint (U 1) x = WithLp.toLp 2 (c • x, s • x) := by
        refine ext_inner_right ℝ fun z => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, U1, WithLp.prod_inner_apply]
        simp [inner_add_right, real_inner_smul_left, real_inner_smul_right]
      change ⟪U 1 (ContinuousLinearMap.adjoint (U 1) x), y⟫ = ⟪x, y⟫
      rw [h, U1]
      change ⟪c • (c • x) + s • (s • x), y⟫ = _
      rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, hs, one_smul]
  have hUK : ∀ z : V, ∑ i, ‖U i z‖ ^ 2 ≤ (1 + c) * ‖z‖ ^ 2 := by
    intro z
    rw [Fin.sum_univ_two, U0, U1, WithLp.prod_norm_sq_eq_of_L2]
    have t : ‖c • z.fst + s • z.snd‖ ≤ c * ‖z.fst‖ + s * ‖z.snd‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    set X := ‖z.fst‖
    set Y := ‖z.snd‖
    have q1 : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
    have q2 : √(1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
    have q3 : √(1 - c) * √(1 + c) = s := by
      rw [← Real.sqrt_mul (by linarith), hsdef]; congr 1; ring
    have q4 := mul_nonneg hc0 (sq_nonneg (√(1 - c) * X - √(1 + c) * Y))
    have q5 : c * (√(1 - c) * X - √(1 + c) * Y) ^ 2 = c * (1 - c) * X ^ 2 - 2 * c * s * X * Y + c * (1 + c) * Y ^ 2 := by
      rw [← q3]; linear_combination c * X ^ 2 * q1 + c * Y ^ 2 * q2
    nlinarith
  have main := HigherDimLQGMetric.Gauss.gaussianHolder_geom_general U hU (K := 1 + c) (by linarith) hUK
    (fun _ => f) (fun _ => hf) (fun _ => h0) (fun _ => h1)
  simp only [Fin.prod_univ_two, U0, U1] at main
  have hm : Measurable fun z : V => f z.fst * f (c • z.fst + s • z.snd) :=
    (hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  rw [← LQGDimension.MaxConc.map_toLp_prod_stdGaussian, integral_map (by fun_prop) hm.aestronglyMeasurable] at main
  rw [sq]
  refine le_trans (le_of_eq ?_) main
  calc ∫ x, gAvg a b f x ^ 2 ∂(stdGaussian E) = ∫ x, ⟪gAvg a b f x, gAvg a b f x⟫ ∂(stdGaussian E) := by
        simp [sq]
    _ = _ := by
        rw [e1]; refine integral_congr_ae (ae_of_all _ fun q => ?_)
        exact mul_comm _ _

end Law

/-- **Lemma 8.3** (`lem:hyper`). -/
theorem gaussian_hypercontractivity (N : ℕ) {u : ℝ} (hu : 0 ≤ u) {f : GSpace N → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hb : ∃ b : ℝ, ∀ x, f x ≤ b) :
    eLpNorm (ouSemi u f) 2 (stdGaussian (GSpace N)) ≤
      eLpNorm f (ENNReal.ofReal (1 + Real.exp (-2 * u))) (stdGaussian (GSpace N)) := by
  obtain ⟨B, hB⟩ := hb
  set γ := stdGaussian (GSpace N)
  set b := max B 1
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  set g : GSpace N → ℝ := fun x => b⁻¹ * f x with hg
  have hgm : Measurable g := hf.const_mul _
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (inv_nonneg.2 hb0.le) (h0 x)
  have hg1 : ∀ x, g x ≤ 1 := fun x => by
    rw [hg]; dsimp only; rw [inv_mul_le_iff₀ hb0, mul_one]; exact (hB x).trans (le_max_left _ _)
  have hfg : f = b • g := by funext x; simp [hg, hb0.ne']
  have hP : ouSemi u f = b • ouSemi u g := by
    funext x; rw [hfg]; simp only [ouSemi, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [hP, hfg, eLpNorm_const_smul, eLpNorm_const_smul]
  gcongr
  have ha : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hle : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hab : Real.exp (-u) ^ 2 + √(1 - Real.exp (-2 * u)) ^ 2 = 1 := by
    rw [ha, Real.sq_sqrt (by linarith)]; ring
  have main := hyper_unit hab hgm hg0 hg1
  rw [ha] at main
  set K := 1 + Real.exp (-2 * u) with hK
  have hK0 : 0 < K := by positivity
  have hgb : ∀ x, ‖g x‖ ≤ 1 := fun x => by rw [Real.norm_of_nonneg (hg0 x)]; exact hg1 x
  have hPg : ouSemi u g = gAvg (Real.exp (-u)) √(1 - Real.exp (-2 * u)) g := rfl
  have m1 : MemLp (ouSemi u g) 2 γ := by
    rw [hPg]
    exact MemLp.of_bound (measurable_gAvg' _ _ hgm).aestronglyMeasurable 1 (ae_of_all _ fun x => norm_gAvg_le hgb _ _ x)
  have m2 : MemLp g (ENNReal.ofReal K) γ := MemLp.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hgb)
  rw [m1.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    m2.eLpNorm_eq_integral_rpow_norm (by simpa using hK0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hK0.le]
  apply ENNReal.ofReal_le_ofReal
  have e1 : ∀ x, ‖ouSemi u g x‖ ^ (2 : ℝ≥0∞).toReal = ouSemi u g x ^ 2 := fun x => by simp
  have e2 : ∀ x, ‖g x‖ ^ K = g x ^ K := fun x => by rw [Real.norm_of_nonneg (hg0 x)]
  simp only [e1, e2]
  have hr : 0 ≤ (∫ x, g x ^ K ∂γ) ^ K⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _) _
  rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt main).trans (Real.sqrt_sq hr).le

end NonposCharge.Proofs
