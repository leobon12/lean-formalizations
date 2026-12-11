import LBMHigherDim.Sphere.Gaussian
import Mathlib

/-!
# The covariance of the stationary solution (blueprint L4, Lemma L4.12, Lemma 3.12(b))

* `integral_mul_ouInt` (Fubini): `E[Z J_λ(W)_t] = ∫_0^∞ e^{−λu} E[Z (W_{t−u} − W_t)] du` for `Z ∈ L²`;
* `integral_ouInt_mul_ouInt`: `E[J_λ J_μ] = 1/(λμ(λ+μ))` (from `E[(W_{t−u} − W_t)(W_{t−v} − W_t)] = min(u, v)`);
* `sigmaInf_eq`: `Σ_{ij} = ∑_{m,m'} κ_m κ_{m'} (−λ_m)^i (−λ_{m'})^j / (λ_m + λ_{m'})` (as `e^{vA}𝐛 = (G^{(k)}(v))_k`);
* **`covariance_xiFlat_same`**: `Cov(Ξ♭(W)_{t,i}, Ξ♭(W)_{t,j}) = Σ_{ij}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

/-! ### Deterministic integrals -/

section Det

theorem integral_exp_mul_min {lam : ℝ} (hlam : 0 < lam) {v : ℝ} (hv : 0 ≤ v) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * min u v = (1 - Real.exp (-lam * v)) / lam ^ 2 := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 v ∪ Ioi v := (Ioc_union_Ioi_eq_Ioi hv).symm
  have hcont : Continuous fun u => Real.exp (-lam * u) * min u v := by fun_prop
  have hint1 : IntegrableOn (fun u => Real.exp (-lam * u) * min u v) (Ioc 0 v) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u => Real.exp (-lam * u) * min u v) (Ioi v) := by
    have := (integrableOn_exp_mul_const lam hlam v).mono_set (Ioi_subset_Ioi hv)
    exact this.congr_fun (fun u hu => by rw [min_eq_right (le_of_lt hu)]) measurableSet_Ioi
  have hdis : Disjoint (Ioc (0 : ℝ) v) (Ioi v) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact not_lt.2 hx.2 hx'
  rw [hsplit, setIntegral_union hdis measurableSet_Ioi hint1 hint2]
  have e1 : ∫ u in Ioc 0 v, Real.exp (-lam * u) * min u v = ∫ u in (0 : ℝ)..v, u * Real.exp (-lam * u) := by
    rw [intervalIntegral.integral_of_le hv]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [min_eq_left hu.2]; ring
  have e2 : ∫ u in Ioi v, Real.exp (-lam * u) * min u v = v * (Real.exp (-lam * v) / lam) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [min_eq_right (le_of_lt hu)],
      integral_mul_const, integral_exp_mul_Ioi (by linarith) v]
    ring
  have hF : ∀ u, HasDerivAt (fun u => -(u / lam + 1 / lam ^ 2) * Real.exp (-lam * u)) (u * Real.exp (-lam * u)) u := by
    intro u
    have h1 : HasDerivAt (fun u => -(u / lam + 1 / lam ^ 2)) (-(1 / lam)) u := by
      have := (((hasDerivAt_id u).div_const lam).add_const (1 / lam ^ 2)).neg
      simp only [id] at this
      exact this.congr_deriv (by ring)
    have h2 := ((hasDerivAt_id u).const_mul (-lam)).exp
    simp only [id, mul_one] at h2
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  rw [e1, e2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

theorem integral_exp_mul_one_sub_exp {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-mu * v) * ((1 - Real.exp (-lam * v)) / lam ^ 2) =
      1 / (lam * mu * (lam + mu)) := by
  have e : ∀ v, Real.exp (-mu * v) * ((1 - Real.exp (-lam * v)) / lam ^ 2) =
      (Real.exp (-mu * v) - Real.exp (-(lam + mu) * v)) / lam ^ 2 := fun v => by
    rw [show -(lam + mu) * v = -mu * v + -lam * v by ring, Real.exp_add]; ring
  simp_rw [e]
  rw [integral_div, integral_sub (integrableOn_exp_mul_const mu hmu 1 |>.congr_fun (fun _ _ => mul_one _)
      measurableSet_Ioi)
    (integrableOn_exp_mul_const (lam + mu) (by linarith) 1 |>.congr_fun (fun _ _ => mul_one _) measurableSet_Ioi),
    integral_exp_neg_mul_Ioi hmu, integral_exp_neg_mul_Ioi (by linarith)]
  field_simp
  ring

theorem min_eq_half (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : (|u| + |v| - |u - v|) / 2 = min u v := by
  rw [abs_of_nonneg hu, abs_of_nonneg hv]
  rcases le_total u v with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

end Det

/-! ### Fubini and the covariance of `J_λ` -/

section Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → C(ℝ, ℝ)}

/-- **Fubini**: `E[Z J_λ(W)_t] = ∫_0^∞ e^{−λu} E[Z (W_{t−u} − W_t)] du`. -/
theorem integral_mul_ouInt (hW : GMCTilings.IsBMPath W P) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZm : Measurable Z)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫ ω, Z ω * ouInt lam t (W ω) ∂P =
      ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * ∫ ω, Z ω * (W ω (t - u) - W ω t) ∂P := by
  have := hW.isProbabilityMeasure
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let X : Ω × ℝ → ℝ := fun p => W p.1 (t - p.2) - W p.1 t
  have hXm : Measurable X :=
    (hW.measurable_uncurry (g := fun u => t - u) (by fun_prop)).sub (hW.measurable_uncurry continuous_const)
  let f : Ω × ℝ → ℝ := fun p => Z p.1 * (Real.exp (-lam * p.2) * X p)
  have hfm : Measurable f :=
    (hZm.comp measurable_fst).mul (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp
      measurable_snd).mul hXm)
  set c : ℝ := ∫ ω, Z ω ^ 2 ∂P
  have hbd : ∀ u : ℝ, 0 ≤ u → ∫ ω, |Z ω * (W ω (t - u) - W ω t)| ∂P ≤ c + u := fun u hu => by
    have hX2 := hW.integral_incr_sq (t - u) t
    rw [show t - u - t = -u by ring, abs_neg, abs_of_nonneg hu] at hX2
    have hi1 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
    have hi2 : Integrable (fun ω => (W ω (t - u) - W ω t) ^ 2) P := (hW.memLp_incr _ _).integrable_sq
    have : ∫ ω, |Z ω * (W ω (t - u) - W ω t)| ∂P ≤ ∫ ω, (Z ω ^ 2 + (W ω (t - u) - W ω t) ^ 2) ∂P := by
      refine integral_mono ((hZ.integrable_mul (hW.memLp_incr _ _)).abs) (hi1.add hi2) fun ω => ?_
      simp only
      rw [abs_mul]
      nlinarith [sq_nonneg (|Z ω| - |W ω (t - u) - W ω t|), sq_abs (Z ω), sq_abs (W ω (t - u) - W ω t)]
    refine this.trans (le_of_eq ?_)
    rw [integral_add hi1 hi2, hX2]
  have hint : Integrable f (P.prod ν) := by
    refine (integrable_prod_iff' hfm.aestronglyMeasurable).2 ⟨ae_of_all _ fun u => ?_, ?_⟩
    · have h2 := (hZ.integrable_mul (hW.memLp_incr (t - u) t)).const_mul (Real.exp (-lam * u))
      refine h2.congr (ae_of_all _ fun ω => ?_)
      simp only [f, X, Pi.mul_apply]; ring
    · have hmeas : Measurable fun u => ∫ ω, ‖f (ω, u)‖ ∂P :=
        (hfm.norm.stronglyMeasurable.integral_prod_left').measurable
      have hdom : IntegrableOn (fun u => Real.exp (-lam * u) * (c + u)) (Ioi 0) :=
        integrableOn_exp_mul hlam (by fun_prop) (C := |c| + 1) (N := 1) fun u hu => by
          have hu0 : (0 : ℝ) < u := hu
          have hc0 : 0 ≤ c := integral_nonneg fun ω => sq_nonneg _
          rw [abs_of_nonneg (by linarith), pow_one]
          nlinarith [abs_nonneg c, le_abs_self c]
      refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
      have hu0 : (0 : ℝ) < u := hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have : ∫ ω, ‖f (ω, u)‖ ∂P = Real.exp (-lam * u) * ∫ ω, |Z ω * (W ω (t - u) - W ω t)| ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [f, X]
        rw [Real.norm_eq_abs, show Z ω * (Real.exp (-lam * u) * (W ω (t - u) - W ω t)) =
          Real.exp (-lam * u) * (Z ω * (W ω (t - u) - W ω t)) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [this]
      exact mul_le_mul_of_nonneg_left (hbd u hu0.le) (Real.exp_pos _).le
  have hsw := integral_integral_swap (f := fun ω u => f (ω, u)) (μ := P) (ν := ν) hint
  have e1 : ∀ ω, ∫ u, f (ω, u) ∂ν = Z ω * ouInt lam t (W ω) := fun ω => by
    simp only [f, X]; rw [integral_const_mul]; rfl
  have e2 : ∀ u, ∫ ω, f (ω, u) ∂P = Real.exp (-lam * u) * ∫ ω, Z ω * (W ω (t - u) - W ω t) ∂P := fun u => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [f, X]; ring
  simp_rw [e1, e2] at hsw
  exact hsw

theorem integral_incr_mul_incr (hW : GMCTilings.IsBMPath W P) (t : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ ω, (W ω (t - v) - W ω t) * (W ω (t - u) - W ω t) ∂P = min u v := by
  rw [hW.integral_incr_mul]
  have e1 : |t - v - t| = v := by rw [show t - v - t = -v by ring, abs_neg, abs_of_nonneg hv]
  have e2 : |t - (t - u)| = u := by rw [show t - (t - u) = u by ring, abs_of_nonneg hu]
  have e3 : |t - v - (t - u)| = |u - v| := by rw [show t - v - (t - u) = u - v by ring]
  have e4 : |t - t| = 0 := by simp
  rw [e1, e2, e3, e4]
  rcases le_total u v with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- `E[J_λ(W)_t J_μ(W)_t] = 1/(λμ(λ+μ))`. -/
theorem integral_ouInt_mul_ouInt (hW : GMCTilings.IsBMPath W P) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (t : ℝ) : ∫ ω, ouInt lam t (W ω) * ouInt mu t (W ω) ∂P = 1 / (lam * mu * (lam + mu)) := by
  have := hW.isProbabilityMeasure
  rw [integral_mul_ouInt hW (memLp_ouInt hW hlam t) ((measurable_ouInt lam t).comp hW.measurable) hmu t]
  have hin : ∀ v, 0 < v → ∫ ω, ouInt lam t (W ω) * (W ω (t - v) - W ω t) ∂P =
      (1 - Real.exp (-lam * v)) / lam ^ 2 := fun v hv => by
    have e : ∀ ω, ouInt lam t (W ω) * (W ω (t - v) - W ω t) = (W ω (t - v) - W ω t) * ouInt lam t (W ω) :=
      fun ω => mul_comm _ _
    simp_rw [e]
    rw [integral_mul_ouInt hW (hW.memLp_incr _ _) ((hW.measurable_eval _).sub (hW.measurable_eval _)) hlam t]
    rw [← integral_exp_mul_min hlam hv.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [integral_incr_mul_incr hW t (le_of_lt hu) hv.le]
  rw [setIntegral_congr_fun measurableSet_Ioi fun v hv => by rw [hin v hv]]
  exact integral_exp_mul_one_sub_exp hlam hmu

end Cov

/-! ### `Σ` in coefficient form -/

section Sigma

variable {d : ℕ}

/-- `σ_{ij} = ∑_{m,m'} κ_m κ_{m'} (−λ_m)^i (−λ_{m'})^j / (λ_m + λ_{m'})`, and its `r`-weighted versions. -/
noncomputable def sigCoef (d : ℕ) (w : ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∑ m : Fin (cD d), ∑ m' : Fin (cD d), kapD d m * (-lamD m) ^ i * (kapD d m' * (-lamD m') ^ j) *
    w (lamD m + lamD m') / (lamD m + lamD m')

theorem mul_vecMulVec_mul_transpose {n : Type*} [Fintype n] (M : Matrix n n ℝ) (b : n → ℝ) (i j : n) :
    (M * vecMulVec b b * Mᵀ) i j = (M *ᵥ b) i * (M *ᵥ b) j := by
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem exp_smul_transpose (r : ℝ) :
    NormedSpace.exp (r • (matA d).transpose) = (NormedSpace.exp (r • matA d)).transpose := by
  rw [← transpose_smul, Matrix.exp_transpose]

theorem gK_mul_gK (i j : ℕ) (v : ℝ) : gK d i v * gK d j v = ∑ m : Fin (cD d), ∑ m' : Fin (cD d),
    kapD d m * (-lamD m) ^ i * (kapD d m' * (-lamD m') ^ j) * Real.exp (-(lamD m + lamD m') * v) := by
  unfold gK expSum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [show -(lamD m + lamD m') * v = -lamD m * v + -lamD m' * v by ring, Real.exp_add]; ring

theorem integral_exp_neg_mul_interval {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ∫ v in (0 : ℝ)..r, Real.exp (-c * v) = (1 - Real.exp (-c * r)) / c := by
  have hF : ∀ v, HasDerivAt (fun v => -Real.exp (-c * v) / c) (Real.exp (-c * v)) v := fun v => by
    have := ((hasDerivAt_id v).const_mul (-c)).exp
    simp only [id, mul_one] at this
    exact (this.neg.div_const c).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

theorem integrableOn_Ioi_exp_neg_mul (lam : ℝ) (hlam : 0 < lam) : IntegrableOn (fun v => Real.exp (-lam * v)) (Ioi 0) :=
  (integrableOn_exp_mul_const lam hlam 1).congr_fun (fun _ _ => mul_one _) measurableSet_Ioi

theorem lamD_add_pos (m m' : ℕ) : 0 < lamD m + lamD m' := add_pos (lamD_pos m) (lamD_pos m')

/-- `Σ = sigmaInf d` in coefficient form. -/
theorem sigmaInf_eq (hd : Even d) (hd4 : 4 ≤ d) (i j : Fin (cD d)) :
    sigmaInf d i j = sigCoef d (fun _ => 1) i j := by
  unfold sigmaInf sigCoef
  have e : ∀ v : ℝ, (NormedSpace.exp (v • matA d) * vecMulVec (vecB d) (vecB d) *
      NormedSpace.exp (v • (matA d).transpose)) i j = gK d i v * gK d j v := fun v => by
    rw [exp_smul_transpose, mul_vecMulVec_mul_transpose, exp_smul_matA_mulVec_vecB hd hd4]
  simp_rw [e, gK_mul_gK]
  rw [integral_finsetSum]
  swap
  · exact fun m _ => integrable_finsetSum _ fun m' _ => (integrableOn_Ioi_exp_neg_mul _ (lamD_add_pos m m')).const_mul _
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum]
  swap
  · exact fun m' _ => (integrableOn_Ioi_exp_neg_mul _ (lamD_add_pos m m')).const_mul _
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [integral_const_mul, integral_exp_neg_mul_Ioi (lamD_add_pos m m')]
  ring

/-- `Σ_r = sigmaR d r` in coefficient form (`r ≥ 0`). -/
theorem sigmaR_eq (hd : Even d) (hd4 : 4 ≤ d) {r : ℝ} (hr : 0 ≤ r) (i j : Fin (cD d)) :
    sigmaR d r i j = sigCoef d (fun s => 1 - Real.exp (-s * r)) i j := by
  unfold sigmaR sigCoef
  have e : ∀ v : ℝ, (NormedSpace.exp (v • matA d) * vecMulVec (vecB d) (vecB d) *
      NormedSpace.exp (v • (matA d).transpose)) i j = gK d i v * gK d j v := fun v => by
    rw [exp_smul_transpose, mul_vecMulVec_mul_transpose, exp_smul_matA_mulVec_vecB hd hd4]
  simp_rw [e, gK_mul_gK]
  have hint : ∀ c : ℝ, IntegrableOn (fun v => Real.exp (c * v)) (Ioc 0 r) := fun c =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_finsetSum]
  swap
  · exact fun m _ => integrable_finsetSum _ fun m' _ => (hint _).const_mul _
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum]
  swap
  · exact fun m' _ => (hint _).const_mul _
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hr,
    integral_exp_neg_mul_interval (lamD_add_pos m m') r]
  ring

end Sigma

/-! ### `Cov(Ξ♭(W)_t) = Σ` -/

section CovX

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → C(ℝ, ℝ)} {d : ℕ}

/-- **Lemma 3.12(b)**: `Cov(Ξ♭(W)_{t,i}, Ξ♭(W)_{t,j}) = Σ_{ij}`. -/
theorem covariance_xiFlat_same (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ)
    (i j : Fin (cD d)) :
    cov[fun ω => xiFlat d (W ω) t i, fun ω => xiFlat d (W ω) t j; P] = sigmaInf d i j := by
  have := hW.isProbabilityMeasure
  rw [covariance_eq_sub (memLp_xiFlat hd hd4 hW t i) (memLp_xiFlat hd hd4 hW t j), integral_xiFlat hd hd4 hW,
    integral_xiFlat hd hd4 hW, mul_zero, sub_zero, sigmaInf_eq hd hd4]
  set c : Fin (cD d) → Fin (cD d) → ℝ := fun i m => kapD d m * (-lamD m) ^ ((i : ℕ) + 1)
  have hae : ∀ᵐ ω ∂P, ((fun ω => xiFlat d (W ω) t i) * fun ω => xiFlat d (W ω) t j) ω =
      ∑ m : Fin (cD d), ∑ m' : Fin (cD d),
        c i m * c j m' * (ouInt (lamD m) t (W ω) * ouInt (lamD m') t (W ω)) := by
    filter_upwards [hW.ae_polyGrowth] with ω hω
    simp only [Pi.mul_apply]
    rw [xiFlat_eq_sum_ouInt hd hd4 hω, xiFlat_eq_sum_ouInt hd hd4 hω, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by simp only [c]; ring
  have hJJ : ∀ m m' : Fin (cD d), Integrable (fun ω => ouInt (lamD m) t (W ω) * ouInt (lamD m') t (W ω)) P :=
    fun m m' => (memLp_ouInt hW (lamD_pos m) t).integrable_mul (memLp_ouInt hW (lamD_pos m') t)
  rw [integral_congr_ae hae, integral_finsetSum]
  swap
  · exact fun m _ => integrable_finsetSum _ fun m' _ => (hJJ m m').const_mul _
  unfold sigCoef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum]
  swap
  · exact fun m' _ => (hJJ m m').const_mul _
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [integral_const_mul, integral_ouInt_mul_ouInt hW (lamD_pos m) (lamD_pos m') t]
  have h1 := (lamD_pos m).ne'
  have h2 := (lamD_pos m').ne'
  have h3 := (lamD_add_pos m m').ne'
  simp only [c, pow_succ]
  field_simp

end CovX

end LBMHigherDim
