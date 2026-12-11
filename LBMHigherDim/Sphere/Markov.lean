import LBMHigherDim.Sphere.Covariance
import GMCTilings.Forgetting.Past
import Mathlib

/-!
# The Markov structure of the stationary solution (blueprint L4, Lemma 3.12(b),(c), Corollary L4.17(b))

For a two-sided Brownian motion `W` and `X = Ξ♭(W)`:
* `indepFun_pastAt_futAt`: the recentred past `pastAt t W` and the future increments `futAt t W` are independent;
* `map_xiFlat_shift`: `X` is stationary;
* `indepFun_markov_past`, `indepFun_markov_incr`: `X_{t+r} − e^{rA} X_t` (a.s. `= Ξ♭(θ_t W)_r`) is independent of
  `(X_u)_{u ≤ t}` and of the increments `(W_u − W_v)_{u,v ≤ t}`;
* `covariance_xiFlat_shift`: `Cov(X_{t+u}, X_t) = e^{uA} Σ`; `covariance_markov`: `Cov(X_{t+r} − e^{rA} X_t) = Σ_r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → C(ℝ, ℝ)} {d : ℕ}

theorem covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- **The past increments and the future increments of a two-sided Brownian motion are independent.** -/
theorem indepFun_pastAt_futAt (hW : GMCTilings.IsBMPath W P) (t : ℝ) :
    IndepFun (fun ω => pastAt t (W ω)) (fun ω => GMCTilings.Forgetting.futAt t (W ω)) P := by
  have := hW.isProbabilityMeasure
  have hG : IsGaussianProcess (Sum.elim (fun (s : ℝ) ω => pastAt t (W ω) s)
      (fun (v : ℝ) ω => GMCTilings.Forgetting.futAt t (W ω) v)) P := by
    refine GMCTilings.isGaussianProcess_finsetSum hW.gaussian (ι := Bool)
      (Sum.elim (fun _ => Finset.univ) (fun _ => Finset.univ))
      (Sum.elim (fun _ b => if b then 1 else -1) (fun _ b => if b then 1 else -1))
      (Sum.elim (fun s b => if b then min s t else t) (fun v b => if b then t + max v 0 else t)) ?_
    rintro (s | v) ω
    · simp [pastAt, sub_eq_add_neg]
    · simp [GMCTilings.Forgetting.futAt, sub_eq_add_neg]
  have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (s : ℝ) ω => pastAt t (W ω) s) (Y := fun (v : ℝ) ω => GMCTilings.Forgetting.futAt t (W ω) v) hG
    (fun s => ((ContinuousMap.measurable_eval s).comp ((measurable_pastAt t).comp hW.measurable)).aemeasurable)
    (fun v => ((ContinuousMap.measurable_eval v).comp
      ((GMCTilings.Forgetting.measurable_futAt t).comp hW.measurable)).aemeasurable)
    (fun s v => by
      show cov[fun ω => W ω (min s t) - W ω t, fun ω => W ω (t + max v 0) - W ω t; P] = 0
      rw [hW.covariance_incr]
      have h1 : min s t ≤ t := min_le_right _ _
      have h2 : 0 ≤ max v 0 := le_max_right _ _
      rw [abs_of_nonpos (by linarith : min s t - t ≤ 0), abs_of_nonpos (by linarith : t - (t + max v 0) ≤ 0),
        abs_of_nonpos (by linarith : min s t - (t + max v 0) ≤ 0), sub_self, abs_zero]
      ring)
  rw [IndepFun_iff_Indep] at hind ⊢
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (GMCTilings.Forgetting.comap_le_comap_coord _))
    (GMCTilings.Forgetting.comap_le_comap_coord _)

/-- **Stationarity** (Lemma 3.12(b)): `(X_{t+r})_t` has the law of `(X_t)_t`. -/
theorem map_xiFlat_shift (d : ℕ) (hW : GMCTilings.IsBMPath W P) (r : ℝ) :
    P.map (fun ω t => xiFlat d (W ω) (t + r)) = P.map (fun ω t => xiFlat d (W ω) t) := by
  have hΦ : Measurable fun w : C(ℝ, ℝ) => fun t => xiFlat d w t :=
    measurable_pi_iff.2 fun t => measurable_xiFlat_apply d t
  have e : (fun ω t => xiFlat d (W ω) (t + r)) = (fun w : C(ℝ, ℝ) => fun t => xiFlat d w t) ∘
      (fun ω => GMCTilings.pathShift r (W ω)) := by
    funext ω t; simp [xiFlat_pathShift]
  have hS := hW.pathShift r
  rw [e, ← Measure.map_map hΦ hS.measurable, hS.map_eq hW, Measure.map_map hΦ hW.measurable]
  rfl

/-- The Markov increment `X_{t+r} − e^{rA} X_t`. -/
noncomputable def markovIncr (d : ℕ) (W : Ω → C(ℝ, ℝ)) (t r : ℝ) (ω : Ω) : Fin (cD d) → ℝ :=
  xiFlat d (W ω) (t + r) - NormedSpace.exp (r • matA d) *ᵥ xiFlat d (W ω) t

theorem ae_markovIncr_eq (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    markovIncr d W t r =ᵐ[P] fun ω => xiFlat d (GMCTilings.Forgetting.futAt t (W ω)) r :=
  hW.ae_polyGrowth.mono fun _ hω => xiFlat_add_sub_exp hd hd4 hω t hr

/-- **Lemma 3.12(c)**: the Markov increment is independent of the past `(X_u)_{u ≤ t}`. -/
theorem indepFun_markov_past (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : IndepFun (markovIncr d W t r) (fun ω (u : Iic t) => xiFlat d (W ω) u) P := by
  have hψ : Measurable fun p : C(ℝ, ℝ) => fun (u : Iic t) => xiFlat d p u :=
    measurable_pi_iff.2 fun u => measurable_xiFlat_apply d u
  have h := (indepFun_pastAt_futAt hW t).symm.comp (measurable_xiFlat_apply d r) hψ
  refine h.congr (ae_markovIncr_eq hd hd4 hW t hr).symm (ae_of_all _ fun ω => ?_)
  funext u
  exact xiFlat_pastAt d (W ω) u.2

/-- **Corollary L4.17(b)**: the Markov increment is independent of the past increments `W_u − W_v`, `u, v ≤ t`. -/
theorem indepFun_markov_incr (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : IndepFun (markovIncr d W t r) (fun ω (p : Iic t × Iic t) => W ω p.1 - W ω p.2) P := by
  have hψ : Measurable fun q : C(ℝ, ℝ) => fun (p : Iic t × Iic t) => q p.1 - q p.2 :=
    measurable_pi_iff.2 fun p => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have h := (indepFun_pastAt_futAt hW t).symm.comp (measurable_xiFlat_apply d r) hψ
  refine h.congr (ae_markovIncr_eq hd hd4 hW t hr).symm (ae_of_all _ fun ω => ?_)
  funext p
  simp only [Function.comp, pastAt, ContinuousMap.coe_mk, min_eq_left (mem_Iic.1 p.1.2),
    min_eq_left (mem_Iic.1 p.2.2)]
  ring

theorem memLp_markovIncr (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t r : ℝ) (i : Fin (cD d)) :
    MemLp (fun ω => markovIncr d W t r ω i) 2 P := by
  have := hW.isProbabilityMeasure
  unfold markovIncr
  simp only [Pi.sub_apply, mulVec, dotProduct]
  exact (memLp_xiFlat hd hd4 hW _ i).sub (memLp_finsetSum _ fun k _ => (memLp_xiFlat hd hd4 hW t k).const_mul _)

theorem covariance_markov_xiFlat (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (i : Fin (cD d)) {u : ℝ} (hu : u ≤ t) (j : Fin (cD d)) :
    cov[fun ω => markovIncr d W t r ω i, fun ω => xiFlat d (W ω) u j; P] = 0 := by
  have h := (indepFun_markov_past hd hd4 hW t hr).comp (measurable_pi_apply i)
    (measurable_pi_apply j |>.comp (measurable_pi_apply (⟨u, hu⟩ : Iic t)))
  exact h.covariance_eq_zero (memLp_markovIncr hd hd4 hW t r i) (memLp_xiFlat hd hd4 hW u j)

/-- **Lemma 3.12(b)**: `Cov(X_{t+u,i}, X_{t,j}) = (e^{uA} Σ)_{ij}`. -/
theorem covariance_xiFlat_shift (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) {u : ℝ}
    (hu : 0 ≤ u) (i j : Fin (cD d)) :
    cov[fun ω => xiFlat d (W ω) (t + u) i, fun ω => xiFlat d (W ω) t j; P] =
      (NormedSpace.exp (u • matA d) * sigmaInf d) i j := by
  have := hW.isProbabilityMeasure
  set E := NormedSpace.exp (u • matA d)
  have hae : (fun ω => xiFlat d (W ω) (t + u) i) =
      (fun ω => ∑ k, E i k * xiFlat d (W ω) t k) + fun ω => markovIncr d W t u ω i := by
    funext ω; simp [markovIncr, mulVec, dotProduct, E]
  rw [hae, covariance_add_left (memLp_finsetSum _ fun k _ => (memLp_xiFlat hd hd4 hW t k).const_mul _)
    (memLp_markovIncr hd hd4 hW t u i) (memLp_xiFlat hd hd4 hW t j),
    covariance_markov_xiFlat hd hd4 hW t hu i le_rfl j, add_zero,
    covariance_fun_sum_left (fun k => (memLp_xiFlat hd hd4 hW t k).const_mul _) (memLp_xiFlat hd hd4 hW t j)]
  simp_rw [covariance_const_mul_left, covariance_xiFlat_same hd hd4 hW, Matrix.mul_apply]

theorem mul_vecMulVec_mul_transpose' {n : Type*} [Fintype n] (M : Matrix n n ℝ) (a b : n → ℝ) :
    M * vecMulVec a b * Mᵀ = vecMulVec (M *ᵥ a) (M *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem sigmaInf_eq_sum (hd : Even d) (hd4 : 4 ≤ d) :
    sigmaInf d = ∑ m : Fin (cD d), ∑ m' : Fin (cD d), (kapD d m * kapD d m' / (lamD m + lamD m')) •
      vecMulVec (fun k : Fin (cD d) => (-lamD m) ^ (k : ℕ)) (fun l : Fin (cD d) => (-lamD m') ^ (l : ℕ)) := by
  ext i j
  rw [sigmaInf_eq hd hd4, sigCoef]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring

theorem exp_smul_matA_mulVec_eigen (hd : Even d) (hd4 : 4 ≤ d) (r : ℝ) (m : Fin (cD d)) :
    NormedSpace.exp (r • matA d) *ᵥ (fun k : Fin (cD d) => (-lamD m) ^ (k : ℕ)) =
      fun k : Fin (cD d) => Real.exp (-lamD m * r) * (-lamD m) ^ (k : ℕ) := by
  have hv : (vanD d)⁻¹ *ᵥ (fun l : Fin (cD d) => (-lamD m) ^ (l : ℕ)) = Pi.single m 1 := by
    have : (fun l : Fin (cD d) => (-lamD m) ^ (l : ℕ)) = vanD d *ᵥ Pi.single m 1 := by
      funext l; simp [vanD, mulVec_single]
    rw [this, mulVec_mulVec, inv_mul_vanD, one_mulVec]
  rw [exp_smul_matA_mulVec hd hd4, hv]
  funext k
  unfold expSum
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

/-- `(e^{rA} Σ e^{rA}ᵀ)_{ij} = σ^{(e^{−sr})}_{ij}` (eigenvector expansion). -/
theorem exp_mul_sigmaInf_mul_transpose (hd : Even d) (hd4 : 4 ≤ d) (r : ℝ) (i j : Fin (cD d)) :
    (NormedSpace.exp (r • matA d) * sigmaInf d * (NormedSpace.exp (r • matA d))ᵀ) i j =
      sigCoef d (fun s => Real.exp (-s * r)) i j := by
  rw [sigmaInf_eq_sum hd hd4]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul_transpose',
    exp_smul_matA_mulVec_eigen hd hd4, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  unfold sigCoef
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  beta_reduce
  rw [show -(lamD m + lamD m') * r = -lamD m * r + -lamD m' * r by ring, Real.exp_add]
  ring

/-- **Lemma 3.12(c)**: `Cov(X_{t+r} − e^{rA} X_t) = Σ_r`. -/
theorem covariance_markov (hd : Even d) (hd4 : 4 ≤ d) (hW : GMCTilings.IsBMPath W P) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (i j : Fin (cD d)) :
    cov[fun ω => markovIncr d W t r ω i, fun ω => markovIncr d W t r ω j; P] = sigmaR d r i j := by
  have := hW.isProbabilityMeasure
  have hD : ∀ i, (fun ω => markovIncr d W t r ω i) =
      fun ω => xiFlat d (W ω) (t + r) i - ∑ k, NormedSpace.exp (r • matA d) i k * xiFlat d (W ω) t k := fun i => by
    funext ω; simp [markovIncr, mulVec, dotProduct]
  have hsum : ∀ i, MemLp (fun ω => ∑ k, NormedSpace.exp (r • matA d) i k * xiFlat d (W ω) t k) 2 P := fun i =>
    memLp_finsetSum _ fun k _ => (memLp_xiFlat hd hd4 hW t k).const_mul _
  -- `Cov(D_i, D_j) = Cov(X_{t+r,i}, D_j)`
  have h1 : cov[fun ω => markovIncr d W t r ω i, fun ω => markovIncr d W t r ω j; P] =
      cov[fun ω => xiFlat d (W ω) (t + r) i, fun ω => markovIncr d W t r ω j; P] := by
    conv_lhs => rw [hD i]
    rw [covariance_fun_sub_left (memLp_xiFlat hd hd4 hW _ i) (hsum i) (memLp_markovIncr hd hd4 hW t r j),
      covariance_fun_sum_left (fun k => (memLp_xiFlat hd hd4 hW t k).const_mul _) (memLp_markovIncr hd hd4 hW t r j)]
    have : ∀ k, cov[fun ω => NormedSpace.exp (r • matA d) i k * xiFlat d (W ω) t k, fun ω => markovIncr d W t r ω j; P] = 0 := fun k => by
      rw [covariance_const_mul_left, covariance_comm, covariance_markov_xiFlat hd hd4 hW t hr j le_rfl k, mul_zero]
    simp_rw [this, Finset.sum_const_zero, sub_zero]
  rw [h1, hD j, covariance_fun_sub_right (memLp_xiFlat hd hd4 hW _ i) (memLp_xiFlat hd hd4 hW _ j) (hsum j),
    covariance_fun_sum_right (fun k => (memLp_xiFlat hd hd4 hW t k).const_mul _) (memLp_xiFlat hd hd4 hW _ i),
    covariance_xiFlat_same hd hd4 hW]
  simp_rw [covariance_const_mul_right, covariance_xiFlat_shift hd hd4 hW t hr]
  have key : ∑ x, NormedSpace.exp (r • matA d) j x * (NormedSpace.exp (r • matA d) * sigmaInf d) i x =
      sigCoef d (fun s => Real.exp (-s * r)) i j := by
    rw [← exp_mul_sigmaInf_mul_transpose hd hd4 r i j]
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [sigmaR_eq hd hd4 hr, sigmaInf_eq hd hd4, key]
  unfold sigCoef
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m' _ => ?_
  ring

end LBMHigherDim
