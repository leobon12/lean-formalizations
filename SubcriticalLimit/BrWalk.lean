import SubcriticalLimit.BrStep

/-!
# Gaussian walks and bridges at integer times

`IsWalk μ S`: `S` is a centered Gaussian process on `ℕ` with covariance `min j k` (Brownian motion sampled at integer times).
`IsBridge μ n B`: `(B k)_{k ≤ n}` is a centered Gaussian vector with covariance `j (n - k) / n`, `j ≤ k` (the standard bridge from zero to zero over `[0, n]`).
The process `B k / (n - k)` has independent increments; `S k - (k / n) S n` is a bridge and is independent of `S n`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SubcriticalLimit.Br

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A standard Gaussian walk: Brownian motion sampled at the integer times. -/
structure IsWalk (μ : Measure Ω) (S : ℕ → Ω → ℝ) : Prop where
  gauss : IsGaussianProcess S μ
  mean : ∀ k, ∫ ω, S k ω ∂μ = 0
  cov : ∀ j k, j ≤ k → cov[S j, S k; μ] = j

/-- The standard Brownian bridge from zero to zero over `[0, n]`, sampled at the integer times `0, …, n`
(the values `B k` for `k > n` play no role). -/
structure IsBridge (μ : Measure Ω) (n : ℕ) (B : ℕ → Ω → ℝ) : Prop where
  gauss : IsGaussianProcess (fun (k : Set.Iic n) => B k) μ
  mean : ∀ k ≤ n, ∫ ω, B k ω ∂μ = 0
  cov : ∀ j k, j ≤ k → k ≤ n → cov[B j, B k; μ] = j * (n - k) / n

/-- Combinations of two values of a Gaussian process. -/
theorem gauss_lin2 {T S : Type*} {X : T → Ω → ℝ} (h : IsGaussianProcess X μ) (f g : S → T) (a b : S → ℝ) :
    IsGaussianProcess (fun s ω => a s * X (f s) ω + b s * X (g s) ω) μ := by
  classical
  exact h.of_isGaussianProcess fun s => ⟨{f s, g s},
    { toFun := fun x => a s * x ⟨f s, by simp⟩ + b s * x ⟨g s, by simp⟩
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring },
    by simp⟩

theorem memLp_of_gauss {T : Type*} {X : T → Ω → ℝ} (h : IsGaussianProcess X μ) (t : T) : MemLp (X t) 2 μ :=
  (h.hasGaussianLaw_eval t).memLp_two

/-- Covariance of combinations of two values. -/
theorem cov_lin2 [IsProbabilityMeasure μ] {X Y Z W : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) (a b c d : ℝ) :
    cov[fun ω => a * X ω + b * Y ω, fun ω => c * Z ω + d * W ω; μ] =
      a * c * cov[X, Z; μ] + a * d * cov[X, W; μ] + b * c * cov[Y, Z; μ] + b * d * cov[Y, W; μ] := by
  have e1 : (fun ω => a * X ω + b * Y ω) = (fun ω => a * X ω) + fun ω => b * Y ω := rfl
  have e2 : (fun ω => c * Z ω + d * W ω) = (fun ω => c * Z ω) + fun ω => d * W ω := rfl
  rw [e1, e2, covariance_add_left (hX.const_mul a) (hY.const_mul b) ((hZ.const_mul c).add (hW.const_mul d)),
    covariance_add_right (hX.const_mul a) (hZ.const_mul c) (hW.const_mul d),
    covariance_add_right (hY.const_mul b) (hZ.const_mul c) (hW.const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- A single variable independent of a process, from zero covariances. -/
theorem indep_of_cov {S : Type*} {X : Ω → ℝ} {Y : S → Ω → ℝ} (h : IsGaussianProcess (Sum.elim (fun _ : Unit => X) Y) μ)
    (hc : ∀ s, cov[X, Y s; μ] = 0) : IndepFun X (fun ω s => Y s ω) μ := by
  have := h.indepFun_of_covariance_eq_zero (fun _ => h.aemeasurable (Sum.inl ())) (fun t => h.aemeasurable (Sum.inr t)) (fun _ t => hc t)
  exact this.comp (φ := fun f : Unit → ℝ => f ()) (ψ := id) (measurable_pi_apply ()) measurable_id

/-- A walk from its bridge. -/
theorem IsWalk.isBridge [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (h : IsWalk μ S) {n : ℕ} (hn : 1 ≤ n) :
    IsBridge μ n fun k ω => S k ω - k / n * S n ω := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm := memLp_of_gauss h.gauss
  have e : ∀ k : ℕ, (fun ω => S k ω - k / n * S n ω) = fun ω => 1 * S k ω + (-(k / n)) * S n ω := fun k => by funext ω; ring
  refine ⟨?_, fun k _ => ?_, fun j k hjk hk => ?_⟩
  · convert gauss_lin2 h.gauss (fun k : Set.Iic n => (k : ℕ)) (fun _ => n) (fun _ => 1) (fun k => -((k : ℕ) / n : ℝ)) using 2 with k
    exact e k
  · rw [integral_sub ((hm k).integrable one_le_two) (((hm n).integrable one_le_two).const_mul _), integral_const_mul, h.mean, h.mean]; simp
  · simp only [e]
    rw [cov_lin2 (hm j) (hm n) (hm k) (hm n), h.cov j k hjk, h.cov j n (hjk.trans hk), covariance_comm, h.cov k n hk, h.cov n n le_rfl]
    field_simp
    ring

/-- The bridge of a walk is independent of the endpoint. -/
theorem IsWalk.indep_endpoint [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (h : IsWalk μ S) {n : ℕ} (hn : 1 ≤ n) :
    IndepFun (S n) (fun ω (k : Set.Iic n) => S k ω - (k : ℕ) / n * S n ω) μ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm := memLp_of_gauss h.gauss
  refine indep_of_cov (Y := fun (k : Set.Iic n) ω => S k ω - (k : ℕ) / n * S n ω) ?_ fun k => ?_
  · convert gauss_lin2 h.gauss (Sum.elim (fun _ : Unit => n) (fun k : Set.Iic n => (k : ℕ))) (fun _ => n) (fun _ => 1)
      (Sum.elim (fun _ => 0) (fun k => -((k : ℕ) / n : ℝ))) using 2 with s
    rcases s with s | s
    · funext ω; simp
    · funext ω; simp; ring
  · have e : (fun ω => S k ω - (k : ℕ) / n * S n ω) = fun ω => 1 * S k ω + (-((k : ℕ) / n)) * S n ω := by funext ω; ring
    have e' : cov[S n, fun ω => S k ω - (k : ℕ) / n * S n ω; μ] =
        cov[fun ω => 1 * S n ω + 0 * S n ω, fun ω => 1 * S k ω + (-((k : ℕ) / n)) * S n ω; μ] := by
      rw [e]; congr 1; funext ω; ring
    rw [e', cov_lin2 (hm n) (hm n) (hm k) (hm n), covariance_comm (S n) (S k), h.cov k n k.2, h.cov n n le_rfl]
    field_simp
    ring

/-- Doob's transform of the bridge, stopped at time `n - 1`. -/
noncomputable def doob (n : ℕ) (B : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := ((n : ℝ) - (min j (n - 1) : ℕ))⁻¹ * B (min j (n - 1)) ω

/-- The variance function of the transform. -/
noncomputable def doobVar (n j : ℕ) : ℝ := (min j (n - 1) : ℕ) / (n * (n - (min j (n - 1) : ℕ)))

section doob

variable {n : ℕ} {B : ℕ → Ω → ℝ}

theorem doob_gauss (h : IsBridge μ n B) : IsGaussianProcess (doob n B) μ := by
  have h1 := gauss_lin2 h.gauss (fun j : ℕ => (⟨min j (n - 1), by simp⟩ : Set.Iic n)) (fun j => ⟨min j (n - 1), by simp⟩)
    (fun j => ((n : ℝ) - (min j (n - 1) : ℕ))⁻¹) (fun _ => 0)
  convert h1 using 3
  simp [doob]

theorem doob_mean (h : IsBridge μ n B) (j : ℕ) : ∫ ω, doob n B j ω ∂μ = 0 := by
  simp only [doob]
  rw [integral_const_mul, h.mean _ (by omega), mul_zero]

theorem doob_cov (h : IsBridge μ n B) (hn : 1 ≤ n) {i j : ℕ} (hij : i ≤ j) : cov[doob n B i, doob n B j; μ] = doobVar n i := by
  have hu : ∀ j, ((min j (n - 1) : ℕ) : ℝ) < n := fun j => by exact_mod_cast (by omega : min j (n - 1) < n)
  have h1 := sub_pos.2 (hu i); have h2 := sub_pos.2 (hu j)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold doob doobVar
  rw [covariance_const_mul_left, covariance_const_mul_right, h.cov _ _ (by omega) (by omega)]
  field_simp

theorem doob_diff_cov [IsProbabilityMeasure μ] (h : IsBridge μ n B) (hn : 1 ≤ n) {i j k l : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    cov[fun ω => doob n B j ω - doob n B i ω, fun ω => doob n B l ω - doob n B k ω; μ] = 0 := by
  have hm := memLp_of_gauss (doob_gauss h)
  have e : ∀ i j, (fun ω => doob n B j ω - doob n B i ω) = fun ω => 1 * doob n B j ω + (-1) * doob n B i ω := fun i j => by funext ω; ring
  rw [e, e, cov_lin2 (hm _) (hm _) (hm _) (hm _), doob_cov h hn (hjk.trans hkl), doob_cov h hn hjk, doob_cov h hn (by omega), doob_cov h hn (by omega)]
  ring

theorem doob_indep [IsProbabilityMeasure μ] (h : IsBridge μ n B) (hn : 1 ≤ n) (k l : ℕ) :
    IndepFun (fun ω => doob n B (k + l) ω - doob n B k ω) (fun ω j => doob n B (k + l + j) ω - doob n B (k + l) ω) μ := by
  refine indep_of_cov (Y := fun j ω => doob n B (k + l + j) ω - doob n B (k + l) ω) ?_ fun j =>
    doob_diff_cov h hn (by omega) le_rfl (by omega)
  convert gauss_lin2 (doob_gauss h) (Sum.elim (fun _ : Unit => k + l) (fun j => k + l + j)) (Sum.elim (fun _ => k) (fun _ => k + l))
    (fun _ => 1) (fun _ => -1) using 2 with s
  rcases s with s | s <;> · funext ω; simp; ring

/-- The increments of the transform are Gaussian. -/
theorem doob_diff_law [IsProbabilityMeasure μ] (h : IsBridge μ n B) (hn : 1 ≤ n) {i j : ℕ} (hij : i ≤ j) :
    μ.map (fun ω => doob n B j ω - doob n B i ω) = gaussianReal 0 (doobVar n j - doobVar n i).toNNReal := by
  have hm := memLp_of_gauss (doob_gauss h)
  rw [((doob_gauss h).hasGaussianLaw_fun_sub (s := j) (t := i)).map_eq_gaussianReal]
  have e : (fun ω => doob n B j ω - doob n B i ω) = fun ω => 1 * doob n B j ω + (-1) * doob n B i ω := by funext ω; ring
  congr 2
  · rw [integral_sub ((hm j).integrable one_le_two) ((hm i).integrable one_le_two), doob_mean h, doob_mean h, sub_zero]
  · have e2 := covariance_self (μ := μ) (X := fun ω => doob n B j ω - doob n B i ω) ((hm j).sub (hm i)).aestronglyMeasurable.aemeasurable
    rw [← e2, e, cov_lin2 (hm _) (hm _) (hm _) (hm _), doob_cov h hn le_rfl,
      covariance_comm (doob n B j) (doob n B i), doob_cov h hn hij, doob_cov h hn le_rfl]
    ring

end doob

/-- A centered Gaussian variable is below `M` standard deviations with probability at most `Φ(M)`. -/
theorem gauss_le {X : Ω → ℝ} (hX : AEMeasurable X μ) {v : ℝ} (hlaw : μ.map X = gaussianReal 0 v.toNNReal) {D M : ℝ}
    (hv : 0 < v) (hD : D ≤ √v * M) : μ {ω | X ω ≤ D} ≤ gaussianReal 0 1 (Set.Iic M) := by
  have h1 : μ {ω | X ω ≤ D} = (μ.map X) (Set.Iic D) := by rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iic]; rfl
  have h2 : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv.le, hv.le]
  rw [h1, hlaw, h2, Measure.map_apply (by fun_prop) measurableSet_Iic]
  refine measure_mono fun x hx => ?_
  have : √v * x ≤ √v * M := le_trans hx hD
  exact le_of_mul_le_mul_left this (Real.sqrt_pos.2 hv)

/-- `Φ(M) ≤ exp (-δ)` for some `δ > 0`. -/
theorem exists_delta (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧ gaussianReal 0 1 (Set.Iic M) ≤ ENNReal.ofReal (Real.exp (-δ)) := by
  have h1 : gaussianReal 0 1 (Set.Ioi M) ≠ 0 := fun h0 => by
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    simp at this
  have h2 : gaussianReal 0 1 (Set.Iic M) < 1 := by
    rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h1
  set p := (gaussianReal 0 1 (Set.Iic M)).toReal with hp
  have hp1 : p < 1 := by rw [hp, ← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal h2.ne_top ENNReal.one_ne_top).2 h2
  have hm : 0 < max p (1 / 2) := lt_max_of_lt_right (by norm_num)
  refine ⟨-Real.log (max p (1 / 2)), neg_pos.2 (Real.log_neg hm (max_lt hp1 (by norm_num))), ?_⟩
  rw [neg_neg, Real.exp_log hm, ← ENNReal.ofReal_toReal h2.ne_top]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

end SubcriticalLimit.Br
