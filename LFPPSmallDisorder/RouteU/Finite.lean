import LFPPSmallDisorder.Defs.Periodic
import LFPPSmallDisorder.Defs.Parisi
import LFPPSmallDisorder.Defs.Guerra
import LFPPSmallDisorder.Profile.Mixture
import LFPPSmallDisorder.Profile.PSD
import LFPPSmallDisorder.Cycle.Resolvent
import LFPPSmallDisorder.Guerra.Shell
import LQGDimension.Statement.Defs
import LQGMetric.Papers.DDDF.L23Gauss

/-!
# U7 — Route U on the `N`-fold product of a finite family

Packet P-LS-U7 of `planning/PACKETS-LS.md` (nodes `RU:U7`, `RU:U7#shell-variance`, `RU:U7#inner-ball`,
`RU:U7#tail`, `RU:anchor-ub`, `RU:anchor-ub#W-instance`, `SD:eq2.7#dictionary`, `SD:s2.1-site-fields`,
`SD:eq2.3`; source SD §2.1–2.2 l. 241–299, BAK5 survey U7, U9; audit AUD-U7 repairs R-1, R-3).

Headline `P_U7_routeU_finite` (probe statement verbatim): for a finite family `F` of periodic
configurations and `β ≥ β₀ = max(1, η_F⁻¹)`, if every radius `r ≥ β⁻²` has a `k`-level witness with
`λ ≤ β³` and `A^full ≤ 2P`, then `β E max_F (X + perDrift) ≤ mM (max(P, 0) + C₀ (1 + log β))`.

**Proof.**
* *Step 1* (`mul_integral_iSup_le`): `β E max ≤ E log Σ_F e^{βX + β perDrift}`; the Gaussian vector
  `βX` has covariance `(β 1) C (β 1)ᵀ` (`mvG_map_matL`: linear images of `multivariateGaussian`).
* *Replicas* (`integral_logSum_tensor`): on `F^N` with the field `Σ_i X^{(i)}_{σ_i}` (covariance
  `sumMat · (1 ⊗ C) · sumMatᵀ`) the free energy is exactly `N` times that of `F`. The product
  configuration has `n = N m` components per site (`ptN`), its energy is `½⟨u, (µ' + tL)u⟩` with
  `t = βa/h`, `µ' = βµh` (`neg_quadCyc_ptN`, `SD:eq2.7#dictionary`), and the covariance dominates
  `Mn B̃(|u − v|²/(Mn))`, `B̃ = β²hB`, by Jensen for the convex `B` (`dom_ptN`, `SD:eq2.3`), with
  equality on the diagonal (`diag_ptN`).
* *Pieces* (radius `s = |u|²/(Mn)`): the configuration with `s = 0` (at most one;
  `single_piece_bound`); the inner region `0 < s < β⁻²` (`inner_piece_bound`: `P_U4_shell_bound` at the
  `0`-level witness with `µ' + λ = β²` on `[r_min, β⁻²)`, so no Euclidean packing is used — AUD-U7 R-1);
  the shells `[β⁻² + jδ, β⁻² + (j+1)δ)`, `δ = (β²h|B'(−2)| + β³ + 1)⁻¹` (`shell_piece_bound`:
  `P_U4_shell_bound` at the witnesses of the hypothesis). Their number `K` does not depend on `N` (the
  point set is bounded: no tail). Empty pieces are dropped (AUD-U7 R-3).
* *Union* (`integral_logSum_le_of_pieces`, `RU:U7#shell-variance` without truncation): the Gaussian
  Poincaré inequality at finite index (`SupLip.variance_le`, from
  `LQGMetric.GaussConc.variance_le_of_lipschitz_vector`) gives
  `E log Σ ≤ log K + max_pieces + K (√(Mn β² h B(0)) + 1)`; dividing by `N` and taking `N` large
  (`choose_N`) leaves an error `≤ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

namespace RouteU7

/-! ## Linear images of centred multivariate Gaussians -/

section Gauss

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]



/-- The linear map `x ↦ A x` between Euclidean spaces. -/
def matL (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

lemma matL_apply (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (k : κ) :
    matL A x k = ∑ i, A k i * x i := by
  simp [matL, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma inner_matL (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ κ) :
    inner ℝ (matL A x) t = inner ℝ x (matL Aᵀ t) := by
  simp only [PiLp.inner_apply, matL_apply, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem mvG_map_matL (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (matL A) = multivariateGaussian 0 (A * S * Aᵀ) := by
  have hPSD : (A * S * Aᵀ).PosSemidef := by
    simpa using hS.mul_mul_conjTranspose_same A
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian hPSD, charFun_apply,
    integral_map (matL A).continuous.aemeasurable (by fun_prop)]
  simp_rw [inner_matL]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have h1 : (matL Aᵀ t).ofLp = Aᵀ *ᵥ t.ofLp := by
    funext i; simp [matL_apply, Matrix.mulVec, dotProduct]
  rw [h1, Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]



lemma integral_comp_matL (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (A : Matrix κ ι ℝ)
    (G : EuclideanSpace ℝ κ → ℝ) (hG : Continuous G) :
    ∫ x, G (matL A x) ∂(multivariateGaussian 0 S)
      = ∫ y, G y ∂(multivariateGaussian 0 (A * S * Aᵀ)) := by
  rw [← mvG_map_matL S hS A, integral_map (matL A).continuous.aemeasurable hG.aestronglyMeasurable]

lemma integrable_comp_matL (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (A : Matrix κ ι ℝ)
    (G : EuclideanSpace ℝ κ → ℝ) (hG : Continuous G)
    (hint : Integrable G (multivariateGaussian 0 (A * S * Aᵀ))) :
    Integrable (fun x => G (matL A x)) (multivariateGaussian 0 S) := by
  rw [← mvG_map_matL S hS A] at hint
  exact (integrable_map_measure hG.aestronglyMeasurable (matL A).continuous.aemeasurable).1 hint

end Gauss

/-! ## Sup-Lipschitz functionals: integrability, Poincaré, union over pieces -/

section Pieces

variable {ι : Type} [Fintype ι] [DecidableEq ι]



/-- `f` is `1`-Lipschitz for the sup metric of the coordinates. -/
def SupLip (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ ι, ∀ D : ℝ, 0 ≤ D → (∀ i, |x i - y i| ≤ D) → f x - f y ≤ D

lemma SupLip.abs_sub_le {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f) (x y : EuclideanSpace ℝ ι) :
    |f x - f y| ≤ ‖x - y‖ := by
  have h : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i => by
    have := PiLp.norm_apply_le (x - y) i
    simpa [Real.norm_eq_abs] using this
  have h' : ∀ i, |y i - x i| ≤ ‖x - y‖ := fun i => by rw [abs_sub_comm]; exact h i
  rw [abs_le]
  constructor
  · have := hf y x _ (norm_nonneg _) h'; linarith
  · exact hf x y _ (norm_nonneg _) h

lemma SupLip.lipschitz {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f) : LipschitzWith 1 f :=
  LipschitzWith.of_le_add_mul 1 fun x y => by
    have := hf.abs_sub_le x y
    rw [dist_eq_norm]; simp only [NNReal.coe_one, one_mul]
    linarith [le_abs_self (f x - f y)]

lemma SupLip.continuous {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f) : Continuous f :=
  hf.lipschitz.continuous

lemma SupLip.memLp_two {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f) (S : Matrix ι ι ℝ) :
    MemLp f 2 (multivariateGaussian 0 S) := by
  have h2 : MemLp (fun x : EuclideanSpace ℝ ι => x) 2 (multivariateGaussian 0 S) := by
    exact IsGaussian.memLp_two_id
  have h3 : MemLp (fun x : EuclideanSpace ℝ ι => ‖x‖) 2 (multivariateGaussian 0 S) := h2.norm
  have hg : MemLp (fun x : EuclideanSpace ℝ ι => |f 0| + ‖x‖) 2 (multivariateGaussian 0 S) :=
    MemLp.add (f := fun _ => |f 0|) (memLp_const (|f 0|)) h3
  refine hg.of_le hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h1 := hf.abs_sub_le x 0
  rw [sub_zero] at h1
  have := abs_sub_abs_le_abs_sub (f x) (f 0)
  have h3 : 0 ≤ |f 0| + ‖x‖ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3]
  linarith

lemma SupLip.integrable {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f) (S : Matrix ι ι ℝ) :
    Integrable f (multivariateGaussian 0 S) :=
  (hf.memLp_two S).integrable one_le_two

/-- Coordinates of a centred multivariate Gaussian have mean zero. -/
lemma integral_coord_mvG (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂(multivariateGaussian 0 S) = 0 := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (i := i))
    (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S) IsGaussian.integrable_id
  simp only [EuclideanSpace.coe_proj, id_eq] at h
  rw [h, integral_id_multivariateGaussian]
  simp

/-- The coordinate map `x ↦ (x (e k))_k`, a continuous linear map into the sup-normed `Fin n → ℝ`. -/
def coordL {n : ℕ} (e : Fin n ≃ ι) : EuclideanSpace ℝ ι →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x k => x (e k)
      map_add' := fun x y => by funext k; simp
      map_smul' := fun c x => by funext k; simp }

lemma coordL_apply {n : ℕ} (e : Fin n ≃ ι) (x : EuclideanSpace ℝ ι) (k : Fin n) :
    coordL e x k = x (e k) := rfl

/-- **Gaussian Poincaré at finite index**: `Var f(X) ≤ max_i S_ii` for `f` sup-Lipschitz. -/
theorem SupLip.variance_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) {V : ℝ} (hV : ∀ i, S i i ≤ V) :
    Var[f; multivariateGaussian 0 S] ≤ V := by
  set n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  set P := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 (fun i => y (e.symm i)))
  have hfg : (fun x => g (coordL e x)) = f := by
    funext x
    simp only [g, coordL_apply, Equiv.apply_symm_apply]
  have hgL : LipschitzWith 1 g := LipschitzWith.of_le_add_mul 1 fun y y' => by
    have := hf (WithLp.toLp 2 (fun i => y (e.symm i))) (WithLp.toLp 2 (fun i => y' (e.symm i)))
      (dist y y') dist_nonneg (fun i => by
        have := dist_le_pi_dist y y' (e.symm i)
        simpa [Real.dist_eq] using this)
    simp only [g, NNReal.coe_one, one_mul]
    linarith
  have hX : HasGaussianLaw (coordL e) P := by
    simpa using (IsGaussian.hasGaussianLaw_id (μ := P)).map (coordL e)
  have h0 : ∀ k, ∫ x, coordL e x k ∂P = 0 := fun k => by
    simp only [coordL_apply]; exact integral_coord_mvG S (e k)
  have hvar : ∀ k, Var[fun x => coordL e x k; P] = S (e k) (e k) := fun k => by
    simp only [coordL_apply]; exact variance_eval_multivariateGaussian hS (e k)
  have hn : Nonempty (Fin n) := ⟨(Fintype.equivFin ι) (Classical.arbitrary ι)⟩
  set W := ⨆ k, Var[fun x => coordL e x k; P]
  have hW0 : 0 ≤ W := by
    obtain ⟨k⟩ := hn
    exact le_trans (variance_nonneg _ _)
      (le_ciSup (Finite.bddAbove_range (fun k => Var[fun x => coordL e x k; P])) k)
  have hWV : W ≤ V := ciSup_le fun k => by rw [hvar]; exact hV _
  have key := LQGMetric.GaussConc.variance_le_of_lipschitz_vector hX h0 (Real.sqrt_nonneg W)
    (Real.sq_sqrt hW0) hgL
  rw [hfg] at key
  rw [Real.sq_sqrt hW0] at key
  simp only [NNReal.coe_one, one_pow, one_mul] at key
  exact key.trans hWV

/-- `E |f − E f| ≤ √V + 1` from the Poincaré bound (AM–GM with `c = √V + 1`). -/
theorem SupLip.integral_abs_sub_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} (hf : SupLip f)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ i, S i i ≤ V) :
    ∫ x, |f x - ∫ y, f y ∂(multivariateGaussian 0 S)| ∂(multivariateGaussian 0 S)
      ≤ Real.sqrt V + 1 := by
  set P := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set m := ∫ y, f y ∂P
  set c := Real.sqrt V + 1
  have hc : 0 < c := by positivity
  have hL2 : MemLp (fun x => f x - m) 2 P := (hf.memLp_two S).sub (memLp_const m)
  have hsq : Integrable (fun x => (f x - m) ^ 2) P := hL2.integrable_sq
  have hvar : ∫ x, (f x - m) ^ 2 ∂P ≤ V := by
    rw [← variance_eq_integral hf.continuous.aemeasurable]; exact hf.variance_le S hS hV
  have hpt : ∀ x, |f x - m| ≤ ((f x - m) ^ 2 + c ^ 2) / (2 * c) := fun x => by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|f x - m| - c), sq_abs (f x - m)]
  calc ∫ x, |f x - m| ∂P ≤ ∫ x, ((f x - m) ^ 2 + c ^ 2) / (2 * c) ∂P :=
        integral_mono (hL2.integrable one_le_two).abs
          ((hsq.add (integrable_const _)).div_const _) hpt
    _ = (∫ x, (f x - m) ^ 2 ∂P + c ^ 2) / (2 * c) := by
        rw [integral_div, integral_add hsq (integrable_const _), integral_const]; simp
    _ ≤ (V + c ^ 2) / (2 * c) := by gcongr
    _ ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        have : V ≤ c ^ 2 := by
          have h1 : V = Real.sqrt V ^ 2 := (Real.sq_sqrt hV0).symm
          nlinarith [Real.sqrt_nonneg V]
        nlinarith


/-- `x ↦ log Σ_{σ ∈ s} exp (x σ + c σ)` is sup-Lipschitz (also for `s = ∅`). -/
lemma supLip_logSum (s : Finset ι) (c : ι → ℝ) :
    SupLip (fun x : EuclideanSpace ℝ ι => Real.log (∑ σ ∈ s, Real.exp (x σ + c σ))) := by
  intro x y D hD hxy
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hD
  have hy : 0 < ∑ σ ∈ s, Real.exp (y σ + c σ) := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have hx : 0 < ∑ σ ∈ s, Real.exp (x σ + c σ) := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have hle : ∑ σ ∈ s, Real.exp (x σ + c σ) ≤ Real.exp D * ∑ σ ∈ s, Real.exp (y σ + c σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hxy σ)).2])
  have := Real.log_le_log hx hle
  rw [Real.log_mul (Real.exp_pos D).ne' hy.ne', Real.log_exp] at this
  linarith

/-- **Union over finitely many pieces** (`RU:U7#shell-variance`, no truncation): if every nonempty
piece has mean free energy at most `b`, the whole free energy is at most
`log K + b + K (√V + 1)`, by the Poincaré bound for each piece. -/
theorem integral_logSum_le_of_pieces [Nonempty ι] (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ i, S i i ≤ V) (c : ι → ℝ) (π : ι → ℕ) (K : ℕ)
    (hπ : ∀ σ, π σ < K) (b : ℝ)
    (hb : ∀ k < K, (∃ σ, π σ = k) →
      ∫ x, Real.log (∑ σ ∈ Finset.univ.filter (fun σ => π σ = k), Real.exp (x σ + c σ))
        ∂(multivariateGaussian 0 S) ≤ b) :
    ∫ x, Real.log (∑ σ, Real.exp (x σ + c σ)) ∂(multivariateGaussian 0 S)
      ≤ Real.log K + b + K * (Real.sqrt V + 1) := by
  set P := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set fk : ℕ → EuclideanSpace ℝ ι → ℝ := fun k x =>
    Real.log (∑ σ ∈ Finset.univ.filter (fun σ => π σ = k), Real.exp (x σ + c σ)) with hfk
  have hfkL : ∀ k, SupLip (fk k) := fun k => supLip_logSum _ c
  set Ek : ℕ → ℝ := fun k => ∫ x, fk k x ∂P
  set G : EuclideanSpace ℝ ι → ℝ := fun x => ∑ k ∈ Finset.range K, |fk k x - Ek k|
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (hπ (Classical.arbitrary ι))
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      Real.log (∑ σ, Real.exp (x σ + c σ)) ≤ Real.log K + b + G x := by
    intro x
    have hsplit : ∑ σ, Real.exp (x σ + c σ) = ∑ k ∈ Finset.range K,
        ∑ σ ∈ Finset.univ.filter (fun σ => π σ = k), Real.exp (x σ + c σ) :=
      (Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.2 (hπ σ)) _).symm
    have hpiece : ∀ k ∈ Finset.range K,
        ∑ σ ∈ Finset.univ.filter (fun σ => π σ = k), Real.exp (x σ + c σ) ≤ Real.exp (b + G x) := by
      intro k hk
      rcases (Finset.univ.filter (fun σ => π σ = k)).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty]; exact (Real.exp_pos _).le
      · have hpos : 0 < ∑ σ ∈ Finset.univ.filter (fun σ => π σ = k), Real.exp (x σ + c σ) :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
        obtain ⟨σ₀, hσ₀⟩ := hne
        have hbk : Ek k ≤ b := hb k (Finset.mem_range.1 hk) ⟨σ₀, (Finset.mem_filter.1 hσ₀).2⟩
        have hG : |fk k x - Ek k| ≤ G x :=
          Finset.single_le_sum (f := fun k => |fk k x - Ek k|) (fun _ _ => abs_nonneg _) hk
        rw [← Real.exp_log hpos]
        refine Real.exp_le_exp.2 ?_
        have : fk k x ≤ Ek k + |fk k x - Ek k| := by linarith [le_abs_self (fk k x - Ek k)]
        exact this.trans (by linarith)
    have hsum : ∑ σ, Real.exp (x σ + c σ) ≤ K * Real.exp (b + G x) := by
      rw [hsplit]
      refine (Finset.sum_le_sum hpiece).trans ?_
      simp
    have hpos : 0 < ∑ σ, Real.exp (x σ + c σ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    calc Real.log (∑ σ, Real.exp (x σ + c σ)) ≤ Real.log (K * Real.exp (b + G x)) :=
          Real.log_le_log hpos hsum
      _ = Real.log K + b + G x := by
          rw [Real.log_mul (by exact_mod_cast hK.ne') (Real.exp_pos _).ne', Real.log_exp]; ring
  have hint_abs : ∀ k, Integrable (fun x => |fk k x - Ek k|) P := fun k =>
    ((hfkL k).integrable S |>.sub (integrable_const _)).abs
  have hintG : Integrable G P := integrable_finsetSum _ fun k _ => hint_abs k
  have hmain : ∫ x, Real.log (∑ σ, Real.exp (x σ + c σ)) ∂P ≤ ∫ x, (Real.log K + b + G x) ∂P :=
    integral_mono ((supLip_logSum Finset.univ c).integrable S)
      ((integrable_const _).add hintG) hpt
  rw [integral_add (integrable_const _) hintG, integral_const, integral_finsetSum _
    (fun k _ => hint_abs k)] at hmain
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmain
  have hbd : ∑ k ∈ Finset.range K, ∫ x, |fk k x - Ek k| ∂P ≤ K * (Real.sqrt V + 1) := by
    calc ∑ k ∈ Finset.range K, ∫ x, |fk k x - Ek k| ∂P
        ≤ ∑ _k ∈ Finset.range K, (Real.sqrt V + 1) :=
          Finset.sum_le_sum fun k _ => (hfkL k).integral_abs_sub_le S hS hV0 hV
      _ = K * (Real.sqrt V + 1) := by simp; ring
  linarith


end Pieces

/-! ## Tensorization over `N` independent copies -/

section Tensor

variable {κ : Type} [Fintype κ] [DecidableEq κ]




/-- Block-diagonal covariance of `N` independent copies. -/
def blockCov (N : ℕ) (CF : Matrix κ κ ℝ) : Matrix (Fin N × κ) (Fin N × κ) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ CF

lemma blockCov_apply (N : ℕ) (CF : Matrix κ κ ℝ) (i j : Fin N) (u v : κ) :
    blockCov N CF (i, u) (j, v) = if i = j then CF u v else 0 := by
  simp [blockCov, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma blockCov_posSemidef (N : ℕ) {CF : Matrix κ κ ℝ} (hCF : CF.PosSemidef) :
    (blockCov N CF).PosSemidef :=
  Matrix.PosSemidef.one.kronecker hCF

/-- `x ↦ (Σ_i x (i, σ i))_σ`. -/
def sumMat (N : ℕ) : Matrix (Fin N → κ) (Fin N × κ) ℝ :=
  Matrix.of fun σ p => if σ p.1 = p.2 then 1 else 0

/-- `x ↦ (x (i, u))_u`. -/
def prjMat (N : ℕ) (i : Fin N) : Matrix κ (Fin N × κ) ℝ :=
  Matrix.of fun u p => if p = (i, u) then 1 else 0

lemma sumMat_cov (N : ℕ) (CF : Matrix κ κ ℝ) (σ τ : Fin N → κ) :
    (sumMat N * blockCov N CF * (sumMat N)ᵀ : Matrix (Fin N → κ) (Fin N → κ) ℝ) σ τ
      = ∑ i, CF (σ i) (τ i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sumMat, Matrix.of_apply,
    Fintype.sum_prod_type, blockCov_apply]
  simp [ite_mul, mul_ite]

lemma prjMat_cov (N : ℕ) (i : Fin N) (CF : Matrix κ κ ℝ) :
    prjMat N i * blockCov N CF * (prjMat N i)ᵀ = CF := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prjMat, Matrix.of_apply,
    Fintype.sum_prod_type, blockCov_apply]
  simp [ite_mul, mul_ite, ite_and]


lemma matL_sumMat (N : ℕ) (x : EuclideanSpace ℝ (Fin N × κ)) (σ : Fin N → κ) :
    matL (sumMat N) x σ = ∑ i, x (i, σ i) := by
  simp [matL_apply, sumMat, Fintype.sum_prod_type, ite_mul]

lemma matL_prjMat (N : ℕ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N × κ)) (u : κ) :
    matL (prjMat N i) x u = x (i, u) := by
  simp [matL_apply, prjMat, ite_mul]

/-- **Tensorization** (`RU:U7`, replicas): the free energy of the `N`-fold product family, whose field is
the sum of `N` independent copies, is exactly `N` times the free energy of one copy. -/
theorem integral_logSum_tensor [Nonempty κ] (N : ℕ) {CF : Matrix κ κ ℝ} (hCF : CF.PosSemidef)
    (d : κ → ℝ) :
    ∫ x, Real.log (∑ σ : Fin N → κ, Real.exp (x σ + ∑ i, d (σ i)))
        ∂(multivariateGaussian 0 (sumMat N * blockCov N CF * (sumMat N)ᵀ))
      = N * ∫ y, Real.log (∑ u, Real.exp (y u + d u)) ∂(multivariateGaussian 0 CF) := by
  have hS := blockCov_posSemidef N hCF
  set g : EuclideanSpace ℝ κ → ℝ := fun y => Real.log (∑ u, Real.exp (y u + d u)) with hg
  have hgL : SupLip g := supLip_logSum Finset.univ d
  rw [← integral_comp_matL (blockCov N CF) hS (sumMat N)
    (fun y => Real.log (∑ σ : Fin N → κ, Real.exp (y σ + ∑ i, d (σ i))))
    (supLip_logSum (ι := Fin N → κ) Finset.univ (fun σ => ∑ i, d (σ i))).continuous]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N × κ),
      Real.log (∑ σ : Fin N → κ, Real.exp (matL (sumMat N) x σ + ∑ i, d (σ i)))
        = ∑ i, g (matL (prjMat N i) x) := by
    intro x
    have h1 : ∀ σ : Fin N → κ, Real.exp (matL (sumMat N) x σ + ∑ i, d (σ i))
        = ∏ i, Real.exp (x (i, σ i) + d (σ i)) := fun σ => by
      rw [matL_sumMat, ← Finset.sum_add_distrib, Real.exp_sum]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i u => Real.exp (x (i, u) + d u)),
      Real.log_prod (fun i _ => (Finset.sum_pos (fun _ _ => Real.exp_pos _)
        Finset.univ_nonempty).ne')]
    simp only [hg, matL_prjMat]
  simp_rw [hpt]
  have hint : ∀ i : Fin N, Integrable (fun x => g (matL (prjMat N i) x))
      (multivariateGaussian 0 (blockCov N CF)) := fun i =>
    integrable_comp_matL _ hS _ g hgL.continuous (by rw [prjMat_cov]; exact hgL.integrable CF)
  rw [integral_finsetSum _ fun i _ => hint i]
  have heach : ∀ i : Fin N, ∫ x, g (matL (prjMat N i) x) ∂(multivariateGaussian 0 (blockCov N CF))
      = ∫ y, g y ∂(multivariateGaussian 0 CF) := fun i => by
    rw [integral_comp_matL _ hS _ g hgL.continuous, prjMat_cov]
  simp_rw [heach]
  simp

end Tensor

/-! ## Geometry of the product family -/

section Geometry

open HigherDimLFPP (Rd)

variable {m M : ℕ}



/-- The configuration of the `N`-fold product: `n = N m` components per site, component
`c ↔ (i, j)` is coordinate `j` of copy `i`. -/
def ptN (N : ℕ) (σ : Fin N → Fin M → Rd m) (a : Fin M) (c : Fin (N * m)) : ℝ :=
  σ (finProdFinEquiv.symm c).1 a (finProdFinEquiv.symm c).2

lemma sum_finProd {N : ℕ} (f : Fin N × Fin m → ℝ) :
    ∑ c : Fin (N * m), f (finProdFinEquiv.symm c) = ∑ i, ∑ j, f (i, j) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

lemma sqCfg_ptN (N : ℕ) (σ : Fin N → Fin M → Rd m) :
    sqCfg (ptN N σ) = ∑ i, ∑ a, ‖σ i a‖ ^ 2 := by
  calc sqCfg (ptN N σ) = ∑ a, ∑ i, ∑ j, σ i a j ^ 2 := by
        unfold sqCfg ptN
        exact Finset.sum_congr rfl fun a _ => sum_finProd (fun p => σ p.1 a p.2 ^ 2)
    _ = ∑ a, ∑ i, ‖σ i a‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ i, ∑ a, ‖σ i a‖ ^ 2 := Finset.sum_comm

lemma sqCfg_ptN_sub (N : ℕ) (σ τ : Fin N → Fin M → Rd m) :
    sqCfg (ptN N σ - ptN N τ) = ∑ i, ∑ a, ‖σ i a - τ i a‖ ^ 2 := by
  calc sqCfg (ptN N σ - ptN N τ) = ∑ a, ∑ i, ∑ j, (σ i a j - τ i a j) ^ 2 := by
        unfold sqCfg
        exact Finset.sum_congr rfl fun a _ =>
          sum_finProd (fun p => (σ p.1 a p.2 - τ p.1 a p.2) ^ 2)
    _ = ∑ a, ∑ i, ‖σ i a - τ i a‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ i, ∑ a, ‖σ i a - τ i a‖ ^ 2 := Finset.sum_comm

lemma quadCyc_ptN (N : ℕ) (t μ' : ℝ) (σ : Fin N → Fin M → Rd m) :
    quadCyc M t μ' (ptN N σ)
      = ∑ i, (μ' * ∑ a, ‖σ i a‖ ^ 2 + t * ∑ a, ‖σ i (finRotate M a) - σ i a‖ ^ 2) := by
  have h2 : ∑ a, ∑ c, (ptN N σ (finRotate M a) c - ptN N σ a c) ^ 2
      = ∑ i, ∑ a, ‖σ i (finRotate M a) - σ i a‖ ^ 2 := by
    calc ∑ a, ∑ c, (ptN N σ (finRotate M a) c - ptN N σ a c) ^ 2
        = ∑ a, ∑ i, ∑ j, (σ i (finRotate M a) j - σ i a j) ^ 2 := by
          unfold ptN
          exact Finset.sum_congr rfl fun a _ =>
            sum_finProd (fun p => (σ p.1 (finRotate M a) p.2 - σ p.1 a p.2) ^ 2)
      _ = ∑ a, ∑ i, ‖σ i (finRotate M a) - σ i a‖ ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq]
      _ = _ := Finset.sum_comm
  unfold quadCyc
  rw [sqCfg_ptN, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The drift of the product family in the β-scaled cycle normalization (`SD:eq2.7#dictionary`):
`−½⟨u, (µ' + tL) u⟩ = β Σ_i perDrift(σ_i)` for `t = βa/h`, `µ' = βµh`. -/
lemma neg_quadCyc_ptN (N : ℕ) {h a μ β : ℝ} (hh : 0 < h) (σ : Fin N → Fin M → Rd m) :
    -quadCyc M (β * a / h) (β * μ * h) (ptN N σ) / 2 = ∑ i, β * perDrift m M h a μ (σ i) := by
  rw [quadCyc_ptN, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold perDrift
  field_simp
  ring


lemma perCov_self (h : ℝ) (B : ℝ → ℝ) (u : Fin M → Rd m) :
    perCov m M h B u u = M * (m * h * B 0) := by
  simp [perCov]

/-- `hdiag` of `P_U4_shell_bound` for the product family (equality). -/
lemma diag_ptN (N : ℕ) (h : ℝ) (B : ℝ → ℝ) (β : ℝ) (σ : Fin N → Fin M → Rd m) :
    β ^ 2 * ∑ i, perCov m M h B (σ i) (σ i) = (M * (N * m : ℕ) : ℝ) * (β ^ 2 * h * B 0) := by
  simp only [perCov_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `hdom` of `P_U4_shell_bound` for the product family (`SD:eq2.3`, `SD:eq2.4#m-component`): Jensen
for the convex `B` over the `N M` site-copies. -/
lemma dom_ptN {B : ℝ → ℝ} (hB : IsCompactMixture B) {N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hM : 1 ≤ M) {h : ℝ} (hh : 0 ≤ h) (β : ℝ) (σ τ : Fin N → Fin M → Rd m) :
    (M * (N * m : ℕ) : ℝ) * (β ^ 2 * h * B (sqCfg (ptN N σ - ptN N τ) / (M * (N * m : ℕ))))
      ≤ β ^ 2 * ∑ i, perCov m M h B (σ i) (τ i) := by
  set x : Fin N × Fin M → ℝ := fun p => ‖σ p.1 p.2 - τ p.1 p.2‖ ^ 2 / m with hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hJ := hB.convexOn.map_sum_le (t := Finset.univ) (w := fun _ => ((N : ℝ) * M)⁻¹) (p := x)
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; field_simp)
    (fun _ _ => Set.mem_univ _)
  have hsum : ∑ p, ((N : ℝ) * M)⁻¹ • x p = sqCfg (ptN N σ - ptN N τ) / (M * (N * m : ℕ)) := by
    rw [sqCfg_ptN_sub, Fintype.sum_prod_type]
    simp only [hx, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    push_cast; field_simp
  have hR : ∑ p, ((N : ℝ) * M)⁻¹ • B (x p)
      = ((N : ℝ) * M)⁻¹ * ∑ i, ∑ a, B (‖σ i a - τ i a‖ ^ 2 / m) := by
    rw [Fintype.sum_prod_type]; simp only [hx, smul_eq_mul, ← Finset.mul_sum]
  rw [hsum, hR] at hJ
  have hE : β ^ 2 * ∑ i, perCov m M h B (σ i) (τ i) = (M * (N * m : ℕ) : ℝ) * (β ^ 2 * h)
      * (((N : ℝ) * M)⁻¹ * ∑ i, ∑ a, B (‖σ i a - τ i a‖ ^ 2 / m)) := by
    simp only [perCov, ← Finset.mul_sum]
    push_cast; field_simp
  rw [hE]
  have hc : 0 ≤ (M * (N * m : ℕ) : ℝ) * (β ^ 2 * h) := by positivity
  calc (M * (N * m : ℕ) : ℝ) * (β ^ 2 * h * B (sqCfg (ptN N σ - ptN N τ) / (M * (N * m : ℕ))))
      = (M * (N * m : ℕ) : ℝ) * (β ^ 2 * h) * B (sqCfg (ptN N σ - ptN N τ) / (M * (N * m : ℕ))) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ hc

/-- A finite family is separated in the sup metric of the coordinates. -/
lemma exists_sep (hm : 1 ≤ m) (hM : 1 ≤ M) (F : Finset (Fin M → Rd m)) :
    ∃ η : ℝ, 0 < η ∧ ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ a j, η ≤ |u a j - v a j| := by
  have hne : (Finset.univ : Finset (Fin M × Fin m)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  set gap : (Fin M → Rd m) × (Fin M → Rd m) → ℝ := fun p =>
    Finset.univ.sup' hne (fun q : Fin M × Fin m => |p.1 q.1 q.2 - p.2 q.1 q.2|) with hgap
  have hgap_pos : ∀ u v : Fin M → Rd m, u ≠ v → 0 < gap (u, v) := by
    intro u v huv
    by_contra hcon
    rw [not_lt] at hcon
    apply huv
    funext a
    ext j
    have := (Finset.sup'_le_iff hne _).1 hcon (a, j) (Finset.mem_univ _)
    have h0 : |u a j - v a j| = 0 := le_antisymm this (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  set D := (F ×ˢ F).filter (fun p => p.1 ≠ p.2)
  rcases D.eq_empty_or_nonempty with hD | hD
  · refine ⟨1, one_pos, fun u hu v hv huv => ?_⟩
    have : (u, v) ∈ D := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩
    rw [hD] at this; exact absurd this (Finset.notMem_empty _)
  · refine ⟨D.inf' hD gap, (Finset.lt_inf'_iff hD).2 fun p hp => ?_, fun u hu v hv huv => ?_⟩
    · exact hgap_pos p.1 p.2 (Finset.mem_filter.1 hp).2
    · have hmem : (u, v) ∈ D := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' hne
        (fun q : Fin M × Fin m => |u q.1 q.2 - v q.1 q.2|)
      refine ⟨q.1, q.2, ?_⟩
      have := Finset.inf'_le gap hmem
      simp only [hgap] at this
      rw [hq] at this
      exact this


end Geometry

/-! ## The `0`-level witness for the inner piece; cycle and mixture facts -/

section Inner


lemma GamFn_ge_log (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    Real.log v ≤ GamFn M t v := by
  rw [GamFn_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : ∑ _k : Fin M, Real.log v ≤ ∑ k, Real.log (v + t * cycleEig M k) :=
    Finset.sum_le_sum fun k _ => Real.log_le_log hv (by
      have := cycleEig_nonneg M k; nlinarith)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [le_inv_mul_iff₀ hM']
  linarith

lemma isCompactMixture_const_mul {B : ℝ → ℝ} (hB : IsCompactMixture B) {c : ℝ} (hc : 0 ≤ c) :
    IsCompactMixture (fun s => c * B s) := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  have : IsFiniteMeasure (ENNReal.ofReal c • ν) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨ENNReal.ofReal c • ν, L, inferInstance, by simp [hsupp], fun s => ?_⟩
  show c * B s = _
  rw [integral_smul_measure, hBν, ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- The trivial `0`-level parameters. -/
def q0 : ℕ → ℝ := fun _ => 0
def mm0 : ℕ → ℝ := fun l => if l = 0 then 0 else 1

lemma isKLevel_zero {r : ℝ} (hr : 0 < r) : IsKLevel 0 r q0 mm0 := by
  refine ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero _), hr, rfl, fun l hl => ?_, fun l hl => ?_, ?_⟩
  · simp [mm0, show l ≠ 0 by omega]
  · interval_cases l; simp [mm0]
  · simp [mm0]

lemma dLev_zero (c mm : ℕ → ℝ) : dLev 0 c mm 1 = 0 := by simp [dLev]

lemma afull2_zero (M : ℕ) (t μ' : ℝ) (Bt : ℝ → ℝ) (r lam : ℝ) :
    Afull2 M t μ' Bt r 0 q0 mm0 lam = Real.log (2 * Real.pi) + lam * r - GamFn M t (μ' + lam)
      + cLev Bt r 0 * Rres M t (μ' + lam) + (Bt 0 - Bt (2 * r) - cLev Bt r 0 * r) := by
  simp [Afull2, dLev_zero, thetaLev, q0, mm0]

/-- The inner piece: `2 A^full` at the `0`-level witness with `µ' + λ = β²`. -/
lemma afull2_inner_le {B : ℝ → ℝ} (hB : IsCompactMixture B) (M : ℕ) (hM : 0 < M) {β h a μ r : ℝ}
    (hβ : 1 ≤ β) (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (hr : 0 < r) (hrβ : r ≤ (β⁻¹) ^ 2) :
    Afull2 M (β * a / h) (β * μ * h) (fun s => β ^ 2 * h * B s) r 0 q0 mm0 (β ^ 2 - β * μ * h)
      ≤ Real.log (2 * Real.pi) + 1 - 2 * Real.log β + 4 * h * (-deriv B 0) := by
  rw [afull2_zero]
  have hβ0 : 0 < β := by linarith
  have hw : β * μ * h + (β ^ 2 - β * μ * h) = β ^ 2 := by ring
  rw [hw]
  have hc : cLev (fun s => β ^ 2 * h * B s) r 0 = -2 * (β ^ 2 * h) * deriv B (2 * r) := by
    simp only [cLev, deriv_const_mul_field']; ring_nf
  rw [hc]
  set d := deriv B (2 * r)
  set d0 := deriv B 0
  have hd : d ≤ 0 := hB.deriv_nonpos _
  have hmono : MonotoneOn (deriv B) Set.univ :=
    hB.convexOn.monotoneOn_deriv fun x _ => hB.differentiable x
  have hd0 : d0 ≤ d := hmono (Set.mem_univ _) (Set.mem_univ _) (by linarith)
  have hβr : β ^ 2 * r ≤ 1 := by
    calc β ^ 2 * r ≤ β ^ 2 * (β⁻¹) ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hslope : d0 ≤ (B (2 * r) - B 0) / (2 * r) := by
    have := hB.convexOn.deriv_le_slope (Set.mem_univ 0) (Set.mem_univ (2 * r)) (by linarith)
      (hB.differentiable 0)
    rwa [slope_def_field, sub_zero] at this
  have hB0 : B 0 - B (2 * r) ≤ -d0 * (2 * r) := by
    rw [le_div_iff₀ (by linarith)] at hslope; linarith
  have hG : 2 * Real.log β ≤ GamFn M (β * a / h) (β ^ 2) := by
    have := GamFn_ge_log M hM (t := β * a / h) (by positivity) (by positivity : (0:ℝ) < β ^ 2)
    rwa [Real.log_pow] at this
  have hR0 : 0 ≤ Rres M (β * a / h) (β ^ 2) := (Rres_pos M hM (by positivity) (by positivity)).le
  have hR1 : Rres M (β * a / h) (β ^ 2) ≤ (β ^ 2)⁻¹ := Rres_le_inv M hM (by positivity) (by positivity)
  have hcR : -2 * (β ^ 2 * h) * d * Rres M (β * a / h) (β ^ 2) ≤ -2 * h * d0 := by
    have h1 : 0 ≤ -2 * (β ^ 2 * h) * d := by
      have : 0 ≤ β ^ 2 * h := by positivity
      nlinarith
    calc -2 * (β ^ 2 * h) * d * Rres M (β * a / h) (β ^ 2)
        ≤ -2 * (β ^ 2 * h) * d * (β ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hR1 h1
      _ = -2 * h * d := by field_simp
      _ ≤ -2 * h * d0 := by nlinarith
  have hlam : (β ^ 2 - β * μ * h) * r ≤ 1 := by
    have : 0 ≤ β * μ * h * r := by positivity
    nlinarith
  have hrest : β ^ 2 * h * B 0 - β ^ 2 * h * B (2 * r) - -2 * (β ^ 2 * h) * d * r
      ≤ -2 * h * d0 := by
    have e : β ^ 2 * h * B 0 - β ^ 2 * h * B (2 * r) - -2 * (β ^ 2 * h) * d * r
        = h * (β ^ 2 * (B 0 - B (2 * r))) + 2 * h * d * (β ^ 2 * r) := by ring
    rw [e]
    have h1 : β ^ 2 * (B 0 - B (2 * r)) ≤ -d0 * 2 * (β ^ 2 * r) := by
      have : 0 ≤ β ^ 2 := by positivity
      nlinarith
    have h2 : -d0 * 2 * (β ^ 2 * r) ≤ -d0 * 2 := by
      have : 0 ≤ -d0 := by linarith
      nlinarith
    have h3 : 2 * h * d * (β ^ 2 * r) ≤ 0 := by
      have : 0 ≤ β ^ 2 * r := by positivity
      have : 2 * h * d ≤ 0 := by nlinarith
      nlinarith
    nlinarith
  linarith


end Inner

/-! ## One piece: the U4 shell bound, unweighted -/

section Piece

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restriction of a vector to the coordinates in `s`. -/
def restrMat (s : Finset ι) : Matrix s ι ℝ := Matrix.of fun a σ => if (a : ι) = σ then 1 else 0

lemma restrMat_cov (s : Finset ι) (C : Matrix ι ι ℝ) (a b : s) :
    (restrMat s * C * (restrMat s)ᵀ) a b = C a b := by
  simp [Matrix.mul_apply, restrMat, ite_mul, mul_ite]

lemma matL_restrMat (s : Finset ι) (x : EuclideanSpace ℝ ι) (a : s) :
    matL (restrMat s) x a = x a := by
  simp [matL_apply, restrMat, ite_mul]

/-- **One piece**: the U4 shell bound for a nonempty piece `s` of a finite index set, in the
unweighted form `E log Σ_{σ∈s} exp(X_σ − ½⟨u_σ, (µ'+tL) u_σ⟩)`; the weights `η^{Mn}` cost
`−Mn log η`. -/
theorem piece_bound (M n : ℕ) (hM : 3 ≤ M) (hn : 1 ≤ n)
    (Bt : ℝ → ℝ) (hBt : IsCompactMixture Bt) {t μ' : ℝ} (ht : 0 < t) (hμ : 0 < μ')
    (pt : ι → Fin M → Fin n → ℝ) {η r δ : ℝ} (hη : 0 < η) (hr : 0 < r) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (s : Finset ι) (hs : s.Nonempty)
    (hsep : ∀ σ ∈ s, ∀ τ ∈ s, σ ≠ τ → ∃ a c, η ≤ |pt σ a c - pt τ a c|)
    (hshell : ∀ σ ∈ s, r ≤ sqCfg (pt σ) / (M * n) ∧ sqCfg (pt σ) / (M * n) < r + δ)
    (hdom : ∀ σ τ, (M * n : ℝ) * Bt (sqCfg (pt σ - pt τ) / (M * n)) ≤ C σ τ)
    (hdiag : ∀ σ, C σ σ ≤ (M * n : ℝ) * Bt 0)
    (k : ℕ) (q mm : ℕ → ℝ) (hk : IsKLevel k r q mm) (lam : ℝ)
    (hW : 0 < μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1) :
    ∫ x, Real.log (∑ σ ∈ s, Real.exp (x σ + -quadCyc M t μ' (pt σ) / 2)) ∂(multivariateGaussian 0 C)
      ≤ (M * n : ℝ) * (Afull2 M t μ' Bt r k q mm lam / 2 + (|deriv Bt (-2)| + max lam 0 / 2) * δ
          + (μ' + 2 * t + max lam 0) * η ^ 2 / 24) - (M * n : ℝ) * Real.log η := by
  have : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  set c : ι → ℝ := fun σ => -quadCyc M t μ' (pt σ) / 2 with hc
  set G : EuclideanSpace ℝ s → ℝ := fun y => Real.log (∑ a : s, Real.exp (y a + c a)) with hG
  have hGL : SupLip G := supLip_logSum (ι := s) Finset.univ (fun a => c a)
  have h1 : ∀ x : EuclideanSpace ℝ ι,
      Real.log (∑ σ ∈ s, Real.exp (x σ + -quadCyc M t μ' (pt σ) / 2))
        = G (matL (restrMat s) x) := fun x => by
    simp only [hG, matL_restrMat]
    rw [Finset.sum_coe_sort s (fun σ => Real.exp (x σ + c σ))]
  simp_rw [h1]
  rw [integral_comp_matL C hC (restrMat s) G hGL.continuous]
  set C' := restrMat s * C * (restrMat s)ᵀ with hC'
  have hC'psd : C'.PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same (restrMat s)
  set w : s → ℝ := fun a => η ^ (M * n) * Real.exp (-(quadCyc M t μ' (pt a)) / 2) with hw
  have h2 : ∀ y : EuclideanSpace ℝ s, logSumExpW w y = G y + (M * n : ℝ) * Real.log η := by
    intro y
    have e : ∑ a : s, w a * Real.exp (y a) = η ^ (M * n) * ∑ a : s, Real.exp (y a + c a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hw, hc, Real.exp_add]; ring
    have hpos : 0 < ∑ a : s, Real.exp (y a + c a) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    simp only [logSumExpW]
    rw [e, Real.log_mul (pow_pos hη _).ne' hpos.ne', Real.log_pow]
    simp only [hG]; push_cast; ring
  have hU := P_U4_shell_bound (ι := s) M n hM hn Bt hBt ht hμ (fun a => pt a) hη hr hδ0 hδ
    (fun a b hab => hsep a a.2 b b.2 (fun h => hab (Subtype.ext h)))
    (fun a => hshell a a.2) C' hC'psd
    (fun a b => by rw [hC', restrMat_cov]; exact hdom a b)
    (fun a => by rw [hC', restrMat_cov]; exact hdiag a) k q mm hk lam hW
  have h3 : ∫ y, logSumExpW w y ∂(multivariateGaussian 0 C')
      = ∫ y, G y ∂(multivariateGaussian 0 C') + (M * n : ℝ) * Real.log η := by
    simp_rw [h2]
    rw [integral_add (hGL.integrable C') (integrable_const _), integral_const]
    simp
  have hU' : ∫ y, logSumExpW w y ∂(multivariateGaussian 0 C') ≤ _ := hU
  linarith

end Piece

/-! ## Elementary bounds -/

section Numeric


lemma cube_term_le {β h a μ L : ℝ} (hβ : 1 ≤ β) (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ)
    (hL : L ≤ β ^ 3) :
    (β * μ * h + 2 * (β * a / h) + L) * ((β⁻¹) ^ 2) ^ 2 / 24 ≤ (μ * h + 2 * a / h + 1) / 24 := by
  have hβ0 : 0 < β := by linarith
  have e : ((β⁻¹) ^ 2) ^ 2 = (β ^ 4)⁻¹ := by rw [inv_pow, inv_pow, ← pow_mul]
  rw [e]
  gcongr ?_ / 24
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h1 : β ≤ β ^ 4 := by nlinarith [pow_le_pow_right₀ hβ (show 1 ≤ 4 by norm_num)]
  have h2 : β ^ 3 ≤ β ^ 4 := pow_le_pow_right₀ hβ (by norm_num)
  have hμh : 0 < μ * h := by positivity
  have hah : 0 < 2 * a / h := by positivity
  have e2 : β * μ * h + 2 * (β * a / h) = β * (μ * h + 2 * a / h) := by ring
  rw [e2]
  nlinarith

lemma log_eta (β : ℝ) : Real.log ((β⁻¹) ^ 2) = -(2 * Real.log β) := by
  rw [Real.log_pow, Real.log_inv]; push_cast; ring

lemma deriv_Bt (B : ℝ → ℝ) (β h x : ℝ) :
    deriv (fun s => β ^ 2 * h * B s) x = β ^ 2 * h * deriv B x := by
  rw [deriv_const_mul_field']

lemma abs_deriv_Bt (B : ℝ → ℝ) {β h : ℝ} (hh : 0 < h) (x : ℝ) :
    |deriv (fun s => β ^ 2 * h * B s) x| = β ^ 2 * h * |deriv B x| := by
  rw [deriv_Bt, abs_mul, abs_of_nonneg (by positivity)]

lemma choose_N (K W : ℝ) (hK : 1 ≤ K) (hW : 0 ≤ W) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.log K + K * (Real.sqrt (N * W) + 1) ≤ N := by
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨⌈2 * (Real.log K + K) + 4 * K ^ 2 * W⌉₊ + 1, by omega, ?_⟩
  set N : ℕ := ⌈2 * (Real.log K + K) + 4 * K ^ 2 * W⌉₊ + 1
  have hN : 2 * (Real.log K + K) + 4 * K ^ 2 * W + 1 ≤ (N : ℝ) := by
    simp only [N]; push_cast
    have := Nat.le_ceil (2 * (Real.log K + K) + 4 * K ^ 2 * W)
    linarith
  have hN0 : (0 : ℝ) < N := by nlinarith
  have hsq : Real.sqrt (N * W) = Real.sqrt N * Real.sqrt W := Real.sqrt_mul hN0.le W
  have h1 : 2 * K * Real.sqrt W ≤ Real.sqrt N := by
    have : Real.sqrt (4 * K ^ 2 * W) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul' _ hW, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by linarith),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at this
  have h2 : K * (Real.sqrt N * Real.sqrt W) ≤ N / 2 := by
    have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    have : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    nlinarith
  rw [hsq]
  nlinarith


end Numeric

/-! ## Step 1 and the zero piece -/

section Step1

open HigherDimLFPP (Rd)

variable {κ : Type} [Fintype κ] [DecidableEq κ]



lemma supLip_iSup [Nonempty κ] (b : κ → ℝ) :
    SupLip (fun x : EuclideanSpace ℝ κ => ⨆ u, x u + b u) := by
  intro x y D hD hxy
  have : (⨆ u, x u + b u) ≤ (⨆ u, y u + b u) + D := ciSup_le fun u => by
    have h1 : y u + b u ≤ ⨆ u, y u + b u :=
      le_ciSup (Finite.bddAbove_range (fun u => y u + b u)) u
    linarith [(abs_le.1 (hxy u)).2]
  simp only
  linarith

lemma matL_smul_one (β : ℝ) (x : EuclideanSpace ℝ κ) (u : κ) :
    matL (β • (1 : Matrix κ κ ℝ)) x u = β * x u := by
  simp [matL_apply, Matrix.one_apply]

/-- **Step 1** (`SD:eq2.7`): `β E max_F (X + b) ≤ E log Σ_F exp(βX + βb)`, the right side written for the
Gaussian vector `βX` with covariance `(β 1) C (β 1)ᵀ`. -/
theorem mul_integral_iSup_le [Nonempty κ] (CF : Matrix κ κ ℝ) (hCF : CF.PosSemidef) (b : κ → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    β * ∫ x, (⨆ u, x u + b u) ∂(multivariateGaussian 0 CF)
      ≤ ∫ y, Real.log (∑ u, Real.exp (y u + β * b u))
          ∂(multivariateGaussian 0 ((β • (1 : Matrix κ κ ℝ)) * CF * (β • (1 : Matrix κ κ ℝ))ᵀ)) := by
  set G : EuclideanSpace ℝ κ → ℝ := fun y => Real.log (∑ u, Real.exp (y u + β * b u)) with hG
  have hGL : SupLip G := supLip_logSum Finset.univ (fun u => β * b u)
  rw [← integral_comp_matL CF hCF _ G hGL.continuous, ← integral_const_mul]
  refine integral_mono (((supLip_iSup b).integrable CF).const_mul β)
    (integrable_comp_matL CF hCF _ G hGL.continuous (hGL.integrable _)) fun x => ?_
  simp only [hG, matL_smul_one]
  have hpos : 0 < ∑ u, Real.exp (β * x u + β * b u) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : (⨆ u, x u + b u) ≤ β⁻¹ * Real.log (∑ u, Real.exp (β * x u + β * b u)) :=
    ciSup_le fun u => by
      rw [le_inv_mul_iff₀ hβ]
      have h1 : Real.exp (β * x u + β * b u) ≤ ∑ u, Real.exp (β * x u + β * b u) :=
        Finset.single_le_sum (f := fun u => Real.exp (β * x u + β * b u))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      linarith
  calc β * (⨆ u, x u + b u) ≤ β * (β⁻¹ * Real.log (∑ u, Real.exp (β * x u + β * b u))) :=
        mul_le_mul_of_nonneg_left hle hβ.le
    _ = _ := by field_simp

lemma smul_one_cov (β : ℝ) (CF : Matrix κ κ ℝ) (u v : κ) :
    ((β • (1 : Matrix κ κ ℝ)) * CF * (β • (1 : Matrix κ κ ℝ))ᵀ) u v = β ^ 2 * CF u v := by
  simp [Matrix.mul_apply, Matrix.one_apply]; ring

lemma sqCfg_nonneg {M n : ℕ} (v : Fin M → Fin n → ℝ) : 0 ≤ sqCfg v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma quadCyc_nonneg {M n : ℕ} {t μ' : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ') (v : Fin M → Fin n → ℝ) :
    0 ≤ quadCyc M t μ' v := by
  unfold quadCyc
  have := sqCfg_nonneg v
  have : 0 ≤ ∑ a, ∑ c, (v (finRotate M a) c - v a c) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- Configurations of zero total radius: at most one (all copies at the origin). -/
lemma eq_of_sqCfg_eq_zero {m M N : ℕ} {F : Finset (Fin M → Rd m)} (σ τ : Fin N → F)
    (hσ : sqCfg (ptN N fun i => (σ i : Fin M → Rd m)) = 0)
    (hτ : sqCfg (ptN N fun i => (τ i : Fin M → Rd m)) = 0) : σ = τ := by
  have hz : ∀ ρ : Fin N → F, sqCfg (ptN N fun i => (ρ i : Fin M → Rd m)) = 0 →
      ∀ i, (ρ i : Fin M → Rd m) = 0 := by
    intro ρ hρ i
    rw [sqCfg_ptN] at hρ
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      fun a _ => sq_nonneg ‖(ρ i : Fin M → Rd m) a‖)).1 hρ i (Finset.mem_univ _)
    funext a
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      sq_nonneg ‖(ρ i : Fin M → Rd m) a‖)).1 h1 a (Finset.mem_univ _)
    simpa using h2
  funext i
  exact Subtype.ext ((hz σ hσ i).trans (hz τ hτ i).symm)


end Step1

/-! ## The three kinds of pieces -/

section Kinds

variable {ι : Type} [Fintype ι] [DecidableEq ι]



/-- **The inner piece** (`RU:U7#inner-ball`, repaired as in AUD-U7 R-1 without `P_E1_packing`):
all points with `0 < |u|²/(Mn) < β⁻²`, bounded by the U4 shell bound at the `0`-level witness with
`µ' + λ = β²` on the shell `[r, β⁻²)`, `r` the least radius of the piece. -/
theorem inner_piece_bound (M n : ℕ) (hM : 3 ≤ M) (hn : 1 ≤ n)
    {B : ℝ → ℝ} (hB : IsCompactMixture B) {h a μ β : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ)
    (hβ1 : 1 ≤ β) (pt : ι → Fin M → Fin n → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (s : Finset ι) (hs : s.Nonempty)
    (hsep : ∀ σ τ, σ ≠ τ → ∃ a' c', (β⁻¹) ^ 2 ≤ |pt σ a' c' - pt τ a' c'|)
    (hmem : ∀ σ ∈ s, 0 < sqCfg (pt σ) / (M * n) ∧ sqCfg (pt σ) / (M * n) < (β⁻¹) ^ 2)
    (hdom : ∀ σ τ, (M * n : ℝ) * (β ^ 2 * h * B (sqCfg (pt σ - pt τ) / (M * n))) ≤ C σ τ)
    (hdiag : ∀ σ, C σ σ ≤ (M * n : ℝ) * (β ^ 2 * h * B 0)) :
    ∫ x, Real.log (∑ σ ∈ s, Real.exp (x σ + -quadCyc M (β * a / h) (β * μ * h) (pt σ) / 2))
        ∂(multivariateGaussian 0 C)
      ≤ (M * n : ℝ) * (Real.log (2 * Real.pi) / 2 + 1 + 2 * h * |deriv B 0| + h * |deriv B (-2)|
          + (μ * h + 2 * a / h + 1) / 24 + Real.log β) := by
  have hβ0 : 0 < β := by linarith
  have hMn : (0 : ℝ) < M * n := by
    have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set η : ℝ := (β⁻¹) ^ 2 with hη_def
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ1)
  have hβη : β ^ 2 * η = 1 := by rw [hη_def]; field_simp
  set sf : ι → ℝ := fun σ => sqCfg (pt σ) / (M * n) with hsf
  obtain ⟨σ₁, hσ₁, hr_eq⟩ := Finset.exists_mem_eq_inf' hs sf
  set r := s.inf' hs sf with hr_def
  have hr0 : 0 < r := by rw [hr_eq]; exact (hmem σ₁ hσ₁).1
  have hrη : r < η := by rw [hr_eq]; exact (hmem σ₁ hσ₁).2
  set δ₁ := η - r with hδ₁_def
  have hδ₁0 : 0 < δ₁ := by linarith only [hrη]
  have hδ₁η : δ₁ ≤ η := by linarith only [hr0]
  set μ' := β * μ * h with hμ'_def
  have hμ' : 0 < μ' := by positivity
  have hW1 : 0 < μ' + (β ^ 2 - μ') - dLev 0 (fun l => cLev (fun s => β ^ 2 * h * B s) r (q0 l))
      mm0 1 := by
    rw [dLev_zero]; have : 0 < β ^ 2 := by positivity
    linarith only [this]
  have hpiece := piece_bound M n hM hn (fun s => β ^ 2 * h * B s)
    (isCompactMixture_const_mul hB (by positivity)) (t := β * a / h) (by positivity) hμ' pt hη hr0
    hδ₁0 (by linarith only [hδ₁η, hη1]) C hC s hs (fun σ _ τ _ hστ => hsep σ τ hστ)
    (fun σ hσ => ⟨Finset.inf'_le sf hσ, by
      have := (hmem σ hσ).2; simp only [hδ₁_def]; linarith only [this]⟩)
    hdom hdiag 0 q0 mm0 (isKLevel_zero hr0) (β ^ 2 - μ') hW1
  have hX : Afull2 M (β * a / h) μ' (fun s => β ^ 2 * h * B s) r 0 q0 mm0 (β ^ 2 - μ')
      ≤ Real.log (2 * Real.pi) + 1 - 2 * Real.log β + 4 * h * (-deriv B 0) :=
    afull2_inner_le hB M (by omega) hβ1 hh ha hμ hr0 hrη.le
  have hd2 : |deriv (fun s => β ^ 2 * h * B s) (-2)| = β ^ 2 * h * |deriv B (-2)| :=
    abs_deriv_Bt B hh (-2)
  have hlam : max (β ^ 2 - μ') 0 ≤ β ^ 2 := max_le (by linarith only [hμ']) (by positivity)
  have h2 : (|deriv (fun s => β ^ 2 * h * B s) (-2)| + max (β ^ 2 - μ') 0 / 2) * δ₁
      ≤ h * |deriv B (-2)| + 1 / 2 := by
    rw [hd2]
    have hA0 : 0 ≤ β ^ 2 * h * |deriv B (-2)| := by positivity
    calc (β ^ 2 * h * |deriv B (-2)| + max (β ^ 2 - μ') 0 / 2) * δ₁
        ≤ (β ^ 2 * h * |deriv B (-2)| + β ^ 2 / 2) * δ₁ := by gcongr
      _ ≤ (β ^ 2 * h * |deriv B (-2)| + β ^ 2 / 2) * η := by gcongr
      _ = h * |deriv B (-2)| * (β ^ 2 * η) + (β ^ 2 * η) / 2 := by ring
      _ = h * |deriv B (-2)| + 1 / 2 := by rw [hβη]; ring
  have hβ23 : β ^ 2 ≤ β ^ 3 := pow_le_pow_right₀ hβ1 (by norm_num)
  have h3 : (μ' + 2 * (β * a / h) + max (β ^ 2 - μ') 0) * η ^ 2 / 24 ≤ (μ * h + 2 * a / h + 1) / 24 :=
    cube_term_le hβ1 hh ha hμ (hlam.trans hβ23)
  have hd0 : -deriv B 0 = |deriv B 0| := (abs_of_nonpos (hB.deriv_nonpos 0)).symm
  have hlogη : Real.log η = -(2 * Real.log β) := log_eta β
  rw [hd0] at hX
  refine hpiece.trans ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hMn.le
  rw [hlogη]
  linarith only [hX, h2, h3]

/-- **A shell piece** (`RU:U7`, the restated per-shell step): all points with
`r ≤ |u|²/(Mn) < r + δ`, `δ = (β²h|B'(−2)| + β³ + 1)⁻¹`, bounded through U4 by any witness of
the hypothesis of `P_U7_routeU_finite` at radius `r`. -/
theorem shell_piece_bound (M n : ℕ) (hM : 3 ≤ M) (hn : 1 ≤ n)
    {B : ℝ → ℝ} (hB : IsCompactMixture B) {h a μ β : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ)
    (hβ1 : 1 ≤ β) (pt : ι → Fin M → Fin n → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (s : Finset ι) (hs : s.Nonempty) {r P : ℝ} (hr : 0 < r)
    (hsep : ∀ σ τ, σ ≠ τ → ∃ a' c', (β⁻¹) ^ 2 ≤ |pt σ a' c' - pt τ a' c'|)
    (hmem : ∀ σ ∈ s, r ≤ sqCfg (pt σ) / (M * n) ∧
      sqCfg (pt σ) / (M * n) < r + (β ^ 2 * h * |deriv B (-2)| + β ^ 3 + 1)⁻¹)
    (hdom : ∀ σ τ, (M * n : ℝ) * (β ^ 2 * h * B (sqCfg (pt σ - pt τ) / (M * n))) ≤ C σ τ)
    (hdiag : ∀ σ, C σ σ ≤ (M * n : ℝ) * (β ^ 2 * h * B 0))
    (hwit : ∃ (k : ℕ) (q mm : ℕ → ℝ) (lam : ℝ), IsKLevel k r q mm ∧ lam ≤ β ^ 3 ∧
          0 < β * μ * h + lam - dLev k (fun l => cLev (fun s => β ^ 2 * h * B s) r (q l)) mm 1 ∧
          Afull2 M (β * a / h) (β * μ * h) (fun s => β ^ 2 * h * B s) r k q mm lam ≤ 2 * P) :
    ∫ x, Real.log (∑ σ ∈ s, Real.exp (x σ + -quadCyc M (β * a / h) (β * μ * h) (pt σ) / 2))
        ∂(multivariateGaussian 0 C)
      ≤ (M * n : ℝ) * (P + 1 + (μ * h + 2 * a / h + 1) / 24 + 2 * Real.log β) := by
  obtain ⟨k, q, mm, lam, hk, hlam3, hW, hA⟩ := hwit
  have hβ0 : 0 < β := by linarith
  have hMn : (0 : ℝ) < M * n := by
    have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set δ : ℝ := (β ^ 2 * h * |deriv B (-2)| + β ^ 3 + 1)⁻¹ with hδ_def
  have hδden : 1 ≤ β ^ 2 * h * |deriv B (-2)| + β ^ 3 + 1 := by
    have : 0 ≤ β ^ 2 * h * |deriv B (-2)| := by positivity
    have : 0 ≤ β ^ 3 := by positivity
    linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hδden
  have hη : 0 < (β⁻¹) ^ 2 := by positivity
  have hpiece := piece_bound M n hM hn (fun s => β ^ 2 * h * B s)
    (isCompactMixture_const_mul hB (by positivity)) (t := β * a / h) (μ' := β * μ * h)
    (by positivity) (by positivity) pt hη hr hδ0 hδ1 C hC s hs
    (fun σ _ τ _ hστ => hsep σ τ hστ) hmem hdom hdiag k q mm hk lam hW
  have hd2 : |deriv (fun s => β ^ 2 * h * B s) (-2)| = β ^ 2 * h * |deriv B (-2)| :=
    abs_deriv_Bt B hh (-2)
  have hlam : max lam 0 ≤ β ^ 3 := max_le hlam3 (by positivity)
  have h2 : (|deriv (fun s => β ^ 2 * h * B s) (-2)| + max lam 0 / 2) * δ ≤ 1 := by
    rw [hd2]
    have hm0 : 0 ≤ max lam 0 := le_max_right _ _
    calc (β ^ 2 * h * |deriv B (-2)| + max lam 0 / 2) * δ
        ≤ (β ^ 2 * h * |deriv B (-2)| + β ^ 3 + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith only [hlam, hm0]) hδ0.le
      _ = 1 := by rw [hδ_def]; field_simp
  have h3 : (β * μ * h + 2 * (β * a / h) + max lam 0) * ((β⁻¹) ^ 2) ^ 2 / 24
      ≤ (μ * h + 2 * a / h + 1) / 24 := cube_term_le hβ1 hh ha hμ hlam
  have hlogη : Real.log ((β⁻¹) ^ 2) = -(2 * Real.log β) := log_eta β
  refine hpiece.trans ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hMn.le
  rw [hlogη]
  linarith only [hA, h2, h3]

/-- **A one-point piece**: `E log exp(X_σ₀ + c) = c`. -/
theorem single_piece_bound (C : Matrix ι ι ℝ) (s : Finset ι) (σ₀ : ι) (hs : s = {σ₀})
    (c : ι → ℝ) (hc : c σ₀ ≤ 0) :
    ∫ x, Real.log (∑ σ ∈ s, Real.exp (x σ + c σ)) ∂(multivariateGaussian 0 C) ≤ 0 := by
  subst hs
  simp only [Finset.sum_singleton, Real.log_exp]
  have hcoord : SupLip (fun x : EuclideanSpace ℝ ι => x σ₀) := fun x y D _ hxy => by
    linarith [(abs_le.1 (hxy σ₀)).2]
  rw [integral_add (hcoord.integrable C) (integrable_const _), integral_coord_mvG,
    integral_const]
  simpa using hc


end Kinds

end RouteU7

open RouteU7

/-- **U7** (`RU:U7`, `#shell-variance`, `#inner-ball`, `#tail`, `RU:anchor-ub`, `#W-instance`,
`SD:eq2.7#dictionary`, `SD:s2.1-site-fields`, `SD:eq2.3`): Route U on the `N`-fold product of a
finite family, at inverse temperature `β`. The constants are `β₀ = max(1, η_F⁻¹)` (`η_F` the least
sup-metric gap of `F`) and `C₀ = 3 + c₁ + ½ log 2π + 2h|B'(0)| + h|B'(−2)|`, `c₁ = (µh + 2a/h + 1)/24`. -/
theorem P_U7_routeU_finite
    (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
    {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (F : Finset (Fin M → Rd m)) :
    ∃ C₀ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ P : ℝ,
      (∀ r : ℝ, (β⁻¹) ^ 2 ≤ r → ∃ (k : ℕ) (q mm : ℕ → ℝ) (lam : ℝ), IsKLevel k r q mm ∧ lam ≤ β ^ 3 ∧
          0 < β * μ * h + lam - dLev k (fun l => cLev (fun s => β ^ 2 * h * B s) r (q l)) mm 1 ∧
          Afull2 M (β * a / h) (β * μ * h) (fun s => β ^ 2 * h * B s) r k q mm lam ≤ 2 * P) →
      β * gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
        ≤ m * M * (max P 0 + C₀ * (1 + Real.log β)) := by
  obtain ⟨ηF, hηF, hsepF⟩ := exists_sep hm (by omega) F
  set c₁ := (μ * h + 2 * a / h + 1) / 24 with hc₁def
  set C₁ := 2 + c₁ + Real.log (2 * Real.pi) / 2 + 2 * h * |deriv B 0| + h * |deriv B (-2)|
    with hC₁def
  refine ⟨C₁ + 1, max 1 ηF⁻¹, le_max_left _ _, fun β hβ P hP => ?_⟩
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ0 : 0 < β := by linarith
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hc₁ : 0 ≤ c₁ := by positivity
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have hC₁ : 2 + c₁ ≤ C₁ := by
    have : 0 ≤ h * |deriv B 0| := by positivity
    have : 0 ≤ h * |deriv B (-2)| := by positivity
    linarith
  have hmM : (1 : ℝ) ≤ m * M := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hRHS0 : 0 ≤ (m : ℝ) * M * (max P 0 + (C₁ + 1) * (1 + Real.log β)) := by
    have : 0 ≤ max P 0 := le_max_right _ _
    have : 0 ≤ C₁ + 1 := by linarith
    positivity
  rcases F.eq_empty_or_nonempty with rfl | hF
  · have : gaussianExpectedMax (∅ : Finset (Fin M → Rd m)) (perCov m M h B) (perDrift m M h a μ)
        = 0 := by simp [LQGDimension.gaussianExpectedMax]
    rw [this, mul_zero]; exact hRHS0
  have : Nonempty F := ⟨⟨hF.choose, hF.choose_spec⟩⟩
  -- one copy: the covariance of `βX` and the free energy `E_F`
  set CF : Matrix F F ℝ := Matrix.of fun u v => perCov m M h B u v with hCFdef
  have hCF : CF.PosSemidef := P_U2_perCov_psd m M hm hh.le B hB F
  set bF : F → ℝ := fun u => perDrift m M h a μ u with hbF
  set CFβ := (β • (1 : Matrix F F ℝ)) * CF * (β • (1 : Matrix F F ℝ))ᵀ with hCFβdef
  have hCFβ : CFβ.PosSemidef := by
    have := hCF.mul_mul_conjTranspose_same (β • (1 : Matrix F F ℝ))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set EF := ∫ y, Real.log (∑ u, Real.exp (y u + β * bF u)) ∂(multivariateGaussian 0 CFβ)
    with hEFdef
  have hstep1 : β * gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ) ≤ EF :=
    mul_integral_iSup_le CF hCF bF hβ0
  -- the β-scaled cycle model
  set t := β * a / h with ht_def
  set μ' := β * μ * h with hμ'_def
  set Bt : ℝ → ℝ := fun s => β ^ 2 * h * B s with hBt_def
  have ht : 0 < t := by positivity
  have hμ' : 0 < μ' := by positivity
  have hBt : IsCompactMixture Bt := isCompactMixture_const_mul hB (by positivity)
  set η : ℝ := (β⁻¹) ^ 2 with hη_def
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη_def]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ1)
  have hηF' : η ≤ ηF := by
    have h1 : η ≤ β⁻¹ := by
      rw [hη_def, sq]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hβ1)
    have h2 : β⁻¹ ≤ ηF := by
      rw [inv_le_comm₀ hβ0 hηF]; exact le_trans (le_max_right _ _) hβ
    linarith
  -- shells and pieces
  set δ : ℝ := (β ^ 2 * h * |deriv B (-2)| + β ^ 3 + 1)⁻¹ with hδ_def
  have hδden : 1 ≤ β ^ 2 * h * |deriv B (-2)| + β ^ 3 + 1 := by
    have : 0 ≤ β ^ 2 * h * |deriv B (-2)| := by positivity
    have : 0 ≤ β ^ 3 := by positivity
    linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hδden
  set T : ℝ := ∑ u ∈ F, ∑ a', ‖u a'‖ ^ 2 with hT_def
  set RF : ℝ := T / (M * m) with hRF_def
  set K : ℕ := ⌈RF / δ⌉₊ + 3 with hK_def
  set W : ℝ := (M * m : ℝ) * (β ^ 2 * h * B 0) with hW_def
  have hW0 : 0 ≤ W := by have := hB.nonneg 0; positivity
  obtain ⟨N, hN1, hNbd⟩ := choose_N K W (by simp only [hK_def]; push_cast; linarith) hW0
  set Bnd := max P 0 + C₁ * (1 + Real.log β) with hBnd_def
  -- the `N`-fold product family
  set n : ℕ := N * m with hn_def
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hMn : (0 : ℝ) < M * n := by
    have : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set pt : (Fin N → F) → Fin M → Fin n → ℝ := fun σ => ptN N (fun i => (σ i : Fin M → Rd m))
    with hpt_def
  set CN := sumMat N * blockCov N CFβ * (sumMat N)ᵀ with hCN_def
  have hCN : CN.PosSemidef := by
    have := (blockCov_posSemidef N hCFβ).mul_mul_conjTranspose_same (sumMat N)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hCN_apply : ∀ σ τ, CN σ τ = β ^ 2 * ∑ i, perCov m M h B (σ i) (τ i) := fun σ τ => by
    rw [hCN_def, sumMat_cov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hCFβdef, smul_one_cov]
    rfl
  have hsepN : ∀ σ τ : Fin N → F, σ ≠ τ → ∃ a' c', η ≤ |pt σ a' c' - pt τ a' c'| := by
    intro σ τ hne
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hcon; push Not at hcon; exact hne (funext hcon)
    have hi' : (σ i : Fin M → Rd m) ≠ τ i := fun h' => hi (Subtype.ext h')
    obtain ⟨a', j, hgap⟩ := hsepF _ (σ i).2 _ (τ i).2 hi'
    refine ⟨a', finProdFinEquiv (i, j), ?_⟩
    simp only [hpt_def, ptN, Equiv.symm_apply_apply]
    linarith
  have hdomN : ∀ σ τ : Fin N → F,
      (M * n : ℝ) * Bt (sqCfg (pt σ - pt τ) / (M * n)) ≤ CN σ τ := fun σ τ => by
    rw [hCN_apply]
    exact dom_ptN hB hN1 hm (by omega) hh.le β _ _
  have hdiagN : ∀ σ : Fin N → F, CN σ σ = (M * n : ℝ) * Bt 0 := fun σ => by
    rw [hCN_apply]
    exact diag_ptN N h B β _
  set sfun : (Fin N → F) → ℝ := fun σ => sqCfg (pt σ) / (M * n) with hsfun
  have hs0 : ∀ σ, 0 ≤ sfun σ := fun σ => div_nonneg (sqCfg_nonneg _) hMn.le
  have hsR : ∀ σ, sfun σ ≤ RF := by
    intro σ
    have h1 : ∀ i, ∑ a', ‖(σ i : Fin M → Rd m) a'‖ ^ 2 ≤ T := fun i =>
      Finset.single_le_sum (f := fun u : Fin M → Rd m => ∑ a', ‖u a'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (σ i).2
    have h2 : sqCfg (pt σ) ≤ N * T := by
      rw [hpt_def, sqCfg_ptN]
      calc ∑ i, ∑ a', ‖(σ i : Fin M → Rd m) a'‖ ^ 2 ≤ ∑ _i : Fin N, T :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = N * T := by simp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hn' : (n : ℝ) = N * m := by rw [hn_def]; push_cast; ring
    calc sfun σ = sqCfg (pt σ) / (M * n) := rfl
      _ ≤ (N * T) / (M * n) := div_le_div_of_nonneg_right h2 hMn.le
      _ = RF := by rw [hRF_def, hn']; field_simp
  set c : (Fin N → F) → ℝ := fun σ => -quadCyc M t μ' (pt σ) / 2 with hc_def
  have hc : ∀ σ, c σ = ∑ i, β * bF (σ i) := fun σ => by
    simp only [hc_def, hpt_def, ht_def, hμ'_def]
    exact neg_quadCyc_ptN N hh _
  have htensor : ∫ x, Real.log (∑ σ, Real.exp (x σ + c σ)) ∂(multivariateGaussian 0 CN)
      = N * EF := by
    simp_rw [hc]
    exact integral_logSum_tensor N hCFβ (fun u => β * bF u)
  -- the pieces: zero radius, the inner region `0 < |u|²/(Mn) < β⁻²`, and the shells of width `δ`
  set π : (Fin N → F) → ℕ := fun σ =>
    if sfun σ = 0 then 0 else if sfun σ < η then 1 else ⌊(sfun σ - η) / δ⌋₊ + 2 with hπ_def
  have hπK : ∀ σ, π σ < K := by
    intro σ
    simp only [hπ_def, hK_def]
    split_ifs with h0 h1
    · omega
    · omega
    · have hle : (sfun σ - η) / δ ≤ RF / δ :=
        div_le_div_of_nonneg_right (by linarith [hsR σ]) hδ0.le
      have := (Nat.floor_le_floor hle).trans (Nat.floor_le_ceil (RF / δ))
      omega
  set V : ℝ := (M * n : ℝ) * Bt 0 with hV_def
  have hV0 : 0 ≤ V := by have := hB.nonneg 0; simp only [hV_def, hBt_def]; positivity
  have hb : ∀ k < K, (∃ σ, π σ = k) →
      ∫ x, Real.log (∑ σ ∈ Finset.univ.filter (fun σ => π σ = k), Real.exp (x σ + c σ))
        ∂(multivariateGaussian 0 CN) ≤ (M * n : ℝ) * Bnd := by
    intro k hk ⟨σ₀, hσ₀⟩
    have hσ₀mem : σ₀ ∈ Finset.univ.filter (fun σ => π σ = k) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ₀⟩
    have hne : (Finset.univ.filter (fun σ => π σ = k)).Nonempty := ⟨σ₀, hσ₀mem⟩
    have hmax : 0 ≤ max P 0 := le_max_right _ _
    have hBnd0 : 0 ≤ Bnd := by
      have : 0 ≤ C₁ := by linarith only [hC₁, hc₁]
      positivity
    rcases k with _ | _ | j
    · -- the configuration of zero radius (at most one)
      have hz : ∀ σ, π σ = 0 → sqCfg (pt σ) = 0 := fun σ h0 => by
        simp only [hπ_def] at h0
        split_ifs at h0 with h1 h2
        · exact (div_eq_zero_iff.1 h1).resolve_right hMn.ne'
      have hsingle : Finset.univ.filter (fun σ => π σ = 0) = {σ₀} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hσ₀mem, fun τ hτ =>
          eq_of_sqCfg_eq_zero τ σ₀ (hz τ (Finset.mem_filter.1 hτ).2) (hz σ₀ hσ₀)⟩
      have hc0 : c σ₀ ≤ 0 := by
        simp only [hc_def]
        have := quadCyc_nonneg (M := M) ht.le hμ'.le (pt σ₀)
        linarith only [this]
      exact (single_piece_bound CN _ σ₀ hsingle c hc0).trans (mul_nonneg hMn.le hBnd0)
    · -- the inner region `0 < |u|²/(Mn) < β⁻²`
      have hmem1 : ∀ σ ∈ Finset.univ.filter (fun σ => π σ = 0 + 1),
          0 < sqCfg (pt σ) / (M * n) ∧ sqCfg (pt σ) / (M * n) < (β⁻¹) ^ 2 := fun σ hσ => by
        have h1 := (Finset.mem_filter.1 hσ).2
        simp only [hπ_def] at h1
        split_ifs at h1 with ha0 ha1
        · exact ⟨lt_of_le_of_ne (hs0 σ) (Ne.symm ha0), ha1⟩
        · omega
      refine (inner_piece_bound M n hM hn hB hh ha hμ hβ1 pt CN hCN _ hne hsepN hmem1
        hdomN (fun σ => (hdiagN σ).le)).trans (mul_le_mul_of_nonneg_left ?_ hMn.le)
      have hlogC : Real.log β ≤ C₁ * Real.log β :=
        le_mul_of_one_le_left hlogβ (by linarith only [hC₁, hc₁])
      have hC1' : Real.log (2 * Real.pi) / 2 + 1 + 2 * h * |deriv B 0| + h * |deriv B (-2)|
          + c₁ ≤ C₁ := by rw [hC₁def]; linarith only
      rw [hBnd_def]
      linarith only [hlogC, hC1', hmax, hc₁def]
    · -- the shell `[β⁻² + jδ, β⁻² + (j+1)δ)`
      have hjδ : 0 ≤ (j : ℝ) * δ := by positivity
      have hrη : η ≤ η + j * δ := by linarith only [hjδ]
      have hmemj : ∀ σ ∈ Finset.univ.filter (fun σ => π σ = j + 1 + 1),
          η + j * δ ≤ sqCfg (pt σ) / (M * n) ∧ sqCfg (pt σ) / (M * n) < η + j * δ + δ :=
        fun σ hσ => by
        have h1 := (Finset.mem_filter.1 hσ).2
        simp only [hπ_def] at h1
        split_ifs at h1 with ha0 ha1
        all_goals (try omega)
        have hfl : ⌊(sfun σ - η) / δ⌋₊ = j := by omega
        have hnn : 0 ≤ (sfun σ - η) / δ :=
          div_nonneg (by linarith only [not_lt.1 ha1]) hδ0.le
        obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff hnn).1 hfl
        rw [le_div_iff₀ hδ0] at hlo
        rw [div_lt_iff₀ hδ0] at hhi
        change η + j * δ ≤ sfun σ ∧ sfun σ < η + j * δ + δ
        constructor
        · linarith only [hlo]
        · linarith only [hhi]
      refine (shell_piece_bound M n hM hn hB hh ha hμ hβ1 pt CN hCN _ hne
        (by linarith only [hrη, hη]) hsepN hmemj hdomN (fun σ => (hdiagN σ).le)
        (hP _ hrη)).trans (mul_le_mul_of_nonneg_left ?_ hMn.le)
      have hlogC : 2 * Real.log β ≤ C₁ * Real.log β :=
        mul_le_mul_of_nonneg_right (by linarith only [hC₁, hc₁]) hlogβ
      have : P ≤ max P 0 := le_max_left _ _
      rw [hBnd_def]
      linarith only [hlogC, hC₁, this, hc₁def]
  have hunion := integral_logSum_le_of_pieces CN hCN hV0 (fun σ => (hdiagN σ).le) c π K hπK
    ((M * n : ℝ) * Bnd) hb
  rw [htensor] at hunion
  have hVW : V = N * W := by
    simp only [hV_def, hW_def, hBt_def, hn_def]; push_cast; ring
  rw [hVW] at hunion
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hMnN : (M * n : ℝ) = N * (M * m) := by simp only [hn_def]; push_cast; ring
  rw [hMnN] at hunion
  have hEF : EF ≤ M * m * Bnd + 1 := by
    have e : (N : ℝ) * (M * m * Bnd + 1) = N * (M * m) * Bnd + N := by ring
    have : (N : ℝ) * EF ≤ N * (M * m * Bnd + 1) := by
      rw [e]; linarith only [hunion, hNbd]
    exact le_of_mul_le_mul_left this hN0
  have hfin : (M : ℝ) * m * Bnd + 1 ≤ m * M * (max P 0 + (C₁ + 1) * (1 + Real.log β)) := by
    have e : (m : ℝ) * M * (max P 0 + (C₁ + 1) * (1 + Real.log β))
        = M * m * Bnd + m * M * (1 + Real.log β) := by rw [hBnd_def]; ring
    have h1 : (1 : ℝ) ≤ m * M * (1 + Real.log β) :=
      hmM.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    rw [e]; linarith only [h1]
  linarith only [hstep1, hEF, hfin]

end LFPPSmallDisorder
