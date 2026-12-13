import LFPPSmallDisorder.Hess.PolyField
import LFPPSmallDisorder.Entropy.Packing
import LQGMetric.Gaussian.ConcentrationLip
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Taylor

/-!
# H3b — Injective norms, the good tensor event, derivative bounds and Taylor (`HESS:lemT1`,
`HESS:good-tensor-event`, `HESS:lemT2`, `HESS:lemT3`)

LS-HESS §4 (blueprint `blueprint/LS-HESS.md` L235–L276), nodes HT2–HT3 of §9, about the explicit
polynomial field `polyField m K c J x = H(x) = Σ_k √(m c_k/m^k) ⟨J_k, x^{⊗k}⟩` of
`LFPPSmallDisorder.Hess.PolyField` (packet H3).

* **Tensors.** A block `T : (Fin k → Fin m) → ℝ` of `J` is read as the continuous `k`-linear form
  `tensorForm m k T (v) = ⟨T, v_1 ⊗ ⋯ ⊗ v_k⟩ = Σ_i T_i Π_j (v_j)_{i_j}`. Its injective norm
  `injNorm m k T` is the operator norm of that form, i.e. the least `C ≥ 0` with
  `|⟨T, v_1 ⊗ ⋯ ⊗ v_k⟩| ≤ C Π|v_j|`; for `k ≥ 1` this is the source's
  `sup{⟨T, y_1 ⊗ ⋯ ⊗ y_k⟩ : |y_i| = 1}` (`abs_tensorForm_le_injNorm`, `injNorm_le_of_unit`).
  `polyField_eq_sum`: `H(x) = Σ_k polyCoef_k ⟨J_k, x^{⊗k}⟩` with `J_k = polyBlock m K J k`.
* **Lemma T1** (`injNorm_polyBlock_tail`, general form `injNorm_tail_of_injective`):
  `P(‖J_k‖_inj > τ_k √m) ≤ 2e^{−m}`, `τ_k = polyTau k = 2√(2(k log(1+4k)+1))`, via the
  `1/(2k)`-net of the sphere (`tensor_exists_sphere_net`, from E1's `P_E1_packing` and a maximal
  separated set), the net bound `‖T‖_inj ≤ 2 max_net |⟨T, ⊗y⟩|` (`injNorm_le_of_net`), the union
  bound and the sharp Gaussian tail of a unit linear functional
  (`tensor_stdGaussian_abs_inner_tail`, from `LQGMetric.GaussConc.tail_le_of_lipschitz`).
* **Good tensor event** (`goodTensorEvent`, closed hence measurable; `goodTensorEvent_compl_le`):
  `Γ = {‖J_k^{(j)}‖_inj ≤ τ_k √m for all j < M, 1 ≤ k ≤ K}` on `⊕_j E_{m,K}` with
  `P(Γᶜ) ≤ 2MKe^{−m}`. Site `j` is `polySite m M K J j`; one site: `IsGoodTensor m K J`.
  `polyEnergy_eq_sum`: `F(u) = Σ_j H_j(u_j) − (a/2h) Σ_j |u_{j+1} − u_j|²`, `H_j` the field of site `j`.
* **Lemma T2.** Exact slot expansion `tensorForm_diag_add` / `polyField_add_eq_sum_slots`
  (`⟨J_k,(x+w)^{⊗k}⟩ = Σ_{A ⊆ {1..k}} ⟨J_k, (w on A, x elsewhere)⟩`), and the slot formula of the
  genuine iterated Fréchet derivatives (`iteratedFDeriv_tensorForm_diag_apply`: ordered `r`-tuples of
  distinct slots). On `Γ`, for `|x| ≤ √(qm)` and every `r ≥ 1`:
  `‖D^rH(x)‖ ≤ Λ_r m^{1−r/2}` (`norm_iteratedFDeriv_polyField_le`), with
  `Λ_r = polyLam c K r q = Σ_{k ≤ K} √c_k (k!/(k−r)!) τ_k (√q)^{k−r}`; applied forms
  `abs_iteratedFDeriv_polyField_apply_le`, `norm_fderiv_polyField_le` (`|∇H| ≤ Λ₁√m`),
  `norm_hess_polyField_le` (`‖∇²H‖ ≤ Λ₂`), `norm_iteratedFDeriv_three_polyField_le` (`≤ Λ₃/√m`),
  `polyField_lipschitz_ball` (`|H(x) − H(x′)| ≤ Λ₁√m |x − x′|`).
* **Lemma T3.** `polyField_taylor3` (`|H(x+w) − H(x) − DH(x)[w] − ½D²H(x)[w,w]| ≤ Λ₃/(6√m) |w|³`,
  both endpoints in the ball; `polyField_taylor3_of_segment` is the source's segment form) and
  `polyField_hess_lipschitz` (`‖∇²H(x) − ∇²H(x′)‖ ≤ (Λ₃/√m) |x − x′|`).
* Bridge to H4's feature-map form: `iteratedFDeriv_polyField_apply_inner`
  (`D^rH(x)[v] = ⟨D^rψ(x)[v], J⟩`, `ψ = polyFeat`). Nets of spheres of radius `R` for H7:
  `tensor_exists_sphere_net_radius`.

Derivatives are Mathlib's `fderiv` / `iteratedFDeriv` of `polyField m K c J` (smooth:
`contDiff_polyField`); the Hessian is `iteratedFDeriv ℝ 2 (polyField m K c J) x`, as in H4's headline.

Packet P-LS-H3b of `planning/PACKETS-LS.md` (ruling LS13).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)

/-! ### Tensors as multilinear forms; the injective norm -/

/-- `⟨T, v_1 ⊗ ⋯ ⊗ v_k⟩ = Σ_i T_i Π_j (v_j)_{i_j}` as a continuous `k`-linear form on `ℝ^m`. -/
def tensorForm (m k : ℕ) (T : (Fin k → Fin m) → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Rd m) ℝ :=
  ∑ i : Fin k → Fin m, T i •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
      (fun j => EuclideanSpace.proj (i j))

theorem tensorForm_apply (m k : ℕ) (T : (Fin k → Fin m) → ℝ) (v : Fin k → Rd m) :
    tensorForm m k T v = ∑ i : Fin k → Fin m, T i * ∏ j, v j (i j) := by
  simp [tensorForm, ContinuousMultilinearMap.mkPiAlgebra_apply]

/-- The injective norm `‖T‖_inj`: the operator norm of `v ↦ ⟨T, v_1 ⊗ ⋯ ⊗ v_k⟩`. -/
def injNorm (m k : ℕ) (T : (Fin k → Fin m) → ℝ) : ℝ := ‖tensorForm m k T‖

theorem injNorm_nonneg (m k : ℕ) (T : (Fin k → Fin m) → ℝ) : 0 ≤ injNorm m k T := norm_nonneg _

/-- `|⟨T, v_1 ⊗ ⋯ ⊗ v_k⟩| ≤ ‖T‖_inj Π|v_j|`. -/
theorem abs_tensorForm_le_injNorm (m k : ℕ) (T : (Fin k → Fin m) → ℝ) (v : Fin k → Rd m) :
    |tensorForm m k T v| ≤ injNorm m k T * ∏ j, ‖v j‖ := by
  rw [← Real.norm_eq_abs]
  exact (tensorForm m k T).le_opNorm v

/-- `‖T‖_inj ≤ C` as soon as `|⟨T, y_1 ⊗ ⋯ ⊗ y_k⟩| ≤ C` for all unit `y_i` (so `‖T‖_inj` is the
supremum over unit vectors). -/
theorem injNorm_le_of_unit {m k : ℕ} (T : (Fin k → Fin m) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y : Fin k → Rd m, (∀ l, ‖y l‖ = 1) → |tensorForm m k T y| ≤ C) : injNorm m k T ≤ C := by
  set F := tensorForm m k T
  refine F.opNorm_le_bound hC fun v => ?_
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv
    rw [F.map_coord_zero i hi, norm_zero]
    positivity
  · push Not at hv
    have hvn : ∀ i, ‖v i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (hv i)
    set u : Fin k → Rd m := fun i => ‖v i‖⁻¹ • v i
    have hu : ∀ l, ‖u l‖ = 1 := fun l => by
      simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (hvn l)
    have hvu : v = fun i => ‖v i‖ • u i := by
      funext i; simp only [u, smul_smul, mul_inv_cancel₀ (hvn i), one_smul]
    rw [hvu, F.map_smul_univ, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hp : (∏ i, ‖‖v i‖ • u i‖) = ∏ i, ‖v i‖ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [norm_smul, hu i, norm_norm, mul_one]
    rw [hp, abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _), mul_comm]
    gcongr
    exact h u hu

/-- The degree-`k` block `J_k ∈ (ℝ^m)^{⊗k}` of `J ∈ E_{m,K}`. -/
def polyBlock (m K : ℕ) (J : EuclideanSpace ℝ (polyIdx m K)) (k : Fin (K + 1)) :
    (Fin k → Fin m) → ℝ := fun i => J ⟨k, i⟩

/-- `H(x) = Σ_k √(m c_k/m^k) ⟨J_k, x^{⊗k}⟩`. -/
theorem polyField_eq_sum (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K)) (x : Rd m) :
    polyField m K c J x =
      ∑ k : Fin (K + 1), polyCoef m c k * tensorForm m k (polyBlock m K J k) (fun _ => x) := by
  simp only [polyField, PiLp.inner_apply, Fintype.sum_sigma, tensorForm_apply, polyBlock,
    polyFeat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ### The constants `τ_k`, `Λ_r` and the good tensor event -/

/-- `τ_k = 2√(2(k log(1+4k)+1))` (Lemma T1). -/
def polyTau (k : ℕ) : ℝ := 2 * Real.sqrt (2 * (k * Real.log (1 + 4 * k) + 1))

theorem polyTau_nonneg (k : ℕ) : 0 ≤ polyTau k := by unfold polyTau; positivity

theorem polyTau_sq (k : ℕ) : polyTau k ^ 2 = 8 * (k * Real.log (1 + 4 * k) + 1) := by
  have h : 0 ≤ 2 * ((k : ℝ) * Real.log (1 + 4 * k) + 1) := by
    have : 0 ≤ Real.log (1 + 4 * (k : ℝ)) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    positivity
  rw [polyTau, mul_pow, Real.sq_sqrt h]; ring

/-- `Λ_r = Σ_{k=r}^K √c_k (k!/(k−r)!) τ_k q^{(k−r)/2}` (Lemma T2); the terms `k < r` vanish since
`k.descFactorial r = 0`, and `(√q)^{k−r} = q^{(k−r)/2}`. -/
def polyLam (c : ℕ → ℝ) (K r : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), Real.sqrt (c k) * k.descFactorial r * polyTau k * Real.sqrt q ^ (k - r)

theorem polyLam_nonneg (c : ℕ → ℝ) (K r : ℕ) (q : ℝ) : 0 ≤ polyLam c K r q :=
  Finset.sum_nonneg fun k _ => by have := polyTau_nonneg k; positivity

/-- The good tensor event of one site: `‖J_k‖_inj ≤ τ_k √m` for `1 ≤ k ≤ K`. -/
def IsGoodTensor (m K : ℕ) (J : EuclideanSpace ℝ (polyIdx m K)) : Prop :=
  ∀ k : Fin (K + 1), 1 ≤ (k : ℕ) → injNorm m k (polyBlock m K J k) ≤ polyTau k * Real.sqrt m

/-- Site `j` of a vector of `⊕_j E_{m,K}` (the tensors `J^{(j)}` of the `j`-th site copy). -/
def polySite (m M K : ℕ) (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (j : Fin M) :
    EuclideanSpace ℝ (polyIdx m K) :=
  WithLp.toLp 2 (fun i => J (j, i))

theorem polySite_apply (m M K : ℕ) (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (j : Fin M)
    (i : polyIdx m K) : polySite m M K J j i = J (j, i) := rfl

/-- **Good tensor event** (`HESS:good-tensor-event`):
`Γ = {‖J_k^{(j)}‖_inj ≤ τ_k √m for all j < M, 1 ≤ k ≤ K}`. -/
def goodTensorEvent (m M K : ℕ) : Set (EuclideanSpace ℝ (Fin M × polyIdx m K)) :=
  {J | ∀ j : Fin M, IsGoodTensor m K (polySite m M K J j)}

/-- `⟨Ψ(u), J⟩ = Σ_j H_j(u_j)` with `H_j = polyField m K c (polySite m M K J j)`. -/
theorem inner_polyFeatSites_eq_sum (m M K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) :
    inner ℝ (polyFeatSites m M K c u) J = ∑ j, polyField m K c (polySite m M K J j) (u j) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, polyField, polySite_apply, polyFeatSites_apply]

/-- `F(u) = Σ_j H_j(u_j) − (a/2h) Σ_j |u_{j+1} − u_j|²`. -/
theorem polyEnergy_eq_sum (m M K : ℕ) (c : ℕ → ℝ) (a h : ℝ)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (u : Fin M → Rd m) :
    polyEnergy m M K c a h J u = ∑ j, polyField m K c (polySite m M K J j) (u j)
      - a / (2 * h) * ∑ j, ‖u (finRotate M j) - u j‖ ^ 2 := by
  rw [polyEnergy, inner_polyFeatSites_eq_sum]

/-! ### Nets of the sphere (HT2) -/

/-- An `η`-net of the unit sphere of `ℝ^m`, of points of norm one, with at most `(1 + 2/η)^m`
points (a separated subset of maximal cardinality; E1 bounds the cardinalities). -/
theorem tensor_exists_sphere_net (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset (Rd m), (∀ y ∈ N, ‖y‖ = 1) ∧ (∀ x : Rd m, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ < η) ∧
      (N.card : ℝ) ≤ (1 + 2 / η) ^ m := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Finset (Rd m), S.card = n ∧ (∀ y ∈ S, ‖y‖ = 1) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → η ≤ ‖x - y‖
  have hbound : ∀ n, P n → (n : ℝ) ≤ (1 + 2 / η) ^ m := by
    rintro n ⟨S, rfl, hS1, hS2⟩
    exact P_E1_packing m hη S (fun x hx => (hS1 x hx).le) hS2
  set B : ℕ := ⌊(1 + 2 / η) ^ m⌋₊
  have hPB : ∀ n, P n → n ≤ B := fun n hn => Nat.le_floor (hbound n hn)
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  set n₀ := Nat.findGreatest P B
  obtain ⟨S, hcard, hS1, hS2⟩ : P n₀ := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨S, hS1, fun x hx => ?_, hcard ▸ hbound _ ⟨S, hcard, hS1, hS2⟩⟩
  by_contra hcon
  push Not at hcon
  have hxS : x ∉ S := fun hxS => by
    have := hcon x hxS
    simp at this
    linarith
  have hP : P (n₀ + 1) := by
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS, hcard], ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · exact hS1 y hy
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hcon b hb
      · rw [norm_sub_rev]; exact hcon a ha
      · exact hS2 a ha b hb hab
  have := Nat.le_findGreatest (hPB _ hP) hP
  omega

/-- An `η`-net of the sphere `{|x| = R}` of `ℝ^m` (`R ≥ 0`), of points of norm `R`, with at most
`(1 + 2R/η)^m` points (for `R = 0` the net is `{0}`). -/
theorem tensor_exists_sphere_net_radius (m : ℕ) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ N : Finset (Rd m), (∀ y ∈ N, ‖y‖ = R) ∧ (∀ x : Rd m, ‖x‖ = R → ∃ y ∈ N, ‖x - y‖ < η) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / η) ^ m := by
  classical
  rcases hR.lt_or_eq with hR | rfl
  · obtain ⟨N, hN1, hNc, hNcard⟩ := tensor_exists_sphere_net m (η := η / R) (by positivity)
    refine ⟨N.image fun y => R • y, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      rw [norm_smul, hN1 y hy, Real.norm_eq_abs, abs_of_pos hR, mul_one]
    · intro x hx
      have hxR : ‖R⁻¹ • x‖ = 1 := by
        rw [norm_smul, hx, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_cancel₀ hR.ne']
      obtain ⟨y, hy, hxy⟩ := hNc _ hxR
      refine ⟨R • y, Finset.mem_image_of_mem _ hy, ?_⟩
      have : x - R • y = R • (R⁻¹ • x - y) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      calc R * ‖R⁻¹ • x - y‖ < R * (η / R) := by gcongr
        _ = η := by field_simp
    · have h2 : 1 + 2 / (η / R) = 1 + 2 * R / η := by field_simp
      rw [← h2]
      exact (Nat.cast_le.2 Finset.card_image_le).trans hNcard
  · refine ⟨{0}, by simp, fun x hx => ⟨0, by simp, by simpa [norm_eq_zero.1 hx] using hη⟩, ?_⟩
    simp

/-- Net bound: if `|⟨T, y_1 ⊗ ⋯ ⊗ y_k⟩| ≤ A` for all `y_i` in a `1/(2k)`-net `N` of the unit sphere
(net points of norm one), then `‖T‖_inj ≤ 2A` (telescoping, `norm_image_sub_le'`). -/
theorem injNorm_le_of_net {m k : ℕ} (hk : 1 ≤ k) (T : (Fin k → Fin m) → ℝ) (N : Finset (Rd m))
    (hN1 : ∀ y ∈ N, ‖y‖ = 1) (hNc : ∀ x : Rd m, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ < 1 / (2 * k))
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ y : Fin k → Rd m, (∀ l, y l ∈ N) → |tensorForm m k T y| ≤ A) :
    injNorm m k T ≤ 2 * A := by
  classical
  set F := tensorForm m k T
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hunit : ∀ u : Fin k → Rd m, (∀ l, ‖u l‖ = 1) → |F u| ≤ A + ‖F‖ / 2 := by
    intro u hu
    choose y hyN hy using fun l => hNc (u l) (hu l)
    have hdiff := F.norm_image_sub_le' u y
    have hprod : ∀ i : Fin k,
        (∏ j, if j = i then ‖u i - y i‖ else max ‖u j‖ ‖y j‖) = ‖u i - y i‖ := by
      intro i
      have : ∀ j, (if j = i then ‖u i - y i‖ else max ‖u j‖ ‖y j‖)
          = if j = i then ‖u i - y i‖ else 1 := by
        intro j; split_ifs <;> simp [hu j, hN1 _ (hyN j)]
      rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_ite_eq' Finset.univ i]; simp
    simp only [hprod] at hdiff
    have hsum : ∑ i : Fin k, ‖u i - y i‖ ≤ 1 / 2 := by
      calc ∑ i : Fin k, ‖u i - y i‖ ≤ ∑ _i : Fin k, 1 / (2 * (k : ℝ)) :=
            Finset.sum_le_sum fun i _ => (hy i).le
        _ = 1 / 2 := by simp; field_simp
    have h1 : |F u| ≤ |F y| + ‖F u - F y‖ := by
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
      have := norm_sub_norm_le (F u) (F y); linarith
    have h2 : ‖F u - F y‖ ≤ ‖F‖ / 2 := by
      refine hdiff.trans ?_
      calc ‖F‖ * ∑ i : Fin k, ‖u i - y i‖ ≤ ‖F‖ * (1 / 2) := by gcongr
        _ = ‖F‖ / 2 := by ring
    linarith [hA y hyN]
  have hle : ‖F‖ ≤ A + ‖F‖ / 2 := injNorm_le_of_unit T (by positivity) hunit
  show ‖F‖ ≤ 2 * A
  linarith

/-! ### Lemma T1 -/

/-- Sharp Gaussian tail of a linear functional of norm at most one:
`P(|⟨e, J⟩| > u) ≤ 2e^{−u²/2}`. -/
theorem tensor_stdGaussian_abs_inner_tail {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e : E)
    (he : ‖e‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian E).real {J | u < |inner ℝ e J|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  set F : E → ℝ := fun J => inner ℝ e J
  have hF : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun J J' => ?_
    simp only [F, ← inner_sub_right, NNReal.coe_one, one_mul, dist_eq_norm]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖e‖ * ‖J - J'‖ ≤ 1 * ‖J - J'‖ := by gcongr
      _ = ‖J - J'‖ := one_mul _
  have hmean : ∫ J, F J ∂(stdGaussian E) = 0 := by
    have h := integral_inner (𝕜 := ℝ) (μ := stdGaussian E) (IsGaussian.integrable_id) e
    simp only [id] at h
    simp only [F]
    rw [h, integral_id_stdGaussian, inner_zero_right]
  have h1 := LQGMetric.GaussConc.tail_le_of_lipschitz hF hu
  have h2 := LQGMetric.GaussConc.lowerTail_le_of_lipschitz hF hu
  rw [hmean] at h1 h2
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h1 h2
  have hsub : {J | u < |inner ℝ e J|} ⊆ {x | u ≤ F x} ∪ {x | F x ≤ -u} := by
    intro J hJ
    simp only [Set.mem_ofPred_eq] at hJ
    rcases le_or_gt 0 (F J) with h | h
    · left; simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg h] at hJ; linarith
    · right; simp only [Set.mem_ofPred_eq]; rw [abs_of_neg h] at hJ; linarith
  calc (stdGaussian E).real {J | u < |inner ℝ e J|}
      ≤ (stdGaussian E).real ({x | u ≤ F x} ∪ {x | F x ≤ -u}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (stdGaussian E).real {x | u ≤ F x} + (stdGaussian E).real {x | F x ≤ -u} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / 2) + Real.exp (-u ^ 2 / 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-u ^ 2 / 2) := by ring

/-- The vector `e = Σ_i (Π_l (y_l)_{i_l}) δ_{r(i)}` of norm one representing
`J ↦ ⟨J ∘ r, y_1 ⊗ ⋯ ⊗ y_k⟩` (for an injective placement `r` and unit `y_l`). -/
theorem tensor_exists_unit_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {m k : ℕ}
    (r : (Fin k → Fin m) → ι) (hr : Function.Injective r) (y : Fin k → Rd m)
    (hy : ∀ l, ‖y l‖ = 1) :
    ∃ e : EuclideanSpace ℝ ι, ‖e‖ ≤ 1 ∧
      ∀ J : EuclideanSpace ℝ ι, inner ℝ e J = tensorForm m k (fun i => J (r i)) y := by
  set P : (Fin k → Fin m) → ℝ := fun i => ∏ l, y l (i l)
  set e : EuclideanSpace ℝ ι := ∑ i, P i • EuclideanSpace.single (r i) (1 : ℝ)
  have hinner : ∀ J : EuclideanSpace ℝ ι, inner ℝ e J = ∑ i, P i * J (r i) := by
    intro J
    simp only [e, sum_inner, inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  refine ⟨e, ?_, fun J => ?_⟩
  · have hcoord : ∀ i, e (r i) = P i := by
      intro i
      have := hinner (EuclideanSpace.single (r i) (1 : ℝ))
      rw [real_inner_comm, EuclideanSpace.inner_single_left] at this
      simp only [conj_trivial, one_mul, PiLp.single_apply, hr.eq_iff] at this
      rw [this]; simp
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      simp only [hcoord]
      have : ∑ i : Fin k → Fin m, P i * P i = ∏ l, ∑ a, y l a * y l a := by
        rw [Fintype.prod_sum (fun (l : Fin k) (a : Fin m) => y l a * y l a)]
        simp only [P, ← Finset.prod_mul_distrib]
      rw [this]
      refine Finset.prod_eq_one fun l _ => ?_
      have h := EuclideanSpace.real_norm_sq_eq (y l)
      rw [hy l, one_pow] at h
      rw [h]; simp [sq]
    have : ‖e‖ = 1 := by
      have h0 : 0 ≤ ‖e‖ := norm_nonneg _
      nlinarith
    exact this.le
  · rw [hinner, tensorForm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Lemma T1** (`HESS:lemT1`), general form: for a standard Gaussian vector `J` of
`EuclideanSpace ℝ ι` and an injective placement `r` of the coordinates of `(ℝ^m)^{⊗k}` (`k ≥ 1`),
`P(‖J ∘ r‖_inj > τ_k √m) ≤ 2e^{−m}`. -/
theorem injNorm_tail_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ℕ) (hk : 1 ≤ k)
    (r : (Fin k → Fin m) → ι) (hr : Function.Injective r) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {J | polyTau k * Real.sqrt m < injNorm m k (fun i => J (r i))} ≤ 2 * Real.exp (-m) := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hη : (0 : ℝ) < 1 / (2 * k) := by positivity
  obtain ⟨N, hN1, hNc, hNcard⟩ := tensor_exists_sphere_net m hη
  have h4k : 1 + 2 / (1 / (2 * (k : ℝ))) = 1 + 4 * k := by field_simp; ring
  rw [h4k] at hNcard
  set Y : Finset (Fin k → Rd m) := Fintype.piFinset fun _ => N
  set u : ℝ := polyTau k * Real.sqrt m / 2
  have hu : 0 ≤ u := by have := polyTau_nonneg k; positivity
  have hvec : ∀ y : Fin k → Rd m, (∀ l, y l ∈ N) → ∃ e : EuclideanSpace ℝ ι, ‖e‖ ≤ 1 ∧
      ∀ J : EuclideanSpace ℝ ι, inner ℝ e J = tensorForm m k (fun i => J (r i)) y :=
    fun y hy => tensor_exists_unit_vector r hr y fun l => hN1 _ (hy l)
  choose! ev hev1 hev2 using hvec
  have hsub : {J : EuclideanSpace ℝ ι | polyTau k * Real.sqrt m < injNorm m k (fun i => J (r i))}
      ⊆ ⋃ y ∈ Y, {J | u < |inner ℝ (ev y) J|} := by
    intro J hJ
    simp only [Set.mem_ofPred_eq] at hJ
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    have := injNorm_le_of_net hk (fun i => J (r i)) N hN1 hNc hu fun y hy => by
      have hyY : y ∈ Y := Fintype.mem_piFinset.2 hy
      rw [← hev2 y hy J]; exact hcon y hyY
    have h2u : 2 * u = polyTau k * Real.sqrt m := by ring
    linarith
  have hexp : Real.exp (-u ^ 2 / 2)
      = Real.exp (-m) * Real.exp (-(m * k * Real.log (1 + 4 * k))) := by
    rw [← Real.exp_add]
    congr 1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [u, div_pow, mul_pow, Real.sq_sqrt hm, polyTau_sq]
    ring
  have hcardY : (Y.card : ℝ) * Real.exp (-(m * k * Real.log (1 + 4 * k))) ≤ 1 := by
    have h14 : (0 : ℝ) < 1 + 4 * k := by positivity
    have hY : (Y.card : ℝ) ≤ ((1 + 4 * (k : ℝ)) ^ m) ^ k := by
      simp only [Y, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow]
      gcongr
    have hE : Real.exp (-(m * k * Real.log (1 + 4 * k))) = (((1 + 4 * (k : ℝ)) ^ m) ^ k)⁻¹ := by
      rw [Real.exp_neg, ← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos h14]
      congr 2; push_cast; ring
    rw [hE]
    have : 0 < ((1 + 4 * (k : ℝ)) ^ m) ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_one this]
    exact hY
  calc (stdGaussian (EuclideanSpace ℝ ι)).real
        {J | polyTau k * Real.sqrt m < injNorm m k (fun i => J (r i))}
      ≤ (stdGaussian (EuclideanSpace ℝ ι)).real (⋃ y ∈ Y, {J | u < |inner ℝ (ev y) J|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ y ∈ Y, (stdGaussian (EuclideanSpace ℝ ι)).real {J | u < |inner ℝ (ev y) J|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ Y, 2 * Real.exp (-u ^ 2 / 2) := by
        refine Finset.sum_le_sum fun y hy => ?_
        exact tensor_stdGaussian_abs_inner_tail _ (hev1 y (Fintype.mem_piFinset.1 hy)) hu
    _ = 2 * Real.exp (-m) * ((Y.card : ℝ) * Real.exp (-(m * k * Real.log (1 + 4 * k)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hexp]; ring
    _ ≤ 2 * Real.exp (-m) * 1 := by gcongr
    _ = 2 * Real.exp (-m) := mul_one _

/-- **Lemma T1** (`HESS:lemT1`): `P(‖J_k‖_inj > τ_k √m) ≤ 2e^{−m}` for the block `J_k`
(`1 ≤ k ≤ K`) of a standard Gaussian vector `J` of `E_{m,K}`. -/
theorem injNorm_polyBlock_tail (m K : ℕ) (k : Fin (K + 1)) (hk : 1 ≤ (k : ℕ)) :
    (stdGaussian (EuclideanSpace ℝ (polyIdx m K))).real
        {J | polyTau k * Real.sqrt m < injNorm m k (polyBlock m K J k)} ≤ 2 * Real.exp (-m) := by
  classical
  exact injNorm_tail_of_injective m k hk (fun i => (⟨k, i⟩ : polyIdx m K))
    fun i i' h => eq_of_heq (Sigma.mk.inj h).2

/-! ### The good tensor event -/

theorem continuous_injNorm_comp {X : Type*} [TopologicalSpace X] {m k : ℕ}
    (f : X → (Fin k → Fin m) → ℝ) (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun x => injNorm m k (f x) := by
  unfold injNorm tensorForm
  exact continuous_norm.comp (continuous_finsetSum _ fun i _ => (hf i).smul continuous_const)

theorem isClosed_goodTensorEvent (m M K : ℕ) : IsClosed (goodTensorEvent m M K) := by
  have h : goodTensorEvent m M K = ⋂ j : Fin M, ⋂ k : Fin (K + 1),
      {J | 1 ≤ (k : ℕ) →
        injNorm m k (polyBlock m K (polySite m M K J j) k) ≤ polyTau k * Real.sqrt m} := by
    ext J; simp [goodTensorEvent, IsGoodTensor]
  rw [h]
  refine isClosed_iInter fun j => isClosed_iInter fun k => ?_
  by_cases hk : 1 ≤ (k : ℕ)
  · simp only [hk, true_implies]
    refine isClosed_le (continuous_injNorm_comp _ fun i => ?_) continuous_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) ((j, ⟨k, i⟩) : Fin M × polyIdx m K)).continuous
  · simp [hk]

/-- `Γ` is an event. -/
theorem measurableSet_goodTensorEvent (m M K : ℕ) : MeasurableSet (goodTensorEvent m M K) :=
  (isClosed_goodTensorEvent m M K).measurableSet

/-- **Good tensor event** (`HESS:good-tensor-event`): `P(Γᶜ) ≤ 2MKe^{−m}` for `J` standard Gaussian
on `⊕_{j<M} E_{m,K}`. -/
theorem goodTensorEvent_compl_le (m M K : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real (goodTensorEvent m M K)ᶜ
      ≤ 2 * M * K * Real.exp (-m) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))
  set B : Fin M → Fin K → Set (EuclideanSpace ℝ (Fin M × polyIdx m K)) := fun j k' =>
    {J | polyTau (k'.succ : ℕ) * Real.sqrt m <
      injNorm m (k'.succ : ℕ) (fun i => J (j, (⟨k'.succ, i⟩ : polyIdx m K)))}
  have hsub : (goodTensorEvent m M K)ᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin M)),
      ⋃ k' ∈ (Finset.univ : Finset (Fin K)), B j k' := by
    intro J hJ
    simp only [goodTensorEvent, IsGoodTensor, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_le] at hJ
    obtain ⟨j, k, hk, hlt⟩ := hJ
    have hk0 : k ≠ 0 := by
      intro h; rw [h] at hk; simp at hk
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk0
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨j, k', hlt⟩
  have hB : ∀ j k', μ.real (B j k') ≤ 2 * Real.exp (-m) := by
    intro j k'
    refine injNorm_tail_of_injective m (k'.succ : ℕ) (by simp) _ ?_
    intro i i' h
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  calc μ.real (goodTensorEvent m M K)ᶜ
      ≤ μ.real (⋃ j ∈ (Finset.univ : Finset (Fin M)),
          ⋃ k' ∈ (Finset.univ : Finset (Fin K)), B j k') :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j : Fin M, μ.real (⋃ k' ∈ (Finset.univ : Finset (Fin K)), B j k') :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin M, ∑ _k' : Fin K, 2 * Real.exp (-m) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k' _ => hB j k')
    _ = 2 * M * K * Real.exp (-m) := by simp; ring

/-- One site: `P(J ∉ Γ) ≤ 2Ke^{−m}` for `J` standard Gaussian on `E_{m,K}`. -/
theorem isGoodTensor_compl_le (m K : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (polyIdx m K))).real {J | ¬ IsGoodTensor m K J}
      ≤ 2 * K * Real.exp (-m) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ (polyIdx m K))
  have hsub : {J | ¬ IsGoodTensor m K J} ⊆ ⋃ k' ∈ (Finset.univ : Finset (Fin K)),
      {J | polyTau (k'.succ : ℕ) * Real.sqrt m <
        injNorm m (k'.succ : ℕ) (polyBlock m K J k'.succ)} := by
    intro J hJ
    simp only [IsGoodTensor, Set.mem_ofPred_eq, not_forall, not_le] at hJ
    obtain ⟨k, hk, hlt⟩ := hJ
    have hk0 : k ≠ 0 := by
      intro h; rw [h] at hk; simp at hk
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk0
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨k', hlt⟩
  calc μ.real {J | ¬ IsGoodTensor m K J}
      ≤ μ.real (⋃ k' ∈ (Finset.univ : Finset (Fin K)),
          {J | polyTau (k'.succ : ℕ) * Real.sqrt m <
            injNorm m (k'.succ : ℕ) (polyBlock m K J k'.succ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k' : Fin K, μ.real
          {J | polyTau (k'.succ : ℕ) * Real.sqrt m <
            injNorm m (k'.succ : ℕ) (polyBlock m K J k'.succ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k' : Fin K, 2 * Real.exp (-m) :=
        Finset.sum_le_sum fun k' _ => injNorm_polyBlock_tail m K k'.succ (by simp)
    _ = 2 * K * Real.exp (-m) := by simp; ring

/-! ### Derivatives: smoothness, slot formulas -/

/-- The diagonal map `x ↦ (x, …, x)`. -/
def tensorDiagCLM (m k : ℕ) : Rd m →L[ℝ] (Fin k → Rd m) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ (Rd m)

theorem norm_tensorDiagCLM_le (m k : ℕ) : ‖tensorDiagCLM m k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun _ => le_rfl

theorem contDiff_tensorForm_diag (m k : ℕ) (T : (Fin k → Fin m) → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : Rd m => tensorForm m k T (fun _ => y)) :=
  (ContinuousMultilinearMap.contDiff _).comp (tensorDiagCLM m k).contDiff

theorem polyField_eq_sum_fun (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K)) :
    polyField m K c J = fun y =>
      ∑ k : Fin (K + 1), polyCoef m c k • tensorForm m k (polyBlock m K J k) (fun _ => y) := by
  funext y; rw [polyField_eq_sum]; rfl

/-- `H` is smooth (every order, including `∞` and `ω`). -/
theorem contDiff_polyField (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K))
    {n : WithTop ℕ∞} : ContDiff ℝ n (polyField m K c J) := by
  rw [polyField_eq_sum_fun]
  exact ContDiff.sum fun k _ => (contDiff_tensorForm_diag m k _).const_smul _

/-- `D^rH(x) = Σ_k polyCoef_k · D^r⟨J_k, x^{⊗k}⟩`. -/
theorem iteratedFDeriv_polyField_eq_sum (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K))
    (r : ℕ) (x : Rd m) :
    iteratedFDeriv ℝ r (polyField m K c J) x = ∑ k : Fin (K + 1), polyCoef m c k •
      iteratedFDeriv ℝ r (fun y => tensorForm m k (polyBlock m K J k) (fun _ => y)) x := by
  have hfun : polyField m K c J = ∑ k : Fin (K + 1),
      fun y => polyCoef m c k • tensorForm m k (polyBlock m K J k) (fun _ => y) := by
    rw [polyField_eq_sum_fun]; funext y; simp [Finset.sum_apply]
  rw [hfun, iteratedFDeriv_sum_apply (u := Finset.univ)
    (f := fun (k : Fin (K + 1)) (y : Rd m) =>
      polyCoef m c k • tensorForm m k (polyBlock m K J k) (fun _ => y))
    (fun k _ => ((contDiff_tensorForm_diag m k _).const_smul _).contDiffAt)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact iteratedFDeriv_const_smul_apply' (contDiff_tensorForm_diag m k _).contDiffAt

/-- `D^rH(x)[v] = ⟨D^rψ(x)[v], J⟩` with `ψ = polyFeat` (the feature-map form of H4's headline). -/
theorem iteratedFDeriv_polyField_apply_inner (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K))
    (r : ℕ) (x : Rd m) (v : Fin r → Rd m) :
    iteratedFDeriv ℝ r (polyField m K c J) x v
      = inner ℝ (iteratedFDeriv ℝ r (polyFeat m K c) x v) J := by
  have h : polyField m K c J = (innerSL ℝ J) ∘ polyFeat m K c := by
    funext y; simp [polyField, real_inner_comm]
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_left (innerSL ℝ J)
    (contDiff_polyFeat m K c (n := r)).contDiffAt le_rfl]
  simp [real_inner_comm]

/-- **Slot expansion** (`HESS:lemT2`): `⟨T, (x+w)^{⊗k}⟩ = Σ_{A ⊆ {1..k}} ⟨T, (w on A, x elsewhere)⟩`. -/
theorem tensorForm_diag_add (m k : ℕ) (T : (Fin k → Fin m) → ℝ) (x w : Rd m) :
    tensorForm m k T (fun _ => x + w)
      = ∑ A : Finset (Fin k), tensorForm m k T (A.piecewise (fun _ => w) (fun _ => x)) := by
  classical
  have h := (tensorForm m k T).map_add_univ (fun _ => w) (fun _ => x)
  have hf : ((fun _ => w) + (fun _ => x) : Fin k → Rd m) = fun _ => x + w := by
    funext; simp [add_comm]
  rw [hf] at h
  rw [h]

/-- **Slot expansion of the field** (`HESS:lemT2`):
`H(x+w) = Σ_k polyCoef_k Σ_{A ⊆ {1..k}} ⟨J_k, (w on A, x elsewhere)⟩`. -/
theorem polyField_add_eq_sum_slots (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K))
    (x w : Rd m) :
    polyField m K c J (x + w) = ∑ k : Fin (K + 1), polyCoef m c k *
      ∑ A : Finset (Fin k),
        tensorForm m k (polyBlock m K J k) (A.piecewise (fun _ => w) (fun _ => x)) := by
  classical
  rw [polyField_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorForm_diag_add]

open scoped Classical in
/-- **Slot formula of the derivatives** (`HESS:lemT2`): `D^r⟨T, x^{⊗k}⟩[v_1,…,v_r]` is the sum over
the ordered `r`-tuples of distinct slots (embeddings `e : Fin r ↪ Fin k`) of
`⟨T, (v_l at slot e(l), x elsewhere)⟩`. -/
theorem iteratedFDeriv_tensorForm_diag_apply (m k : ℕ) (T : (Fin k → Fin m) → ℝ) (r : ℕ)
    (x : Rd m) (v : Fin r → Rd m) :
    iteratedFDeriv ℝ r (fun y => tensorForm m k T (fun _ => y)) x v
      = ∑ e : Fin r ↪ Fin k, tensorForm m k T
          (fun j => if h : j ∈ Set.range e then v (e.toEquivRange.symm ⟨j, h⟩) else x) := by
  have h : (fun y => tensorForm m k T (fun _ => y)) = tensorForm m k T ∘ tensorDiagCLM m k := rfl
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ (ContinuousMultilinearMap.contDiff _) _
    (by exact_mod_cast le_top), ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  funext j
  by_cases hj : j ∈ Set.range e
  · simp only [hj, tensorDiagCLM, dite_true, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.id_apply]
    congr
    exact Subsingleton.elim _ _
  · simp [hj, tensorDiagCLM]

/-! ### Lemma T2: derivative bounds on the good event -/

/-- `‖D^r⟨T, x^{⊗k}⟩‖ ≤ (k!/(k−r)!) ‖T‖_inj |x|^{k−r}`. -/
theorem norm_iteratedFDeriv_form_diag_le {m k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Rd m) ℝ) (r : ℕ) (x : Rd m) :
    ‖iteratedFDeriv ℝ r (fun y => T (fun _ => y)) x‖ ≤ k.descFactorial r * ‖T‖ * ‖x‖ ^ (k - r) := by
  have h : (fun y => T (fun _ => y)) = T ∘ tensorDiagCLM m k := rfl
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ T.contDiff _ (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin r, ‖tensorDiagCLM m k‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (norm_tensorDiagCLM_le m k)
  have h2 := T.norm_iteratedFDeriv_le r (tensorDiagCLM m k x)
  have h3 : ‖tensorDiagCLM m k x‖ ≤ ‖x‖ := by
    simpa using (tensorDiagCLM m k).le_of_opNorm_le (norm_tensorDiagCLM_le m k) x
  simp only [Fintype.card_fin] at h2
  calc ‖iteratedFDeriv ℝ r (⇑T) (tensorDiagCLM m k x)‖ * ∏ _i : Fin r, ‖tensorDiagCLM m k‖
      ≤ ‖iteratedFDeriv ℝ r (⇑T) (tensorDiagCLM m k x)‖ * 1 := by gcongr
    _ ≤ k.descFactorial r * ‖T‖ * ‖tensorDiagCLM m k x‖ ^ (k - r) := by rw [mul_one]; exact h2
    _ ≤ k.descFactorial r * ‖T‖ * ‖x‖ ^ (k - r) := by gcongr

/-- `m^{(1−k)/2} · √m · √m^{k−r} = m^{1−r/2}` for `r ≤ k`. -/
theorem polyT_rpow_exponent {m : ℝ} (hm : 0 < m) {k r : ℕ} (hkr : r ≤ k) :
    m ^ ((1 - (k : ℝ)) / 2) * Real.sqrt m * Real.sqrt m ^ (k - r) = m ^ (1 - (r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm.le, ← Real.rpow_add hm,
    ← Real.rpow_add hm, Nat.cast_sub hkr]
  congr 1; ring

/-- **Lemma T2** (`HESS:lemT2`): on `Γ`, for `|x| ≤ √(qm)` and every `r ≥ 1`,
`‖D^rH(x)‖ ≤ Λ_r m^{1−r/2}` (operator norm of the `r`-linear map `D^rH(x)`). -/
theorem norm_iteratedFDeriv_polyField_le (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {r : ℕ} (hr : 1 ≤ r) {x : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) :
    ‖iteratedFDeriv ℝ r (polyField m K c J) x‖ ≤ polyLam c K r q * (m : ℝ) ^ (1 - (r : ℝ) / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [iteratedFDeriv_polyField_eq_sum, polyLam, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
    (fun k => Real.sqrt (c k) * k.descFactorial r * polyTau k * Real.sqrt q ^ (k - r) *
      (m : ℝ) ^ (1 - (r : ℝ) / 2))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  have hT := norm_iteratedFDeriv_form_diag_le (tensorForm m k (polyBlock m K J k)) r x
  have hcoef : ‖polyCoef m c k‖ = Real.sqrt (c k) * (m : ℝ) ^ ((1 - (k : ℝ)) / 2) := by
    rw [polyCoef_eq m hm c k (hc k), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hcoef]
  rcases lt_or_ge (k : ℕ) r with hkr | hkr
  · have h0 : (k : ℕ).descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hkr
    rw [h0, Nat.cast_zero, zero_mul, zero_mul] at hT
    have : ‖iteratedFDeriv ℝ r (fun y => tensorForm m k (polyBlock m K J k) fun _ => y) x‖ = 0 :=
      le_antisymm hT (norm_nonneg _)
    rw [this, h0]; simp
  · have hk1 : 1 ≤ (k : ℕ) := hr.trans hkr
    have hinj := hJ k hk1
    have htau : 0 ≤ polyTau k := polyTau_nonneg k
    have hxs : ‖x‖ ^ ((k : ℕ) - r) ≤ Real.sqrt q ^ ((k : ℕ) - r) * Real.sqrt m ^ ((k : ℕ) - r) := by
      rw [← mul_pow, ← Real.sqrt_mul hq]; gcongr
    calc Real.sqrt (c k) * (m : ℝ) ^ ((1 - ((k : ℕ) : ℝ)) / 2) *
          ‖iteratedFDeriv ℝ r (fun y => tensorForm m k (polyBlock m K J k) fun _ => y) x‖
        ≤ Real.sqrt (c k) * (m : ℝ) ^ ((1 - ((k : ℕ) : ℝ)) / 2) *
          ((k : ℕ).descFactorial r * (polyTau k * Real.sqrt m) *
            (Real.sqrt q ^ ((k : ℕ) - r) * Real.sqrt m ^ ((k : ℕ) - r))) := by
          gcongr
          refine hT.trans ?_
          unfold injNorm at hinj
          gcongr
      _ = Real.sqrt (c k) * (k : ℕ).descFactorial r * polyTau k * Real.sqrt q ^ ((k : ℕ) - r) *
          ((m : ℝ) ^ ((1 - ((k : ℕ) : ℝ)) / 2) * Real.sqrt m * Real.sqrt m ^ ((k : ℕ) - r)) := by
          ring
      _ = _ := by rw [polyT_rpow_exponent hm0 hkr]

/-- Lemma T2, applied: `|D^rH(x)[v_1,…,v_r]| ≤ Λ_r m^{1−r/2} Π|v_i|` on `Γ`, `|x| ≤ √(qm)`, `r ≥ 1`. -/
theorem abs_iteratedFDeriv_polyField_apply_le (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ c k) {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K))
    (hJ : IsGoodTensor m K J) {r : ℕ} (hr : 1 ≤ r) {x : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m))
    (v : Fin r → Rd m) :
    |iteratedFDeriv ℝ r (polyField m K c J) x v|
      ≤ polyLam c K r q * (m : ℝ) ^ (1 - (r : ℝ) / 2) * ∏ i, ‖v i‖ := by
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ r (polyField m K c J) x).le_opNorm v).trans
    (by gcongr; exact norm_iteratedFDeriv_polyField_le m K hm c hc hq J hJ hr hx)

/-- Lemma T2, `r = 1`: `|∇H(x)| ≤ Λ₁ √m` on `Γ` for `|x| ≤ √(qm)`. -/
theorem norm_fderiv_polyField_le (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) :
    ‖fderiv ℝ (polyField m K c J) x‖ ≤ polyLam c K 1 q * Real.sqrt m := by
  have h := norm_iteratedFDeriv_polyField_le m K hm c hc hq J hJ (r := 1) le_rfl hx
  rw [norm_iteratedFDeriv_one] at h
  rw [Real.sqrt_eq_rpow]
  convert h using 2
  norm_num

/-- Lemma T2, `r = 2`: `‖∇²H(x)‖ ≤ Λ₂` on `Γ` for `|x| ≤ √(qm)`. -/
theorem norm_hess_polyField_le (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) :
    ‖iteratedFDeriv ℝ 2 (polyField m K c J) x‖ ≤ polyLam c K 2 q := by
  have h := norm_iteratedFDeriv_polyField_le m K hm c hc hq J hJ (r := 2) (by norm_num) hx
  simpa using h

theorem polyField_rpow_three (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 - ((3 : ℕ) : ℝ) / 2) = (Real.sqrt m)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm0.le]
  norm_num

/-- Lemma T2, `r = 3`: `‖D³H(x)‖ ≤ Λ₃/√m` on `Γ` for `|x| ≤ √(qm)`. -/
theorem norm_iteratedFDeriv_three_polyField_le (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ c k) {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K))
    (hJ : IsGoodTensor m K J) {x : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) :
    ‖iteratedFDeriv ℝ 3 (polyField m K c J) x‖ ≤ polyLam c K 3 q / Real.sqrt m := by
  have h := norm_iteratedFDeriv_polyField_le m K hm c hc hq J hJ (r := 3) (by norm_num) hx
  rw [polyField_rpow_three m hm] at h
  simpa [div_eq_mul_inv] using h

/-- Lemma T2, consequence: `|H(x) − H(x′)| ≤ Λ₁ √m |x − x′|` on `Γ` for `|x|, |x′| ≤ √(qm)`. -/
theorem polyField_lipschitz_ball (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x x' : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) (hx' : ‖x'‖ ≤ Real.sqrt (q * m)) :
    |polyField m K c J x - polyField m K c J x'| ≤ polyLam c K 1 q * Real.sqrt m * ‖x - x'‖ := by
  have hd : Differentiable ℝ (polyField m K c J) :=
    (contDiff_polyField m K c J (n := 1)).differentiable one_ne_zero
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0 : Rd m) (Real.sqrt (q * m))).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) (fun y hy => norm_fderiv_polyField_le m K hm c hc hq J hJ (by simpa using hy))
    (by simpa using hx') (by simpa using hx)

/-! ### Lemma T3: third-order Taylor and Hessian Lipschitz on the good event -/

/-- `dⁿ/dsⁿ f(x + s w) = Dⁿf(x + s w)[w, …, w]`. -/
theorem tensor_iteratedDeriv_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (x w : E) (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun t : ℝ => f (x + t • w)) s
      = iteratedFDeriv ℝ n f (x + s • w) (fun _ => w) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) w
  have hL : ∀ t, L t = t • w := fun t => rfl
  have hfun : (fun t : ℝ => f (x + t • w)) = (fun z => f (x + z)) ∘ L := by
    funext t; simp [hL]
  have hf' : ContDiff ℝ ⊤ (fun z => f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hfun,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hf' s le_top,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left, hL]
  simp [hL]

theorem tensor_norm_segment_le {m : ℕ} {ρ : ℝ} {x w : Rd m} (hx : ‖x‖ ≤ ρ) (hxw : ‖x + w‖ ≤ ρ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖x + s • w‖ ≤ ρ := by
  have h :=
    (convex_closedBall (0 : Rd m) ρ).add_smul_mem (by simpa using hx) (by simpa using hxw) hs
  simpa using h

/-- **Lemma T3** (`HESS:lemT3`, third-order Taylor): on `Γ`, if `|x|, |x + w| ≤ √(qm)` (hence the
segment lies in the ball), then
`|H(x+w) − H(x) − DH(x)[w] − ½D²H(x)[w,w]| ≤ (Λ₃/(6√m)) |w|³`. -/
theorem polyField_taylor3 (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x w : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) (hxw : ‖x + w‖ ≤ Real.sqrt (q * m)) :
    |polyField m K c J (x + w) - polyField m K c J x - fderiv ℝ (polyField m K c J) x w
        - 1 / 2 * iteratedFDeriv ℝ 2 (polyField m K c J) x ![w, w]|
      ≤ polyLam c K 3 q / (6 * Real.sqrt m) * ‖w‖ ^ 3 := by
  set H := polyField m K c J with hH
  have hHs : ContDiff ℝ ⊤ H := contDiff_polyField m K c J
  set g : ℝ → ℝ := fun t => H (x + t • w) with hg
  have hgs : ContDiff ℝ ⊤ g := hHs.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨s, hs, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1)
    (n := 2) zero_ne_one (hgs.contDiffOn.of_le le_top)
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have huo : Set.uIoo (0 : ℝ) 1 = Set.Ioo 0 1 := Set.uIoo_of_le zero_le_one
  rw [huo] at hs
  have hwithin : ∀ k : ℕ, iteratedDerivWithin k g (Set.uIcc 0 1) 0 = iteratedDeriv k g 0 := by
    intro k
    rw [hu]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hgs.contDiffAt.of_le le_top) ⟨le_rfl, zero_le_one⟩
  rw [taylor_within_apply] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hwithin] at hrem
  have h0 : iteratedDeriv 0 g 0 = H x := by simp [hg]
  have h1 : iteratedDeriv 1 g 0 = fderiv ℝ H x w := by
    rw [tensor_iteratedDeriv_comp_line hHs, iteratedFDeriv_one_apply]; simp
  have h2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 H x ![w, w] := by
    rw [tensor_iteratedDeriv_comp_line hHs]
    simp only [zero_smul, add_zero]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  have h3 : iteratedDeriv 3 g s = iteratedFDeriv ℝ 3 H (x + s • w) (fun _ => w) :=
    tensor_iteratedDeriv_comp_line hHs x w 3 s
  have hg1 : g 1 = H (x + w) := by simp [hg]
  rw [h0, h1, h2, h3, hg1] at hrem
  have key : H (x + w) - H x - fderiv ℝ H x w - 1 / 2 * iteratedFDeriv ℝ 2 H x ![w, w]
      = iteratedFDeriv ℝ 3 H (x + s • w) (fun _ => w) / 6 := by
    have h3f : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3f] at hrem
    simp only [Nat.factorial, Nat.cast_one, inv_one, one_mul, sub_zero, one_pow, smul_eq_mul,
      mul_one, Nat.succ_eq_add_one, zero_add] at hrem
    linarith
  rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hseg : ‖x + s • w‖ ≤ Real.sqrt (q * m) := tensor_norm_segment_le hx hxw ⟨hs.1.le, hs.2.le⟩
  have hb := norm_iteratedFDeriv_three_polyField_le m K hm c hc hq J hJ hseg
  have happ := (iteratedFDeriv ℝ 3 H (x + s • w)).le_opNorm (fun _ => w)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at happ
  rw [← Real.norm_eq_abs]
  have hm0 : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  calc ‖iteratedFDeriv ℝ 3 H (x + s • w) (fun _ => w)‖ / 6
      ≤ polyLam c K 3 q / Real.sqrt m * ‖w‖ ^ 3 / 6 := by
        gcongr; exact happ.trans (by gcongr)
    _ = polyLam c K 3 q / (6 * Real.sqrt m) * ‖w‖ ^ 3 := by field_simp

/-- **Lemma T3** in the source's form: the hypothesis is `|x + sw| ≤ √(qm)` for `s ∈ [0,1]`. -/
theorem polyField_taylor3_of_segment (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x w : Rd m} (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x + s • w‖ ≤ Real.sqrt (q * m)) :
    |polyField m K c J (x + w) - polyField m K c J x - fderiv ℝ (polyField m K c J) x w
        - 1 / 2 * iteratedFDeriv ℝ 2 (polyField m K c J) x ![w, w]|
      ≤ polyLam c K 3 q / (6 * Real.sqrt m) * ‖w‖ ^ 3 :=
  polyField_taylor3 m K hm c hc hq J hJ (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩)
    (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)

/-- **Lemma T3** (`HESS:lemT3`, Hessian Lipschitz): on `Γ`, for `|x|, |x′| ≤ √(qm)`,
`‖∇²H(x) − ∇²H(x′)‖ ≤ (Λ₃/√m) |x − x′|`. -/
theorem polyField_hess_lipschitz (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x x' : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) (hx' : ‖x'‖ ≤ Real.sqrt (q * m)) :
    ‖iteratedFDeriv ℝ 2 (polyField m K c J) x - iteratedFDeriv ℝ 2 (polyField m K c J) x'‖
      ≤ polyLam c K 3 q / Real.sqrt m * ‖x - x'‖ := by
  have hHs : ContDiff ℝ ⊤ (polyField m K c J) := contDiff_polyField m K c J
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 (polyField m K c J)) :=
    hHs.differentiable_iteratedFDeriv (by exact WithTop.coe_lt_top _)
  refine (convex_closedBall (0 : Rd m) (Real.sqrt (q * m))).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) (fun y hy => ?_) (by simpa using hx') (by simpa using hx)
  rw [norm_fderiv_iteratedFDeriv]
  exact norm_iteratedFDeriv_three_polyField_le m K hm c hc hq J hJ (by simpa using hy)

/-- Hessian Lipschitz, applied: `|D²H(x)[v,v′] − D²H(x′)[v,v′]| ≤ (Λ₃/√m)|x − x′||v||v′|`. -/
theorem abs_hess_polyField_sub_apply_le (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {q : ℝ} (hq : 0 ≤ q) (J : EuclideanSpace ℝ (polyIdx m K)) (hJ : IsGoodTensor m K J)
    {x x' : Rd m} (hx : ‖x‖ ≤ Real.sqrt (q * m)) (hx' : ‖x'‖ ≤ Real.sqrt (q * m)) (v v' : Rd m) :
    |iteratedFDeriv ℝ 2 (polyField m K c J) x ![v, v']
        - iteratedFDeriv ℝ 2 (polyField m K c J) x' ![v, v']|
      ≤ polyLam c K 3 q / Real.sqrt m * ‖x - x'‖ * (‖v‖ * ‖v'‖) := by
  rw [← Real.norm_eq_abs, ← sub_apply]
  refine ((iteratedFDeriv ℝ 2 (polyField m K c J) x
    - iteratedFDeriv ℝ 2 (polyField m K c J) x').le_opNorm _).trans ?_
  have hp : ∏ i : Fin 2, ‖(![v, v'] : Fin 2 → Rd m) i‖ = ‖v‖ * ‖v'‖ := by
    simp [Fin.prod_univ_two]
  rw [hp]
  gcongr
  exact polyField_hess_lipschitz m K hm c hc hq J hJ hx hx'

end LFPPSmallDisorder
