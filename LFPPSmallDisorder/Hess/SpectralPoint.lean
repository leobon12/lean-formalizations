import LFPPSmallDisorder.Defs.Hess
import LFPPSmallDisorder.Hess.RMT.EdgeCount
import LQGMetric.Gaussian.ConcentrationLip
import Mathlib.Analysis.Matrix.Spectrum

/-!
# H6 — Random matrices II: the edge count at speed `m²`, for compressions (`HESS:propSL`, count form)

Packet P-LS-H6 of `planning/PACKETS-LS.md` (LS-HESS §5.2–5.3, §9 HR7–HR11; blueprint `blueprint/LS-HESS.md` L420–L481).
Headline (probe `planning/drafts/PLAN-LS/Probe.lean`, early-start form, H5's probe headline `P_H5_edge_count_lower` as
the hypothesis `hH5`): `P_H6_edge_count_whp_of`. For `A(ζ) = σ ⊕_j G_j(ζ) − tL ⊗ I_m` and every subspace `V` of
codimension `≤ M`,

  `P(N_V(A, 𝖾 − δ) < c₂ mM) ≤ exp(−c₂ m²)`,   `N_V(X, thr) = edgeCountOn V X thr`.

**Route (SIMPLER than the blueprint's; no functional calculus, no `E‖A‖` bound, no exchangeability).**
* *Count perturbation* (`SpectralPoint.edgeCountOn_le_add`, replaces RM7 + RM9): for symmetric `E` and `codim V ≤ r`,
  `N_⊤(X, thr) ≤ N_V(X + E, thr − η) + r + ‖E‖_F²/η²`. Proof: take a witness `W` for `N_⊤(X, thr)`, intersect it with
  `V` (loses `≤ r`, `finrank_le_finrank_inf_add`) and with the orthogonal complement of the eigenvectors of `E` with
  eigenvalue `< −η` (`card_eigenvalues_lt_mul_le`: there are `≤ ‖E‖_F²/η²` of them, by `Σ μ_j² = ‖E‖_F²`).
* *Concentration of the distance to the good set* (`SpectralPoint.stdCoord_far_le`, replaces RM8): if `P(S) ≥ c`, the
  Euclidean distance `d = infDist · S` (1-Lipschitz) has `E d ≤ 1 − 2 log c` (lower tail at `d = 0` on `S`), so
  `P(d ≥ ρ) ≤ exp(−ρ²/8)` for `ρ ≥ 2(1 − 2 log c)` (upper tail). Host `LQGMetric.GaussConc.{tail,lowerTail}_le_of_lipschitz`
  on `stdGaussian (EuclideanSpace ℝ κ)`, transferred to `stdCoord κ` on ALL sets by `stdCoord_real_eq_preimage`
  (`MeasurableEquiv.toLp`).
* *Assembly* (`SpectralPoint.edgeCount_whp_of_prob`): with `S = {N_⊤(A, 𝖾 − δ/2) ≥ c₁ mM}` (probability `≥ c₁` by H5),
  `ρ = √a · m`, `a = c₁(δ/2)²/(8σ²)`: a point at distance `< ρ` from `S` has `‖A(ζ) − A(ζ')‖_F² ≤ (2σ²/m)ρ²`
  (`frob_blockA_goe_sub_le`), so `N_V(A(ζ), 𝖾 − δ) ≥ c₁ mM − M − c₁m/4 ≥ (c₁/2) mM` once `c₁ m ≥ 4`.
  `c₂ = min(c₁/2, a/8)`.

**Node → declaration map.**
`HESS:RM7` → `SpectralPoint.edgeCountOn_le_add` (with `dot_mulVec_eq_sum`, `sum_eigenvalues_sq`,
`card_eigenvalues_lt_mul_le`); `HESS:RM8` → `SpectralPoint.stdCoord_far_le`; `HESS:RM9` →
`SpectralPoint.finrank_le_finrank_inf_add` (the `r` term of `edgeCountOn_le_add`: exact cost `M`, not `O(√m)`);
`HESS:propSL#cutoff` → not needed (count form; `edgeCountOn` replaces `Tr f_δ`); `HESS:propSL#rmt-application` →
the hypothesis `hH5` applied at `δ/2`; `HESS:propSL#compression-means` → `SpectralPoint.edgeCountOn_le_add`;
`HESS:propSL#deviation` → `SpectralPoint.edgeCount_whp_of_prob`; `HESS:propSL` (part (i), count form) →
`P_H6_edge_count_whp_of`. `HESS:RM10` (exchangeability) and part (ii) of Proposition SL (per-site balance) are not
stated by the probe headline and are not formalized here (see the report `planning/reports/P-LS-H6.md`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace LFPPSmallDisorder

namespace SpectralPoint

section Count

variable {κ : Type} [Fintype κ]

/-- The set whose supremum is `edgeCountOn` is bounded by `card κ`. -/
theorem bddAbove_edgeCountOn_set (V : Submodule ℝ (κ → ℝ)) (X : Matrix κ κ ℝ) (thr : ℝ) :
    BddAbove {k : ℕ | ∃ W : Submodule ℝ (κ → ℝ), W ≤ V ∧ Module.finrank ℝ W = k ∧
      ∀ x ∈ W, thr * (x ⬝ᵥ x) ≤ x ⬝ᵥ X.mulVec x} := by
  refine ⟨Fintype.card κ, ?_⟩
  rintro k ⟨W, -, rfl, -⟩
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le W

/-- Any subspace of `V` on which the form is `≥ thr` has dimension `≤ edgeCountOn V X thr`. -/
theorem finrank_le_edgeCountOn {V W : Submodule ℝ (κ → ℝ)} {X : Matrix κ κ ℝ} {thr : ℝ} (hWV : W ≤ V)
    (hW : ∀ x ∈ W, thr * (x ⬝ᵥ x) ≤ x ⬝ᵥ X.mulVec x) :
    Module.finrank ℝ W ≤ edgeCountOn V X thr :=
  le_csSup (bddAbove_edgeCountOn_set V X thr) ⟨W, hWV, rfl, hW⟩

/-- The supremum defining `edgeCountOn` is attained. -/
theorem exists_edgeCountOn_witness (V : Submodule ℝ (κ → ℝ)) (X : Matrix κ κ ℝ) (thr : ℝ) :
    ∃ W : Submodule ℝ (κ → ℝ), W ≤ V ∧ Module.finrank ℝ W = edgeCountOn V X thr ∧
      ∀ x ∈ W, thr * (x ⬝ᵥ x) ≤ x ⬝ᵥ X.mulVec x := by
  have hne : ({k : ℕ | ∃ W : Submodule ℝ (κ → ℝ), W ≤ V ∧ Module.finrank ℝ W = k ∧
      ∀ x ∈ W, thr * (x ⬝ᵥ x) ≤ x ⬝ᵥ X.mulVec x}).Nonempty :=
    ⟨0, ⊥, bot_le, finrank_bot ℝ _, fun x hx => by rw [(Submodule.mem_bot ℝ).1 hx]; simp⟩
  exact Nat.sSup_mem hne (bddAbove_edgeCountOn_set V X thr)

/-- Intersecting with a subspace of codimension `≤ r` loses at most `r` dimensions. -/
theorem finrank_le_finrank_inf_add {W K : Submodule ℝ (κ → ℝ)} {r : ℕ}
    (hK : Fintype.card κ ≤ Module.finrank ℝ K + r) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ K : Submodule ℝ (κ → ℝ)) + r := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
  have h2 := Submodule.finrank_le (W ⊔ K)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

end Count

section Spectral

variable {κ : Type} [Fintype κ] [DecidableEq κ] {E : Matrix κ κ ℝ}

/-- The `j`-th eigenvector of a real symmetric matrix, as a function. -/
abbrev evec (hE : E.IsHermitian) (j : κ) : κ → ℝ := (hE.eigenvectorBasis j).ofLp

theorem inner_toLp_evec (hE : E.IsHermitian) (j : κ) (y : κ → ℝ) :
    inner ℝ (hE.eigenvectorBasis j) (WithLp.toLp 2 y) = y ⬝ᵥ evec hE j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem inner_toLp_evec' (hE : E.IsHermitian) (j : κ) (y : κ → ℝ) :
    inner ℝ (WithLp.toLp 2 y) (hE.eigenvectorBasis j) = y ⬝ᵥ evec hE j := by
  rw [real_inner_comm, inner_toLp_evec]

/-- Parseval in the eigenbasis: `Σ_j (y·v_j)² = y·y`. -/
theorem sum_dot_evec_sq (hE : E.IsHermitian) (y : κ → ℝ) :
    ∑ j, (y ⬝ᵥ evec hE j) ^ 2 = y ⬝ᵥ y := by
  have h := (hE.eigenvectorBasis).sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 y)
  simp only [inner_toLp_evec, inner_toLp_evec'] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [sq] using h

/-- Expansion in the eigenbasis: `y = Σ_j (y·v_j) v_j`. -/
theorem sum_dot_evec_smul (hE : E.IsHermitian) (y : κ → ℝ) :
    ∑ j, (y ⬝ᵥ evec hE j) • evec hE j = y := by
  have h := congrArg WithLp.ofLp ((hE.eigenvectorBasis).sum_repr' (WithLp.toLp 2 y))
  simp only [inner_toLp_evec, WithLp.ofLp_sum, WithLp.ofLp_smul] at h
  exact h

/-- The quadratic form in the eigenbasis: `y·Ey = Σ_j μ_j (y·v_j)²`. -/
theorem dot_mulVec_eq_sum (hE : E.IsHermitian) (y : κ → ℝ) :
    y ⬝ᵥ E *ᵥ y = ∑ j, hE.eigenvalues j * (y ⬝ᵥ evec hE j) ^ 2 := by
  have hEy : E *ᵥ y = ∑ j, ((y ⬝ᵥ evec hE j) * hE.eigenvalues j) • evec hE j := by
    conv_lhs => rw [← sum_dot_evec_smul hE y]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hE.mulVec_eigenvectorBasis, smul_smul]
  rw [hEy, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- The eigenvectors are unit vectors. -/
theorem evec_dot_self (hE : E.IsHermitian) (j : κ) : evec hE j ⬝ᵥ evec hE j = 1 := by
  have h1 : inner ℝ (hE.eigenvectorBasis j) (hE.eigenvectorBasis j) = 1 := by
    rw [real_inner_self_eq_norm_sq, (hE.eigenvectorBasis).orthonormal.1 j]; norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa using h1

/-- `Σ_j μ_j² = ‖E‖_F²`. -/
theorem sum_eigenvalues_sq (hE : E.IsHermitian) :
    ∑ j, hE.eigenvalues j ^ 2 = ∑ a, ∑ b, E a b ^ 2 := by
  have h1 : ∀ j, hE.eigenvalues j ^ 2 = ∑ a, (E *ᵥ evec hE j) a ^ 2 := by
    intro j
    rw [hE.mulVec_eigenvectorBasis]
    have := evec_dot_self hE j
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show ∑ a, evec hE j a ^ 2 = evec hE j ⬝ᵥ evec hE j by simp [dotProduct, sq], this, mul_one]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 := sum_dot_evec_sq hE (fun b => E a b)
  simp only [dotProduct] at h2
  simp only [Matrix.mulVec, dotProduct, sq] at h2 ⊢
  exact h2

/-- Few eigenvalues below `-η`: `η² · #{j : μ_j < -η} ≤ ‖E‖_F²`. -/
theorem card_eigenvalues_lt_mul_le (hE : E.IsHermitian) {η : ℝ} (hη : 0 < η) :
    (Fintype.card {j // hE.eigenvalues j < -η} : ℝ) * η ^ 2 ≤ ∑ a, ∑ b, E a b ^ 2 := by
  rw [← sum_eigenvalues_sq hE, Fintype.card_subtype]
  calc ((Finset.univ.filter fun j => hE.eigenvalues j < -η).card : ℝ) * η ^ 2
      = ∑ j ∈ Finset.univ.filter (fun j => hE.eigenvalues j < -η), η ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => hE.eigenvalues j < -η), hE.eigenvalues j ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := (Finset.mem_filter.1 hj).2
        nlinarith
    _ ≤ ∑ j, hE.eigenvalues j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => sq_nonneg _)

end Spectral

section Perturb

variable {κ : Type} [Fintype κ]

/-- **The count under a Frobenius-small symmetric perturbation and a compression** (replaces RM7 and RM9).
If `E` is symmetric and `V` has codimension `≤ r`, then
`N_⊤(X, thr) ≤ N_V(X + E, thr - η) + r + ‖E‖_F²/η²`. -/
theorem edgeCountOn_le_add {X E : Matrix κ κ ℝ} (hE : E.IsHermitian) (V : Submodule ℝ (κ → ℝ)) {r : ℕ}
    (hV : Fintype.card κ ≤ Module.finrank ℝ V + r) {thr η : ℝ} (hη : 0 < η) :
    (edgeCountOn ⊤ X thr : ℝ) ≤ edgeCountOn V (X + E) (thr - η) + r + (∑ a, ∑ b, E a b ^ 2) / η ^ 2 := by
  classical
  obtain ⟨W, -, hWk, hW⟩ := exists_edgeCountOn_witness ⊤ X thr
  let I := {j // hE.eigenvalues j < -η}
  let L : (κ → ℝ) →ₗ[ℝ] (I → ℝ) := Matrix.mulVecLin (Matrix.of fun (j : I) (a : κ) => evec hE j.1 a)
  have hK : Fintype.card κ ≤ Module.finrank ℝ (LinearMap.ker L) + Fintype.card I := by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fintype_fun_eq_card] at h1 h2
    omega
  have hKmem : ∀ x ∈ LinearMap.ker L, ∀ j : I, x ⬝ᵥ evec hE j.1 = 0 := by
    intro x hx j
    have := congrFun (LinearMap.mem_ker.1 hx) j
    rw [dotProduct_comm]
    simpa [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  set W' : Submodule ℝ (κ → ℝ) := (W ⊓ LinearMap.ker L) ⊓ V with hW'def
  have hW' : ∀ x ∈ W', (thr - η) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X + E) *ᵥ x := by
    intro x hx
    have hxW : x ∈ W := hx.1.1
    have hxK : x ∈ LinearMap.ker L := hx.1.2
    have h1 := hW x hxW
    have h2 : -η * (x ⬝ᵥ x) ≤ x ⬝ᵥ E *ᵥ x := by
      rw [dot_mulVec_eq_sum hE, ← sum_dot_evec_sq hE x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : hE.eigenvalues j < -η
      · rw [hKmem x hxK ⟨j, hj⟩]; simp
      · exact mul_le_mul_of_nonneg_right (not_lt.1 hj) (sq_nonneg _)
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  have hcount : Module.finrank ℝ W' ≤ edgeCountOn V (X + E) (thr - η) :=
    finrank_le_edgeCountOn inf_le_right hW'
  have hdim1 := finrank_le_finrank_inf_add (W := W) hK
  have hdim2 : Module.finrank ℝ (W ⊓ LinearMap.ker L : Submodule ℝ (κ → ℝ)) ≤
      Module.finrank ℝ W' + r := finrank_le_finrank_inf_add hV
  have hI : (Fintype.card I : ℝ) ≤ (∑ a, ∑ b, E a b ^ 2) / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact card_eigenvalues_lt_mul_le hE hη
  have hnat : edgeCountOn ⊤ X thr ≤ edgeCountOn V (X + E) (thr - η) + r + Fintype.card I := by
    rw [← hWk]; omega
  have hcast : (edgeCountOn ⊤ X thr : ℝ) ≤ edgeCountOn V (X + E) (thr - η) + r + Fintype.card I := by
    exact_mod_cast hnat
  linarith

end Perturb

section Gauss

variable {κ : Type} [Fintype κ]

/-- `stdCoord κ` is the image of `stdGaussian (EuclideanSpace ℝ κ)` under the measurable equivalence `WithLp.ofLp`,
so the two agree on ALL sets (measurable or not). -/
theorem stdCoord_real_eq_preimage (T : Set (κ → ℝ)) :
    (stdCoord κ).real T = (stdGaussian (EuclideanSpace ℝ κ)).real (WithLp.ofLp ⁻¹' T) := by
  simp only [measureReal_def]
  rw [← map_pi_eq_stdGaussian, ← MeasurableEquiv.coe_toLp, MeasurableEquiv.map_apply]
  rfl

/-- **Concentration of the Euclidean distance to a set of probability `≥ c`** (replaces RM8). If
`P(S) ≥ c > 0` and `ρ ≥ 2(1 - 2 log c)`, the set of points at Euclidean distance `≥ ρ` from `S` has probability
`≤ exp(-ρ²/8)`. (Gaussian concentration, `tail_le_of_lipschitz` and `lowerTail_le_of_lipschitz`, for the
`1`-Lipschitz function `infDist · S`.) -/
theorem stdCoord_far_le (S : Set (κ → ℝ)) {c ρ : ℝ} (hc : 0 < c) (hS : c ≤ (stdCoord κ).real S)
    (hρ : 2 * (1 - 2 * Real.log c) ≤ ρ) :
    (stdCoord κ).real {ζ | ∀ ζ' ∈ S, ρ ^ 2 ≤ ∑ k, (ζ k - ζ' k) ^ 2} ≤ Real.exp (-ρ ^ 2 / 8) := by
  rw [stdCoord_real_eq_preimage] at hS ⊢
  set γ := stdGaussian (EuclideanSpace ℝ κ) with hγ
  set S' : Set (EuclideanSpace ℝ κ) := WithLp.ofLp ⁻¹' S with hS'
  have hne : S'.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hS
    simp at hS
    linarith
  have hd : LipschitzWith 1 fun y => Metric.infDist y S' := Metric.lipschitz_infDist_pt S'
  set μd := ∫ y, Metric.infDist y S' ∂γ with hμd
  have hμd0 : 0 ≤ μd := integral_nonneg fun y => Metric.infDist_nonneg
  have hlow := LQGMetric.GaussConc.lowerTail_le_of_lipschitz hd hμd0
  rw [← hγ, ← hμd] at hlow
  have hsub : S' ⊆ {y | Metric.infDist y S' - μd ≤ -μd} := fun y hy => by
    simp [Metric.infDist_zero_of_mem hy]
  have h1 : c ≤ Real.exp (-μd ^ 2 / 2) := by
    refine hS.trans ((measureReal_mono hsub).trans ?_)
    simpa using hlow
  have h2 : μd ^ 2 ≤ -2 * Real.log c := by
    have := Real.log_le_log hc h1
    rw [Real.log_exp] at this
    linarith
  have h3 : 2 * μd ≤ ρ := by nlinarith [sq_nonneg (μd - 1)]
  have hu : 0 ≤ ρ - μd := by linarith
  have hup := LQGMetric.GaussConc.tail_le_of_lipschitz hd hu
  rw [← hγ, ← hμd] at hup
  have hsub2 : WithLp.ofLp ⁻¹' {ζ : κ → ℝ | ∀ ζ' ∈ S, ρ ^ 2 ≤ ∑ k, (ζ k - ζ' k) ^ 2} ⊆
      {y | ρ - μd ≤ Metric.infDist y S' - μd} := by
    intro y hy
    have hy : ∀ ζ' ∈ S, ρ ^ 2 ≤ ∑ k, (y.ofLp k - ζ' k) ^ 2 := hy
    show ρ - μd ≤ Metric.infDist y S' - μd
    by_contra hlt
    have hlt' : Metric.infDist y S' < ρ := by linarith
    obtain ⟨y', hy', hyy'⟩ := (Metric.infDist_lt_iff hne).1 hlt'
    have hdist : dist y y' ^ 2 = ∑ k, (y.ofLp k - y'.ofLp k) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.dist_eq, sq_abs]
    have h4 := hy y'.ofLp hy'
    have h0 : 0 ≤ dist y y' := dist_nonneg
    nlinarith
  calc γ.real (WithLp.ofLp ⁻¹' {ζ : κ → ℝ | ∀ ζ' ∈ S, ρ ^ 2 ≤ ∑ k, (ζ k - ζ' k) ^ 2})
      ≤ γ.real {y | ρ - μd ≤ Metric.infDist y S' - μd} := measureReal_mono hsub2
    _ ≤ Real.exp (-(ρ - μd) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) := hup
    _ ≤ Real.exp (-ρ ^ 2 / 8) := by
      apply Real.exp_le_exp.2
      have h5 : ρ / 2 ≤ ρ - μd := by linarith
      have hρ0 : 0 ≤ ρ / 2 := by linarith
      have h6 := mul_le_mul h5 h5 hρ0 hu
      push_cast
      nlinarith

end Gauss

section Block

variable {m M : ℕ}

/-- `A(ζ) − A(ζ')`: the cycle part cancels. -/
theorem blockA_goe_sub (σ t : ℝ) (ζ ζ' : Fin M × Fin m × Fin m → ℝ) :
    blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ') =
      Matrix.of fun x y => if x.1 = y.1 then
        σ * ((ζ (x.1, x.2, y.2) - ζ' (x.1, x.2, y.2)) + (ζ (x.1, y.2, x.2) - ζ' (x.1, y.2, x.2))) /
          Real.sqrt (2 * m) else 0 := by
  ext x y
  simp only [Matrix.sub_apply, blockA, goeBlocks, Matrix.of_apply]
  split_ifs <;> ring

/-- `A(ζ) − A(ζ')` is symmetric. -/
theorem isHermitian_blockA_goe_sub (σ t : ℝ) (ζ ζ' : Fin M × Fin m × Fin m → ℝ) :
    (blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ')).IsHermitian := by
  rw [blockA_goe_sub]
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases h : x.1 = y.1
  · simp only [h, ↓reduceIte]
    ring
  · simp [h, Ne.symm h]

/-- `‖A(ζ) − A(ζ')‖_F² ≤ (2σ²/m) |ζ − ζ'|²`. -/
theorem frob_blockA_goe_sub_le (hm : 0 < m) (σ t : ℝ) (ζ ζ' : Fin M × Fin m × Fin m → ℝ) :
    ∑ x, ∑ y, (blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ')) x y ^ 2 ≤
      2 * σ ^ 2 / m * ∑ k, (ζ k - ζ' k) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [blockA_goe_sub]
  simp only [Matrix.of_apply]
  set d : Fin M × Fin m × Fin m → ℝ := fun k => ζ k - ζ' k with hd
  have hentry : ∀ x y : Fin M × Fin m,
      (if x.1 = y.1 then σ * ((ζ (x.1, x.2, y.2) - ζ' (x.1, x.2, y.2)) +
        (ζ (x.1, y.2, x.2) - ζ' (x.1, y.2, x.2))) / Real.sqrt (2 * m) else 0) ^ 2 ≤
      if x.1 = y.1 then σ ^ 2 / m * (d (x.1, x.2, y.2) ^ 2 + d (x.1, y.2, x.2) ^ 2) else 0 := by
    intro x y
    split_ifs
    · rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [show σ ^ 2 / m * (d (x.1, x.2, y.2) ^ 2 + d (x.1, y.2, x.2) ^ 2) =
          σ ^ 2 * (2 * (d (x.1, x.2, y.2) ^ 2 + d (x.1, y.2, x.2) ^ 2)) / (2 * m) by
            field_simp]
      gcongr
      simp only [hd]
      nlinarith [sq_nonneg (ζ (x.1, x.2, y.2) - ζ' (x.1, x.2, y.2) - (ζ (x.1, y.2, x.2) - ζ' (x.1, y.2, x.2)))]
    · simp
  have hrow : ∀ x : Fin M × Fin m,
      ∑ y : Fin M × Fin m, (if x.1 = y.1 then σ ^ 2 / m * (d (x.1, x.2, y.2) ^ 2 + d (x.1, y.2, x.2) ^ 2)
        else 0) = ∑ b, σ ^ 2 / m * (d (x.1, x.2, b) ^ 2 + d (x.1, b, x.2) ^ 2) := by
    intro x
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · simp
    · intro j' _ hj'
      simp [Ne.symm hj']
    · simp
  have hS1 : ∑ x : Fin M × Fin m, ∑ b, d (x.1, x.2, b) ^ 2 = ∑ k, d k ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
  have hS2 : ∑ x : Fin M × Fin m, ∑ b, d (x.1, b, x.2) ^ 2 = ∑ k, d k ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc _ ≤ ∑ x : Fin M × Fin m, ∑ y : Fin M × Fin m,
        (if x.1 = y.1 then σ ^ 2 / m * (d (x.1, x.2, y.2) ^ 2 + d (x.1, y.2, x.2) ^ 2) else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hentry x y
    _ = ∑ x : Fin M × Fin m, ∑ b, σ ^ 2 / m * (d (x.1, x.2, b) ^ 2 + d (x.1, b, x.2) ^ 2) :=
        Finset.sum_congr rfl fun x _ => hrow x
    _ = σ ^ 2 / m * (∑ x : Fin M × Fin m, ∑ b, d (x.1, x.2, b) ^ 2 +
          ∑ x : Fin M × Fin m, ∑ b, d (x.1, b, x.2) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * σ ^ 2 / m * ∑ k, d k ^ 2 := by
        rw [hS1, hS2]; ring

end Block

section Upgrade

variable {m M : ℕ}

theorem isProbabilityMeasure_stdCoord (κ : Type) [Fintype κ] : IsProbabilityMeasure (stdCoord κ) := by
  unfold stdCoord; infer_instance

/-- **From a constant probability to speed `m²`, uniformly over compressions** (Proposition SL (i), count form).
If the count of `A(ζ)` at level `thr` is `≥ c₁ mM` with probability `≥ c₁`, then for every `V` of codimension `≤ M`
the count of `A(ζ)` on `V` at level `thr − η` is `≥ (c₁/2) mM` except with probability
`exp(−(a/8) m²)`, `a = c₁η²/(8σ²)`, as soon as `c₁ m ≥ 4` and `√a m ≥ 2(1 − 2 log c₁)`. -/
theorem edgeCount_whp_of_prob (hm : 0 < m) (hM : 1 ≤ M) {σ t thr η c₁ : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hc₁ : 0 < c₁)
    (hP : c₁ ≤ (stdCoord (Fin M × Fin m × Fin m)).real
      {ζ | c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) thr})
    (hm1 : 4 ≤ c₁ * m) (hm2 : 2 * (1 - 2 * Real.log c₁) ≤ Real.sqrt (c₁ * η ^ 2 / (8 * σ ^ 2)) * m)
    (V : Submodule ℝ (Fin M × Fin m → ℝ)) (hV : m * M ≤ Module.finrank ℝ V + M) :
    (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (thr - η) < c₁ / 2 * (m * M)}
      ≤ Real.exp (-(c₁ * η ^ 2 / (8 * σ ^ 2) / 8) * m ^ 2) := by
  have := isProbabilityMeasure_stdCoord (Fin M × Fin m × Fin m)
  set a2 := c₁ * η ^ 2 / (8 * σ ^ 2) with ha2
  have ha2pos : 0 < a2 := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set S := {ζ : Fin M × Fin m × Fin m → ℝ |
    c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) thr} with hS
  have hρ2 : (Real.sqrt a2 * m) ^ 2 = a2 * m ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha2pos.le]
  have hfar := stdCoord_far_le S hc₁ hP hm2
  have hV' : Fintype.card (Fin M × Fin m) ≤ Module.finrank ℝ V + M := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]; exact hV
  refine (measureReal_mono ?_).trans (hfar.trans (le_of_eq ?_))
  · intro ζ hζ ζ' hζ'
    have hζ : (edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (thr - η) : ℝ) < c₁ / 2 * (m * M) := hζ
    have hζ'' : c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ')) thr := hζ'
    by_contra hlt
    rw [not_le] at hlt
    have hpert := edgeCountOn_le_add (X := blockA m M σ t (goeBlocks m M ζ'))
      (isHermitian_blockA_goe_sub σ t ζ ζ') V hV' (thr := thr) hη
    rw [add_sub_cancel] at hpert
    have hfrob := frob_blockA_goe_sub_le hm σ t ζ ζ'
    have hF : (∑ x, ∑ y, (blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ')) x y ^ 2)
        / η ^ 2 ≤ c₁ * m / 4 := by
      rw [div_le_iff₀ (by positivity)]
      refine hfrob.trans ?_
      calc 2 * σ ^ 2 / m * ∑ k, (ζ k - ζ' k) ^ 2 ≤ 2 * σ ^ 2 / m * (a2 * m ^ 2) := by
            rw [← hρ2]; gcongr
        _ = c₁ * m / 4 * η ^ 2 := by
            rw [ha2]; field_simp; ring
    have hu : 0 ≤ c₁ * m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hM' hu, mul_le_mul_of_nonneg_right hm1 (by positivity : (0:ℝ) ≤ M)]
  · rw [hρ2]; congr 1; ring

end Upgrade

end SpectralPoint

/-- **H6, early-start form** (HESS:propSL, count form; H5's probe headline `P_H5_edge_count_lower` as the hypothesis
`hH5`): the count of eigenvalues of `A = σ ⊕_j G_j − tL ⊗ I_m` above `𝖾 − δ` on any subspace of codimension `≤ M` is
`≥ c₂ mM` except with probability `≤ exp(−c₂ m²)`. -/
theorem P_H6_edge_count_whp_of
    (hH5 : ∀ (M : ℕ) (_hM : 3 ≤ M) {σ t δ : ℝ} (_hσ : 0 < σ) (_ht : 0 < t) (_hδ : 0 < δ),
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        c₁ ≤ (stdCoord (Fin M × Fin m × Fin m)).real
          {ζ | c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ)})
    (M : ℕ) (hM : 3 ≤ M) {σ t δ : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule ℝ (Fin M × Fin m → ℝ),
      m * M ≤ Module.finrank ℝ V + M →
      (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ) < c₂ * (m * M)}
        ≤ Real.exp (-c₂ * m ^ 2) := by
  obtain ⟨c₁, hc₁, m₀, hm₀⟩ := hH5 M hM hσ ht (half_pos hδ)
  set a2 := c₁ * (δ / 2) ^ 2 / (8 * σ ^ 2) with ha2
  have ha2pos : 0 < a2 := by positivity
  have hsa : 0 < Real.sqrt a2 := Real.sqrt_pos.2 ha2pos
  refine ⟨min (c₁ / 2) (a2 / 8), lt_min (by positivity) (by positivity),
    max m₀ (max ⌈4 / c₁⌉₊ ⌈2 * (1 - 2 * Real.log c₁) / Real.sqrt a2⌉₊), ?_⟩
  intro m hm V hV
  have := SpectralPoint.isProbabilityMeasure_stdCoord (Fin M × Fin m × Fin m)
  have hm₀' : m₀ ≤ m := le_of_max_le_left hm
  have hmA : ⌈4 / c₁⌉₊ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_right hm)
  have hmB : ⌈2 * (1 - 2 * Real.log c₁) / Real.sqrt a2⌉₊ ≤ m :=
    le_trans (le_max_right _ _) (le_of_max_le_right hm)
  have hmpos : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) hmA
  have hm1 : 4 ≤ c₁ * m := by
    have h := (Nat.le_ceil (4 / c₁)).trans (Nat.cast_le.2 hmA)
    rw [div_le_iff₀ hc₁] at h
    linarith
  have hm2 : 2 * (1 - 2 * Real.log c₁) ≤ Real.sqrt a2 * m := by
    have h := (Nat.le_ceil (2 * (1 - 2 * Real.log c₁) / Real.sqrt a2)).trans (Nat.cast_le.2 hmB)
    rw [div_le_iff₀ hsa] at h
    linarith
  have key := SpectralPoint.edgeCount_whp_of_prob hmpos (by omega) hσ (half_pos hδ) hc₁ (hm₀ m hm₀') hm1 hm2 V hV
  rw [show edgeFn M t (σ ^ 2) - δ / 2 - δ / 2 = edgeFn M t (σ ^ 2) - δ by ring] at key
  refine (measureReal_mono ?_).trans (key.trans ?_)
  · intro ζ hζ
    have hζ : (edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ) : ℝ)
        < min (c₁ / 2) (a2 / 8) * (m * M) := hζ
    show (edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ) : ℝ) < c₁ / 2 * (m * M)
    calc (edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ) : ℝ)
        < min (c₁ / 2) (a2 / 8) * (m * M) := hζ
      _ ≤ c₁ / 2 * (m * M) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · apply Real.exp_le_exp.2
    have := min_le_right (c₁ / 2) (a2 / 8)
    nlinarith [sq_nonneg (m : ℝ)]


/-- **Proposition SL (i), the edge count at speed `m²`** (packet P-LS-H6, probe statement), unconditional: the early-start
form `P_H6_edge_count_whp_of` with the landed H5 headline `P_H5_edge_count_lower` plugged in (orchestrator plug-in). -/
theorem P_H6_edge_count_whp (M : ℕ) (hM : 3 ≤ M) {σ t δ : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule ℝ (Fin M × Fin m → ℝ),
      m * M ≤ Module.finrank ℝ V + M →
      (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | edgeCountOn V (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ) < c₂ * (m * M)}
        ≤ Real.exp (-c₂ * m ^ 2) :=
  P_H6_edge_count_whp_of P_H5_edge_count_lower M hM hσ ht hδ

end LFPPSmallDisorder
