import LFPPSmallDisorder.Defs.Cycle
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

/-!
# U1 — Cycle resolvent: `R`, `K = R⁻¹`, `Γ`, `Λ`

Packet P-LS-U1 of `planning/PACKETS-LS.md` (nodes `SD:eq2.5`, `SD:eq2.6`, `SD:eq2.6#derivative`,
`SD:s2.2-beta-scaling`, `HESS:lemD1`, `RU:U2-continuity#K-lipschitz`; source SD (2.5)–(2.6), LS-HESS §2).

Method: the cycle Laplacian `L = cycleLap M` is symmetric and PSD (`⟨x, L x⟩ = Σ (x_i - x_{i+1})²`) with the constant
vector in its kernel. Mathlib's spectral theorem gives `v I + t L = U diag(v + t ℓ_k) Uᵀ` with `ℓ_k = cycleEig M k ≥ 0`
and some `ℓ_{k₀} = 0`, so `R(v) = M⁻¹ Σ (v + t ℓ_k)⁻¹` and `Γ(v) = M⁻¹ Σ log (v + t ℓ_k)`. Everything else is
elementary:
* `1/(M v) ≤ R(v) ≤ 1/v`, and `R(v) - R(u) ≥ (u - v)/(M u v)` for `v ≤ u` (zero mode);
* `K(s)` is the root of `R = s` (intermediate value theorem on `[1/(M s), 1/s]`);
* `Γ(w) ≤ Γ(v) + R(v)(w - v)` termwise from `log x ≤ x - 1`, which gives `Λ = inf_w [s w - Γ(w)]` and `Λ' = K`;
* the Lipschitz bound `|K(s) - K(s')| ≤ M |s - s'| / min(s, s')²` from the zero-mode inequality, with no derivatives.

The helper lemmas need only `0 < M` and `0 ≤ t`; the headlines keep the probe's `3 ≤ M`, `0 < t`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Matrix Filter Topology Asymptotics

namespace LFPPSmallDisorder

/-- The action of the cycle Laplacian: `(L x)_i = 2 x_i - x_{i+1} - x_{i-1}`. -/
theorem cycleLap_mulVec (M : ℕ) (x : Fin M → ℝ) (i : Fin M) :
    (cycleLap M *ᵥ x) i = 2 * x i - x (finRotate M i) - x ((finRotate M).symm i) := by
  have h : ∀ j, (i = finRotate M j) ↔ j = (finRotate M).symm i := fun j => by
    rw [eq_comm, ← Equiv.eq_symm_apply]
  simp only [cycleLap, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h]

/-- The cycle Laplacian is symmetric. -/
theorem cycleLap_isHermitian (M : ℕ) : (cycleLap M).IsHermitian := by
  ext i j
  have h : (j = i) = (i = j) := propext eq_comm
  simp only [Matrix.conjTranspose_apply, star_trivial, cycleLap, Matrix.of_apply, h]
  ring

/-- Quadratic form of the cycle Laplacian: `<x, L x> = sum_i (x_i - x_{i+1})^2` (so `L` is PSD). -/
theorem cycleLap_quad (M : ℕ) (x : Fin M → ℝ) :
    x ⬝ᵥ (cycleLap M *ᵥ x) = ∑ i, (x i - x (finRotate M i)) ^ 2 := by
  simp only [dotProduct, cycleLap_mulVec]
  have h1 : ∑ i, x i * x ((finRotate M).symm i) = ∑ i, x i * x (finRotate M i) := by
    rw [← Equiv.sum_comp (finRotate M)]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have h2 : ∑ i, x (finRotate M i) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp (finRotate M) (fun i => x i ^ 2)
  have hL : ∀ i, x i * (2 * x i - x (finRotate M i) - x ((finRotate M).symm i))
      = x i ^ 2 + x i ^ 2 - x i * x (finRotate M i) - x i * x ((finRotate M).symm i) := fun i => by ring
  have hR : ∀ i, (x i - x (finRotate M i)) ^ 2
      = x i ^ 2 - 2 * (x i * x (finRotate M i)) + x (finRotate M i) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_congr rfl (fun i _ => hR i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- The eigenvalues of the cycle Laplacian (in the order of Mathlib's spectral theorem). -/
def cycleEig (M : ℕ) : Fin M → ℝ := (cycleLap_isHermitian M).eigenvalues

/-- The eigenvalues `l_k` of the cycle Laplacian are nonnegative. -/
theorem cycleEig_nonneg (M : ℕ) (k : Fin M) : 0 ≤ cycleEig M k := by
  unfold cycleEig
  rw [(cycleLap_isHermitian M).eigenvalues_eq k]
  simp only [star_trivial, RCLike.re_to_real]
  rw [cycleLap_quad]
  positivity

/-- The constant vector is in the kernel of the cycle Laplacian. -/
theorem cycleLap_mulVec_one (M : ℕ) : cycleLap M *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  funext i
  simp only [cycleLap_mulVec, Pi.zero_apply]
  norm_num

/-- The zero mode: some eigenvalue `l_{k0}` vanishes (`M >= 1`). -/
theorem exists_cycleEig_eq_zero (M : ℕ) (hM : 0 < M) : ∃ k, cycleEig M k = 0 := by
  have hdet : (cycleLap M).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, cycleLap_mulVec_one M⟩
    intro h
    have := congrFun h ⟨0, hM⟩
    simp at this
  rw [(cycleLap_isHermitian M).det_eq_prod_eigenvalues] at hdet
  simpa [cycleEig, Finset.prod_eq_zero_iff] using hdet

/-- Orthogonal diagonalization `v I + t L = U diag(v + t l_k) U^T`, with `U` independent of `v, t`. -/
theorem cycleLap_diag (M : ℕ) : ∃ U : Matrix (Fin M) (Fin M) ℝ, star U * U = 1 ∧ U * star U = 1 ∧
    ∀ v t : ℝ, v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M
      = U * diagonal (fun k => v + t * cycleEig M k) * star U := by
  set hA := cycleLap_isHermitian M
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ), Unitary.star_mul_self_of_mem
    hA.eigenvectorUnitary.2, Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2, ?_⟩
  intro v t
  set U := (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hspec : cycleLap M = U * diagonal (cycleEig M) * star U := by
    have := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    have e : (RCLike.ofReal ∘ hA.eigenvalues : Fin M → ℝ) = cycleEig M := by
      funext k; simp [cycleEig]
    rw [e] at this
    exact this
  have hd : diagonal (fun k => v + t * cycleEig M k) = v • (1 : Matrix (Fin M) (Fin M) ℝ)
      + t • diagonal (cycleEig M) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd, hspec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU,
    Matrix.mul_smul, Matrix.smul_mul]


/-- SD (2.5), spectral form: `R(v) = M^{-1} sum_k (v + t l_k)^{-1}` whenever no factor vanishes. -/
theorem Rres_eq_sum (M : ℕ) {t v : ℝ} (h : ∀ k, v + t * cycleEig M k ≠ 0) :
    Rres M t v = (M : ℝ)⁻¹ * ∑ k, (v + t * cycleEig M k)⁻¹ := by
  obtain ⟨U, h1, h2, hd⟩ := cycleLap_diag M
  unfold Rres
  congr 1
  set D := diagonal (fun k => v + t * cycleEig M k)
  have hDi : D⁻¹ = diagonal (fun k => (v + t * cycleEig M k)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun k => inv_mul_cancel₀ (h k))
  rw [hd v t, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h2, Matrix.inv_eq_left_inv h1,
    hDi, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one, trace_diagonal]

/-- `det (v I + t L) = prod_k (v + t l_k)`. -/
theorem cycleLap_det_eq_prod (M : ℕ) (t v : ℝ) :
    (v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M).det = ∏ k, (v + t * cycleEig M k) := by
  obtain ⟨U, h1, h2, hd⟩ := cycleLap_diag M
  rw [hd v t, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, h1, Matrix.det_one,
    one_mul, det_diagonal]

/-- Spectral form of `Gamma`: `Gamma(v) = M^{-1} sum_k log (v + t l_k)` whenever no factor vanishes. -/
theorem GamFn_eq_sum (M : ℕ) {t v : ℝ} (h : ∀ k, v + t * cycleEig M k ≠ 0) :
    GamFn M t v = (M : ℝ)⁻¹ * ∑ k, Real.log (v + t * cycleEig M k) := by
  unfold GamFn
  rw [cycleLap_det_eq_prod, Real.log_prod (fun k _ => h k)]

/-- Positivity of the spectrum of `v I + t L` for `v > 0`, `t >= 0`. -/
theorem add_mul_cycleEig_pos (M : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (k : Fin M) :
    0 < v + t * cycleEig M k := by
  have := cycleEig_nonneg M k; positivity

/-- Lemma D1: `R(v) <= 1/v`. -/
theorem Rres_le_inv (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) : Rres M t v ≤ v⁻¹ := by
  rw [Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : ∑ k, (v + t * cycleEig M k)⁻¹ ≤ ∑ _k : Fin M, v⁻¹ := by
    apply Finset.sum_le_sum
    intro k _
    have := cycleEig_nonneg M k
    exact inv_anti₀ hv (by nlinarith)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  calc (M : ℝ)⁻¹ * ∑ k, (v + t * cycleEig M k)⁻¹ ≤ (M : ℝ)⁻¹ * (M * v⁻¹) := by gcongr
    _ = v⁻¹ := by field_simp

/-- Lemma D1: `1/(M v) <= R(v)` (zero mode). -/
theorem inv_le_Rres (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) : (M * v)⁻¹ ≤ Rres M t v := by
  rw [Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')]
  obtain ⟨k0, hk0⟩ := exists_cycleEig_eq_zero M hM
  have : (v + t * cycleEig M k0)⁻¹ ≤ ∑ k, (v + t * cycleEig M k)⁻¹ :=
    Finset.single_le_sum (f := fun k => (v + t * cycleEig M k)⁻¹)
      (fun k _ => (inv_pos.2 (add_mul_cycleEig_pos M ht hv k)).le) (Finset.mem_univ k0)
  rw [hk0, mul_zero, add_zero] at this
  rw [mul_inv]
  gcongr

/-- The zero mode gives `R(v) - R(u) ≥ (u - v)/(M u v)` for `0 < v ≤ u`. -/
theorem Rres_sub_ge (M : ℕ) (hM : 0 < M) {t u v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (hvu : v ≤ u) :
    (u - v) / (M * u * v) ≤ Rres M t v - Rres M t u := by
  have hu : 0 < u := hv.trans_le hvu
  rw [Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne'),
    Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hu k).ne'), ← mul_sub, ← Finset.sum_sub_distrib]
  obtain ⟨k0, hk0⟩ := exists_cycleEig_eq_zero M hM
  have hterm : ∀ k, 0 ≤ (v + t * cycleEig M k)⁻¹ - (u + t * cycleEig M k)⁻¹ := fun k => by
    have := add_mul_cycleEig_pos M ht hv k
    rw [sub_nonneg]
    exact inv_anti₀ this (by linarith)
  have : (v + t * cycleEig M k0)⁻¹ - (u + t * cycleEig M k0)⁻¹
      ≤ ∑ k, ((v + t * cycleEig M k)⁻¹ - (u + t * cycleEig M k)⁻¹) :=
    Finset.single_le_sum (f := fun k => (v + t * cycleEig M k)⁻¹ - (u + t * cycleEig M k)⁻¹)
      (fun k _ => hterm k) (Finset.mem_univ k0)
  rw [hk0, mul_zero, add_zero, add_zero] at this
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (u - v) / (M * u * v) = (M : ℝ)⁻¹ * (v⁻¹ - u⁻¹) := by field_simp
  rw [e]
  gcongr


/-- `R(v) > 0` for `v > 0`. -/
theorem Rres_pos (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) : 0 < Rres M t v := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact (inv_pos.2 (by positivity)).trans_le (inv_le_Rres M hM ht hv)

/-- Lemma D1: `R` is continuous on `(0, oo)`. -/
theorem Rres_continuousOn (M : ℕ) {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (Rres M t) (Ioi 0) := by
  have h : EqOn (fun v => (M : ℝ)⁻¹ * ∑ k, (v + t * cycleEig M k)⁻¹) (Rres M t) (Ioi 0) :=
    fun v hv => (Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')).symm
  refine ContinuousOn.congr ?_ h.symm
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => ?_)
  exact ContinuousOn.inv₀ (by fun_prop) (fun v hv => (add_mul_cycleEig_pos M ht hv k).ne')

/-- Lemma D1: `R` is strictly decreasing on `(0, oo)`. -/
theorem Rres_strictAntiOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    StrictAntiOn (Rres M t) (Ioi 0) := by
  intro v hv u hu hvu
  have hv' : 0 < v := hv
  have hu' : 0 < u := hu
  have h1 := Rres_sub_ge M hM ht hv' hvu.le
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : 0 < (u - v) / (M * u * v) := div_pos (by linarith) (by positivity)
  linarith

/-- `K(s)` is the root of `R(v) = s`, located in `[1/(M s), 1/s]` (intermediate value theorem). -/
theorem exists_Kres_eq (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    ∃ v, ((M : ℝ) * s)⁻¹ ≤ v ∧ v ≤ s⁻¹ ∧ Rres M t v = s ∧ Kres M t s = v := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : 0 < ((M : ℝ) * s)⁻¹ := by positivity
  have hab : ((M : ℝ) * s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs (by nlinarith)
  have hcont : ContinuousOn (Rres M t) (Icc ((M : ℝ) * s)⁻¹ s⁻¹) :=
    (Rres_continuousOn M ht).mono fun x hx => ha.trans_le hx.1
  have hfa : s ≤ Rres M t ((M : ℝ) * s)⁻¹ := by
    have h := inv_le_Rres M hM ht ha
    have e : ((M : ℝ) * ((M : ℝ) * s)⁻¹)⁻¹ = s := by field_simp
    rwa [e] at h
  have hfb : Rres M t s⁻¹ ≤ s := by
    simpa using Rres_le_inv M hM ht (inv_pos.2 hs)
  obtain ⟨v, hv, hRv⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  have hv0 : 0 < v := ha.trans_le hv.1
  refine ⟨v, hv.1, hv.2, hRv, ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨hv0, hRv.le⟩, ?_⟩
  rintro w ⟨hw, hRw⟩
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := Rres_strictAntiOn M hM ht hw hv0 hlt
  linarith

/-- `K(s) > 0`. -/
theorem Kres_pos (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) : 0 < Kres M t s := by
  obtain ⟨v, h1, -, -, h4⟩ := exists_Kres_eq M hM ht hs
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [h4]; exact (inv_pos.2 (by positivity)).trans_le h1

/-- `R(K(s)) = s`. -/
theorem Rres_Kres (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) : Rres M t (Kres M t s) = s := by
  obtain ⟨v, -, -, h3, h4⟩ := exists_Kres_eq M hM ht hs
  rw [h4, h3]

/-- `1/(M s) <= K(s)`. -/
theorem inv_le_Kres (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    ((M : ℝ) * s)⁻¹ ≤ Kres M t s := by
  obtain ⟨v, h1, -, -, h4⟩ := exists_Kres_eq M hM ht hs
  rw [h4]; exact h1

/-- `K(s) <= 1/s`. -/
theorem Kres_le_inv (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) : Kres M t s ≤ s⁻¹ := by
  obtain ⟨v, -, h2, -, h4⟩ := exists_Kres_eq M hM ht hs
  rw [h4]; exact h2

/-- Uniqueness: `R(v) = s` with `v > 0` forces `K(s) = v`. -/
theorem Kres_eq_of_Rres_eq (M : ℕ) (hM : 0 < M) {t s v : ℝ} (ht : 0 ≤ t) (hv : 0 < v)
    (h : Rres M t v = s) : Kres M t s = v := by
  have hs : 0 < s := h ▸ Rres_pos M hM ht hv
  exact (Rres_strictAntiOn M hM ht).injOn (Kres_pos M hM ht hs) hv ((Rres_Kres M hM ht hs).trans h.symm)

/-- `K(R(v)) = v`. -/
theorem Kres_Rres (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) : Kres M t (Rres M t v) = v :=
  Kres_eq_of_Rres_eq M hM ht hv rfl

/-- `K` is strictly decreasing on `(0, oo)`. -/
theorem Kres_strictAntiOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    StrictAntiOn (Kres M t) (Ioi 0) := by
  intro s hs s' hs' hss'
  by_contra hle
  replace hle := le_of_not_gt hle
  have := (Rres_strictAntiOn M hM ht).antitoneOn (Kres_pos M hM ht hs) (Kres_pos M hM ht hs') hle
  rw [Rres_Kres M hM ht hs, Rres_Kres M hM ht hs'] at this
  linarith

/-- Tangent-line inequality for `Γ` (concavity): `Γ(w) ≤ Γ(v) + R(v)(w - v)`. -/
theorem GamFn_le_tangent (M : ℕ) {t v w : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (hw : 0 < w) :
    GamFn M t w ≤ GamFn M t v + Rres M t v * (w - v) := by
  rw [GamFn_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hw k).ne'),
    GamFn_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne'),
    Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')]
  have key : ∀ k, Real.log (w + t * cycleEig M k)
      ≤ Real.log (v + t * cycleEig M k) + (v + t * cycleEig M k)⁻¹ * (w - v) := by
    intro k
    have ha := add_mul_cycleEig_pos M ht hw k
    have hb := add_mul_cycleEig_pos M ht hv k
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have e : (w + t * cycleEig M k) / (v + t * cycleEig M k) - 1
        = (v + t * cycleEig M k)⁻¹ * (w - v) := by field_simp; ring
    linarith
  calc (M : ℝ)⁻¹ * ∑ k, Real.log (w + t * cycleEig M k)
      ≤ (M : ℝ)⁻¹ * ∑ k, (Real.log (v + t * cycleEig M k) + (v + t * cycleEig M k)⁻¹ * (w - v)) := by
        gcongr with k; exact key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring

/-- SD (2.6): `Lambda(s) = s K(s) - Gamma(K(s)) = inf_{w > 0} [s w - Gamma(w)]`. -/
theorem LamFn_eq_iInf (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    LamFn M t s = ⨅ w : Set.Ioi (0 : ℝ), s * (w : ℝ) - GamFn M t w := by
  have hK := Kres_pos M hM ht hs
  have hRK := Rres_Kres M hM ht hs
  have hlow : ∀ w : Ioi (0 : ℝ), LamFn M t s ≤ s * (w : ℝ) - GamFn M t w := by
    rintro ⟨w, hw⟩
    have h := GamFn_le_tangent M ht hK hw
    rw [hRK] at h
    unfold LamFn
    linarith
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  apply le_antisymm (le_ciInf hlow)
  have hbdd : BddBelow (range fun w : Ioi (0 : ℝ) => s * (w : ℝ) - GamFn M t w) := by
    refine ⟨LamFn M t s, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hlow w
  exact ciInf_le hbdd ⟨Kres M t s, hK⟩

/-- The Lipschitz bound for `s <= s'`. -/
theorem Kres_lipschitz_ordered (M : ℕ) (hM : 0 < M) {t s s' : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hss' : s ≤ s') :
    |Kres M t s - Kres M t s'| ≤ M * |s - s'| / (min s s') ^ 2 := by
  have hs' : 0 < s' := hs.trans_le hss'
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hu := Kres_pos M hM ht hs
  have hv := Kres_pos M hM ht hs'
  have hRu := Rres_Kres M hM ht hs
  have hRv := Rres_Kres M hM ht hs'
  have hvu : Kres M t s' ≤ Kres M t s := (Kres_strictAntiOn M hM ht).antitoneOn hs hs' hss'
  have key := Rres_sub_ge M hM ht hv hvu
  rw [hRu, hRv] at key
  have hu' := Kres_le_inv M hM ht hs
  have hv' : Kres M t s' ≤ s⁻¹ := (Kres_le_inv M hM ht hs').trans (inv_anti₀ hs hss')
  rw [abs_of_nonneg (sub_nonneg.2 hvu), abs_of_nonpos (by linarith : s - s' ≤ 0), min_eq_left hss', neg_sub]
  have h1 : Kres M t s - Kres M t s' ≤ (s' - s) * (M * Kres M t s * Kres M t s') := by
    rwa [div_le_iff₀ (by positivity)] at key
  have h2 : (M : ℝ) * Kres M t s * Kres M t s' ≤ M * s⁻¹ * s⁻¹ := by gcongr
  calc Kres M t s - Kres M t s' ≤ (s' - s) * (M * Kres M t s * Kres M t s') := h1
    _ ≤ (s' - s) * (M * s⁻¹ * s⁻¹) := by gcongr
    _ = M * (s' - s) / s ^ 2 := by field_simp

/-- `|K(s) - K(s')| <= M |s - s'| / min(s, s')^2` (zero mode; no derivative needed). -/
theorem Kres_lipschitz (M : ℕ) (hM : 0 < M) {t s s' : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hs' : 0 < s') :
    |Kres M t s - Kres M t s'| ≤ M * |s - s'| / (min s s') ^ 2 := by
  rcases le_total s s' with h | h
  · exact Kres_lipschitz_ordered M hM ht hs h
  · have := Kres_lipschitz_ordered M hM ht hs' h
    rwa [abs_sub_comm (Kres M t s') (Kres M t s), abs_sub_comm s' s, min_comm] at this

/-- **U1** (`SD:eq2.5`, `SD:eq2.6`, `HESS:lemD1`): `K = R^{-1}` is well defined, with bounds,
and `Lambda` is the infimum `inf_{w > 0} [s w - Gamma(w)]`. -/
theorem P_U1_Kres_spec (M : ℕ) (hM : 3 ≤ M) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 < Kres M t s ∧ Rres M t (Kres M t s) = s ∧ (M * s)⁻¹ ≤ Kres M t s ∧ Kres M t s ≤ s⁻¹ ∧
      LamFn M t s = ⨅ w : Set.Ioi (0 : ℝ), s * (w : ℝ) - GamFn M t w := by
  have hM0 : 0 < M := by omega
  exact ⟨Kres_pos M hM0 ht.le hs, Rres_Kres M hM0 ht.le hs, inv_le_Kres M hM0 ht.le hs,
    Kres_le_inv M hM0 ht.le hs, LamFn_eq_iInf M hM0 ht.le hs⟩

/-- **U1** (`RU:U2-continuity#K-lipschitz`): Lipschitz bound for `K`. -/
theorem P_U1_Kres_lipschitz (M : ℕ) (hM : 3 ≤ M) {t s s' : ℝ} (ht : 0 < t) (hs : 0 < s) (hs' : 0 < s') :
    |Kres M t s - Kres M t s'| ≤ M * |s - s'| / (min s s') ^ 2 :=
  Kres_lipschitz M (by omega) ht.le hs hs'


/-! ### Exports: Lemma D1 limits and bijections, `Γ' = R`, concavity, `Λ' = K`, β-scalings -/

theorem Rres_tendsto_nhdsGT_zero (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (Rres M t) (𝓝[>] 0) atTop := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h : Tendsto (fun v : ℝ => (M : ℝ)⁻¹ * v⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 hM')
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [← mul_inv]
  exact inv_le_Rres M hM ht hv

/-- Lemma D1: `R(oo) = 0`. -/
theorem Rres_tendsto_atTop (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (Rres M t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with v hv
    exact (Rres_pos M hM ht hv).le
  · filter_upwards [eventually_gt_atTop 0] with v hv
    exact Rres_le_inv M hM ht hv

/-- Lemma D1: `R` is a bijection of `(0, oo)`. -/
theorem Rres_bijOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : BijOn (Rres M t) (Ioi 0) (Ioi 0) :=
  ⟨fun _ hv => Rres_pos M hM ht hv, (Rres_strictAntiOn M hM ht).injOn,
    fun s hs => ⟨Kres M t s, Kres_pos M hM ht hs, Rres_Kres M hM ht hs⟩⟩

/-- Lemma D1: `K = R^{-1}` is a bijection of `(0, oo)`. -/
theorem Kres_bijOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : BijOn (Kres M t) (Ioi 0) (Ioi 0) :=
  ⟨fun _ hs => Kres_pos M hM ht hs, (Kres_strictAntiOn M hM ht).injOn,
    fun v hv => ⟨Rres M t v, Rres_pos M hM ht hv, Kres_Rres M hM ht hv⟩⟩

/-- `K` is continuous at every `s > 0`. -/
theorem Kres_continuousAt (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    ContinuousAt (Kres M t) s := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (s / 2) (ε * s ^ 2 / (4 * M)), by positivity, fun {x} hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx1 : |x - s| < s / 2 := hx.trans_le (min_le_left _ _)
  have hx2 : |x - s| < ε * s ^ 2 / (4 * M) := hx.trans_le (min_le_right _ _)
  have hxpos : s / 2 < x := by have := (abs_lt.1 hx1).1; linarith
  have hmin : s / 2 ≤ min x s := le_min hxpos.le (by linarith)
  have hL := Kres_lipschitz M hM ht (by linarith : 0 < x) hs
  calc |Kres M t x - Kres M t s| ≤ M * |x - s| / (min x s) ^ 2 := hL
    _ ≤ M * |x - s| / (s / 2) ^ 2 := by gcongr
    _ < M * (ε * s ^ 2 / (4 * M)) / (s / 2) ^ 2 := by gcongr
    _ = ε := by field_simp; ring

/-- `K` is continuous on `(0, oo)`. -/
theorem Kres_continuousOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (Kres M t) (Ioi 0) :=
  fun _ hs => (Kres_continuousAt M hM ht hs).continuousWithinAt

/-- `Γ' = R` on `(0, ∞)`. -/
theorem GamFn_hasDerivAt (M : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    HasDerivAt (GamFn M t) (Rres M t v) v := by
  have heq : GamFn M t =ᶠ[𝓝 v] fun w => (M : ℝ)⁻¹ * ∑ k, Real.log (w + t * cycleEig M k) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact GamFn_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hw k).ne')
  rw [Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hv k).ne')]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ => ?_)
  have h := ((hasDerivAt_id' v).add_const (t * cycleEig M k)).log (add_mul_cycleEig_pos M ht hv k).ne'
  simpa [one_div] using h

/-- `Gamma` is strictly concave on `(0, oo)`. -/
theorem GamFn_strictConcaveOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    StrictConcaveOn ℝ (Ioi 0) (GamFn M t) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
  · exact fun v hv => (GamFn_hasDerivAt M ht hv).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro v hv u hu hvu
    rw [(GamFn_hasDerivAt M ht hv).deriv, (GamFn_hasDerivAt M ht hu).deriv]
    exact Rres_strictAntiOn M hM ht hv hu hvu

/-- `Gamma` is concave on `(0, oo)`. -/
theorem GamFn_concaveOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : ConcaveOn ℝ (Ioi 0) (GamFn M t) :=
  (GamFn_strictConcaveOn M hM ht).concaveOn

/-- `Λ(s') - Λ(s) ≤ (s' - s) K(s)` (the envelope inequality behind `Λ' = K`). -/
theorem LamFn_sub_le (M : ℕ) (hM : 0 < M) {t s s' : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hs' : 0 < s') :
    LamFn M t s' - LamFn M t s ≤ (s' - s) * Kres M t s := by
  have h := GamFn_le_tangent M ht (Kres_pos M hM ht hs') (Kres_pos M hM ht hs)
  rw [Rres_Kres M hM ht hs'] at h
  unfold LamFn
  linear_combination h

/-- `Λ' = K` on `(0, ∞)`. -/
theorem LamFn_hasDerivAt (M : ℕ) (hM : 0 < M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    HasDerivAt (LamFn M t) (Kres M t s) s := by
  rw [hasDerivAt_iff_isLittleO]
  have hK : (fun s' => Kres M t s' - Kres M t s) =o[𝓝 s] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff, tendsto_sub_nhds_zero_iff]
    exact Kres_continuousAt M hM ht hs
  have hprod : (fun s' => (s' - s) * (Kres M t s' - Kres M t s)) =o[𝓝 s] (fun s' => s' - s) := by
    simpa using (isBigO_refl (fun s' => s' - s) (𝓝 s)).mul_isLittleO hK
  refine IsBigO.trans_isLittleO ?_ hprod
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioi_mem_nhds hs] with s' hs'
  have h1 := LamFn_sub_le M hM ht hs hs'
  have h2 := LamFn_sub_le M hM ht hs' hs
  simp only [smul_eq_mul, Real.norm_eq_abs, one_mul]
  rw [abs_le]
  constructor
  · have : -|(s' - s) * (Kres M t s' - Kres M t s)| ≤ (s' - s) * (Kres M t s' - Kres M t s) :=
      neg_abs_le _
    nlinarith
  · have : 0 ≤ |(s' - s) * (Kres M t s' - Kres M t s)| := abs_nonneg _
    nlinarith

/-- `Lambda` is continuous on `(0, oo)`. -/
theorem LamFn_continuousOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (LamFn M t) (Ioi 0) :=
  fun _ hs => (LamFn_hasDerivAt M hM ht hs).continuousAt.continuousWithinAt

/-- `Lambda` is strictly increasing on `(0, oo)` (`Lambda' = K > 0`). -/
theorem LamFn_strictMonoOn (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) : StrictMonoOn (LamFn M t) (Ioi 0) := by
  intro s hs s' hs' hss'
  have h := LamFn_sub_le M hM ht hs' hs
  have hK := Kres_pos M hM ht hs'
  nlinarith

/-- `R_{βt}(v) = β⁻¹ R_t(v/β)`. -/
theorem Rres_mul_left (M : ℕ) {β t v : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (hv : 0 < v) :
    Rres M (β * t) v = β⁻¹ * Rres M t (v / β) := by
  have hvb : 0 < v / β := div_pos hv hβ
  rw [Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M (mul_nonneg hβ.le ht) hv k).ne'),
    Rres_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hvb k).ne'), mul_left_comm β⁻¹ ((M : ℝ)⁻¹),
    Finset.mul_sum _ _ β⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : v + β * t * cycleEig M k = β * (v / β + t * cycleEig M k) := by
    rw [mul_add, mul_div_cancel₀ _ hβ.ne']; ring
  rw [e, mul_inv]

/-- `Γ_{βt}(v) = log β + Γ_t(v/β)`. -/
theorem GamFn_mul_left (M : ℕ) (hM : 0 < M) {β t v : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (hv : 0 < v) :
    GamFn M (β * t) v = Real.log β + GamFn M t (v / β) := by
  have hvb : 0 < v / β := div_pos hv hβ
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [GamFn_eq_sum M (fun k => (add_mul_cycleEig_pos M (mul_nonneg hβ.le ht) hv k).ne'),
    GamFn_eq_sum M (fun k => (add_mul_cycleEig_pos M ht hvb k).ne')]
  have e : ∀ k, Real.log (v + β * t * cycleEig M k) = Real.log β + Real.log (v / β + t * cycleEig M k) := by
    intro k
    have h1 : v + β * t * cycleEig M k = β * (v / β + t * cycleEig M k) := by
      rw [mul_add, mul_div_cancel₀ _ hβ.ne']; ring
    rw [h1, Real.log_mul hβ.ne' (add_mul_cycleEig_pos M ht hvb k).ne']
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- β-scaling (SD §2.2): `K_{βt}(s) = β K_t(βs)`. -/
theorem Kres_mul_left (M : ℕ) (hM : 0 < M) {β t s : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (hs : 0 < s) :
    Kres M (β * t) s = β * Kres M t (β * s) := by
  have hbs : 0 < β * s := mul_pos hβ hs
  have hK := Kres_pos M hM ht hbs
  apply Kres_eq_of_Rres_eq M hM (mul_nonneg hβ.le ht) (mul_pos hβ hK)
  rw [Rres_mul_left M hβ ht (mul_pos hβ hK), mul_div_cancel_left₀ _ hβ.ne', Rres_Kres M hM ht hbs,
    ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]

/-- β-scaling (SD §2.2): `Λ_{βt}(s) = Λ_t(βs) - log β`. -/
theorem LamFn_mul_left (M : ℕ) (hM : 0 < M) {β t s : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (hs : 0 < s) :
    LamFn M (β * t) s = LamFn M t (β * s) - Real.log β := by
  have hbs : 0 < β * s := mul_pos hβ hs
  have hK := Kres_pos M hM ht hbs
  unfold LamFn
  rw [Kres_mul_left M hM hβ ht hs, GamFn_mul_left M hM hβ ht (mul_pos hβ hK), mul_div_cancel_left₀ _ hβ.ne']
  ring

end LFPPSmallDisorder
