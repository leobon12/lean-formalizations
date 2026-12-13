import LFPPSmallDisorder.Defs.Hess
import LFPPSmallDisorder.Cycle.Resolvent
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-!
# H5a / HR1 — the resolvent of a real symmetric matrix (`HESS:RM1`)

Packet P-LS-H5a (first half of H5, ruling LS14) of `planning/PACKETS-LS.md` (LS-HESS §5 RM1, §9 HR1; blueprint
`blueprint/LS-HESS.md` §5.1).

For a real symmetric matrix `A` (any finite index type) and `z ∈ ℂ` with `Im z > 0`, the resolvent is
`resolv A z = (z I − A)⁻¹` (`Matrix` nonsingular inverse of `zSubC A z = z • 1 − A.map ofReal`). Everything is derived from
one identity, `im_star_dotProduct_zSubC`: `Im ⟨u, (z − A) u⟩ = Im z · |u|²` (the quadratic form of `A` is real). It gives

* invertibility (`isUnit_det_zSubC`, `zSubC_mul_resolv`, `resolv_mul_zSubC`);
* `‖G‖ ≤ 1/Im z` in the form `Im z² |G v|² ≤ |v|²` (`sq_im_mul_sum_resolv_mulVec_le`), columns
  (`sq_im_mul_sum_resolv_col_le`), entries (`norm_resolv_apply_le`), products (`norm_sum_resolv_mul_resolv_le`) and
  Frobenius norms (`sq_im_mul_frobSq_resolv_mul_le`, `sq_im_mul_frobSq_mul_resolv_le`; `frobSq X = ∑ |X_xy|²`);
* the Ward identity `Im G_yy = −Im z ∑_x |G_xy|²` (`im_resolv_apply_self`), hence `Im tr G < 0` (`im_trace_resolv_neg`)
  and every partial trace has `Im ≤ 0` (`im_sum_resolv_diag_nonpos`).

Also: `Gᵀ = G` (`transpose_resolv`, `resolv_apply_comm`); the resolvent identity `G(A) − G(A') = G(A)(A − A')G(A')`
(`resolv_sub_resolv`); continuity (`continuous_resolv_apply`) and the derivative `∂G = G (∂A) G` along lines
(`hasDerivAt_resolv_apply`; proved from the resolvent identity, so `hasDerivAt_ringInverse` is not needed); the spectral
formula `G_xy = ∑_i (z − λ_i)⁻¹ φ_i(x) φ_i(y)` with Mathlib's real eigenbasis (`resolv_apply_eq_sum`); trace Cauchy–Schwarz
`|tr (XY)|² ≤ ‖X‖_F² ‖Y‖_F²` (`norm_trace_mul_sq_le`).

The block matrix: `blockA m M σ t G = σ • blockDiagM G − t • lapKron m M` (`blockA_eq_sub`), symmetric for symmetric
blocks (`blockA_isHermitian`, `blockA_goeBlocks_isHermitian`), affine in the Gaussian coordinates with direction
`goeDir m M σ k = ∂A/∂ζ_k` (`blockA_goeBlocks_add_smul_single`); `resolvGOE m M σ t z ζ` is its resolvent, with
`continuous_resolvGOE_apply`, `norm_resolvGOE_apply_le` and `hasDerivAt_resolvGOE_apply`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix Filter Topology ComplexConjugate

namespace LFPPSmallDisorder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `z I − A` as a complex matrix. -/
def zSubC (A : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ := z • (1 : Matrix ι ι ℂ) - A.map (↑)

/-- The resolvent `G = (z I − A)⁻¹` of a real matrix at a complex point. -/
def resolv (A : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ := (zSubC A z)⁻¹

theorem symm_apply_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : ι) :
    A y x = A x y := by
  simpa using congrFun (congrFun hA x) y

/-- The quadratic form of a real symmetric matrix at a complex vector is real. -/
theorem im_star_dotProduct_map_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ (A.map (↑) *ᵥ u)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, map_sum, map_mul,
    Complex.conj_ofReal, RCLike.star_def, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [symm_apply_of_isHermitian hA]
  ring

theorem star_dotProduct_self_eq (u : ι → ℂ) : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Ward-type identity**: `Im ⟨u, (z − A) u⟩ = Im z · |u|²` for real symmetric `A`. -/
theorem im_star_dotProduct_zSubC {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (z : ℂ) (u : ι → ℂ) :
    (star u ⬝ᵥ (zSubC A z *ᵥ u)).im = z.im * ∑ x, ‖u x‖ ^ 2 := by
  rw [zSubC, sub_mulVec, dotProduct_sub, Complex.sub_im, im_star_dotProduct_map_mulVec hA,
    smul_mulVec, one_mulVec, dotProduct_smul, star_dotProduct_self_eq, smul_eq_mul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `Im z² |u|² ≤ |(z − A) u|²`. -/
theorem sq_im_mul_sum_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (u : ι → ℂ) : z.im ^ 2 * ∑ x, ‖u x‖ ^ 2 ≤ ∑ x, ‖(zSubC A z *ᵥ u) x‖ ^ 2 := by
  set v := zSubC A z *ᵥ u
  set U := ∑ x, ‖u x‖ ^ 2
  set V := ∑ x, ‖v x‖ ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : z.im * U ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
    rw [← im_star_dotProduct_zSubC hA z u]
    refine (Complex.im_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [v]
  have h2 : (∑ x, ‖u x‖ * ‖v x‖) ^ 2 ≤ U * V := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : (z.im * U) ^ 2 ≤ U * V := by
    have : 0 ≤ z.im * U := mul_nonneg hz.le hU
    nlinarith
  rcases hU.eq_or_lt with h | h
  · rw [← h]; simp only [mul_zero]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · nlinarith

theorem isUnit_det_zSubC {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (zSubC A z).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := (exists_mulVec_eq_zero_iff).mpr h0
  have h := sq_im_mul_sum_le hA hz v
  rw [hv0] at h
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at h
  have hsum : ∑ x, ‖v x‖ ^ 2 = 0 := by
    have hU : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : 0 < z.im ^ 2 := by positivity
    nlinarith
  apply hv
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum x
    (Finset.mem_univ _)
  simpa using this

theorem zSubC_mul_resolv {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    zSubC A z * resolv A z = 1 :=
  mul_nonsing_inv _ (isUnit_det_zSubC hA hz)

theorem resolv_mul_zSubC {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    resolv A z * zSubC A z = 1 :=
  nonsing_inv_mul _ (isUnit_det_zSubC hA hz)

/-- `Im z² |G v|² ≤ |v|²`, i.e. `‖G‖ ≤ 1/Im z`. -/
theorem sq_im_mul_sum_resolv_mulVec_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (v : ι → ℂ) :
    z.im ^ 2 * ∑ x, ‖(resolv A z *ᵥ v) x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
  have h := sq_im_mul_sum_le hA hz (resolv A z *ᵥ v)
  rwa [mulVec_mulVec, zSubC_mul_resolv hA hz, one_mulVec] at h

theorem sq_im_mul_sum_resolv_col_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (y : ι) : z.im ^ 2 * ∑ x, ‖resolv A z x y‖ ^ 2 ≤ 1 := by
  have h := sq_im_mul_sum_resolv_mulVec_le hA hz (Pi.single y 1)
  simp only [mulVec_single_one, col_apply] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem norm_resolv_apply_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (x y : ι) : ‖resolv A z x y‖ ≤ 1 / z.im := by
  have h := sq_im_mul_sum_resolv_col_le hA hz y
  have h1 : ‖resolv A z x y‖ ^ 2 ≤ ∑ x', ‖resolv A z x' y‖ ^ 2 :=
    Finset.single_le_sum (f := fun x' => ‖resolv A z x' y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)
  rw [le_div_iff₀ hz]
  have h2 : (‖resolv A z x y‖ * z.im) ^ 2 ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (resolv A z x y), sq_nonneg (‖resolv A z x y‖ * z.im - 1)]


/-! ### Symmetry, the Ward identity, traces -/

theorem transpose_zSubC {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (z : ℂ) :
    (zSubC A z)ᵀ = zSubC A z := by
  ext x y
  simp [zSubC, transpose_apply, one_apply, eq_comm, symm_apply_of_isHermitian hA x y]

theorem transpose_resolv {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (z : ℂ) :
    (resolv A z)ᵀ = resolv A z := by
  rw [resolv, transpose_nonsing_inv, transpose_zSubC hA]

/-- `Gᵀ = G`: the resolvent of a real symmetric matrix is complex symmetric. -/
theorem resolv_apply_comm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (z : ℂ) (x y : ι) :
    resolv A z y x = resolv A z x y := by
  have := congrFun (congrFun (transpose_resolv hA z) x) y
  simpa [transpose_apply] using this

/-- **Ward identity**: `Im G_yy = −Im z · ∑_x |G_xy|²`. -/
theorem im_resolv_apply_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (y : ι) : (resolv A z y y).im = -(z.im * ∑ x, ‖resolv A z x y‖ ^ 2) := by
  have h := im_star_dotProduct_zSubC hA z (resolv A z *ᵥ Pi.single y 1)
  rw [mulVec_mulVec, zSubC_mul_resolv hA hz, one_mulVec, dotProduct_single, mul_one] at h
  simp only [mulVec_single_one, col_apply, Pi.star_apply, RCLike.star_def, Complex.conj_im] at h
  linarith

theorem im_resolv_apply_self_nonpos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (y : ι) : (resolv A z y y).im ≤ 0 := by
  rw [im_resolv_apply_self hA hz]
  have : 0 ≤ ∑ x, ‖resolv A z x y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- Partial traces have nonpositive imaginary part. -/
theorem im_sum_resolv_diag_nonpos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (S : Finset ι) : (∑ y ∈ S, resolv A z y y).im ≤ 0 := by
  rw [Complex.im_sum]
  exact Finset.sum_nonpos fun y _ => im_resolv_apply_self_nonpos hA hz y

theorem im_trace_resolv {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    (resolv A z).trace.im = -(z.im * ∑ y, ∑ x, ‖resolv A z x y‖ ^ 2) := by
  rw [trace, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => im_resolv_apply_self hA hz y

theorem im_trace_resolv_nonpos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : (resolv A z).trace.im ≤ 0 := by
  simpa [trace] using im_sum_resolv_diag_nonpos hA hz Finset.univ

/-- Each column of `G` is nonzero: `∑_x |G_xy|² ≥ 0` is in fact `> 0`. -/
theorem sum_norm_resolv_col_pos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (y : ι) : 0 < ∑ x, ‖resolv A z x y‖ ^ 2 := by
  rcases (Finset.sum_nonneg (fun x _ => sq_nonneg ‖resolv A z x y‖)).eq_or_lt with h | h
  · exfalso
    have hcol : ∀ x, resolv A z x y = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h.symm x
        (Finset.mem_univ _)
      simpa using this
    have h1 := congrFun (congrFun (zSubC_mul_resolv hA hz) y) y
    simp only [mul_apply, hcol, mul_zero, Finset.sum_const_zero, one_apply_eq] at h1
    exact zero_ne_one h1
  · exact h

theorem im_trace_resolv_neg [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : (resolv A z).trace.im < 0 := by
  rw [im_trace_resolv hA hz, neg_lt_zero]
  obtain ⟨y⟩ := ‹Nonempty ι›
  refine mul_pos hz ?_
  exact lt_of_lt_of_le (sum_norm_resolv_col_pos hA hz y)
    (Finset.single_le_sum (f := fun y => ∑ x, ‖resolv A z x y‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ y))

/-- Rows and columns of `G` have norm `≤ 1/Im z`, so every partial product `∑_{w ∈ S} G_xw G'_wy` is
`≤ 1/(Im z Im z')`. -/
theorem norm_sum_resolv_mul_resolv_le {A A' : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (S : Finset ι) (x y : ι) :
    ‖∑ w ∈ S, resolv A z x w * resolv A' z' w y‖ ≤ 1 / (z.im * z'.im) := by
  have hrow : ∑ w ∈ S, ‖resolv A z x w‖ ^ 2 ≤ 1 / z.im ^ 2 := by
    have h := sq_im_mul_sum_resolv_col_le hA hz x
    have hsub : ∑ w ∈ S, ‖resolv A z x w‖ ^ 2 ≤ ∑ w, ‖resolv A z w x‖ ^ 2 := by
      calc ∑ w ∈ S, ‖resolv A z x w‖ ^ 2 ≤ ∑ w, ‖resolv A z x w‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
        _ = ∑ w, ‖resolv A z w x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [resolv_apply_comm hA z w x]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcol : ∑ w ∈ S, ‖resolv A' z' w y‖ ^ 2 ≤ 1 / z'.im ^ 2 := by
    have h := sq_im_mul_sum_resolv_col_le hA' hz' y
    have hsub : ∑ w ∈ S, ‖resolv A' z' w y‖ ^ 2 ≤ ∑ w, ‖resolv A' z' w y‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : ‖∑ w ∈ S, resolv A z x w * resolv A' z' w y‖ ≤
      ∑ w ∈ S, ‖resolv A z x w‖ * ‖resolv A' z' w y‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun w => ‖resolv A z x w‖)
    (fun w => ‖resolv A' z' w y‖)
  have h3 : (∑ w ∈ S, ‖resolv A z x w‖ * ‖resolv A' z' w y‖) ^ 2 ≤ (1 / (z.im * z'.im)) ^ 2 := by
    refine h2.trans ?_
    have e : (1 / (z.im * z'.im)) ^ 2 = (1 / z.im ^ 2) * (1 / z'.im ^ 2) := by
      field_simp
    rw [e]
    exact mul_le_mul hrow hcol (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have h0 : 0 ≤ ∑ w ∈ S, ‖resolv A z x w‖ * ‖resolv A' z' w y‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpos : 0 < 1 / (z.im * z'.im) := by positivity
  refine h1.trans ?_
  nlinarith

/-! ### The resolvent identity, continuity, derivative -/

/-- **Resolvent identity**: `G(A) − G(A') = G(A) (A − A') G(A')`. -/
theorem resolv_sub_resolv {A A' : Matrix ι ι ℝ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    resolv A z - resolv A' z = resolv A z * (A - A').map ((↑) : ℝ → ℂ) * resolv A' z := by
  have e : (A - A').map ((↑) : ℝ → ℂ) = zSubC A' z - zSubC A z := by
    ext x y; simp [zSubC]
  rw [e, Matrix.mul_sub, Matrix.sub_mul, resolv_mul_zSubC hA hz, Matrix.one_mul,
    Matrix.mul_assoc, zSubC_mul_resolv hA' hz, Matrix.mul_one]

theorem continuous_resolv_apply {X : Type*} [TopologicalSpace X] {A : X → Matrix ι ι ℝ}
    (hAc : Continuous A) (hA : ∀ p, (A p).IsHermitian) {z : ℂ} (hz : 0 < z.im) (x y : ι) :
    Continuous fun p => resolv (A p) z x y := by
  have hZ : Continuous fun p => zSubC (A p) z := by
    unfold zSubC
    refine continuous_const.sub ?_
    exact (Continuous.matrix_map hAc Complex.continuous_ofReal)
  have hinv : Continuous fun p => (zSubC (A p) z)⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    refine (continuousAt_matrix_inv _ ?_).comp hZ.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_zSubC (hA p) hz).ne_zero
  exact (continuous_apply y).comp ((continuous_apply x).comp hinv)

/-- **Derivative of the resolvent** along a line of symmetric matrices: `∂G = G (∂A) G`. -/
theorem hasDerivAt_resolv_apply {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (x y : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => resolv (A + s • B) z x y)
      ((resolv (A + t • B) z * B.map ((↑) : ℝ → ℂ) * resolv (A + t • B) z) x y) t := by
  have hH : ∀ s : ℝ, (A + s • B).IsHermitian := fun s => by
    unfold Matrix.IsHermitian
    rw [conjTranspose_add, conjTranspose_smul, hA, hB, star_trivial]
  have hcont : Continuous fun s : ℝ => A + s • B := by fun_prop
  set F : ℝ → ℂ := fun s => (resolv (A + s • B) z * B.map ((↑) : ℝ → ℂ) * resolv (A + t • B) z) x y
  have hFc : Continuous F := by
    simp only [F]
    simp only [mul_apply]
    refine continuous_finsetSum _ fun b _ => ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_finsetSum _ fun a _ => ?_
    exact (continuous_resolv_apply hcont hH hz x a).mul continuous_const
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ s, s ≠ t → slope (fun s : ℝ => resolv (A + s • B) z x y) t s = F s := by
    intro s hs
    rw [slope_def_module]
    have e := congrFun (congrFun (resolv_sub_resolv (hH s) (hH t) hz) x) y
    simp only [Matrix.sub_apply] at e
    rw [e]
    have e2 : (A + s • B - (A + t • B)).map ((↑) : ℝ → ℂ) = ((s - t : ℝ) : ℂ) • B.map ((↑) : ℝ → ℂ) := by
      ext a b; simp; ring
    rw [e2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have : ((s : ℂ) - t) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs
    rw [Complex.real_smul]
    push_cast
    field_simp
    rfl
  have : Tendsto F (𝓝[≠] t) (𝓝 (F t)) := hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hslope s hs).symm


/-! ### Spectral formula -/

theorem sum_eigenvectorBasis_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : ι) :
    ∑ i, hA.eigenvectorBasis i x * hA.eigenvectorBasis i y = (1 : Matrix ι ι ℝ) x y := by
  have h := congrFun (congrFun (Unitary.coe_mul_star_self hA.eigenvectorUnitary) x) y
  simpa [mul_apply, Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply] using h

theorem sub_eigenvalues_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : ι) : z - (hA.eigenvalues i : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- **Spectral formula**: `G_xy = ∑_i (z − λ_i)⁻¹ φ_i(x) φ_i(y)` (real orthonormal eigenvectors `φ_i`). -/
theorem resolv_apply_eq_sum {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (x y : ι) :
    resolv A z x y = ∑ i, (z - (hA.eigenvalues i : ℂ))⁻¹ *
      ((hA.eigenvectorBasis i x : ℂ) * (hA.eigenvectorBasis i y : ℂ)) := by
  set S : Matrix ι ι ℂ := Matrix.of fun x y => ∑ i, (z - (hA.eigenvalues i : ℂ))⁻¹ *
      ((hA.eigenvectorBasis i x : ℂ) * (hA.eigenvectorBasis i y : ℂ)) with hS
  have hmul : zSubC A z * S = 1 := by
    ext x y
    have hev : ∀ i, ∑ w, A x w * hA.eigenvectorBasis i w =
        hA.eigenvalues i * hA.eigenvectorBasis i x := fun i => by
      have := congrFun (hA.mulVec_eigenvectorBasis i) x
      simpa [mulVec, dotProduct] using this
    have hevC : ∀ i, ∑ w, (A x w : ℂ) * (hA.eigenvectorBasis i w : ℂ) =
        (hA.eigenvalues i : ℂ) * (hA.eigenvectorBasis i x : ℂ) := fun i => by
      exact_mod_cast hev i
    have e1 : (zSubC A z * S) x y = ∑ w, (z * (1 : Matrix ι ι ℂ) x w - (A x w : ℂ)) * S w y := by
      simp [mul_apply, zSubC]
    have e2 : ∑ w, z * (1 : Matrix ι ι ℂ) x w * S w y = z * S x y := by
      simp [one_apply]
    have e3 : ∑ w, (A x w : ℂ) * S w y = ∑ i, (z - (hA.eigenvalues i : ℂ))⁻¹ *
        (hA.eigenvectorBasis i y : ℂ) * ((hA.eigenvalues i : ℂ) * (hA.eigenvectorBasis i x : ℂ)) := by
      have hi : ∀ i, (z - (hA.eigenvalues i : ℂ))⁻¹ * (hA.eigenvectorBasis i y : ℂ) *
          ((hA.eigenvalues i : ℂ) * (hA.eigenvectorBasis i x : ℂ)) =
          ∑ w, (z - (hA.eigenvalues i : ℂ))⁻¹ * (hA.eigenvectorBasis i y : ℂ) *
            ((A x w : ℂ) * (hA.eigenvectorBasis i w : ℂ)) := by
        intro i; rw [← hevC i, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hS, of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    calc (zSubC A z * S) x y
        = ∑ i, (z - (hA.eigenvalues i : ℂ))⁻¹ * (hA.eigenvectorBasis i y : ℂ) *
            (z * (hA.eigenvectorBasis i x : ℂ) -
              (hA.eigenvalues i : ℂ) * (hA.eigenvectorBasis i x : ℂ)) := by
          rw [e1]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          rw [e2, e3, hS, of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ i, (hA.eigenvectorBasis i x : ℂ) * (hA.eigenvectorBasis i y : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_mul]
          field_simp [sub_eigenvalues_ne_zero hA hz i]
      _ = (1 : Matrix ι ι ℂ) x y := by
          have := sum_eigenvectorBasis_mul hA x y
          have h2 : ((∑ i, hA.eigenvectorBasis i x * hA.eigenvectorBasis i y : ℝ) : ℂ) =
              (((1 : Matrix ι ι ℝ) x y : ℝ) : ℂ) := by rw [this]
          push_cast at h2
          rw [h2]
          by_cases hxy : x = y <;> simp [one_apply, hxy]
  have := inv_eq_right_inv hmul
  rw [resolv, this]
  rfl

/-! ### Frobenius bounds -/

/-- The squared Frobenius norm `∑_{x,y} |X_xy|²`. -/
def frobSq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ := ∑ x, ∑ y, ‖X x y‖ ^ 2

theorem frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_transpose {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    frobSq Xᵀ = frobSq X := by
  unfold frobSq; rw [Finset.sum_comm]; rfl

/-- `Im z² ‖G X‖_F² ≤ ‖X‖_F²`. -/
theorem sq_im_mul_frobSq_resolv_mul_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (X : Matrix ι ι ℂ) :
    z.im ^ 2 * frobSq (resolv A z * X) ≤ frobSq X := by
  unfold frobSq
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun x y => ‖X x y‖ ^ 2)]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := sq_im_mul_sum_resolv_mulVec_le hA hz (fun x => X x y)
  simpa [mulVec, dotProduct, mul_apply] using h

/-- `Im z² ‖X G‖_F² ≤ ‖X‖_F²`. -/
theorem sq_im_mul_frobSq_mul_resolv_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (X : Matrix ι ι ℂ) :
    z.im ^ 2 * frobSq (X * resolv A z) ≤ frobSq X := by
  have h := sq_im_mul_frobSq_resolv_mul_le hA hz Xᵀ
  rwa [← transpose_resolv hA z, ← transpose_mul, frobSq_transpose, frobSq_transpose] at h

/-- Cauchy–Schwarz for the trace: `|tr (X Y)|² ≤ ‖X‖_F² ‖Y‖_F²`. -/
theorem norm_trace_mul_sq_le (X Y : Matrix ι ι ℂ) :
    ‖(X * Y).trace‖ ^ 2 ≤ frobSq X * frobSq Y := by
  have h1 : ‖(X * Y).trace‖ ≤ ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    simp only [trace, diag, mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => ‖X p.1 p.2‖)
    (fun p : ι × ι => ‖Y p.2 p.1‖)
  have e1 : ∑ p : ι × ι, ‖X p.1 p.2‖ ^ 2 = frobSq X := by
    rw [Fintype.sum_prod_type]; rfl
  have e2 : ∑ p : ι × ι, ‖Y p.2 p.1‖ ^ 2 = frobSq Y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [e1, e2] at h2
  have h0 : 0 ≤ ‖(X * Y).trace‖ := norm_nonneg _
  nlinarith


/-! ### The block matrix `A = σ ⊕_j G_j − t L ⊗ I_m` of GOE blocks -/

section Block

variable {m M : ℕ}

/-- The block-diagonal matrix `⊕_j G_j` on `Fin M × Fin m`. -/
def blockDiagM (G : Fin M → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then G x.1 x.2 y.2 else 0

/-- `L ⊗ I_m` on `Fin M × Fin m`. -/
def lapKron (m M : ℕ) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => if x.2 = y.2 then cycleLap M x.1 y.1 else 0

theorem blockA_eq_sub (σ t : ℝ) (G : Fin M → Matrix (Fin m) (Fin m) ℝ) :
    blockA m M σ t G = σ • blockDiagM G - t • lapKron m M := by
  ext x y
  simp only [blockA, blockDiagM, lapKron, of_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_zero]

theorem goeBlocks_apply_comm (ζ : Fin M × Fin m × Fin m → ℝ) (j : Fin M) (a b : Fin m) :
    goeBlocks m M ζ j b a = goeBlocks m M ζ j a b := by
  simp [goeBlocks, add_comm]

theorem goeBlocks_add_smul (ζ ζ' : Fin M × Fin m × Fin m → ℝ) (s : ℝ) :
    goeBlocks m M (ζ + s • ζ') = goeBlocks m M ζ + s • goeBlocks m M ζ' := by
  ext j a b
  simp only [goeBlocks, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  ring

theorem blockA_isHermitian (σ t : ℝ) {G : Fin M → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ j a b, G j b a = G j a b) : (blockA m M σ t G).IsHermitian := by
  ext x y
  have hL := symm_apply_of_isHermitian (cycleLap_isHermitian M) x.1 y.1
  simp only [conjTranspose_apply, star_trivial, blockA, of_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2, hG]
  · simp [h1, h2, Ne.symm h1, hL]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem blockA_goeBlocks_isHermitian (σ t : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ) :
    (blockA m M σ t (goeBlocks m M ζ)).IsHermitian :=
  blockA_isHermitian σ t (goeBlocks_apply_comm ζ)

/-- `∂A/∂ζ_k = σ ⊕_j (∂G_j/∂ζ_k)`. -/
def goeDir (m M : ℕ) (σ : ℝ) (k : Fin M × Fin m × Fin m) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  σ • blockDiagM (goeBlocks m M (Pi.single k 1))

theorem goeDir_isHermitian (σ : ℝ) (k : Fin M × Fin m × Fin m) : (goeDir m M σ k).IsHermitian := by
  have h := blockA_goeBlocks_isHermitian (m := m) (M := M) σ 0 (Pi.single k 1)
  have e : goeDir m M σ k = blockA m M σ 0 (goeBlocks m M (Pi.single k 1)) := by
    rw [blockA_eq_sub, zero_smul, sub_zero]; rfl
  rw [e]; exact h

/-- `A(ζ + s e_k) = A(ζ) + s ∂A/∂ζ_k` (the block matrix is affine in `ζ`). -/
theorem blockA_goeBlocks_add_smul_single (σ t : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ)
    (k : Fin M × Fin m × Fin m) (s : ℝ) :
    blockA m M σ t (goeBlocks m M (ζ + s • Pi.single k 1)) =
      blockA m M σ t (goeBlocks m M ζ) + s • goeDir m M σ k := by
  rw [blockA_eq_sub, blockA_eq_sub, goeBlocks_add_smul, goeDir]
  ext x y
  simp only [blockDiagM, of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs
  · rw [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · ring

theorem continuous_blockA_goeBlocks (σ t : ℝ) :
    Continuous fun ζ : Fin M × Fin m × Fin m → ℝ => blockA m M σ t (goeBlocks m M ζ) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [blockA, goeBlocks, of_apply]
  split_ifs <;> fun_prop

/-- The resolvent `G(ζ) = (z − A(ζ))⁻¹` of the GOE block matrix. -/
def resolvGOE (m M : ℕ) (σ t : ℝ) (z : ℂ) (ζ : Fin M × Fin m × Fin m → ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  resolv (blockA m M σ t (goeBlocks m M ζ)) z

theorem continuous_resolvGOE_apply (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (x y : Fin M × Fin m) :
    Continuous fun ζ => resolvGOE m M σ t z ζ x y :=
  continuous_resolv_apply (continuous_blockA_goeBlocks σ t) (blockA_goeBlocks_isHermitian σ t) hz x y

theorem norm_resolvGOE_apply_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (ζ : Fin M × Fin m × Fin m → ℝ)
    (x y : Fin M × Fin m) : ‖resolvGOE m M σ t z ζ x y‖ ≤ 1 / z.im :=
  norm_resolv_apply_le (blockA_goeBlocks_isHermitian σ t ζ) hz x y

/-- Derivative of `G(ζ)` along the coordinate `ζ_k`: `∂_k G = G (∂A/∂ζ_k) G`. -/
theorem hasDerivAt_resolvGOE_apply (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) (k : Fin M × Fin m × Fin m) (x y : Fin M × Fin m) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => resolvGOE m M σ t z (ζ + s • Pi.single k 1) x y)
      ((resolvGOE m M σ t z (ζ + s₀ • Pi.single k 1) * (goeDir m M σ k).map ((↑) : ℝ → ℂ) *
        resolvGOE m M σ t z (ζ + s₀ • Pi.single k 1)) x y) s₀ := by
  simp only [resolvGOE, blockA_goeBlocks_add_smul_single]
  exact hasDerivAt_resolv_apply (blockA_goeBlocks_isHermitian σ t ζ) (goeDir_isHermitian σ k) hz
    x y s₀

end Block

end LFPPSmallDisorder
