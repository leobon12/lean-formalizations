import SmallParameterAllDim.G.Lower.Tube
import SmallParameterAllDim.G.Lower.CMHom
import HigherDimLQGMetric.LogEnergy.QuantDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The bending drift and its Cameron–Martin bound, G (9.4) (packet G2-P9f of `planning/PLAN-G.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §9, proof of Proposition 9.1, Step 2 (p. 28):
for transverse `b` with `|b| ≤ 1` and `0 < R ≤ R_d`,
`g_{b,R}(s, y) = Q η(s) χ(y/R) log σ_{ψ_{Rb}}(s, y)` and (9.4)
`sup_{|b|≤1} ‖f_{b,R}‖_{H_d} ≤ C_d Q R^{3/2}`, `‖f_{b,R} − f_{b',R}‖_{H_d} ≤ C_d Q R^{3/2} |b − b'|`.

In Lean (flaw F9.5 of `blueprint/G2.md`) the Cameron–Martin norm is the dual bound
`HigherDimLQGMetric.IsCMBounded F C` (`|∫ F φ| ≤ C logNorm φ` on mean-zero tests), which ignores additive constants,
so the pinned `f_{b,R} = g_{b,R} − ⟨g_{b,R}, σ_d⟩` is replaced by `g_{b,R}` itself. Main results:

* `bendDrift Q R b` (`= g_{b,R}`), `bendDriftC` (as `C(ℝ^d, ℝ)`); `contDiff_bendDrift`, `hasCompactSupport_bendDrift`,
  `tsupport_bendDrift_subset` (in the box `cutBox d R = {|s − 1/2| ≤ 1, |y| ≤ 400R}`), `bendDrift_zero`;
* `bendDrift_eq_log`: on `U_R = slabU d 200 R` (the slab of `G/Lower/Tube.lean`),
  `g_{b,R} = Q log σ_{ψ_{Rb}}` (`bendPsiScale`), i.e. the conformal coordinate drift;
* **`bendDrift_isCMBounded`** (9.4): `∃ C > 0, ∀ Q ≥ 0, ∀ 0 < R ≤ 1/1000, ∀ b b'` transverse in the unit ball,
  `IsCMBounded g_{b,R} (C Q R^{3/2})` and `IsCMBounded (g_{b,R} − g_{b',R}) (C Q R^{3/2} |b − b'|)`.

Route (G2-P9e's SIMPLER note: real-space scaling instead of G's transverse Fourier change of variables, valid in every d).
1. `σ_{ψ_u}⁻¹ = P_u` is the quadratic polynomial `bendP u` (`bendPsiScale_inv_eq_bendP`, from G2-P9a′'s
   `bendDen_neg_bendA_symm`); on the open region `O_R ⊇ S_R` one has `|P_u − P_{u'}| ≤ C R|u − u'|`,
   `‖D(P_u − P_{u'})‖ ≤ C|u − u'|`, `‖D²(P_u − P_{u'})‖ ≤ C R|u − u'|` and `‖D^i P_u‖ ≤ 1` (`i ≥ 1`).
2. `log P_u − log P_{u'} = log(1 + E)`, `E = (P_u − P_{u'})/P_{u'}`, and with `a = R|u − u'|`,
   `log(1 + E) = a · φ_a(E/a)`, `φ_a(w) = a⁻¹ log(1 + a w)`, whose derivatives of order `≥ 1` are bounded uniformly in
   `a ≤ 1`. Faà di Bruno (`norm_iteratedFDeriv_comp_le`) then gives the **key estimate**
   `‖D^j(log P_u − log P_{u'})‖ ≤ C · R|u − u'| · R^{-j}` (`exists_bendLog_sub_bound`); `log` and `1/t` are replaced by
   smooth substitutes `slog`, `sinv` that agree with them on `[1/2, ∞)`.
3. The cutoff `η(s) χ(y/R)` has `‖D^i‖ ≤ C R^{-i}` (`exists_bendCut_deriv_bound`); by Leibniz, with `u = Rb`,
   `|g_{b,R} − g_{b',R}| ≤ M R²` and `‖D^{2d}(g_{b,R} − g_{b',R})‖ ≤ M R² R^{-2d}`, `M = C Q |b − b'|`.
4. `exists_isCMBounded_of_deriv_bound`: G2-P9e's homogeneous bound `isCMBounded_homogeneous` with `m = d`
   (`θ = 1/4`), `‖Δ^d F‖ ≤ d^d ‖D^{2d} F‖` (`HigherDimLQGMetric.iterLap_compactComplexSchwartz_norm_le`) and
   `|S_R| ≤ 2 (800R)^{d−1}` (`volume_cutBox_le`) give `IsCMBounded F (K₀ M R^{(d−1)/2 + 2 − d/2}) = (K₀ M R^{3/2})`.
   The sup bound is the Lipschitz bound with `b' = 0` (`g_{0,R} = 0`).

Dimension: only `1 ≤ d` is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal Nat

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)
open HigherDimLQGMetric

variable {d : ℕ}

section Generic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_affine_le (v : F) (L : E →L[ℝ] F) (x : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y => v + L y) x‖ ≤ if i = 1 then ‖L‖ else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (fun y => v + L y) = fun _ => L := by
    funext y
    exact ((L.hasFDerivAt).const_add v).fderiv
  rw [hfd]
  rcases j with _ | j
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem smooth_le (i : ℕ) : ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

theorem exists_bound_iteratedFDeriv_of_compact {f : E → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (smooth_le 0)).bounded_above_of_compact_support
      (hc.iteratedFDeriv 0)
    refine ⟨max C 0, le_max_right _ _, fun i hi x => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hC x).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ :=
      (hf.continuous_iteratedFDeriv (smooth_le (n + 1))).bounded_above_of_compact_support
        (hc.iteratedFDeriv (n + 1))
    refine ⟨max C C', hC0.trans (le_max_left _ _), fun i hi x => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (hC i (by omega) x).trans (le_max_left _ _)
    · obtain rfl : i = n + 1 := by omega
      exact (hC' x).trans (le_max_right _ _)

theorem exists_bound_iteratedFDeriv_on {f : E → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (smooth_le 0)).continuousOn
    refine ⟨max C 0, le_max_right _ _, fun i hi x hx => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hC x hx).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (smooth_le (n + 1))).continuousOn
    refine ⟨max C C', hC0.trans (le_max_left _ _), fun i hi x hx => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (hC i (by omega) x hx).trans (le_max_left _ _)
    · obtain rfl : i = n + 1 := by omega
      exact (hC' x hx).trans (le_max_right _ _)

/-- composition with a continuous linear map on the right: `‖D^i (f ∘ L)‖ ≤ ‖D^i f‖ ‖L‖^i` -/
theorem norm_iteratedFDeriv_comp_clm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (L : G →L[ℝ] E) (x : G) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
  rw [L.iteratedFDeriv_comp_right hf x (smooth_le i)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

end Generic

/-! ## quadratics -/

/-- the real inner product as a continuous bilinear map -/
def innerR (d : ℕ) : Rd d →L[ℝ] Rd d →L[ℝ] ℝ := innerSL ℝ (E := Rd d)

theorem innerR_apply (x y : Rd d) : innerR d x y = ⟪x, y⟫ := rfl

theorem norm_innerR_le : ‖innerR d‖ ≤ 1 := norm_innerSL_le (𝕜 := ℝ) (E := Rd d)

def quadF (a : ℝ) (V : Rd d) (c : ℝ) (x : Rd d) : ℝ := a + ⟪V, x⟫ + c * ‖x‖ ^ 2

theorem contDiff_quadF (a : ℝ) (V : Rd d) (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (quadF a V c) :=
  (contDiff_const.add (innerSL ℝ V).contDiff).add (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem fderiv_quadF (a : ℝ) (V : Rd d) (c : ℝ) :
    fderiv ℝ (quadF a V c) = fun x => innerSL ℝ V + ((2 * c) • (innerR d)) x := by
  funext x
  have h1 : HasFDerivAt (fun y : Rd d => ⟪V, y⟫) (innerSL ℝ V) x := (innerSL ℝ V).hasFDerivAt
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h3 := (h1.const_add a).add (h2.const_mul c)
  rw [show quadF a V c = ((fun x => a + ⟪V, x⟫) + fun y => c * ‖y‖ ^ 2) from rfl, h3.fderiv]
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    innerR_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem norm_iteratedFDeriv_quadF_le (a : ℝ) (V : Rd d) (c : ℝ) (x : Rd d) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (quadF a V c) x‖ ≤
      if i = 1 then ‖V‖ + 2 * |c| * ‖x‖ else if i = 2 then 2 * |c| else 0 := by
  have hL : ‖(2 * c) • (innerR d)‖ ≤ 2 * |c| := by
    refine (ContinuousLinearMap.opNorm_smul_le (2 * c) (innerR d)).trans ?_
    have := norm_innerR_le (d := d)
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [abs_nonneg c, norm_nonneg (innerR d)]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, fderiv_quadF]
  rcases j with _ | j
  · simp only [norm_iteratedFDeriv_zero, zero_add, ite_true]
    refine (norm_add_le _ _).trans ?_
    rw [innerSL_apply_norm]
    have := ((2 * c) • (innerR d)).le_opNorm x
    nlinarith [norm_nonneg x]
  · have h := norm_iteratedFDeriv_affine_le (innerSL ℝ V)
      ((2 * c) • (innerR d)) x (i := j + 1) (by omega)
    rcases j with _ | j
    · simp only [ite_true] at h ⊢
      simpa using h.trans hL
    · simp only [show j + 1 + 1 ≠ 1 by omega, ite_false] at h
      simp only [show j + 1 + 1 + 1 ≠ 1 by omega, show j + 1 + 1 + 1 ≠ 2 by omega, ite_false]
      exact h


/-! ## smooth substitutes for `log` and `t ↦ 1/t` -/

/-- `m(t) = 1/4 + (t − 1/4) s(4t − 1)` (`s` = `Real.smoothTransition`): smooth, `≥ 1/4`, `= t` for `t ≥ 1/2` -/
def bendM (t : ℝ) : ℝ := 1 / 4 + (t - 1 / 4) * Real.smoothTransition (4 * t - 1)

theorem bendM_eq {t : ℝ} (ht : 1 / 2 ≤ t) : bendM t = t := by
  rw [bendM, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem quarter_le_bendM (t : ℝ) : 1 / 4 ≤ bendM t := by
  rcases le_total t (1 / 4) with h | h
  · rw [bendM, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have := Real.smoothTransition.nonneg (4 * t - 1); unfold bendM; nlinarith

theorem bendM_ne_zero (t : ℝ) : bendM t ≠ 0 := by linarith [quarter_le_bendM t]

theorem contDiff_bendM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bendM :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- a smooth function equal to `log` on `[1/2, ∞)` -/
def slog (t : ℝ) : ℝ := Real.log (bendM t)

/-- a smooth function equal to `t ↦ 1/t` on `[1/2, ∞)` -/
def sinv (t : ℝ) : ℝ := (bendM t)⁻¹

theorem slog_eq {t : ℝ} (ht : 1 / 2 ≤ t) : slog t = Real.log t := by rw [slog, bendM_eq ht]

theorem sinv_eq {t : ℝ} (ht : 1 / 2 ≤ t) : sinv t = t⁻¹ := by rw [sinv, bendM_eq ht]

theorem contDiff_slog : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) slog :=
  contDiff_bendM.log bendM_ne_zero

theorem contDiff_sinv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sinv :=
  contDiff_bendM.inv bendM_ne_zero

theorem slog_one : slog 1 = 0 := by rw [slog_eq (by norm_num), Real.log_one]

/-- `|log x| ≤ 4 |x − 1|` for `x ≥ 1/4` -/
theorem abs_log_le_four_mul {x : ℝ} (hx : 1 / 4 ≤ x) : |Real.log x| ≤ 4 * |x - 1| := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have h2 : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx0
  rw [abs_le]
  constructor
  · rcases le_total 1 x with h | h
    · have : 0 ≤ Real.log x := Real.log_nonneg h
      have : 0 ≤ |x - 1| := abs_nonneg _
      linarith
    · have hinv : x⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ hx0 (by norm_num)]
        linarith
      have hxx : 1 - x⁻¹ = -(1 - x) * x⁻¹ := by field_simp; ring
      rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      have : -(1 - x) * x⁻¹ ≥ -(1 - x) * 4 := by
        have : 0 ≤ 1 - x := by linarith
        nlinarith
      linarith
  · have : x - 1 ≤ |x - 1| := le_abs_self _
    have : 0 ≤ |x - 1| := abs_nonneg _
    linarith

/-! ## the cutoff `η(s) χ(y/R)` -/

/-- the horizontal cutoff `η`: `1` on `[−1/4, 5/4]`, support `[−1/2, 3/2]` -/
def driftEta : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩

/-- the transverse cutoff `χ`: `1` on `B̄(0, 200)`, support `B̄(0, 400)` -/
def driftChi (d : ℕ) : ContDiffBump (0 : Rd d) := ⟨200, 400, by norm_num, by norm_num⟩

/-- `x ↦ s = ⟪e₁, x⟫` as a continuous linear map -/
def horizL (d : ℕ) : Rd d →L[ℝ] ℝ := innerSL ℝ (e₁ d)

/-- `x ↦ y = x − s e₁` as a continuous linear map -/
def transvL (d : ℕ) : Rd d →L[ℝ] Rd d :=
  ContinuousLinearMap.id ℝ (Rd d) - (horizL d).smulRight (e₁ d)

theorem horizL_apply (x : Rd d) : horizL d x = horiz x := rfl

theorem transvL_apply (x : Rd d) : transvL d x = transv x := rfl

theorem norm_horizL_le (hd : 0 < d) : ‖horizL d‖ ≤ 1 := by
  rw [horizL, innerSL_apply_norm, HigherDimLFPP.Lower.norm_e₁ hd]

theorem norm_transvL_le (hd : 0 < d) : ‖transvL d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [transvL_apply, one_mul]; exact HigherDimLFPP.Lower.norm_transv_le hd x

/-- the cutoff `η(s) χ(y/R)` of G p. 28 -/
def bendCut (R : ℝ) (x : Rd d) : ℝ := driftEta (horiz x) * driftChi d (R⁻¹ • transv x)

theorem bendCut_eq_mul (R : ℝ) :
    bendCut (d := d) R = fun x => (driftEta ∘ horizL d) x * (driftChi d ∘ (R⁻¹ • transvL d)) x :=
  rfl

theorem contDiff_bendCut (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bendCut (d := d) R) := by
  rw [bendCut_eq_mul]
  exact (driftEta.contDiff.comp (horizL d).contDiff).mul
    ((driftChi d).contDiff.comp (R⁻¹ • transvL d).contDiff)

theorem bendCut_nonneg (R : ℝ) (x : Rd d) : 0 ≤ bendCut R x :=
  mul_nonneg driftEta.nonneg (driftChi d).nonneg

theorem bendCut_le_one (R : ℝ) (x : Rd d) : bendCut R x ≤ 1 := by
  have h1 : driftEta (horiz x) ≤ 1 := driftEta.le_one
  have h2 : driftChi d (R⁻¹ • transv x) ≤ 1 := (driftChi d).le_one
  have h3 : 0 ≤ driftChi d (R⁻¹ • transv x) := (driftChi d).nonneg
  have h4 : 0 ≤ driftEta (horiz x) := driftEta.nonneg
  unfold bendCut; nlinarith

/-- the closed box `S_R = {|s − 1/2| ≤ 1, |y| ≤ 400 R}` containing the support of the cutoff -/
def cutBox (d : ℕ) (R : ℝ) : Set (Rd d) := {x | |horiz x - 1 / 2| ≤ 1 ∧ ‖transv x‖ ≤ 400 * R}

theorem isClosed_cutBox (d : ℕ) (R : ℝ) : IsClosed (cutBox d R) := by
  have hh : Continuous (fun x : Rd d => horiz x) := (horizL d).continuous
  have ht : Continuous (fun x : Rd d => transv x) := (transvL d).continuous
  exact (isClosed_le ((hh.sub continuous_const).abs) continuous_const).inter
    (isClosed_le ht.norm continuous_const)

theorem tsupport_bendCut_subset {R : ℝ} (hR : 0 < R) :
    tsupport (bendCut (d := d) R) ⊆ cutBox d R := by
  refine closure_minimal (fun x hx => ?_) (isClosed_cutBox d R)
  have h1 : driftEta (horiz x) ≠ 0 := left_ne_zero_of_mul hx
  have h2 : driftChi d (R⁻¹ • transv x) ≠ 0 := right_ne_zero_of_mul hx
  have h1' : horiz x ∈ Function.support driftEta := h1
  have h2' : R⁻¹ • transv x ∈ Function.support (driftChi d) := h2
  rw [driftEta.support_eq, Metric.mem_ball, Real.dist_eq] at h1'
  rw [(driftChi d).support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR] at h2'
  refine ⟨h1'.le, ?_⟩
  have h3 : ‖transv x‖ < 400 * R := by
    have := (inv_mul_lt_iff₀ hR).1 h2'
    simpa [driftChi, mul_comm] using this
  exact h3.le

theorem bendCut_eq_one {R : ℝ} (hR : 0 < R) {x : Rd d} (hx : x ∈ slabU d 200 R) : bendCut R x = 1 := by
  obtain ⟨h1, h2, h3⟩ := hx
  rw [bendCut, driftEta.one_of_mem_closedBall, (driftChi d).one_of_mem_closedBall, one_mul]
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    show R⁻¹ * ‖transv x‖ ≤ 200
    rw [inv_mul_le_iff₀ hR]; linarith
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -(3 / 4 : ℝ) ≤ horiz x - 1 / 2 ∧ horiz x - 1 / 2 ≤ 3 / 4
    constructor <;> linarith

/-- the derivative bounds of the cutoff: `‖D^i (η(s) χ(y/R))‖ ≤ C R^{-i}` -/
theorem exists_bendCut_deriv_bound (hd : 0 < d) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ i ≤ n, ∀ x : Rd d,
      ‖iteratedFDeriv ℝ i (bendCut (d := d) R) x‖ ≤ C * (R⁻¹) ^ i := by
  obtain ⟨Cη, hCη0, hCη⟩ :=
    exists_bound_iteratedFDeriv_of_compact driftEta.contDiff driftEta.hasCompactSupport n
  obtain ⟨Cχ, hCχ0, hCχ⟩ :=
    exists_bound_iteratedFDeriv_of_compact (driftChi d).contDiff (driftChi d).hasCompactSupport n
  refine ⟨2 ^ n * (Cη * Cχ), by positivity, fun R hR hR1 i hi x => ?_⟩
  have hRi : 1 ≤ R⁻¹ := (one_le_inv₀ hR).2 hR1
  have hL : ‖R⁻¹ • transvL d‖ ≤ R⁻¹ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    have := norm_transvL_le hd
    nlinarith [inv_pos.2 hR]
  rw [bendCut_eq_mul]
  refine (norm_iteratedFDeriv_mul_le (driftEta.contDiff.comp (horizL d).contDiff)
    ((driftChi d).contDiff.comp (R⁻¹ • transvL d).contDiff) x (smooth_le i)).trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (driftEta ∘ horizL d) x‖ *
      ‖iteratedFDeriv ℝ (i - j) (driftChi d ∘ (R⁻¹ • transvL d)) x‖ ≤
      (i.choose j : ℝ) * (Cη * Cχ * (R⁻¹) ^ i) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : ‖iteratedFDeriv ℝ j (driftEta ∘ horizL d) x‖ ≤ Cη := by
      refine (norm_iteratedFDeriv_comp_clm_le driftEta.contDiff _ x j).trans ?_
      have := hCη j (by omega) (horizL d x)
      have h2 : ‖horizL d‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_horizL_le hd)
      calc _ ≤ Cη * 1 := mul_le_mul this h2 (by positivity) hCη0
        _ = Cη := mul_one _
    have h2 : ‖iteratedFDeriv ℝ (i - j) (driftChi d ∘ (R⁻¹ • transvL d)) x‖ ≤ Cχ * (R⁻¹) ^ i := by
      refine (norm_iteratedFDeriv_comp_clm_le (driftChi d).contDiff _ x (i - j)).trans ?_
      have := hCχ (i - j) (by omega) ((R⁻¹ • transvL d) x)
      have h3 : ‖R⁻¹ • transvL d‖ ^ (i - j) ≤ (R⁻¹) ^ i :=
        (pow_le_pow_left₀ (norm_nonneg _) hL _).trans (pow_le_pow_right₀ hRi (by omega))
      exact mul_le_mul this h3 (by positivity) hCχ0
    have hc : (0 : ℝ) ≤ i.choose j := by positivity
    calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (driftEta ∘ horizL d) x‖ *
          ‖iteratedFDeriv ℝ (i - j) (driftChi d ∘ (R⁻¹ • transvL d)) x‖
        ≤ (i.choose j : ℝ) * Cη * (Cχ * (R⁻¹) ^ i) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  push_cast
  have h0 : 0 ≤ Cη * Cχ * (R⁻¹) ^ i := by positivity
  calc (2 : ℝ) ^ i * (Cη * Cχ * (R⁻¹) ^ i) ≤ 2 ^ n * (Cη * Cχ * (R⁻¹) ^ i) := by gcongr
    _ = _ := by ring


/-! ## the polynomial `P_u = σ_{ψ_u}⁻¹` -/

/-- `P_u(x) = σ_{ψ_u}(x)⁻¹ = 1 + κ_u (8⟪x,u⟫ + 16|u|²(|x|² − s))` (G p. 28; `bendPsiScale_inv_eq_bendP`) -/
def bendP (u x : Rd d) : ℝ :=
  1 + bendKappa u * (8 * ⟪x, u⟫ + 16 * ‖u‖ ^ 2 * (‖x‖ ^ 2 - ⟪x, e₁ d⟫))

theorem bendPsiScale_inv_eq_bendP (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    (bendPsiScale u x)⁻¹ = bendP u x := by
  rw [bendPsiScale, inv_inv, bendDen_neg_bendA_symm hd hu, bendP]

/-- the linear coefficient of `P_u` -/
def bendV (u : Rd d) : Rd d := (8 * bendKappa u) • u - (16 * bendKappa u * ‖u‖ ^ 2) • e₁ d

/-- the quadratic coefficient of `P_u` -/
def bendC (u : Rd d) : ℝ := 16 * bendKappa u * ‖u‖ ^ 2

theorem bendP_eq_quadF (u : Rd d) : bendP u = quadF 1 (bendV u) (bendC u) := by
  funext x
  simp only [bendP, quadF, bendV, bendC, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm x u, real_inner_comm x (e₁ d)]
  ring

theorem bendP_sub_eq_quadF (u u' : Rd d) :
    (fun x => bendP u x - bendP u' x) = quadF 0 (bendV u - bendV u') (bendC u - bendC u') := by
  funext x
  rw [bendP_eq_quadF, bendP_eq_quadF]
  simp only [quadF, inner_sub_left]
  ring

theorem bendKappa_zero : bendKappa (0 : Rd d) = 1 := by simp [bendKappa]

theorem bendP_zero (x : Rd d) : bendP 0 x = 1 := by simp [bendP]

theorem contDiff_bendP (u : Rd d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bendP u) := by
  rw [bendP_eq_quadF]; exact contDiff_quadF _ _ _

/-- the open region `O_R = {|s − 1/2| < 3/2, |y| < 500 R}` on which all bounds hold -/
def bendRegion (d : ℕ) (R : ℝ) : Set (Rd d) := {x | |horiz x - 1 / 2| < 3 / 2 ∧ ‖transv x‖ < 500 * R}

theorem isOpen_bendRegion (d : ℕ) (R : ℝ) : IsOpen (bendRegion d R) := by
  have hh : Continuous (fun x : Rd d => horiz x) := (horizL d).continuous
  have ht : Continuous (fun x : Rd d => transv x) := (transvL d).continuous
  exact (isOpen_lt ((hh.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ht.norm continuous_const)

theorem cutBox_subset_bendRegion {R : ℝ} (hR : 0 < R) : cutBox d R ⊆ bendRegion d R :=
  fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem inner_eq_inner_transv {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) : ⟪x, u⟫ = ⟪transv x, u⟫ := by
  rw [HigherDimLFPP.Lower.transv, inner_sub_left, inner_smul_left, real_inner_comm u (e₁ d), hu]
  simp

theorem norm_le_of_mem_bendRegion (hd : 0 < d) {R : ℝ} (hR : R ≤ 1 / 1000) {x : Rd d}
    (hx : x ∈ bendRegion d R) : ‖x‖ ≤ 3 ∧ |‖x‖ ^ 2 - horiz x| ≤ 7 := by
  obtain ⟨h1, h2⟩ := hx
  have hs : |horiz x| ≤ 2 := by
    rw [abs_lt] at h1; rw [abs_le]; constructor <;> linarith
  have hy : ‖transv x‖ ≤ 1 / 2 := by linarith
  have hx2 := HigherDimLFPP.Lower.norm_sq_eq_horiz_sq_add hd x
  have hsq : ‖x‖ ^ 2 ≤ 9 := by
    rw [hx2]
    have : horiz x ^ 2 ≤ 4 := by nlinarith [abs_nonneg (horiz x), sq_abs (horiz x)]
    nlinarith [norm_nonneg (transv x)]
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg x]
  · have hy2 : ‖transv x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (transv x)]
    rw [hx2, abs_le]
    rw [abs_le] at hs
    constructor <;> nlinarith [sq_nonneg (horiz x - 1 / 2), sq_nonneg ‖transv x‖]

theorem abs_sq_norm_sub_sq_norm_le {R : ℝ} {u u' : Rd d} (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R) :
    |‖u‖ ^ 2 - ‖u'‖ ^ 2| ≤ 2 * R * ‖u - u'‖ := by
  have h1 : |‖u‖ - ‖u'‖| ≤ ‖u - u'‖ := abs_norm_sub_norm_le u u'
  rw [show ‖u‖ ^ 2 - ‖u'‖ ^ 2 = (‖u‖ - ‖u'‖) * (‖u‖ + ‖u'‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖u'‖)]
  have : ‖u‖ + ‖u'‖ ≤ 2 * R := by linarith
  calc |‖u‖ - ‖u'‖| * (‖u‖ + ‖u'‖) ≤ ‖u - u'‖ * (2 * R) :=
        mul_le_mul h1 this (by positivity) (norm_nonneg _)
    _ = _ := by ring

theorem abs_bendKappa_sub_le {R : ℝ} {u u' : Rd d} (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R) :
    |bendKappa u - bendKappa u'| ≤ 8 * R * ‖u - u'‖ := by
  have hk : bendKappa u - bendKappa u' = 4 * (‖u'‖ ^ 2 - ‖u‖ ^ 2) * bendKappa u * bendKappa u' := by
    unfold bendKappa
    have h1 := (one_add_four_pos u).ne'
    have h2 := (one_add_four_pos u').ne'
    field_simp
    ring
  have hn := abs_sq_norm_sub_sq_norm_le hu hu'
  rw [abs_sub_comm] at hn
  have hk1 := bendKappa_le_one u
  have hk2 := bendKappa_le_one u'
  have hk1' := (bendKappa_pos u).le
  have hk2' := (bendKappa_pos u').le
  rw [hk, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk1', abs_of_nonneg hk2']
  norm_num
  have h0 : 0 ≤ |‖u'‖ ^ 2 - ‖u‖ ^ 2| := abs_nonneg _
  calc 4 * |‖u'‖ ^ 2 - ‖u‖ ^ 2| * bendKappa u * bendKappa u'
      ≤ 4 * |‖u'‖ ^ 2 - ‖u‖ ^ 2| * 1 * 1 := by gcongr
    _ ≤ 8 * R * ‖u - u'‖ := by
        have : ‖u' - u‖ = ‖u - u'‖ := norm_sub_rev _ _
        linarith

theorem norm_kappa_smul_sub_le {R : ℝ} (hR : R ≤ 1 / 1000) {u u' : Rd d} (hu : ‖u‖ ≤ R)
    (hu' : ‖u'‖ ≤ R) : ‖bendKappa u • u - bendKappa u' • u'‖ ≤ 2 * ‖u - u'‖ := by
  have he : bendKappa u • u - bendKappa u' • u' =
      bendKappa u • (u - u') + (bendKappa u - bendKappa u') • u' := by
    rw [smul_sub, sub_smul]; abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (bendKappa_pos u)]
  have h1 := abs_bendKappa_sub_le hu hu'
  have hk := bendKappa_le_one u
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  have h2 : |bendKappa u - bendKappa u'| * ‖u'‖ ≤ 8 * R * ‖u - u'‖ * R :=
    mul_le_mul h1 hu' (norm_nonneg _) (by positivity)
  have h3 : bendKappa u * ‖u - u'‖ ≤ ‖u - u'‖ := by nlinarith [norm_nonneg (u - u')]
  have h4 : 8 * R * ‖u - u'‖ * R ≤ ‖u - u'‖ := by
    have : 8 * R * R ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (u - u')]
  linarith

theorem abs_bendC_sub_le {R : ℝ} (hR : R ≤ 1 / 1000) {u u' : Rd d} (hu : ‖u‖ ≤ R)
    (hu' : ‖u'‖ ≤ R) : |bendC u - bendC u'| ≤ 48 * R * ‖u - u'‖ := by
  have he : bendC u - bendC u' =
      16 * (bendKappa u * (‖u‖ ^ 2 - ‖u'‖ ^ 2) + (bendKappa u - bendKappa u') * ‖u'‖ ^ 2) := by
    unfold bendC; ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have h1 := abs_bendKappa_sub_le hu hu'
  have h2 := abs_sq_norm_sub_sq_norm_le hu hu'
  have hk := bendKappa_le_one u
  have hk0 := (bendKappa_pos u).le
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  have hu2 : ‖u'‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
  have ha : |bendKappa u * (‖u‖ ^ 2 - ‖u'‖ ^ 2)| ≤ 2 * R * ‖u - u'‖ := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc bendKappa u * |‖u‖ ^ 2 - ‖u'‖ ^ 2| ≤ 1 * (2 * R * ‖u - u'‖) :=
          mul_le_mul hk h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hb : |(bendKappa u - bendKappa u') * ‖u'‖ ^ 2| ≤ 8 * R * ‖u - u'‖ * R ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u'‖ ^ 2)]
    exact mul_le_mul h1 hu2 (by positivity) (by positivity)
  have hc := abs_add_le (bendKappa u * (‖u‖ ^ 2 - ‖u'‖ ^ 2)) ((bendKappa u - bendKappa u') * ‖u'‖ ^ 2)
  have hR2 : R ^ 2 ≤ 1 / 8 := by nlinarith
  have : 8 * R * ‖u - u'‖ * R ^ 2 ≤ R * ‖u - u'‖ := by
    have h0 : 0 ≤ R * ‖u - u'‖ := by positivity
    nlinarith
  linarith

theorem norm_bendV_sub_le {R : ℝ} (hd : 0 < d) (hR : R ≤ 1 / 1000) {u u' : Rd d} (hu : ‖u‖ ≤ R)
    (hu' : ‖u'‖ ≤ R) : ‖bendV u - bendV u'‖ ≤ 17 * ‖u - u'‖ := by
  have he : bendV u - bendV u' = (8 : ℝ) • (bendKappa u • u - bendKappa u' • u') -
      (bendC u - bendC u') • e₁ d := by
    simp only [bendV, bendC, smul_sub, sub_smul, smul_smul]
    ring_nf
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 8), mul_one]
  have h1 := norm_kappa_smul_sub_le hR hu hu'
  have h2 := abs_bendC_sub_le hR hu hu'
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  nlinarith [norm_nonneg (u - u')]

theorem norm_bendV_le {R : ℝ} (hd : 0 < d) (hR : R ≤ 1 / 1000) {u : Rd d} (hu : ‖u‖ ≤ R) :
    ‖bendV u‖ ≤ 17 * R := by
  have h := norm_bendV_sub_le hd hR hu (u' := 0) (by simp; linarith [norm_nonneg u])
  have h0 : bendV (0 : Rd d) = 0 := by simp [bendV]
  rw [h0, sub_zero, sub_zero] at h
  nlinarith

theorem abs_bendC_le {R : ℝ} (hR : R ≤ 1 / 1000) {u : Rd d} (hu : ‖u‖ ≤ R) :
    |bendC u| ≤ 48 * R * R := by
  have h := abs_bendC_sub_le hR hu (u' := 0) (by simp; linarith [norm_nonneg u])
  have h0 : bendC (0 : Rd d) = 0 := by simp [bendC]
  rw [h0, sub_zero, sub_zero] at h
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
  calc |bendC u| ≤ 48 * R * ‖u‖ := h
    _ ≤ 48 * R * R := by gcongr

/-- value bound for the difference: `|P_u(x) − P_{u'}(x)| ≤ 8400 R |u − u'|` on `O_R` -/
theorem abs_bendP_sub_le (hd : 0 < d) {R : ℝ} (hR : R ≤ 1 / 1000) {u u' : Rd d}
    (hu : ⟪u, e₁ d⟫ = 0) (hu' : ⟪u', e₁ d⟫ = 0) (huR : ‖u‖ ≤ R) (hu'R : ‖u'‖ ≤ R) {x : Rd d}
    (hx : x ∈ bendRegion d R) : |bendP u x - bendP u' x| ≤ 8400 * R * ‖u - u'‖ := by
  set W := bendKappa u • u - bendKappa u' • u' with hW
  have hWe : ⟪W, e₁ d⟫ = 0 := by
    rw [hW, inner_sub_left, inner_smul_left, inner_smul_left, hu, hu']; simp
  have he : bendP u x - bendP u' x =
      8 * ⟪transv x, W⟫ + (bendC u - bendC u') * (‖x‖ ^ 2 - horiz x) := by
    rw [← inner_eq_inner_transv hWe, hW]
    simp only [bendP, bendC, inner_sub_right, inner_smul_right, HigherDimLFPP.Lower.horiz,
      real_inner_comm (e₁ d) x]
    ring
  rw [he]
  have h1 := norm_kappa_smul_sub_le hR huR hu'R
  have h2 := abs_bendC_sub_le hR huR hu'R
  obtain ⟨_, hx7⟩ := norm_le_of_mem_bendRegion hd hR hx
  have hy : ‖transv x‖ ≤ 500 * R := hx.2.le
  have hR0 : 0 ≤ R := (norm_nonneg u).trans huR
  have hi : |⟪transv x, W⟫| ≤ 500 * R * (2 * ‖u - u'‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hy (hW ▸ h1) (norm_nonneg _) (by positivity))
  have hc : |(bendC u - bendC u') * (‖x‖ ^ 2 - horiz x)| ≤ 48 * R * ‖u - u'‖ * 7 := by
    rw [abs_mul]; exact mul_le_mul h2 hx7 (abs_nonneg _) (by positivity)
  calc |8 * ⟪transv x, W⟫ + (bendC u - bendC u') * (‖x‖ ^ 2 - horiz x)|
      ≤ |8 * ⟪transv x, W⟫| + |(bendC u - bendC u') * (‖x‖ ^ 2 - horiz x)| := abs_add_le _ _
    _ ≤ 8 * (500 * R * (2 * ‖u - u'‖)) + 48 * R * ‖u - u'‖ * 7 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; gcongr
    _ ≤ 8400 * R * ‖u - u'‖ := by nlinarith [norm_nonneg (u - u')]

theorem bendP_mem_Icc (hd : 0 < d) {R : ℝ} (hR : R ≤ 1 / 1000) {u : Rd d}
    (hu : ⟪u, e₁ d⟫ = 0) (huR : ‖u‖ ≤ R) {x : Rd d} (hx : x ∈ bendRegion d R) :
    bendP u x ∈ Icc (99 / 100 : ℝ) (101 / 100) := by
  have h := abs_bendP_sub_le hd hR hu (u' := 0) (by simp) huR (by simp; linarith [norm_nonneg u]) hx
  rw [bendP_zero, sub_zero] at h
  have hR0 : 0 ≤ R := (norm_nonneg u).trans huR
  have : 8400 * R * ‖u‖ ≤ 1 / 100 := by nlinarith [norm_nonneg u]
  rw [abs_le] at h
  constructor <;> linarith

/-- derivative bounds for the difference: `‖D^i (P_u − P_{u'})(x)‖ ≤ 8400 R|u − u'| R^{-i}` on `O_R` -/
theorem norm_iteratedFDeriv_bendP_sub_le (hd : 0 < d) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000)
    {u u' : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu' : ⟪u', e₁ d⟫ = 0) (huR : ‖u‖ ≤ R) (hu'R : ‖u'‖ ≤ R)
    {x : Rd d} (hx : x ∈ bendRegion d R) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => bendP u y - bendP u' y) x‖ ≤
      8400 * (R * ‖u - u'‖) * (R⁻¹) ^ i := by
  have hRi : 1 ≤ R⁻¹ := (one_le_inv₀ hR0).2 (by linarith)
  have hδ := norm_nonneg (u - u')
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
    have := abs_bendP_sub_le hd hR hu hu' huR hu'R hx
    linarith
  · rw [bendP_sub_eq_quadF]
    refine (norm_iteratedFDeriv_quadF_le _ _ _ x (by omega)).trans ?_
    have hV := norm_bendV_sub_le hd hR huR hu'R
    have hC := abs_bendC_sub_le hR huR hu'R
    obtain ⟨hx3, _⟩ := norm_le_of_mem_bendRegion hd hR hx
    have hpos : 0 ≤ 8400 * (R * ‖u - u'‖) * (R⁻¹) ^ (i + 1) := by positivity
    rcases i with _ | i
    · simp only [ite_true]
      rw [pow_one]
      have hRR : R * ‖u - u'‖ * R⁻¹ = ‖u - u'‖ := by field_simp
      have : 2 * |bendC u - bendC u'| * ‖x‖ ≤ 2 * (48 * R * ‖u - u'‖) * 3 := by
        gcongr
      calc ‖bendV u - bendV u'‖ + 2 * |bendC u - bendC u'| * ‖x‖
          ≤ 17 * ‖u - u'‖ + 2 * (48 * R * ‖u - u'‖) * 3 := by linarith
        _ ≤ 8400 * ‖u - u'‖ := by nlinarith
        _ = 8400 * (R * ‖u - u'‖) * R⁻¹ := by rw [mul_assoc, hRR]
    · rcases i with _ | i
      · simp only [show (0 + 1 + 1 : ℕ) ≠ 1 by omega, ite_false, ite_true]
        have h1 : (1 : ℝ) ≤ (R⁻¹) ^ (0 + 1 + 1) := one_le_pow₀ hRi
        have h2 : 2 * |bendC u - bendC u'| ≤ 8400 * (R * ‖u - u'‖) := by nlinarith
        calc 2 * |bendC u - bendC u'| ≤ 8400 * (R * ‖u - u'‖) * 1 := by linarith
          _ ≤ _ := by gcongr
      · simp only [show i + 1 + 1 + 1 ≠ 1 by omega, show i + 1 + 1 + 1 ≠ 2 by omega, ite_false]
        exact hpos

/-- derivative bounds for one polynomial: `‖D^i P_u(x)‖ ≤ 1` for `i ≥ 1` on `O_R` -/
theorem norm_iteratedFDeriv_bendP_le (hd : 0 < d) {R : ℝ} (hR : R ≤ 1 / 1000) {u : Rd d}
    (huR : ‖u‖ ≤ R) {x : Rd d} (hx : x ∈ bendRegion d R) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (bendP u) x‖ ≤ 1 := by
  rw [bendP_eq_quadF]
  refine (norm_iteratedFDeriv_quadF_le _ _ _ x hi).trans ?_
  have hV := norm_bendV_le hd hR huR
  have hC := abs_bendC_le hR huR
  obtain ⟨hx3, _⟩ := norm_le_of_mem_bendRegion hd hR hx
  have hR0 : 0 ≤ R := (norm_nonneg u).trans huR
  split_ifs
  · have : 2 * |bendC u| * ‖x‖ ≤ 2 * (48 * R * R) * 3 := by gcongr
    nlinarith
  · nlinarith
  · norm_num


/-! ## the difference of logarithms -/

theorem exists_sinv_comp_bound (hd : 0 < d) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, R ≤ 1 / 1000 → ∀ u : Rd d, ⟪u, e₁ d⟫ = 0 → ‖u‖ ≤ R →
      ∀ x ∈ bendRegion d R, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => sinv (bendP u y)) x‖ ≤ C := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_bound_iteratedFDeriv_on contDiff_sinv
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) n
  refine ⟨n ! * Cs, by positivity, fun R hR u hu huR x hx k hk => ?_⟩
  have hP := bendP_mem_Icc hd hR hu huR hx
  have hP' : bendP u x ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hP.1], by linarith [hP.2]⟩
  have h := norm_iteratedFDeriv_comp_le contDiff_sinv (contDiff_bendP u) (smooth_le k) x
    (C := Cs) (D := 1) (fun i hi => hCs i (by omega) _ hP')
    (fun i hi1 hik => by rw [one_pow]; exact norm_iteratedFDeriv_bendP_le hd hR huR hx hi1)
  rw [one_pow, mul_one] at h
  refine (show ‖iteratedFDeriv ℝ k (sinv ∘ bendP u) x‖ ≤ _ from h).trans ?_
  have : (k ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hk
  gcongr

theorem exists_scaledLog_deriv_bound (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ w : ℝ, 1 + a * w ∈ Icc (1 / 2 : ℝ) 2 →
      ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun w => a⁻¹ * slog (1 + a * w)) w‖ ≤ C := by
  obtain ⟨Cl, hCl0, hCl⟩ := exists_bound_iteratedFDeriv_on contDiff_slog
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) n
  refine ⟨n ! * Cl, by positivity, fun a ha ha1 w hw i hi1 hin => ?_⟩
  have haff : (fun w : ℝ => 1 + a * w) = fun w => (1 : ℝ) + (a • ContinuousLinearMap.id ℝ ℝ) w := by
    funext w; simp [smul_eq_mul]
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℝ => 1 + a * w) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hcomp : (fun w => a⁻¹ * slog (1 + a * w)) = fun w => a⁻¹ • (slog ∘ fun w => 1 + a * w) w := rfl
  rw [hcomp, iteratedFDeriv_const_smul_apply' ((contDiff_slog.comp hsm).of_le (smooth_le i)).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
  have hFdB := norm_iteratedFDeriv_comp_le contDiff_slog hsm (smooth_le i) w (C := Cl) (D := a)
    (fun k hk => hCl k (by omega) _ hw) (fun k hk1 hki => by
      rw [haff]
      refine (norm_iteratedFDeriv_affine_le _ _ w hk1).trans ?_
      split_ifs with h1
      · subst h1
        rw [pow_one]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos ha]
        have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
        nlinarith
      · positivity)
  have hai : a⁻¹ * a ^ i ≤ 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ, ← mul_assoc, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
    exact pow_le_one₀ ha.le ha1
  have : (i ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hin
  calc a⁻¹ * ‖iteratedFDeriv ℝ i (slog ∘ fun w => 1 + a * w) w‖ ≤ a⁻¹ * (i ! * Cl * a ^ i) := by
        gcongr
    _ = i ! * Cl * (a⁻¹ * a ^ i) := by ring
    _ ≤ i ! * Cl * 1 := by gcongr
    _ ≤ n ! * Cl := by rw [mul_one]; gcongr


/-- on `O_R`, `1 + (P_u − P_{u'}) / P_{u'} = P_u / P_{u'} ∈ [1/2, 2]` and the logarithms subtract -/
theorem bendP_ratio (hd : 0 < d) {R : ℝ} (hR : R ≤ 1 / 1000) {u u' : Rd d}
    (hu : ⟪u, e₁ d⟫ = 0) (hu' : ⟪u', e₁ d⟫ = 0) (huR : ‖u‖ ≤ R) (hu'R : ‖u'‖ ≤ R) {y : Rd d}
    (hy : y ∈ bendRegion d R) :
    1 + (bendP u y - bendP u' y) * sinv (bendP u' y) ∈ Icc (1 / 2 : ℝ) 2 ∧
      slog (bendP u y) - slog (bendP u' y) = slog (1 + (bendP u y - bendP u' y) * sinv (bendP u' y)) := by
  have h1 := bendP_mem_Icc hd hR hu huR hy
  have h2 := bendP_mem_Icc hd hR hu' hu'R hy
  have hp : 0 < bendP u' y := by linarith [h2.1]
  have hq : 0 < bendP u y := by linarith [h1.1]
  have he : 1 + (bendP u y - bendP u' y) * sinv (bendP u' y) = bendP u y / bendP u' y := by
    rw [sinv_eq (by linarith [h2.1])]; field_simp; ring
  have hI : bendP u y / bendP u' y ∈ Icc (1 / 2 : ℝ) 2 := by
    constructor
    · rw [le_div_iff₀ hp]; linarith [h1.1, h2.2]
    · rw [div_le_iff₀ hp]; linarith [h1.2, h2.1]
  rw [he]
  refine ⟨hI, ?_⟩
  rw [slog_eq (by linarith [h1.1]), slog_eq (by linarith [h2.1]), slog_eq hI.1,
    Real.log_div hq.ne' hp.ne']

/-- **The key estimate.** On `O_R`, for `|u|, |u'| ≤ R` transverse and `j ≤ n`:
`‖D^j (log P_u − log P_{u'})(x)‖ ≤ C · R|u − u'| · R^{-j}` (with `log` replaced by its smooth substitute `slog`). -/
theorem exists_bendLog_sub_bound (hd : 0 < d) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 1000 → ∀ u u' : Rd d, ⟪u, e₁ d⟫ = 0 → ⟪u', e₁ d⟫ = 0 →
      ‖u‖ ≤ R → ‖u'‖ ≤ R → ∀ x ∈ bendRegion d R, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun y => slog (bendP u y) - slog (bendP u' y)) x‖ ≤
        C * (R * ‖u - u'‖) * (R⁻¹) ^ j := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sinv_comp_bound hd n
  obtain ⟨Cφ1, hCφ10, hCφ1⟩ := exists_scaledLog_deriv_bound n
  set KE : ℝ := 2 ^ n * (8400 * Cs) with hKE
  have hKE0 : 0 ≤ KE := by positivity
  set K' : ℝ := max KE 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  set Cφ : ℝ := max (4 * KE) Cφ1 with hCφ
  have hCφ0 : 0 ≤ Cφ := le_max_of_le_right hCφ10
  refine ⟨n ! * Cφ * K' ^ n, by positivity, fun R hR0 hR u u' hu hu' huR hu'R x hx j hj => ?_⟩
  have hRi : 1 ≤ R⁻¹ := (one_le_inv₀ hR0).2 (by linarith)
  set a := R * ‖u - u'‖ with ha_def
  have ha0 : 0 ≤ a := by positivity
  rcases ha0.eq_or_lt with ha | ha
  · have huu : u = u' := by
      have h0 : ‖u - u'‖ = 0 := by
        rcases mul_eq_zero.1 ha.symm with h | h
        · exact absurd h hR0.ne'
        · exact h
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    subst huu
    simp only [sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  have ha1 : a ≤ 1 := by
    have : ‖u - u'‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    calc a = R * ‖u - u'‖ := rfl
      _ ≤ R * (2 * R) := by gcongr
      _ ≤ 1 := by nlinarith
  -- the quotient `E = (P_u − P_{u'}) / P_{u'}`
  set E : Rd d → ℝ := fun y => (bendP u y - bendP u' y) * sinv (bendP u' y) with hE
  have hEs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E :=
    ((contDiff_bendP u).sub (contDiff_bendP u')).mul (contDiff_sinv.comp (contDiff_bendP u'))
  have hEb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i E x‖ ≤ KE * a * (R⁻¹) ^ i := by
    intro i hi
    refine (norm_iteratedFDeriv_mul_le (f := fun y => bendP u y - bendP u' y)
      (g := fun y => sinv (bendP u' y)) ((contDiff_bendP u).sub (contDiff_bendP u'))
      (contDiff_sinv.comp (contDiff_bendP u')) x (smooth_le i)).trans ?_
    have hterm : ∀ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
        ‖iteratedFDeriv ℝ k (fun y => bendP u y - bendP u' y) x‖ *
        ‖iteratedFDeriv ℝ (i - k) (fun y => sinv (bendP u' y)) x‖ ≤
        (i.choose k : ℝ) * (8400 * a * (R⁻¹) ^ i * Cs) := by
      intro k hk
      have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h1 := norm_iteratedFDeriv_bendP_sub_le hd hR0 hR hu hu' huR hu'R hx k
      have h1' : 8400 * a * (R⁻¹) ^ k ≤ 8400 * a * (R⁻¹) ^ i := by
        gcongr
      have h2 := hCs R hR u' hu' hu'R x hx (i - k) (by omega)
      have hc : (0 : ℝ) ≤ i.choose k := by positivity
      calc (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun y => bendP u y - bendP u' y) x‖ *
            ‖iteratedFDeriv ℝ (i - k) (fun y => sinv (bendP u' y)) x‖
          ≤ (i.choose k : ℝ) * (8400 * a * (R⁻¹) ^ i) * Cs := by
            gcongr
            exact h1.trans h1'
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
    have h0 : 0 ≤ 8400 * a * (R⁻¹) ^ i * Cs := by positivity
    push_cast
    calc (2 : ℝ) ^ i * (8400 * a * (R⁻¹) ^ i * Cs) ≤ 2 ^ n * (8400 * a * (R⁻¹) ^ i * Cs) := by
          gcongr
      _ = KE * a * (R⁻¹) ^ i := by rw [hKE]; ring
  have hE0 : |E x| ≤ KE * a := by
    have := hEb 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at this
  obtain ⟨hEI, -⟩ := bendP_ratio hd hR hu hu' huR hu'R hx
  -- the rescaled function `v = E / a` and the scaled logarithm `φ`
  set v : Rd d → ℝ := fun y => a⁻¹ * E y with hv
  have hvs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v := contDiff_const.mul hEs
  set ph : ℝ → ℝ := fun w => a⁻¹ * slog (1 + a * w) with hph
  have hphs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ph :=
    contDiff_const.mul (contDiff_slog.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hav : ∀ y, a * v y = E y := fun y => by rw [hv]; field_simp
  have hvb : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i v x‖ ≤ (K' * R⁻¹) ^ i := by
    intro i hi1 hij
    rw [hv, show (fun y => a⁻¹ * E y) = fun y => a⁻¹ • E y from rfl,
      iteratedFDeriv_const_smul_apply' (hEs.of_le (smooth_le i)).contDiffAt, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
    have h1 := hEb i (by omega)
    have hKi : KE ≤ K' ^ i := (le_max_left _ _).trans (le_self_pow₀ hK'1 (by omega))
    calc a⁻¹ * ‖iteratedFDeriv ℝ i E x‖ ≤ a⁻¹ * (KE * a * (R⁻¹) ^ i) := by gcongr
      _ = KE * (R⁻¹) ^ i := by field_simp
      _ ≤ K' ^ i * (R⁻¹) ^ i := by gcongr
      _ = (K' * R⁻¹) ^ i := (mul_pow _ _ _).symm
  have hphC : ∀ i ≤ j, ‖iteratedFDeriv ℝ i ph (v x)‖ ≤ Cφ := by
    intro i hij
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hph]
      simp only
      rw [hav x, abs_mul, abs_of_pos (inv_pos.2 ha), slog_eq hEI.1]
      have hl := abs_log_le_four_mul (x := 1 + E x) (by linarith [hEI.1])
      rw [add_sub_cancel_left] at hl
      calc a⁻¹ * |Real.log (1 + E x)| ≤ a⁻¹ * (4 * (KE * a)) := by
            gcongr; exact hl.trans (by linarith)
        _ = 4 * KE := by field_simp
        _ ≤ Cφ := le_max_left _ _
    · have hw : 1 + a * v x ∈ Icc (1 / 2 : ℝ) 2 := by rw [hav x]; exact hEI
      exact (hCφ1 a ha ha1 (v x) hw i hi0 (by omega)).trans (le_max_right _ _)
  have hFdB := norm_iteratedFDeriv_comp_le hphs hvs (smooth_le j) x hphC hvb
  -- identify the difference of logarithms with `a · φ ∘ v` near `x`
  have heq : (fun y => slog (bendP u y) - slog (bendP u' y)) =ᶠ[nhds x] fun y => a • (ph ∘ v) y := by
    filter_upwards [(isOpen_bendRegion d R).mem_nhds hx] with y hy
    obtain ⟨-, hlog⟩ := bendP_ratio hd hR hu hu' huR hu'R hy
    rw [hlog, Function.comp_apply, hph, smul_eq_mul]
    simp only
    rw [hav y, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply'
    ((hphs.comp hvs).of_le (smooth_le j)).contDiffAt, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hjn : (j ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hj
  have hKj : K' ^ j ≤ K' ^ n := pow_le_pow_right₀ hK'1 hj
  calc a * ‖iteratedFDeriv ℝ j (ph ∘ v) x‖ ≤ a * (j ! * Cφ * (K' * R⁻¹) ^ j) := by gcongr
    _ = j ! * Cφ * K' ^ j * a * (R⁻¹) ^ j := by rw [mul_pow]; ring
    _ ≤ n ! * Cφ * K' ^ n * a * (R⁻¹) ^ j := by gcongr


/-! ## the volume of the cutoff box -/

theorem volume_cutBox_le (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    volume (cutBox d R) ≤ ENNReal.ofReal (2 * (800 * R) ^ (d - 1)) := by
  have hd0 : 0 < d := hd
  set lo : Fin d → ℝ := fun i => if (i : ℕ) = 0 then -1 / 2 else -(400 * R) with hlo
  set hi : Fin d → ℝ := fun i => if (i : ℕ) = 0 then 3 / 2 else 400 * R with hhi
  have hsub : cutBox d R ⊆ (WithLp.ofLp : Rd d → (Fin d → ℝ)) ⁻¹' Icc lo hi := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi0 : (i : ℕ) = 0
      · have : i = ⟨0, hd0⟩ := Fin.ext hi0
        subst this
        simp only [hlo, ite_true]
        rw [← HigherDimLFPP.Lower.horiz_apply hd0]
        rw [abs_le] at h1; linarith [h1.1]
      · simp only [hlo, hi0, ite_false]
        have := HigherDimLFPP.Lower.abs_ofLp_le_norm_transv x hi0
        rw [abs_le] at this; linarith [this.1]
    · by_cases hi0 : (i : ℕ) = 0
      · have : i = ⟨0, hd0⟩ := Fin.ext hi0
        subst this
        simp only [hhi, ite_true]
        rw [← HigherDimLFPP.Lower.horiz_apply hd0]
        rw [abs_le] at h1; linarith [h1.2]
      · simp only [hhi, hi0, ite_false]
        have := HigherDimLFPP.Lower.abs_ofLp_le_norm_transv x hi0
        rw [abs_le] at this; linarith [this.2]
  refine (measure_mono hsub).trans ?_
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  simp only [hlo, hhi, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have e1 : (400 * R - -(400 * R)) = 800 * R := by ring
  have e2 : ((3 : ℝ) / 2 - -1 / 2) = 2 := by norm_num
  rw [e1, e2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]

/-! ## from derivative bounds to the Cameron–Martin bound -/

/-- **Derivative bounds give `IsCMBounded F (K₀ M R^{3/2})`.** If a compact smooth `F` is supported in the box
`S_R = {|s − 1/2| ≤ 1, |y| ≤ 400R}`, `|F| ≤ M R²` and `‖D^{2d} F‖ ≤ M R² R^{-2d}`, then
`IsCMBounded F (K₀ M R^{3/2})` (P9e's homogeneous bound with `m = d`, `θ = 1/4`, and `|S_R| ≤ C R^{d-1}`). -/
theorem exists_isCMBounded_of_deriv_bound (hd : 1 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (F : Rd d → ℝ) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
      (_hc : HasCompactSupport F) (R M : ℝ), 0 < R → R ≤ 1 → 0 ≤ M →
      tsupport F ⊆ cutBox d R → (∀ x, |F x| ≤ M * R ^ 2) →
      (∀ x, ‖iteratedFDeriv ℝ (2 * d) F x‖ ≤ M * R ^ 2 * (R⁻¹) ^ (2 * d)) →
      IsCMBounded F (K₀ * M * R ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, hK, hCM⟩ := isCMBounded_homogeneous hd d (by omega)
  set V₀ : ℝ := 2 * 800 ^ (d - 1) with hV₀
  set W : ℝ := V₀ ^ 4 * (d : ℝ) ^ (2 * d) with hW
  set K₀ : ℝ := K * max 1 W with hK₀
  refine ⟨K₀, by positivity, fun F hF hc R M hR hR1 hM hsupp hF0 hFn => ?_⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hθ : (d : ℝ) / (4 * (d : ℕ)) = 1 / 4 := by field_simp
  have h := hCM hF hc
  rw [hθ] at h
  set f := compactComplexSchwartz hF hc with hf
  set A : ℝ := ∫ x : Rd d, F x ^ 2 with hA
  set B : ℝ := ∫ x : Rd d, ‖iterLap d f x‖ ^ 2 with hB
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  -- the volume of the box
  set V : ℝ := (volume (cutBox d R)).toReal with hV
  have hVfin : volume (cutBox d R) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_cutBox_le hd hR)
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVle : V ≤ V₀ * R ^ (d - 1) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_cutBox_le hd hR)
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    rw [hV₀, mul_pow] at *
    linarith
  have hmeas : MeasurableSet (cutBox d R) := (isClosed_cutBox d R).measurableSet
  have hfsupp : tsupport (f : Rd d → ℂ) ⊆ cutBox d R :=
    (tsupport_comp_subset Complex.ofReal_zero F).trans hsupp
  -- `A ≤ V (M R²)²`
  have hAle : A ≤ V * (M * R ^ 2) ^ 2 := by
    have h1 := integral_norm_sq_le_of_support f (cutBox d R) hmeas hVfin hfsupp (M := M * R ^ 2)
      (fun x => by
        rw [hf, compactComplexSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]; exact hF0 x)
    have h2 : (∫ x : Rd d, ‖f x‖ ^ 2) = A := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hf, compactComplexSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h2] at h1; exact h1
  -- `B ≤ V (d^d M R² R^{-2d})²`
  have hBle : B ≤ V * ((d : ℝ) ^ d * (M * R ^ 2 * (R⁻¹) ^ (2 * d))) ^ 2 := by
    refine integral_norm_sq_le_of_support (iterLap d f) (cutBox d R) hmeas hVfin
      ((tsupport_iterLap_subset d f).trans hfsupp) (fun x => ?_)
    refine (iterLap_compactComplexSchwartz_norm_le hF hc d x).trans ?_
    gcongr
    exact hFn x
  refine h.mono ?_
  -- compare eighth powers
  set a := Real.sqrt A
  set b := Real.sqrt B
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hlhs0 : 0 ≤ K * a ^ (1 - (1 / 4 : ℝ)) * b ^ (1 / 4 : ℝ) := by positivity
  have hrhs0 : 0 ≤ K₀ * M * R ^ (3 / 2 : ℝ) := by positivity
  refine (pow_le_pow_iff_left₀ hlhs0 hrhs0 (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
  have hpa : (a ^ (1 - (1 / 4 : ℝ))) ^ (8 : ℕ) = A ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0, show (1 - (1 / 4 : ℝ)) * ((8 : ℕ) : ℝ) = (6 : ℕ) by
      norm_num, Real.rpow_natCast, show a ^ 6 = (a ^ 2) ^ 3 by ring, Real.sq_sqrt hA0]
  have hpb : (b ^ (1 / 4 : ℝ)) ^ (8 : ℕ) = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, show (1 / 4 : ℝ) * ((8 : ℕ) : ℝ) = (2 : ℕ) by
      norm_num, Real.rpow_natCast, Real.sq_sqrt hB0]
  have hpR : (R ^ (3 / 2 : ℝ)) ^ (8 : ℕ) = R ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, show (3 / 2 : ℝ) * ((8 : ℕ) : ℝ) = (12 : ℕ) by
      norm_num, Real.rpow_natCast]
  rw [mul_pow, mul_pow, hpa, hpb, mul_pow, mul_pow, hpR]
  -- `A³ B ≤ V⁴ M⁸ R^{12}·d^{2d} R^{4-4d}` and `V⁴ ≤ V₀⁴ R^{4d-4}`
  have hA3 : A ^ 3 ≤ (V * (M * R ^ 2) ^ 2) ^ 3 := pow_le_pow_left₀ hA0 hAle 3
  have hVR : V ^ 4 ≤ (V₀ * R ^ (d - 1)) ^ 4 := pow_le_pow_left₀ hV0 hVle 4
  have hkey : A ^ 3 * B ≤ W * M ^ 8 * R ^ 12 := by
    have hstep : A ^ 3 * B ≤ (V * (M * R ^ 2) ^ 2) ^ 3 *
        (V * ((d : ℝ) ^ d * (M * R ^ 2 * (R⁻¹) ^ (2 * d))) ^ 2) :=
      mul_le_mul hA3 hBle hB0 (by positivity)
    refine hstep.trans ?_
    have heq : (V * (M * R ^ 2) ^ 2) ^ 3 * (V * ((d : ℝ) ^ d * (M * R ^ 2 * (R⁻¹) ^ (2 * d))) ^ 2) =
        V ^ 4 * (d : ℝ) ^ (2 * d) * M ^ 8 * (R ^ 12 * ((R ^ 2 * (R⁻¹) ^ (2 * d)) ^ 2)) := by ring
    have heq2 : (V₀ * R ^ (d - 1)) ^ 4 * (d : ℝ) ^ (2 * d) * M ^ 8 *
        (R ^ 12 * ((R ^ 2 * (R⁻¹) ^ (2 * d)) ^ 2)) =
        W * M ^ 8 * R ^ 12 * ((R ^ 2 * (R⁻¹) ^ (2 * d) * R ^ (d - 1)) ^ 2 * R ^ (2 * (d - 1))) := by
      rw [hW]; ring
    have hlast : (R ^ 2 * (R⁻¹) ^ (2 * d) * R ^ (d - 1)) ^ 2 * R ^ (2 * (d - 1)) = 1 := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hR0 : R ≠ 0 := hR.ne'
      have e1 : (R⁻¹) ^ (2 * (d' + 1)) = ((R ^ d') ^ 2 * R ^ 2)⁻¹ := by
        rw [inv_pow]; congr 1; ring
      rw [e1]
      field_simp
      ring
    rw [heq]
    calc V ^ 4 * (d : ℝ) ^ (2 * d) * M ^ 8 * (R ^ 12 * ((R ^ 2 * (R⁻¹) ^ (2 * d)) ^ 2))
        ≤ (V₀ * R ^ (d - 1)) ^ 4 * (d : ℝ) ^ (2 * d) * M ^ 8 *
            (R ^ 12 * ((R ^ 2 * (R⁻¹) ^ (2 * d)) ^ 2)) := by gcongr
      _ = W * M ^ 8 * R ^ 12 := by rw [heq2, hlast, mul_one]
  have hW1 : W ≤ max 1 W ^ 8 :=
    (le_max_right 1 W).trans (le_self_pow₀ (le_max_left 1 W) (by norm_num))
  calc K ^ 8 * A ^ 3 * B = K ^ 8 * (A ^ 3 * B) := by ring
    _ ≤ K ^ 8 * (W * M ^ 8 * R ^ 12) := by gcongr
    _ ≤ K ^ 8 * (max 1 W ^ 8 * M ^ 8 * R ^ 12) := by gcongr
    _ = K₀ ^ 8 * M ^ 8 * R ^ 12 := by rw [hK₀]; ring


/-! ## the bending drift -/

theorem isCompact_cutBox (hd : 0 < d) (R : ℝ) : IsCompact (cutBox d R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cutBox d R) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Rd d)) (r := 3 / 2 + 400 * R)).subset fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx := HigherDimLFPP.Lower.horiz_add_transv x
  have hs : |horiz x| ≤ 3 / 2 := by
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  calc ‖x‖ = ‖horiz x • e₁ d + transv x‖ := by rw [hx]
    _ ≤ ‖horiz x • e₁ d‖ + ‖transv x‖ := norm_add_le _ _
    _ = |horiz x| + ‖transv x‖ := by
        rw [norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, mul_one, Real.norm_eq_abs]
    _ ≤ 3 / 2 + 400 * R := by linarith

/-- **The bending drift** `g_{b,R} = Q η(s) χ(y/R) log σ_{ψ_{Rb}}` (G p. 28, Step 2). Here `log σ_ψ = −log P_u`
(`bendPsiScale_inv_eq_bendP`), and `log` is written through its smooth substitute `slog`, which agrees with `log` on
the support of the cutoff (`bendDrift_eq_log`), so `g_{b,R}` is smooth on all of `ℝ^d`. -/
def bendDrift (Q R : ℝ) (b : Rd d) (x : Rd d) : ℝ := bendCut R x * (-Q * slog (bendP (R • b) x))

theorem contDiff_bendDrift (Q R : ℝ) (b : Rd d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bendDrift Q R b) :=
  (contDiff_bendCut R).mul (contDiff_const.mul (contDiff_slog.comp (contDiff_bendP _)))

theorem continuous_bendDrift (Q R : ℝ) (b : Rd d) : Continuous (bendDrift Q R b) :=
  (contDiff_bendDrift Q R b).continuous

/-- the drift as a continuous map (the form used by `Mob.IsMobCoupling` and `cmSpace`) -/
def bendDriftC (Q R : ℝ) (b : Rd d) : C(Rd d, ℝ) := ⟨bendDrift Q R b, continuous_bendDrift Q R b⟩

theorem bendDriftC_apply (Q R : ℝ) (b x : Rd d) : bendDriftC Q R b x = bendDrift Q R b x := rfl

theorem bendCut_eq_zero_of_notMem {R : ℝ} (hR : 0 < R) {x : Rd d} (hx : x ∉ cutBox d R) :
    bendCut R x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_bendCut_subset hR h)

theorem bendDrift_eq_zero_of_notMem {Q R : ℝ} (hR : 0 < R) (b : Rd d) {x : Rd d}
    (hx : x ∉ cutBox d R) : bendDrift Q R b x = 0 := by
  rw [bendDrift, bendCut_eq_zero_of_notMem hR hx, zero_mul]

theorem tsupport_bendDrift_subset {Q R : ℝ} (hR : 0 < R) (b : Rd d) :
    tsupport (bendDrift Q R b) ⊆ cutBox d R :=
  closure_minimal (fun _x hx => by_contra fun h => hx (bendDrift_eq_zero_of_notMem hR b h))
    (isClosed_cutBox d R)

theorem hasCompactSupport_bendDrift (hd : 0 < d) {Q R : ℝ} (hR : 0 < R) (b : Rd d) :
    HasCompactSupport (bendDrift Q R b) :=
  HasCompactSupport.intro (isCompact_cutBox hd R) fun _ hx => bendDrift_eq_zero_of_notMem hR b hx

theorem bendDrift_zero (Q R : ℝ) : bendDrift Q R (0 : Rd d) = 0 := by
  funext x
  simp [bendDrift, bendP_zero, slog_one]

theorem slabU_subset_cutBox {R : ℝ} (hR : 0 < R) : slabU d 200 R ⊆ cutBox d R := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, by linarith⟩
  rw [abs_le]; constructor <;> linarith

/-- **On `U_R` the drift is the conformal coordinate drift** `Q log σ_{ψ_{Rb}}` (G p. 28). -/
theorem bendDrift_eq_log (hd : 0 < d) {Q R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000) {b : Rd d}
    (hb : ⟪b, e₁ d⟫ = 0) (hb1 : ‖b‖ ≤ 1) {x : Rd d} (hx : x ∈ slabU d 200 R) :
    bendDrift Q R b x = Q * Real.log (bendPsiScale (R • b) x) := by
  have hu : ⟪R • b, e₁ d⟫ = 0 := by rw [inner_smul_left, hb]; simp
  have huR : ‖R • b‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    calc R * ‖b‖ ≤ R * 1 := by gcongr
      _ = R := mul_one R
  have hxO : x ∈ bendRegion d R :=
    cutBox_subset_bendRegion hR0 (slabU_subset_cutBox hR0 hx)
  have hP := bendP_mem_Icc hd hR hu huR hxO
  have hσ : bendPsiScale (R • b) x = (bendP (R • b) x)⁻¹ := by
    rw [← bendPsiScale_inv_eq_bendP hd hu, inv_inv]
  rw [bendDrift, bendCut_eq_one hR0 hx, one_mul, slog_eq (by linarith [hP.1]), hσ, Real.log_inv]
  ring

theorem bendDrift_sub_eq (Q R : ℝ) (b b' : Rd d) :
    (fun x => bendDrift Q R b x - bendDrift Q R b' x) =
      fun x => bendCut R x * (-Q * (slog (bendP (R • b) x) - slog (bendP (R • b') x))) := by
  funext x; simp only [bendDrift]; ring

/-! ## (9.4) -/

/-- **G (9.4), Lipschitz part.** `‖g_{b,R} − g_{b',R}‖_{H_d} ≤ C Q R^{3/2} |b − b'|`, in the dual form `IsCMBounded`. -/
theorem bendDrift_sub_isCMBounded (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q R : ℝ, 0 ≤ Q → 0 < R → R ≤ 1 / 1000 → ∀ b b' : Rd d,
      ⟪b, e₁ d⟫ = 0 → ⟪b', e₁ d⟫ = 0 → ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
      IsCMBounded (fun x => bendDrift Q R b x - bendDrift Q R b' x)
        (C * Q * R ^ (3 / 2 : ℝ) * ‖b - b'‖) := by
  have hd0 : 0 < d := hd
  set n := 2 * d with hn
  obtain ⟨K₀, hK₀, hGL⟩ := exists_isCMBounded_of_deriv_bound hd
  obtain ⟨Cc, hCc0, hCc⟩ := exists_bendCut_deriv_bound hd0 n
  obtain ⟨CA, hCA0, hCA⟩ := exists_bendLog_sub_bound hd0 n
  set Kc : ℝ := 2 ^ n * (Cc + 1) * (CA + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  refine ⟨K₀ * Kc, by positivity, fun Q R hQ hR0 hR b b' hb hb' hb1 hb'1 => ?_⟩
  have hR1 : R ≤ 1 := by linarith
  have hRi : 1 ≤ R⁻¹ := (one_le_inv₀ hR0).2 hR1
  set u := R • b with hu_def
  set u' := R • b' with hu'_def
  have hu : ⟪u, e₁ d⟫ = 0 := by rw [hu_def, inner_smul_left, hb]; simp
  have hu' : ⟪u', e₁ d⟫ = 0 := by rw [hu'_def, inner_smul_left, hb']; simp
  have hnorm : ∀ c : Rd d, ‖c‖ ≤ 1 → ‖R • c‖ ≤ R := fun c hc => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    calc R * ‖c‖ ≤ R * 1 := by gcongr
      _ = R := mul_one R
  have huR := hnorm b hb1
  have hu'R := hnorm b' hb'1
  set ε := ‖b - b'‖ with hε
  have hε0 : 0 ≤ ε := norm_nonneg _
  have ha : R * ‖u - u'‖ = R ^ 2 * ε := by
    rw [hu_def, hu'_def, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]; ring
  set A : Rd d → ℝ := fun x => slog (bendP u x) - slog (bendP u' x) with hA
  have hAs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A :=
    (contDiff_slog.comp (contDiff_bendP u)).sub (contDiff_slog.comp (contDiff_bendP u'))
  set G : Rd d → ℝ := fun x => -Q * A x with hG
  have hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := contDiff_const.mul hAs
  set M : ℝ := Kc * Q * ε with hM
  have hM0 : 0 ≤ M := by positivity
  rw [bendDrift_sub_eq]
  set F : Rd d → ℝ := fun x => bendCut R x * G x with hF
  have hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := (contDiff_bendCut R).mul hGs
  have hF0 : ∀ x ∉ cutBox d R, F x = 0 := fun x hx => by
    rw [hF]; simp only; rw [bendCut_eq_zero_of_notMem hR0 hx, zero_mul]
  have hFc : HasCompactSupport F := HasCompactSupport.intro (isCompact_cutBox hd0 R) hF0
  have hFsupp : tsupport F ⊆ cutBox d R :=
    closure_minimal (fun x hx => by_contra fun h => hx (hF0 x h)) (isClosed_cutBox d R)
  -- derivative bounds of `G` on the region
  have hGb : ∀ x ∈ bendRegion d R, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j G x‖ ≤ Q * (CA * (R ^ 2 * ε) * (R⁻¹) ^ j) := by
    intro x hx j hj
    rw [hG, show (fun x => -Q * A x) = fun x => (-Q) • A x from rfl,
      iteratedFDeriv_const_smul_apply' (hAs.of_le (smooth_le j)).contDiffAt, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hQ]
    have := hCA R hR0 hR u u' hu hu' huR hu'R x hx j hj
    rw [ha] at this
    gcongr
  -- the value bound
  have hval : ∀ x, |F x| ≤ M * R ^ 2 := by
    intro x
    by_cases hx : x ∈ cutBox d R
    · have hxO := cutBox_subset_bendRegion hR0 hx
      have h1 := hGb x hxO 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at h1
      rw [hF]; simp only
      rw [abs_mul, abs_of_nonneg (bendCut_nonneg R x)]
      have hc1 := bendCut_le_one R x
      have hK : Q * (CA * (R ^ 2 * ε)) ≤ M * R ^ 2 := by
        rw [hM, hKc]
        have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have hQε : 0 ≤ Q * ε * R ^ 2 := by positivity
        have : CA ≤ 2 ^ n * (Cc + 1) * (CA + 1) := by
          have h3 : CA + 1 ≤ 2 ^ n * (Cc + 1) * (CA + 1) := by
            have : 1 ≤ 2 ^ n * (Cc + 1) := by nlinarith
            nlinarith
          linarith
        calc Q * (CA * (R ^ 2 * ε)) = CA * (Q * ε * R ^ 2) := by ring
          _ ≤ (2 ^ n * (Cc + 1) * (CA + 1)) * (Q * ε * R ^ 2) := by gcongr
          _ = _ := by ring
      calc bendCut R x * |G x| ≤ 1 * (Q * (CA * (R ^ 2 * ε))) :=
            mul_le_mul hc1 h1 (abs_nonneg _) zero_le_one
        _ ≤ M * R ^ 2 := by rw [one_mul]; exact hK
    · rw [hF0 x hx, abs_zero]; positivity
  -- the derivative bound
  have hder : ∀ x, ‖iteratedFDeriv ℝ (2 * d) F x‖ ≤ M * R ^ 2 * (R⁻¹) ^ (2 * d) := by
    intro x
    rw [← hn]
    refine (norm_iteratedFDeriv_mul_le (contDiff_bendCut R) hGs x (smooth_le n)).trans ?_
    have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (bendCut R) x‖ * ‖iteratedFDeriv ℝ (n - i) G x‖ ≤
        (n.choose i : ℝ) * (Cc * Q * CA * (R ^ 2 * ε) * (R⁻¹) ^ n) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hc : (0 : ℝ) ≤ n.choose i := by positivity
      by_cases hx : x ∈ tsupport (bendCut (d := d) R)
      · have hxO := cutBox_subset_bendRegion hR0 (tsupport_bendCut_subset hR0 hx)
        have h1 := hCc R hR0 hR1 i hi' x
        have h2 := hGb x hxO (n - i) (by omega)
        have hpow : (R⁻¹) ^ i * (R⁻¹) ^ (n - i) = (R⁻¹) ^ n := by
          rw [← pow_add]; congr 1; omega
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (bendCut R) x‖ * ‖iteratedFDeriv ℝ (n - i) G x‖
            ≤ (n.choose i : ℝ) * (Cc * (R⁻¹) ^ i) * (Q * (CA * (R ^ 2 * ε) * (R⁻¹) ^ (n - i))) := by
              gcongr
          _ = (n.choose i : ℝ) * (Cc * Q * CA * (R ^ 2 * ε) * ((R⁻¹) ^ i * (R⁻¹) ^ (n - i))) := by
              ring
          _ = _ := by rw [hpow]
      · have h0 : iteratedFDeriv ℝ i (bendCut (d := d) R) x = 0 :=
          Function.notMem_support.1 fun h => hx (support_iteratedFDeriv_subset i h)
        rw [h0, norm_zero, mul_zero, zero_mul]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    rw [hM, hKc]
    have hX : 0 ≤ Q * ε * R ^ 2 * (R⁻¹) ^ n := by positivity
    calc (2 : ℝ) ^ n * (Cc * Q * CA * (R ^ 2 * ε) * (R⁻¹) ^ n)
        = (2 ^ n * Cc * CA) * (Q * ε * R ^ 2 * (R⁻¹) ^ n) := by ring
      _ ≤ (2 ^ n * (Cc + 1) * (CA + 1)) * (Q * ε * R ^ 2 * (R⁻¹) ^ n) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by ring
  refine (hGL F hFs hFc R M hR0 hR1 hM0 hFsupp hval hder).mono (le_of_eq ?_)
  rw [hM]; ring

/-- **G (9.4)** (packet G2-P9f): there is `C > 0` (depending only on `d`) such that for `Q ≥ 0`, `0 < R ≤ 1/1000`
and transverse `b, b'` with `|b|, |b'| ≤ 1`,
`IsCMBounded g_{b,R} (C Q R^{3/2})` and `IsCMBounded (g_{b,R} − g_{b',R}) (C Q R^{3/2} |b − b'|)`. -/
theorem bendDrift_isCMBounded (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q R : ℝ, 0 ≤ Q → 0 < R → R ≤ 1 / 1000 → ∀ b b' : Rd d,
      ⟪b, e₁ d⟫ = 0 → ⟪b', e₁ d⟫ = 0 → ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
      IsCMBounded (bendDrift Q R b) (C * Q * R ^ (3 / 2 : ℝ)) ∧
      IsCMBounded (fun x => bendDrift Q R b x - bendDrift Q R b' x)
        (C * Q * R ^ (3 / 2 : ℝ) * ‖b - b'‖) := by
  obtain ⟨C, hC, h⟩ := bendDrift_sub_isCMBounded hd
  refine ⟨C, hC, fun Q R hQ hR0 hR b b' hb hb' hb1 hb'1 => ⟨?_, h Q R hQ hR0 hR b b' hb hb' hb1 hb'1⟩⟩
  have h0 := h Q R hQ hR0 hR b 0 hb (by simp) hb1 (by simp)
  rw [bendDrift_zero, sub_zero] at h0
  simp only [Pi.zero_apply, sub_zero] at h0
  refine h0.mono ?_
  have : 0 ≤ C * Q * R ^ (3 / 2 : ℝ) := by positivity
  calc C * Q * R ^ (3 / 2 : ℝ) * ‖b‖ ≤ C * Q * R ^ (3 / 2 : ℝ) * 1 := by gcongr
    _ = _ := mul_one _

end SmallParameterAllDim.G
