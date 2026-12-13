import LFPPSmallDisorder.Defs.Guerra
import LQGDimension.Gaussian.SteinIBP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Analysis.Matrix.Order

/-!
# U3 — Guerra's RSB bound at finite index (`ext:guerra-rsb`)

For a finite index set `ι`, positive weights `w`, a PSD covariance `C` and a `k`-level
Parisi-type ladder (masses `0 = m₀ ≤ m₁ ≤ … ≤ m_{k+1} = 1`, PSD increments `Γ_l`), the
replica-symmetry-breaking bound

  `E log Σ_i w_i e^{X_i} ≤ nestList (m_l, Γ_l) (logSumExpW w) 0 + (D₀ - Σ_l (m_{l+1} - m_l) ρ_l) / 2`,

`X ~ N(0, C)`, holds as soon as `C_ii - Σ_l Γ_l(ii) ≤ D₀` and
`ρ_l ≤ C_ij - Σ_{l' ≤ l} Γ_{l'}(ij)` for all `i, j` (`LFPPSmallDisorder.P_U3_guerra_finite`).
No overlap structure is assumed.

**Proof (Guerra's interpolation, trigonometric form).**  Interpolate `X = sin θ · √C ξ₀` against
the cascade `cos θ · Σ_l √Γ_l ξ_l`, `θ ∈ [0, π/2]`.  Every level is smooth in `θ` (no `√t`
endpoint singularity), and `c c' = ± sin θ cos θ =: ± κ(θ)` at each level.

* Part A: Gaussian integration by parts `∫ ⟪a, x⟫ G(x) dγ = ∫ DG(x) a dγ` for `C¹` functions of
  exponential growth (the host `LQGDimension.SteinIBP` lemmas need bounded functions; their
  proofs are adapted, and `hasDerivAt_gaussianPDFReal_std`, `integrable_gaussianReal_std_iff`,
  `insertNth_eq_add_smul_single` are reused).
* Part B: differentiation under the integral of `(t, y) ↦ ∫ g t (y + c t • S ξ) dγ(ξ)`.
* Part C: one level `lev m S c g` (mass `m ≥ 0`), with its value, time derivative `Df`,
  gradient `pf` (a probability vector) and Hessian `Hf` (`Good`).
* Part D: the innermost function `logSumExpW w`.
* Part E: the invariant
  `D + κ ⟪B, H + m_head · p pᵀ⟫ ≤ κ · (D₀ - Σ (m_{l+1} - m_l) ρ_l)` for admissible `B`,
  propagated through the levels (`inv_step`, `inv_list`), the endpoint identities at
  `θ = 0, π/2`, and monotonicity of `φ(θ) - R sin² θ / 2`.

Source: BAK5 survey U4 (`blueprint/LS-SURVEY-BAK5.md` §U4); Guerra 2003; Talagrand vol. II §14.4.
Packet P-LS-U3 of `planning/PACKETS-LS.md`.  Helpers live in `LFPPSmallDisorder.U3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder.U3

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma mul_le_sq_add (β C r : ℝ) (hC : 0 < C) : β * r ≤ C * r ^ 2 + β ^ 2 / (4 * C) := by
  have h : 0 ≤ (2 * C * r - β) ^ 2 / (4 * C) := by positivity
  have e : (2 * C * r - β) ^ 2 / (4 * C) = C * r ^ 2 + β ^ 2 / (4 * C) - β * r := by
    field_simp; ring
  linarith

/-- Exponential moments of the norm under the standard Gaussian. -/
lemma integrable_exp_mul_norm (β : ℝ) :
    Integrable (fun x : E => Real.exp (β * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hint.const_mul (Real.exp (β ^ 2 / (4 * C)))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [mul_le_sq_add β C ‖x‖ hC])

/-- A measurable function with exponential growth is integrable under the standard Gaussian. -/
lemma integrable_of_le_exp {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : AEStronglyMeasurable f (stdGaussian E)) {A B : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ A * Real.exp (B * ‖x‖)) : Integrable f (stdGaussian E) :=
  ((integrable_exp_mul_norm B).const_mul A).mono' hf (ae_of_all _ hb)

lemma integrable_norm_mul_exp (β : ℝ) :
    Integrable (fun x : E => ‖x‖ * Real.exp (β * ‖x‖)) (stdGaussian E) := by
  refine integrable_of_le_exp (A := 1) (B := β + 1) (by fun_prop) fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, add_mul, one_mul, Real.exp_add,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖x‖]) (Real.exp_pos _).le

end Moments

/-! ### Gaussian integration by parts for functions of exponential growth -/

section IBP

open LQGDimension.SteinIBP

/-- One-dimensional Stein identity under integrability hypotheses only. -/
theorem integral_mul_gaussianReal_std_of_integrable {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (h1 : Integrable (fun x => x * g x) (gaussianReal 0 1))
    (h2 : Integrable g' (gaussianReal 0 1)) (h3 : Integrable g (gaussianReal 0 1)) :
    ∫ x, x * g x ∂(gaussianReal 0 1) = ∫ x, g' x ∂(gaussianReal 0 1) := by
  rw [integrable_gaussianReal_std_iff] at h1 h2 h3
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g)
    (v := gaussianPDFReal 0 1) (u' := g') (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hg x) (fun x _ => hasDerivAt_gaussianPDFReal_std x) ?_ ?_ ?_
  · simp only [smul_eq_mul]
    have e1 : (fun x => gaussianPDFReal 0 1 x * (x * g x)) =
        fun x => -(g x * (-x * gaussianPDFReal 0 1 x)) := by
      funext x; ring
    rw [e1, integral_neg, ibp, neg_neg]
    congr 1; funext x; ring
  · have e : (g * fun x => -x * gaussianPDFReal 0 1 x) =
        fun x => -(gaussianPDFReal 0 1 x * (x * g x)) := by
      funext x; simp only [Pi.mul_apply]; ring
    rw [e]; exact h1.neg
  · have e : (g' * gaussianPDFReal 0 1) = fun x => gaussianPDFReal 0 1 x * g' x := by
      funext x; simp only [Pi.mul_apply]; ring
    rw [e]; exact h2
  · have e : (g * gaussianPDFReal 0 1) = fun x => gaussianPDFReal 0 1 x * g x := by
      funext x; simp only [Pi.mul_apply]; ring
    rw [e]; exact h3

/-- Stein identity in one coordinate of `ℝ^{n+1}`, under integrability hypotheses only. -/
theorem integral_coord_mul_pi_succ_of_integrable {n : ℕ} (k : Fin (n + 1))
    {h h' : (Fin (n + 1) → ℝ) → ℝ}
    (hh : ∀ c t, HasDerivAt (fun s : ℝ => h (c + s • Pi.single k 1))
      (h' (c + t • Pi.single k 1)) t)
    (hint1 : Integrable (fun c : Fin (n + 1) → ℝ => c k * h c)
      (Measure.pi fun _ => gaussianReal 0 1))
    (hint2 : Integrable h' (Measure.pi fun _ => gaussianReal 0 1))
    (hint3 : Integrable h (Measure.pi fun _ => gaussianReal 0 1)) :
    ∫ c, c k * h c ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ c, h' c ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  have hmp :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) k).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k with he
  have hint1' : Integrable (fun x : ℝ × (Fin n → ℝ) => e.symm x k * h (e.symm x))
      ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    hmp.integrable_comp_of_integrable hint1
  have hint2' : Integrable (fun x : ℝ × (Fin n → ℝ) => h' (e.symm x))
      ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    hmp.integrable_comp_of_integrable hint2
  have hint3' : Integrable (fun x : ℝ × (Fin n → ℝ) => h (e.symm x))
      ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    hmp.integrable_comp_of_integrable hint3
  rw [← hmp.integral_comp' (fun c => c k * h c), ← hmp.integral_comp' h',
    integral_prod_symm _ hint1', integral_prod_symm _ hint2']
  refine integral_congr_ae ?_
  filter_upwards [hint1'.prod_left_ae, hint2'.prod_left_ae, hint3'.prod_left_ae] with r h1 h2 h3
  simp only [he, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same] at h1 h2 h3 ⊢
  refine integral_mul_gaussianReal_std_of_integrable (g := fun t => h (Fin.insertNth k t r))
    (g' := fun t => h' (Fin.insertNth k t r)) (fun t => ?_) h1 h2 h3
  have := hh (Fin.insertNth k 0 r) t
  simp only [← insertNth_eq_add_smul_single] at this
  exact this

theorem integral_coord_mul_pi_of_integrable {N : ℕ} (k : Fin N) {h h' : (Fin N → ℝ) → ℝ}
    (hh : ∀ c t, HasDerivAt (fun s : ℝ => h (c + s • Pi.single k 1))
      (h' (c + t • Pi.single k 1)) t)
    (hint1 : Integrable (fun c : Fin N → ℝ => c k * h c) (Measure.pi fun _ => gaussianReal 0 1))
    (hint2 : Integrable h' (Measure.pi fun _ => gaussianReal 0 1))
    (hint3 : Integrable h (Measure.pi fun _ => gaussianReal 0 1)) :
    ∫ c, c k * h c ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ c, h' c ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  cases N with
  | zero => exact k.elim0
  | succ n => exact integral_coord_mul_pi_succ_of_integrable k hh hint1 hint2 hint3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian integration by parts** for a differentiable function of exponential growth whose
derivative also has exponential growth: `E[⟪a, x⟫ G(x)] = E[DG(x) a]`. -/
theorem integral_inner_mul_of_growth {G : E → ℝ} {DG : E → E →L[ℝ] ℝ} {A B : ℝ}
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hGb : ∀ x, |G x| ≤ A * Real.exp (B * ‖x‖))
    (hDGb : ∀ x, ‖DG x‖ ≤ A * Real.exp (B * ‖x‖)) (a : E) :
    ∫ x, ⟪a, x⟫ * G x ∂(stdGaussian E) = ∫ x, DG x a ∂(stdGaussian E) := by
  have hDG : DG = fderiv ℝ G := funext fun x => (hG x).fderiv.symm
  have hDGm : Measurable DG := hDG ▸ measurable_fderiv ℝ G
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  -- integrability on `E`
  have iG : Integrable G (stdGaussian E) :=
    integrable_of_le_exp hGc.aestronglyMeasurable fun x => by rw [Real.norm_eq_abs]; exact hGb x
  have iDG : ∀ v : E, Integrable (fun x => DG x v) (stdGaussian E) := fun v =>
    integrable_of_le_exp (A := A * ‖v‖) (B := B)
      ((hDGm.apply_continuousLinearMap v).aestronglyMeasurable) fun x => by
      calc ‖DG x v‖ ≤ ‖DG x‖ * ‖v‖ := (DG x).le_opNorm v
        _ ≤ A * Real.exp (B * ‖x‖) * ‖v‖ := by gcongr; exact hDGb x
        _ = A * ‖v‖ * Real.exp (B * ‖x‖) := by ring
  have iIG : ∀ v : E, Integrable (fun x => ⟪v, x⟫ * G x) (stdGaussian E) := fun v => by
    refine ((integrable_norm_mul_exp (E := E) B).const_mul (‖v‖ * A)).mono'
      ((continuous_const.inner continuous_id).mul hGc).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪v, x⟫| * |G x| ≤ (‖v‖ * ‖x‖) * (A * Real.exp (B * ‖x‖)) :=
          mul_le_mul (abs_real_inner_le_norm v x) (hGb x) (abs_nonneg _) (by positivity)
      _ = ‖v‖ * A * (‖x‖ * Real.exp (B * ‖x‖)) := by ring
  -- coordinates
  set N := Module.finrank ℝ E
  set b := stdOrthonormalBasis ℝ E with hb
  set T : (Fin N → ℝ) → E := fun c => ∑ i, c i • b i with hT
  have hTc : Continuous T := by rw [hT]; fun_prop
  have hγ : stdGaussian E = (Measure.pi fun _ : Fin N => gaussianReal 0 1).map T :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hTk : ∀ c k, ⟪b k, T c⟫ = c k := fun c k => by
    simp only [hT, inner_sum, inner_smul_right, b.inner_eq_ite]
    simp
  have hTadd : ∀ c (k : Fin N) (s : ℝ), T (c + s • Pi.single k 1) = T c + s • b k := by
    intro c k s
    simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.single_apply, add_smul,
      Finset.sum_add_distrib, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have transp : ∀ {f : E → ℝ}, Integrable f (stdGaussian E) →
      Integrable (f ∘ T) (Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
    intro f hf
    rw [hγ] at hf
    exact hf.comp_measurable hTc.measurable
  have hk : ∀ k : Fin N, ∫ c, c k * G (T c) ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ c, DG (T c) (b k) ∂(Measure.pi fun _ => gaussianReal 0 1) := by
    intro k
    refine integral_coord_mul_pi_of_integrable k (h := fun c => G (T c))
      (h' := fun c => DG (T c) (b k)) (fun c t => ?_) ?_ (transp (iDG (b k))) (transp iG)
    · simp only [hTadd]
      have h1 : HasDerivAt (fun s : ℝ => T c + s • b k) (b k) t := by
        simpa using ((hasDerivAt_id t).smul_const (b k)).const_add (T c)
      exact (hG _).comp_hasDerivAt t h1
    · have := transp (iIG (b k))
      refine this.congr (ae_of_all _ fun c => ?_)
      simp [hTk]
  rw [hγ, integral_map hTc.aemeasurable (by rw [← hγ]; exact (iIG a).aestronglyMeasurable),
    integral_map hTc.aemeasurable (by rw [← hγ]; exact (iDG a).aestronglyMeasurable)]
  have e1 : ∀ c, ⟪a, T c⟫ * G (T c) = ∑ k, ⟪a, b k⟫ * (c k * G (T c)) := by
    intro c
    simp only [hT, inner_sum, real_inner_smul_right, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ c, DG (T c) a = ∑ k, ⟪a, b k⟫ * DG (T c) (b k) := by
    intro c
    conv_lhs => rw [← b.sum_repr' a]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  simp only [e1, e2]
  rw [integral_finsetSum _ fun k _ => ?_, integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul, hk k]
  · exact (transp (iDG (b k))).const_mul _
  · have := (transp (iIG (b k))).const_mul ⟪a, b k⟫
    refine this.congr (ae_of_all _ fun c => ?_)
    simp [hTk]

end IBP

/-! ### The core lemma: a Gaussian smoothing with a time-dependent scale -/

section Core

 set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Eι" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

/-- `trS S M = Σ_k ⟪S e_k, M (S e_k)⟫` (equal to `Σ_{ab} Γ_ab M_ab` when `S = √Γ`). -/
def trS (S M : Eι →L[ℝ] Eι) : ℝ :=
  ∑ k, ⟪S (EuclideanSpace.basisFun ι ℝ k), M (S (EuclideanSpace.basisFun ι ℝ k))⟫

lemma norm_shift_le (S : Eι →L[ℝ] Eι) {c : ℝ} (hc : |c| ≤ 1) (y ξ : Eι) :
    ‖y + c • S ξ‖ ≤ ‖y‖ + ‖S‖ * ‖ξ‖ := by
  calc ‖y + c • S ξ‖ ≤ ‖y‖ + ‖c • S ξ‖ := norm_add_le _ _
    _ ≤ ‖y‖ + ‖S‖ * ‖ξ‖ := by
      gcongr
      rw [norm_smul, Real.norm_eq_abs]
      calc |c| * ‖S ξ‖ ≤ 1 * ‖S ξ‖ := by gcongr
        _ ≤ ‖S‖ * ‖ξ‖ := by rw [one_mul]; exact S.le_opNorm ξ

lemma exp_shift_le (S : Eι →L[ℝ] Eι) {c B : ℝ} (hc : |c| ≤ 1) (hB : 0 ≤ B) (y ξ : Eι) :
    Real.exp (B * ‖y + c • S ξ‖) ≤ Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [norm_shift_le S hc y ξ])

lemma integrable_shift {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : Eι → F} (hf : Measurable f) {A B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y, ‖f y‖ ≤ A * Real.exp (B * ‖y‖)) (S : Eι →L[ℝ] Eι) {c : ℝ} (hc : |c| ≤ 1)
    (y : Eι) : Integrable (fun ξ => f (y + c • S ξ)) γ := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine integrable_of_le_exp (A := A * Real.exp (B * ‖y‖)) (B := B * ‖S‖)
    ((hf.comp (by fun_prop)).aestronglyMeasurable) fun ξ => ?_
  calc ‖f (y + c • S ξ)‖ ≤ A * Real.exp (B * ‖y + c • S ξ‖) := hb _
    _ ≤ A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖)) := by
      gcongr; exact exp_shift_le S hc hB y ξ
    _ = _ := by ring

/-- Gaussian integration by parts in the form used by the core lemma. -/
lemma integral_inner_shift_eq {ph : Eι → Eι} {Hh : Eι → Eι →L[ℝ] Eι} {A B : ℝ} (hB : 0 ≤ B)
    (h2 : ∀ y, HasFDerivAt ph (Hh y) y) (hb2 : ∀ y, ‖ph y‖ ≤ A * Real.exp (B * ‖y‖))
    (hb3 : ∀ y, ‖Hh y‖ ≤ A * Real.exp (B * ‖y‖)) (S : Eι →L[ℝ] Eι) {c : ℝ} (hc : |c| ≤ 1)
    (y : Eι) :
    ∫ ξ, ⟪ph (y + c • S ξ), S ξ⟫ ∂γ = c * ∫ ξ, trS S (Hh (y + c • S ξ)) ∂γ := by
  set b := EuclideanSpace.basisFun ι ℝ with hbdef
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb2 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hHm : Measurable Hh := by
    have : Hh = fderiv ℝ ph := funext fun y => (h2 y).fderiv.symm
    exact this ▸ measurable_fderiv ℝ ph
  have hpc : Continuous ph := continuous_iff_continuousAt.2 fun y => (h2 y).continuousAt
  -- the k-th IBP
  have hk : ∀ k, ∫ ξ, ⟪b k, ξ⟫ * ⟪S (b k), ph (y + c • S ξ)⟫ ∂γ =
      c * ∫ ξ, ⟪S (b k), Hh (y + c • S ξ) (S (b k))⟫ ∂γ := by
    intro k
    set A' := (‖S‖ + 1) ^ 2 * A * Real.exp (B * ‖y‖) with hA'
    have hSb : ‖S (b k)‖ ≤ ‖S‖ := by
      calc ‖S (b k)‖ ≤ ‖S‖ * ‖b k‖ := S.le_opNorm _
        _ = ‖S‖ := by rw [b.orthonormal.1 k, mul_one]
    have hS1 : ‖S‖ ≤ (‖S‖ + 1) ^ 2 := by nlinarith [norm_nonneg S]
    have hS2 : ‖S‖ * ‖S‖ ≤ (‖S‖ + 1) ^ 2 := by nlinarith [norm_nonneg S]
    have hderiv : ∀ ξ, HasFDerivAt (fun ξ => ⟪S (b k), ph (y + c • S ξ)⟫)
        ((innerSL ℝ (S (b k))).comp ((Hh (y + c • S ξ)).comp (c • S))) ξ := by
      intro ξ
      have hin : HasFDerivAt (fun ξ : Eι => y + c • S ξ) (c • S) ξ := by
        have := ((c • S).hasFDerivAt (x := ξ)).const_add y
        simpa using this
      exact ((innerSL ℝ (S (b k))).hasFDerivAt).comp ξ ((h2 _).comp ξ hin)
    have := integral_inner_mul_of_growth (G := fun ξ => ⟪S (b k), ph (y + c • S ξ)⟫)
      (A := A') (B := B * ‖S‖) hderiv (fun ξ => ?_) (fun ξ => ?_) (b k)
    · rw [this, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_apply, map_smul, smul_eq_mul]
    · calc |⟪S (b k), ph (y + c • S ξ)⟫| ≤ ‖S (b k)‖ * ‖ph (y + c • S ξ)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖S‖ * (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) := by
          gcongr
          exact (hb2 _).trans (by gcongr; exact exp_shift_le S hc hB y ξ)
        _ ≤ (‖S‖ + 1) ^ 2 * (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) := by
          gcongr
        _ = _ := by rw [hA']; ring
    · calc ‖(innerSL ℝ (S (b k))).comp ((Hh (y + c • S ξ)).comp (c • S))‖
          ≤ ‖innerSL ℝ (S (b k))‖ * (‖Hh (y + c • S ξ)‖ * ‖c • S‖) := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖S‖ * ((A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) * ‖S‖) := by
            rw [innerSL_apply_norm]
            gcongr
            · exact (hb3 _).trans (by gcongr; exact exp_shift_le S hc hB y ξ)
            · rw [norm_smul, Real.norm_eq_abs]
              calc |c| * ‖S‖ ≤ 1 * ‖S‖ := by gcongr
                _ = ‖S‖ := one_mul _
        _ = (‖S‖ * ‖S‖) * (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) := by ring
        _ ≤ (‖S‖ + 1) ^ 2 * (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) := by
          gcongr
        _ = _ := by rw [hA']; ring
  -- expand `S ξ` in the basis
  have hexp : ∀ ξ, ⟪ph (y + c • S ξ), S ξ⟫ = ∑ k, ⟪b k, ξ⟫ * ⟪S (b k), ph (y + c • S ξ)⟫ := by
    intro ξ
    have hSξ : S ξ = ∑ k, ⟪b k, ξ⟫ • S (b k) := by
      conv_lhs => rw [← b.sum_repr' ξ]
      simp only [map_sum, map_smul]
    rw [show ⟪ph (y + c • S ξ), S ξ⟫ = ⟪ph (y + c • S ξ), ∑ k, ⟪b k, ξ⟫ • S (b k)⟫ from
      congrArg _ hSξ]
    simp only [inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (S (b k))]
  have hint : ∀ k, Integrable (fun ξ => ⟪b k, ξ⟫ * ⟪S (b k), ph (y + c • S ξ)⟫) γ := by
    intro k
    refine ((integrable_norm_mul_exp (E := Eι) (B * ‖S‖)).const_mul
      (‖S‖ * A * Real.exp (B * ‖y‖))).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |⟪b k, ξ⟫| ≤ ‖ξ‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 k, one_mul]
    have h2' : |⟪S (b k), ph (y + c • S ξ)⟫| ≤
        ‖S‖ * (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      · calc ‖S (b k)‖ ≤ ‖S‖ * ‖b k‖ := S.le_opNorm _
          _ = ‖S‖ := by rw [b.orthonormal.1 k, mul_one]
      · exact (hb2 _).trans (by gcongr; exact exp_shift_le S hc hB y ξ)
    calc |⟪b k, ξ⟫| * |⟪S (b k), ph (y + c • S ξ)⟫|
        ≤ ‖ξ‖ * (‖S‖ * (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖)))) :=
          mul_le_mul h1 h2' (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hint2 : ∀ k, Integrable (fun ξ => ⟪S (b k), Hh (y + c • S ξ) (S (b k))⟫) γ := by
    intro k
    refine integrable_shift (f := fun z => ⟪S (b k), Hh z (S (b k))⟫)
      (A := ‖S (b k)‖ * ‖S (b k)‖ * A) ?_ hB (fun z => ?_) S hc y
    · exact Measurable.inner measurable_const (hHm.apply_continuousLinearMap _)
    · rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖S (b k)‖ * ‖Hh z (S (b k))‖ ≤ ‖S (b k)‖ * (‖Hh z‖ * ‖S (b k)‖) := by
            gcongr; exact (Hh z).le_opNorm _
        _ ≤ ‖S (b k)‖ * ((A * Real.exp (B * ‖z‖)) * ‖S (b k)‖) := by gcongr; exact hb3 z
        _ = _ := by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ => hint k]
  simp only [hk, trS, ← hbdef]
  rw [integral_finsetSum _ fun k _ => hint2 k, Finset.mul_sum]

/-- The joint linear form `(dt, dy) ↦ a dt + ⟪p, dy⟫`. -/
def jointL (a : ℝ) (p : Eι) : ℝ × Eι →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ Eι + (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ Eι)

@[simp] lemma jointL_apply (a : ℝ) (p : Eι) (v : ℝ × Eι) : jointL a p v = a * v.1 + ⟪p, v.2⟫ := by
  simp [jointL]

lemma norm_jointL_le (a : ℝ) (p : Eι) : ‖jointL a p‖ ≤ |a| + ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [jointL_apply, Real.norm_eq_abs]
  calc |a * v.1 + ⟪p, v.2⟫| ≤ |a| * |v.1| + ‖p‖ * ‖v.2‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ |a| * ‖v‖ + ‖p‖ * ‖v‖ := by
        gcongr
        · exact (Real.norm_eq_abs v.1).symm ▸ norm_fst_le v
        · exact norm_snd_le v
    _ = (|a| + ‖p‖) * ‖v‖ := by ring

lemma continuous_jointL : Continuous fun q : ℝ × Eι => jointL q.1 q.2 := by
  unfold jointL
  fun_prop

lemma measurable_of_joint {g D : ℝ → Eι → ℝ} {p : ℝ → Eι → Eι}
    (h1 : ∀ t y, HasFDerivAt (fun x : ℝ × Eι => g x.1 x.2) (jointL (D t y) (p t y)) (t, y))
    (t : ℝ) : Measurable (D t) := by
  have e : D t = fun y => fderiv ℝ (fun x : ℝ × Eι => g x.1 x.2) (t, y) (1, 0) := by
    funext y; rw [(h1 t y).fderiv]; simp
  rw [e]
  exact (measurable_fderiv_apply_const ℝ _ _).comp (measurable_const.prodMk measurable_id)

lemma continuous_of_joint {g D : ℝ → Eι → ℝ} {p : ℝ → Eι → Eι}
    (h1 : ∀ t y, HasFDerivAt (fun x : ℝ × Eι => g x.1 x.2) (jointL (D t y) (p t y)) (t, y))
    (t : ℝ) : Continuous (g t) :=
  continuous_iff_continuousAt.2 fun y =>
    (h1 t y).continuousAt.comp
      ((continuous_const.prodMk continuous_id : Continuous fun y : Eι => (t, y)).continuousAt)

lemma measurable_of_hess {p : Eι → Eι} {H : Eι → Eι →L[ℝ] Eι} (h2 : ∀ y, HasFDerivAt p (H y) y) :
    Measurable H := by
  have : H = fderiv ℝ p := funext fun y => (h2 y).fderiv.symm
  exact this ▸ measurable_fderiv ℝ p

lemma nonneg_of_bound {F : Type*} [NormedAddCommGroup F] {f : Eι → F} {A B : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A * Real.exp (B * ‖y‖)) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)

/-- Local uniform exponential bound used for domination. -/
lemma exp_shift_le_local (S : Eι →L[ℝ] Eι) {c A B : ℝ} (hc : |c| ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {y z : Eι} (hz : ‖z‖ ≤ ‖y‖ + 1) (ξ : Eι) :
    A * Real.exp (B * ‖z + c • S ξ‖) ≤
      A * Real.exp (B * (‖y‖ + 1)) * Real.exp ((B * ‖S‖) * ‖ξ‖) := by
  rw [mul_assoc]
  gcongr
  refine (exp_shift_le S hc hB z ξ).trans ?_
  gcongr

/-- **Core lemma, joint derivative.** -/
theorem core_joint {c c' : ℝ → ℝ} (hc : ∀ t, HasDerivAt c (c' t) t) (hcb : ∀ t, |c t| ≤ 1)
    (hc'b : ∀ t, |c' t| ≤ 1) (S : Eι →L[ℝ] Eι) {h Dh : ℝ → Eι → ℝ} {ph : ℝ → Eι → Eι}
    {Hh : ℝ → Eι → Eι →L[ℝ] Eι} {A B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ t y, HasFDerivAt (fun x : ℝ × Eι => h x.1 x.2) (jointL (Dh t y) (ph t y)) (t, y))
    (h2 : ∀ t y, HasFDerivAt (ph t) (Hh t y) y)
    (hb0 : ∀ t y, |h t y| ≤ A * Real.exp (B * ‖y‖))
    (hb1 : ∀ t y, |Dh t y| ≤ A * Real.exp (B * ‖y‖))
    (hb2 : ∀ t y, ‖ph t y‖ ≤ A * Real.exp (B * ‖y‖))
    (hb3 : ∀ t y, ‖Hh t y‖ ≤ A * Real.exp (B * ‖y‖)) (t : ℝ) (y : Eι) :
    HasFDerivAt (fun x : ℝ × Eι => ∫ ξ, h x.1 (x.2 + c x.1 • S ξ) ∂γ)
      (jointL (∫ ξ, Dh t (y + c t • S ξ) ∂γ +
          c t * c' t * ∫ ξ, trS S (Hh t (y + c t • S ξ)) ∂γ)
        (∫ ξ, ph t (y + c t • S ξ) ∂γ)) (t, y) := by
  have hA : 0 ≤ A := nonneg_of_bound (f := h 0) (fun y => by rw [Real.norm_eq_abs]; exact hb0 0 y)
  have hDm : ∀ t, Measurable (Dh t) := measurable_of_joint h1
  have hpc : ∀ t, Continuous (ph t) := fun t =>
    continuous_iff_continuousAt.2 fun y => (h2 t y).continuousAt
  have hhc : ∀ t, Continuous (h t) := continuous_of_joint h1
  set F' : ℝ × Eι → Eι → ℝ × Eι →L[ℝ] ℝ := fun x ξ =>
    jointL (Dh x.1 (x.2 + c x.1 • S ξ) + c' x.1 * ⟪ph x.1 (x.2 + c x.1 • S ξ), S ξ⟫)
      (ph x.1 (x.2 + c x.1 • S ξ)) with hF'
  set bound : Eι → ℝ := fun ξ => A * Real.exp (B * (‖y‖ + 1)) *
    (2 * Real.exp ((B * ‖S‖) * ‖ξ‖) + ‖S‖ * (‖ξ‖ * Real.exp ((B * ‖S‖) * ‖ξ‖))) with hbound
  have hbound_int : Integrable bound γ :=
    (((integrable_exp_mul_norm _).const_mul 2).add
      ((integrable_norm_mul_exp _).const_mul ‖S‖)).const_mul _
  have hderiv : ∀ x : ℝ × Eι, ∀ ξ, HasFDerivAt (fun x : ℝ × Eι => h x.1 (x.2 + c x.1 • S ξ))
      (F' x ξ) x := by
    intro x ξ
    have hc1 : HasFDerivAt (fun x : ℝ × Eι => c x.1) (c' x.1 • ContinuousLinearMap.fst ℝ ℝ Eι) x :=
      (hc x.1).comp_hasFDerivAt x hasFDerivAt_fst
    have h2nd : HasFDerivAt (fun x : ℝ × Eι => x.2 + c x.1 • S ξ)
        (ContinuousLinearMap.snd ℝ ℝ Eι +
          (c' x.1 • ContinuousLinearMap.fst ℝ ℝ Eι).smulRight (S ξ)) x :=
      hasFDerivAt_snd.add (hc1.smul_const (S ξ))
    have hψ := (hasFDerivAt_fst (p := x)).prodMk h2nd
    have := (h1 x.1 (x.2 + c x.1 • S ξ)).comp x hψ
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hF', inner_add_right, inner_smul_right]; ring
  have hbd : ∀ x ∈ Metric.ball (t, y) 1, ∀ ξ, ‖F' x ξ‖ ≤ bound ξ := by
    intro x hx ξ
    have hx2 : ‖x.2‖ ≤ ‖y‖ + 1 := by
      have : ‖x.2 - y‖ < 1 := by
        have h := Metric.mem_ball.1 hx
        rw [dist_eq_norm] at h
        exact lt_of_le_of_lt (norm_snd_le (x - (t, y))) h
      linarith [norm_sub_norm_le x.2 y]
    have hE := exp_shift_le_local S (hcb x.1) hA hB hx2 ξ
    have hD := (hb1 x.1 (x.2 + c x.1 • S ξ)).trans hE
    have hP := (hb2 x.1 (x.2 + c x.1 • S ξ)).trans hE
    refine (norm_jointL_le _ _).trans ?_
    have hin : |c' x.1 * ⟪ph x.1 (x.2 + c x.1 • S ξ), S ξ⟫| ≤
        ‖ph x.1 (x.2 + c x.1 • S ξ)‖ * (‖S‖ * ‖ξ‖) := by
      rw [abs_mul]
      calc |c' x.1| * |⟪ph x.1 (x.2 + c x.1 • S ξ), S ξ⟫|
          ≤ 1 * (‖ph x.1 (x.2 + c x.1 • S ξ)‖ * ‖S ξ‖) := by
            gcongr
            · exact hc'b _
            · exact abs_real_inner_le_norm _ _
        _ ≤ _ := by rw [one_mul]; gcongr; exact S.le_opNorm ξ
    set K := A * Real.exp (B * (‖y‖ + 1)) * Real.exp ((B * ‖S‖) * ‖ξ‖)
    calc |Dh x.1 (x.2 + c x.1 • S ξ) + c' x.1 * ⟪ph x.1 (x.2 + c x.1 • S ξ), S ξ⟫| +
          ‖ph x.1 (x.2 + c x.1 • S ξ)‖
        ≤ K + K * (‖S‖ * ‖ξ‖) + K := by
          refine add_le_add ((abs_add_le _ _).trans (add_le_add hD (hin.trans ?_))) hP
          gcongr
      _ = bound ξ := by rw [hbound]; ring
  have hF'm : AEStronglyMeasurable (F' (t, y)) γ := by
    refine (continuous_jointL (ι := ι)).comp_aestronglyMeasurable
      (AEStronglyMeasurable.prodMk ?_ ?_)
    · exact (((hDm t).comp (by fun_prop)).add (measurable_const.mul
        (Measurable.inner ((hpc t).comp (by fun_prop)).measurable
          (by fun_prop)))).aestronglyMeasurable
    · exact ((hpc t).comp (by fun_prop)).aestronglyMeasurable
  have iH : Integrable (fun ξ => h t (y + c t • S ξ)) γ :=
    integrable_shift (f := h t) (hhc t).measurable hB
      (fun z => by rw [Real.norm_eq_abs]; exact hb0 t z) S (hcb t) y
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := γ) (x₀ := (t, y))
    (F := fun x ξ => h x.1 (x.2 + c x.1 • S ξ)) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun x => ((hhc x.1).comp (by fun_prop)).aestronglyMeasurable)
    iH hF'm (ae_of_all _ fun ξ x hx => hbd x hx ξ) hbound_int
    (ae_of_all _ fun ξ x _ => hderiv x ξ)
  refine hmain.congr_fderiv ?_
  -- identify the integral of the derivative
  have hF'int : Integrable (F' (t, y)) γ :=
    hbound_int.mono' hF'm (ae_of_all _ fun ξ => hbd (t, y) (Metric.mem_ball_self one_pos) ξ)
  have iD : Integrable (fun ξ => Dh t (y + c t • S ξ)) γ :=
    integrable_shift (hDm t) hB (fun z => by rw [Real.norm_eq_abs]; exact hb1 t z) S (hcb t) y
  have iP : Integrable (fun ξ => ph t (y + c t • S ξ)) γ :=
    integrable_shift (hpc t).measurable hB (hb2 t) S (hcb t) y
  have iPS : Integrable (fun ξ => ⟪ph t (y + c t • S ξ), S ξ⟫) γ := by
    refine ((integrable_norm_mul_exp (E := Eι) (B * ‖S‖)).const_mul
      (A * Real.exp (B * ‖y‖) * ‖S‖)).mono'
      (Measurable.inner ((hpc t).comp (by fun_prop)).measurable (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖ph t (y + c t • S ξ)‖ * ‖S ξ‖
        ≤ (A * (Real.exp (B * ‖y‖) * Real.exp ((B * ‖S‖) * ‖ξ‖))) * (‖S‖ * ‖ξ‖) := by
          gcongr
          · exact (hb2 t _).trans (by gcongr; exact exp_shift_le S (hcb t) hB y ξ)
          · exact S.le_opNorm ξ
      _ = _ := by ring
  have hibp := integral_inner_shift_eq hB (h2 t) (hb2 t) (hb3 t) S (hcb t) y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.integral_apply hF'int]
  simp only [hF', jointL_apply]
  have hpv : ∫ ξ, ⟪ph t (y + c t • S ξ), v.2⟫ ∂γ = ⟪∫ ξ, ph t (y + c t • S ξ) ∂γ, v.2⟫ := by
    simp_rw [real_inner_comm v.2]; exact integral_inner iP v.2
  have i1 : Integrable (fun ξ => (Dh t (y + c t • S ξ) + c' t * ⟪ph t (y + c t • S ξ), S ξ⟫) *
      v.1) γ := (iD.add (iPS.const_mul _)).mul_const _
  have i2 : Integrable (fun ξ => ⟪ph t (y + c t • S ξ), v.2⟫) γ := iP.inner_const _
  have i3 : Integrable (fun ξ => c' t * ⟪ph t (y + c t • S ξ), S ξ⟫) γ := iPS.const_mul _
  rw [integral_add i1 i2, integral_mul_const, integral_add iD i3, integral_const_mul, hibp, hpv]
  ring

/-- **Core lemma, Hessian.** -/
theorem core_hess {c : ℝ → ℝ} (hcb : ∀ t, |c t| ≤ 1) (S : Eι →L[ℝ] Eι) {ph : ℝ → Eι → Eι}
    {Hh : ℝ → Eι → Eι →L[ℝ] Eι} {A B : ℝ} (hB : 0 ≤ B)
    (h2 : ∀ t y, HasFDerivAt (ph t) (Hh t y) y)
    (hb2 : ∀ t y, ‖ph t y‖ ≤ A * Real.exp (B * ‖y‖))
    (hb3 : ∀ t y, ‖Hh t y‖ ≤ A * Real.exp (B * ‖y‖)) (t : ℝ) (y : Eι) :
    HasFDerivAt (fun y => ∫ ξ, ph t (y + c t • S ξ) ∂γ) (∫ ξ, Hh t (y + c t • S ξ) ∂γ) y := by
  have hA : 0 ≤ A := nonneg_of_bound (hb2 0)
  have hpc : Continuous (ph t) := continuous_iff_continuousAt.2 fun y => (h2 t y).continuousAt
  have hHm : Measurable (Hh t) := measurable_of_hess (h2 t)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := γ) (x₀ := y)
    (F := fun y ξ => ph t (y + c t • S ξ)) (F' := fun y ξ => Hh t (y + c t • S ξ))
    (bound := fun ξ => A * Real.exp (B * (‖y‖ + 1)) * Real.exp ((B * ‖S‖) * ‖ξ‖))
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun x => (hpc.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_shift hpc.measurable hB (hb2 t) S (hcb t) y)
    ((hHm.comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun ξ x hx => ?_) ((integrable_exp_mul_norm _).const_mul _)
    (ae_of_all _ fun ξ x _ => ?_)
  · have hx2 : ‖x‖ ≤ ‖y‖ + 1 := by
      have := Metric.mem_ball.1 hx
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le x y]
    exact (hb3 t _).trans (exp_shift_le_local S (hcb t) hA hB hx2 ξ)
  · have := (h2 t (x + c t • S ξ)).comp x ((hasFDerivAt_id x).add_const (c t • S ξ))
    rw [ContinuousLinearMap.comp_id] at this
    exact this

end Core

/-! ### Levels: the regularity class and the level operator -/

section Levels

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Eι" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

/-- The rank-one operator `v ↦ ⟪p, v⟫ p`. -/
def rank1 (p : Eι) : Eι →L[ℝ] Eι := (innerSL ℝ p).smulRight p

@[simp] lemma rank1_apply (p v : Eι) : rank1 p v = ⟪p, v⟫ • p := by simp [rank1]

lemma norm_rank1_le (p : Eι) : ‖rank1 p‖ ≤ ‖p‖ * ‖p‖ := by
  rw [rank1, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

/-- `trS S` as a continuous linear functional. -/
def trSL (S : Eι →L[ℝ] Eι) : (Eι →L[ℝ] Eι) →L[ℝ] ℝ :=
  ∑ k, (innerSL ℝ (S (EuclideanSpace.basisFun ι ℝ k))).comp
    (ContinuousLinearMap.apply ℝ Eι (S (EuclideanSpace.basisFun ι ℝ k)))

lemma trSL_apply (S M : Eι →L[ℝ] Eι) : trSL S M = trS S M := by
  simp [trSL, trS]

lemma abs_trS_le (S M : Eι →L[ℝ] Eι) :
    |trS S M| ≤ Fintype.card ι * (‖S‖ * ‖S‖) * ‖M‖ := by
  unfold trS
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k, |⟪S (EuclideanSpace.basisFun ι ℝ k), M (S (EuclideanSpace.basisFun ι ℝ k))⟫| ≤
      ‖S‖ * ‖S‖ * ‖M‖ := by
    intro k
    have hS : ‖S (EuclideanSpace.basisFun ι ℝ k)‖ ≤ ‖S‖ := by
      calc _ ≤ ‖S‖ * ‖EuclideanSpace.basisFun ι ℝ k‖ := S.le_opNorm _
        _ = ‖S‖ := by rw [(EuclideanSpace.basisFun ι ℝ).orthonormal.1 k, mul_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖S (EuclideanSpace.basisFun ι ℝ k)‖ * (‖M‖ * ‖S (EuclideanSpace.basisFun ι ℝ k)‖) := by
          gcongr; exact M.le_opNorm _
      _ ≤ ‖S‖ * (‖M‖ * ‖S‖) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma norm_le_one_of_simplex {q : Eι} (hnn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) : ‖q‖ ≤ 1 := by
  have h1 : ∀ i, q i ≤ 1 := fun i => by
    rw [← hs]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hsq : ‖q‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc ∑ i, q i ^ 2 ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => by
          nlinarith [hnn i, h1 i]
      _ = 1 := hs
  nlinarith [norm_nonneg q]

lemma integral_apply_coord {f : Eι → Eι} (hf : Integrable f γ) (i : ι) :
    (∫ x, f x ∂γ) i = ∫ x, f x i ∂γ := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf
  simpa using this.symm

/-- The regularity class of the nested functions: joint space–time derivative `(D, p)`,
spatial Hessian `H`, a probability-vector gradient and uniform bounds. -/
structure Good (g D : ℝ → Eι → ℝ) (p : ℝ → Eι → Eι) (H : ℝ → Eι → Eι →L[ℝ] Eι) (K : ℝ) :
    Prop where
  joint : ∀ t y, HasFDerivAt (fun x : ℝ × Eι => g x.1 x.2) (jointL (D t y) (p t y)) (t, y)
  hess : ∀ t y, HasFDerivAt (p t) (H t y) y
  pnn : ∀ t y i, 0 ≤ p t y i
  psum : ∀ t y, ∑ i, p t y i = 1
  Hb : ∀ t y, ‖H t y‖ ≤ K
  Db : ∀ t y, |D t y| ≤ K
  gb : ∀ t y, |g t y| ≤ K + ‖y‖

/-- One level of the interpolated nested functional (Gaussian scale `c t • S`). -/
def lev (m : ℝ) (S : Eι →L[ℝ] Eι) (c : ℝ → ℝ) (g : ℝ → Eι → ℝ) (t : ℝ) (y : Eι) : ℝ :=
  if m = 0 then ∫ ξ, g t (y + c t • S ξ) ∂γ
  else m⁻¹ * Real.log (∫ ξ, Real.exp (m * g t (y + c t • S ξ)) ∂γ)

/-- The Gibbs weight of a level. -/
def wt (m : ℝ) (S : Eι →L[ℝ] Eι) (c : ℝ → ℝ) (g : ℝ → Eι → ℝ) (t : ℝ) (y ξ : Eι) : ℝ :=
  Real.exp (m * g t (y + c t • S ξ))

def Zf (m : ℝ) (S : Eι →L[ℝ] Eι) (c : ℝ → ℝ) (g : ℝ → Eι → ℝ) (t : ℝ) (y : Eι) : ℝ :=
  ∫ ξ, wt m S c g t y ξ ∂γ

def pf (m : ℝ) (S : Eι →L[ℝ] Eι) (c : ℝ → ℝ) (g : ℝ → Eι → ℝ) (p : ℝ → Eι → Eι) (t : ℝ)
    (y : Eι) : Eι :=
  (Zf m S c g t y)⁻¹ • ∫ ξ, wt m S c g t y ξ • p t (y + c t • S ξ) ∂γ

def Mf (m : ℝ) (S : Eι →L[ℝ] Eι) (c : ℝ → ℝ) (g : ℝ → Eι → ℝ) (p : ℝ → Eι → Eι)
    (H : ℝ → Eι → Eι →L[ℝ] Eι) (t : ℝ) (y : Eι) : Eι →L[ℝ] Eι :=
  (Zf m S c g t y)⁻¹ • ∫ ξ, wt m S c g t y ξ •
    (H t (y + c t • S ξ) + m • rank1 (p t (y + c t • S ξ))) ∂γ

def Hf (m : ℝ) (S : Eι →L[ℝ] Eι) (c : ℝ → ℝ) (g : ℝ → Eι → ℝ) (p : ℝ → Eι → Eι)
    (H : ℝ → Eι → Eι →L[ℝ] Eι) (t : ℝ) (y : Eι) : Eι →L[ℝ] Eι :=
  Mf m S c g p H t y - m • rank1 (pf m S c g p t y)

def Df (m : ℝ) (S : Eι →L[ℝ] Eι) (c c' : ℝ → ℝ) (g D : ℝ → Eι → ℝ) (p : ℝ → Eι → Eι)
    (H : ℝ → Eι → Eι →L[ℝ] Eι) (t : ℝ) (y : Eι) : ℝ :=
  (Zf m S c g t y)⁻¹ * ∫ ξ, wt m S c g t y ξ * D t (y + c t • S ξ) ∂γ +
    c t * c' t * trS S (Mf m S c g p H t y)

section Weights

variable {m : ℝ} {S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {c c' : ℝ → ℝ}
  {g D : ℝ → EuclideanSpace ℝ ι → ℝ} {p : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {H : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {K : ℝ}

lemma Good.K_nonneg (hG : Good g D p H K) : 0 ≤ K := (abs_nonneg _).trans (hG.Db 0 0)

lemma Good.cont (hG : Good g D p H K) (t : ℝ) : Continuous (g t) := continuous_of_joint hG.joint t

lemma Good.pcont (hG : Good g D p H K) (t : ℝ) : Continuous (p t) :=
  continuous_iff_continuousAt.2 fun y => (hG.hess t y).continuousAt

lemma Good.Dmeas (hG : Good g D p H K) (t : ℝ) : Measurable (D t) := measurable_of_joint hG.joint t

lemma Good.Hmeas (hG : Good g D p H K) (t : ℝ) : Measurable (H t) := measurable_of_hess (hG.hess t)

lemma Good.pnorm (hG : Good g D p H K) (t : ℝ) (y : Eι) : ‖p t y‖ ≤ 1 :=
  norm_le_one_of_simplex (hG.pnn t y) (hG.psum t y)

lemma Good.space (hG : Good g D p H K) (t : ℝ) (y : Eι) :
    HasFDerivAt (g t) (innerSL ℝ (p t y)) y := by
  have := (hG.joint t y).comp y (hasFDerivAt_prodMk_right t y)
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

lemma wt_pos (t : ℝ) (y ξ : Eι) : 0 < wt m S c g t y ξ := Real.exp_pos _

lemma wt_le (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y ξ : Eι) :
    wt m S c g t y ξ ≤ Real.exp (m * (K + ‖y‖)) * Real.exp ((m * ‖S‖) * ‖ξ‖) := by
  rw [wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := (le_abs_self _).trans (hG.gb t (y + c t • S ξ))
  have h2 := norm_shift_le S (hcb t) y ξ
  nlinarith

lemma wt_ge (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y ξ : Eι) :
    Real.exp (-(m * (K + ‖y‖))) * Real.exp (-(m * ‖S‖) * ‖ξ‖) ≤ wt m S c g t y ξ := by
  rw [wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := neg_abs_le (g t (y + c t • S ξ))
  have h1' := hG.gb t (y + c t • S ξ)
  have h2 := norm_shift_le S (hcb t) y ξ
  nlinarith

lemma wt_cont (hG : Good g D p H K) (t : ℝ) (y : Eι) : Continuous (wt m S c g t y) := by
  unfold wt
  exact Real.continuous_exp.comp (continuous_const.mul ((hG.cont t).comp (by fun_prop)))

lemma integrable_wt_smul (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ)
    (y : Eι) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Eι → F}
    (hf : AEStronglyMeasurable f γ) {C : ℝ} (hb : ∀ ξ, ‖f ξ‖ ≤ C) :
    Integrable (fun ξ => wt m S c g t y ξ • f ξ) γ := by
  refine integrable_of_le_exp (A := C * Real.exp (m * (K + ‖y‖))) (B := m * ‖S‖)
    ((wt_cont hG t y).aestronglyMeasurable.smul hf) fun ξ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wt_pos t y ξ)]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  calc wt m S c g t y ξ * ‖f ξ‖ ≤
      (Real.exp (m * (K + ‖y‖)) * Real.exp ((m * ‖S‖) * ‖ξ‖)) * C :=
        mul_le_mul (wt_le hG hm hcb t y ξ) (hb ξ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma integrable_wt (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι) :
    Integrable (wt m S c g t y) γ := by
  have := integrable_wt_smul (S := S) hG hm hcb t y (f := fun _ => (1 : ℝ))
    aestronglyMeasurable_const (C := 1) (fun _ => by simp)
  simpa using this

lemma Zf_pos (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι) :
    0 < Zf m S c g t y :=
  integral_exp_pos (integrable_wt hG hm hcb t y)

/-- Tilted averages of bounded functions are bounded. -/
lemma norm_avg_le (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Eι → F}
    {C : ℝ} (hb : ∀ ξ, ‖f ξ‖ ≤ C) :
    ‖(Zf m S c g t y)⁻¹ • ∫ ξ, wt m S c g t y ξ • f ξ ∂γ‖ ≤ C := by
  have hZ := Zf_pos (S := S) hG hm hcb t y
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hZ, inv_mul_le_iff₀ hZ]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun ξ => C * wt m S c g t y ξ) γ :=
    (integrable_wt hG hm hcb t y).const_mul C
  calc ∫ ξ, ‖wt m S c g t y ξ • f ξ‖ ∂γ ≤ ∫ ξ, C * wt m S c g t y ξ ∂γ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _) hi
          (ae_of_all _ fun ξ => ?_)
        simp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wt_pos t y ξ), mul_comm]
        exact mul_le_mul_of_nonneg_right (hb ξ) (wt_pos t y ξ).le
    _ = Zf m S c g t y * C := by rw [integral_const_mul, mul_comm]; rfl

/-- Tilted averages respect upper bounds. -/
lemma avg_le (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι)
    {f : Eι → ℝ} (hf : Integrable (fun ξ => wt m S c g t y ξ * f ξ) γ) {C : ℝ}
    (hb : ∀ ξ, f ξ ≤ C) :
    (Zf m S c g t y)⁻¹ * ∫ ξ, wt m S c g t y ξ * f ξ ∂γ ≤ C := by
  have hZ := Zf_pos (S := S) hG hm hcb t y
  rw [inv_mul_le_iff₀ hZ]
  calc ∫ ξ, wt m S c g t y ξ * f ξ ∂γ ≤ ∫ ξ, C * wt m S c g t y ξ ∂γ := by
        refine integral_mono hf ((integrable_wt hG hm hcb t y).const_mul C) fun ξ => ?_
        simp only
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb ξ) (wt_pos t y ξ).le
    _ = Zf m S c g t y * C := by rw [integral_const_mul, mul_comm]; rfl

lemma continuous_rank1 : Continuous (rank1 (ι := ι)) := by
  unfold rank1
  fun_prop

lemma pf_coord (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι)
    (i : ι) : pf m S c g p t y i =
      (Zf m S c g t y)⁻¹ * ∫ ξ, wt m S c g t y ξ * p t (y + c t • S ξ) i ∂γ := by
  have hi := integrable_wt_smul (S := S) hG hm hcb t y (f := fun ξ => p t (y + c t • S ξ))
    ((hG.pcont t).comp (by fun_prop)).aestronglyMeasurable (C := 1) (fun ξ => hG.pnorm t _)
  rw [pf, PiLp.smul_apply, integral_apply_coord hi, smul_eq_mul]
  simp

lemma pf_nonneg (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι)
    (i : ι) : 0 ≤ pf m S c g p t y i := by
  rw [pf_coord hG hm hcb]
  exact mul_nonneg (inv_nonneg.2 (Zf_pos hG hm hcb t y).le)
    (integral_nonneg fun ξ => mul_nonneg (wt_pos t y ξ).le (hG.pnn t _ i))

lemma pf_sum (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι) :
    ∑ i, pf m S c g p t y i = 1 := by
  simp only [pf_coord hG hm hcb]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · have : ∀ ξ, ∑ i, wt m S c g t y ξ * p t (y + c t • S ξ) i = wt m S c g t y ξ := fun ξ => by
      rw [← Finset.mul_sum, hG.psum, mul_one]
    simp only [this]
    exact inv_mul_cancel₀ (Zf_pos hG hm hcb t y).ne'
  · intro i _
    have hpc := hG.pcont t
    have hci : Continuous fun ξ => p t (y + c t • S ξ) i := by fun_prop
    have := integrable_wt_smul (S := S) hG hm hcb t y (f := fun ξ => p t (y + c t • S ξ) i)
      hci.aestronglyMeasurable (C := 1) (fun ξ => ?_)
    · simpa using this
    · exact (PiLp.norm_apply_le _ _).trans (hG.pnorm t _)

lemma norm_Mf_le (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι) :
    ‖Mf m S c g p H t y‖ ≤ K + m := by
  refine norm_avg_le hG hm hcb t y fun ξ => ?_
  · refine (norm_add_le _ _).trans (add_le_add (hG.Hb t _) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
    have h1 := hG.pnorm t (y + c t • S ξ)
    have h2 := (norm_rank1_le (p t (y + c t • S ξ))).trans
      (mul_le_one_aux h1 (norm_nonneg _) h1)
    calc m * ‖rank1 (p t (y + c t • S ξ))‖ ≤ m * 1 := by gcongr
      _ = m := mul_one m

lemma norm_Hf_le (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1) (t : ℝ) (y : Eι) :
    ‖Hf m S c g p H t y‖ ≤ K + 2 * m := by
  have h1 : ‖pf m S c g p t y‖ ≤ 1 :=
    norm_le_one_of_simplex (pf_nonneg hG hm hcb t y) (pf_sum hG hm hcb t y)
  have h2 := (norm_rank1_le (pf m S c g p t y)).trans (mul_le_one_aux h1 (norm_nonneg _) h1)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
  have := norm_Mf_le (S := S) hG hm hcb t y
  nlinarith

lemma abs_Df_le (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1)
    (hcc : ∀ t, |c t * c' t| ≤ 1) (t : ℝ) (y : Eι) :
    |Df m S c c' g D p H t y| ≤ K + Fintype.card ι * (‖S‖ * ‖S‖) * (K + m) := by
  have h1 : |(Zf m S c g t y)⁻¹ * ∫ ξ, wt m S c g t y ξ * D t (y + c t • S ξ) ∂γ| ≤ K := by
    have := norm_avg_le (S := S) hG hm hcb t y (f := fun ξ => D t (y + c t • S ξ)) (C := K)
      (fun ξ => by rw [Real.norm_eq_abs]; exact hG.Db t _)
    simpa [smul_eq_mul, Real.norm_eq_abs] using this
  have h2 : |c t * c' t * trS S (Mf m S c g p H t y)| ≤
      Fintype.card ι * (‖S‖ * ‖S‖) * (K + m) := by
    rw [abs_mul]
    calc |c t * c' t| * |trS S (Mf m S c g p H t y)| ≤
        1 * (Fintype.card ι * (‖S‖ * ‖S‖) * (K + m)) := by
          refine mul_le_mul (hcc t) ((abs_trS_le _ _).trans ?_) (abs_nonneg _) zero_le_one
          gcongr
          exact norm_Mf_le hG hm hcb t y
      _ = _ := one_mul _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma integrable_norm_std : Integrable (fun ξ : Eι => ‖ξ‖) γ :=
  integrable_of_le_exp (A := 1) (B := 1) continuous_norm.aestronglyMeasurable fun ξ => by
    rw [norm_norm, one_mul, one_mul]; linarith [Real.add_one_le_exp ‖ξ‖]

/-! #### Mass zero -/

lemma wt_zero (t : ℝ) (y ξ : Eι) : wt 0 S c g t y ξ = 1 := by simp [wt]

lemma Zf_zero (t : ℝ) (y : Eι) : Zf 0 S c g t y = 1 := by simp [Zf, wt_zero]

lemma pf_zero (t : ℝ) (y : Eι) : pf 0 S c g p t y = ∫ ξ, p t (y + c t • S ξ) ∂γ := by
  simp [pf, Zf_zero, wt_zero]

lemma zero_smul_clm (X : Eι →L[ℝ] Eι) : (0 : ℝ) • X = 0 := by ext v; simp

lemma Mf_zero (t : ℝ) (y : Eι) : Mf 0 S c g p H t y = ∫ ξ, H t (y + c t • S ξ) ∂γ := by
  simp only [Mf, Zf_zero, wt_zero, zero_smul_clm, add_zero, one_smul, inv_one]

lemma Hf_zero (t : ℝ) (y : Eι) : Hf 0 S c g p H t y = ∫ ξ, H t (y + c t • S ξ) ∂γ := by
  simp only [Hf, Mf_zero, zero_smul_clm, sub_zero]

lemma lev_zero_apply (t : ℝ) (y : Eι) : lev 0 S c g t y = ∫ ξ, g t (y + c t • S ξ) ∂γ := by
  simp [lev]

lemma hcc_of {c c' : ℝ → ℝ} (hcb : ∀ t, |c t| ≤ 1) (hc'b : ∀ t, |c' t| ≤ 1) (t : ℝ) :
    |c t * c' t| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one_aux (hcb t) (abs_nonneg _) (hc'b t)

theorem lev_zero_good (hc : ∀ t, HasDerivAt c (c' t) t) (hcb : ∀ t, |c t| ≤ 1)
    (hc'b : ∀ t, |c' t| ≤ 1) (hG : Good g D p H K) :
    ∃ K', Good (lev 0 S c g) (Df 0 S c c' g D p H) (pf 0 S c g p) (Hf 0 S c g p H) K' := by
  have hK := hG.K_nonneg
  have bnd : ∀ {a : ℝ} (y : Eι), a ≤ K + 1 + ‖y‖ → a ≤ (K + 1) * Real.exp (1 * ‖y‖) := by
    intro a y ha
    have := Real.add_one_le_exp ‖y‖
    rw [one_mul]
    nlinarith [norm_nonneg y]
  have hb0 : ∀ t y, |g t y| ≤ (K + 1) * Real.exp (1 * ‖y‖) := fun t y =>
    bnd y ((hG.gb t y).trans (by linarith))
  have hb1 : ∀ t y, |D t y| ≤ (K + 1) * Real.exp (1 * ‖y‖) := fun t y =>
    bnd y ((hG.Db t y).trans (by linarith [norm_nonneg y]))
  have hb2 : ∀ t y, ‖p t y‖ ≤ (K + 1) * Real.exp (1 * ‖y‖) := fun t y =>
    bnd y ((hG.pnorm t y).trans (by linarith [norm_nonneg y]))
  have hb3 : ∀ t y, ‖H t y‖ ≤ (K + 1) * Real.exp (1 * ‖y‖) := fun t y =>
    bnd y ((hG.Hb t y).trans (by linarith [norm_nonneg y]))
  have hHi : ∀ t y, Integrable (fun ξ => H t (y + c t • S ξ)) γ := fun t y =>
    integrable_shift (hG.Hmeas t) zero_le_one (hb3 t) S (hcb t) y
  have hDf : ∀ t y, Df 0 S c c' g D p H t y =
      ∫ ξ, D t (y + c t • S ξ) ∂γ + c t * c' t * ∫ ξ, trS S (H t (y + c t • S ξ)) ∂γ := by
    intro t y
    simp only [Df, Zf_zero, wt_zero, Mf_zero, inv_one, one_mul]
    rw [← trSL_apply, ← (trSL S).integral_comp_comm (hHi t y)]
    simp only [trSL_apply]
  set M1 := ∫ ξ, ‖ξ‖ ∂γ with hM1
  have hM1n : 0 ≤ M1 := integral_nonneg fun ξ => norm_nonneg ξ
  refine ⟨K + Fintype.card ι * (‖S‖ * ‖S‖) * K + ‖S‖ * M1, ?_⟩
  have hn : 0 ≤ (Fintype.card ι : ℝ) * (‖S‖ * ‖S‖) * K := by positivity
  have hSM : 0 ≤ ‖S‖ * M1 := by positivity
  refine ⟨fun t y => ?_, fun t y => ?_, fun t y i => ?_, fun t y => ?_, fun t y => ?_,
    fun t y => ?_, fun t y => ?_⟩
  · simp only [lev_zero_apply, hDf, pf_zero]
    exact core_joint hc hcb hc'b S zero_le_one hG.joint hG.hess hb0 hb1 hb2 hb3 t y
  · have e : pf 0 S c g p t = fun y => ∫ ξ, p t (y + c t • S ξ) ∂γ := funext fun y => pf_zero t y
    rw [e, Hf_zero]
    exact core_hess hcb S zero_le_one hG.hess hb2 hb3 t y
  · exact pf_nonneg hG le_rfl hcb t y i
  · exact pf_sum hG le_rfl hcb t y
  · have := norm_Hf_le (S := S) hG le_rfl hcb t y
    linarith
  · have := abs_Df_le (S := S) (c' := c') hG le_rfl hcb (hcc_of hcb hc'b) t y
    rw [add_zero] at this
    linarith
  · rw [lev_zero_apply]
    have hint : Integrable (fun ξ => K + ‖y‖ + ‖S‖ * ‖ξ‖) γ :=
      (integrable_const _).add (integrable_norm_std.const_mul _)
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ξ, |g t (y + c t • S ξ)| ∂γ ≤ ∫ ξ, K + ‖y‖ + ‖S‖ * ‖ξ‖ ∂γ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ξ => abs_nonneg _) hint
            (ae_of_all _ fun ξ => ?_)
          have := hG.gb t (y + c t • S ξ)
          have := norm_shift_le S (hcb t) y ξ
          simp only
          linarith
      _ = K + ‖y‖ + ‖S‖ * M1 := by
          rw [integral_add (integrable_const _) (integrable_norm_std.const_mul _),
            integral_const, integral_const_mul]
          simp [hM1]
      _ ≤ _ := by linarith

/-! #### Positive mass -/

lemma lev_pos_apply (hm : 0 < m) (t : ℝ) (y : Eι) :
    lev m S c g t y = m⁻¹ * Real.log (Zf m S c g t y) := by
  simp [lev, hm.ne', Zf, wt]

theorem lev_pos_good (hm : 0 < m) (hc : ∀ t, HasDerivAt c (c' t) t) (hcb : ∀ t, |c t| ≤ 1)
    (hc'b : ∀ t, |c' t| ≤ 1) (hG : Good g D p H K) :
    ∃ K', Good (lev m S c g) (Df m S c c' g D p H) (pf m S c g p) (Hf m S c g p H) K' := by
  have hm0 : 0 ≤ m := hm.le
  have hK := hG.K_nonneg
  set h : ℝ → Eι → ℝ := fun t y => Real.exp (m * g t y) with hh
  set Dh : ℝ → Eι → ℝ := fun t y => m * D t y * Real.exp (m * g t y) with hDh
  set ph : ℝ → Eι → Eι := fun t y => (m * Real.exp (m * g t y)) • p t y with hph
  set Hh : ℝ → Eι → Eι →L[ℝ] Eι :=
    fun t y => (m * Real.exp (m * g t y)) • (H t y + m • rank1 (p t y)) with hHh
  have h1 : ∀ t y, HasFDerivAt (fun x : ℝ × Eι => h x.1 x.2) (jointL (Dh t y) (ph t y)) (t, y) := by
    intro t y
    have := ((hG.joint t y).const_mul m).exp
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jointL_apply, inner_smul_left, hDh, hph]; ring
  have h2 : ∀ t y, HasFDerivAt (ph t) (Hh t y) y := by
    intro t y
    have hc1 : HasFDerivAt (fun y => m * Real.exp (m * g t y))
        (m • (Real.exp (m * g t y) • (m • innerSL ℝ (p t y)))) y :=
      (((hG.space t y).const_mul m).exp).const_mul m
    have := hc1.smul (hG.hess t y)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [hHh, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, rank1_apply, innerSL_apply_apply, smul_eq_mul,
      smul_add, smul_smul]
    module
  have hE : ∀ t y, Real.exp (m * g t y) ≤ Real.exp (m * K) * Real.exp (m * ‖y‖) := by
    intro t y
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (le_abs_self _).trans (hG.gb t y)
    nlinarith
  set A := (1 + m) * (1 + K + m) * Real.exp (m * K) with hA
  have hAb : ∀ {X : ℝ}, 0 ≤ X → X ≤ (1 + m) * (1 + K + m) → ∀ t y,
      X * Real.exp (m * g t y) ≤ A * Real.exp (m * ‖y‖) := by
    intro X hX0 hX t y
    calc X * Real.exp (m * g t y) ≤ ((1 + m) * (1 + K + m)) *
        (Real.exp (m * K) * Real.exp (m * ‖y‖)) :=
          mul_le_mul hX (hE t y) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hA]; ring
  have hb0 : ∀ t y, |h t y| ≤ A * Real.exp (m * ‖y‖) := fun t y => by
    rw [hh, abs_of_pos (Real.exp_pos _), ← one_mul (Real.exp _)]
    exact hAb zero_le_one (by nlinarith) t y
  have hb1 : ∀ t y, |Dh t y| ≤ A * Real.exp (m * ‖y‖) := fun t y => by
    simp only [hDh]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hm0]
    calc m * |D t y| * Real.exp (m * g t y) ≤ (m * K) * Real.exp (m * g t y) := by
          gcongr; exact hG.Db t y
      _ ≤ _ := hAb (by positivity) (by nlinarith) t y
  have hb2 : ∀ t y, ‖ph t y‖ ≤ A * Real.exp (m * ‖y‖) := fun t y => by
    simp only [hph]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hm0]
    calc m * Real.exp (m * g t y) * ‖p t y‖ ≤ m * Real.exp (m * g t y) * 1 := by
          gcongr; exact hG.pnorm t y
      _ = m * Real.exp (m * g t y) := mul_one _
      _ ≤ _ := hAb hm0 (by nlinarith) t y
  have hb3 : ∀ t y, ‖Hh t y‖ ≤ A * Real.exp (m * ‖y‖) := fun t y => by
    simp only [hHh]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hm0]
    have hp1 := hG.pnorm t y
    have hr : ‖rank1 (p t y)‖ ≤ 1 := (norm_rank1_le _).trans (mul_le_one_aux hp1 (norm_nonneg _) hp1)
    have hX : ‖H t y + m • rank1 (p t y)‖ ≤ K + m := by
      refine (norm_add_le _ _).trans (add_le_add (hG.Hb t y) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm0]
      nlinarith [norm_nonneg (rank1 (p t y))]
    calc m * Real.exp (m * g t y) * ‖H t y + m • rank1 (p t y)‖ ≤
        m * Real.exp (m * g t y) * (K + m) := by gcongr
      _ = (m * (K + m)) * Real.exp (m * g t y) := by ring
      _ ≤ _ := hAb (by positivity) (by nlinarith) t y
  have hJ := fun t y => core_joint hc hcb hc'b S hm0 h1 h2 hb0 hb1 hb2 hb3 t y
  have hHJ := fun t y => core_hess hcb S hm0 h2 hb2 hb3 t y
  -- integrability of the tilted integrands
  have iX : ∀ t y, Integrable (fun ξ => wt m S c g t y ξ •
      (H t (y + c t • S ξ) + m • rank1 (p t (y + c t • S ξ)))) γ := fun t y =>
    integrable_wt_smul hG hm0 hcb t y
      ((((hG.Hmeas t).comp (by fun_prop)).aestronglyMeasurable).add
        ((continuous_rank1.comp ((hG.pcont t).comp (by fun_prop))).aestronglyMeasurable.const_smul m))
      (C := K + m) (fun ξ => by
        have hp1 := hG.pnorm t (y + c t • S ξ)
        have hr := (norm_rank1_le (p t (y + c t • S ξ))).trans (mul_le_one_aux hp1 (norm_nonneg _) hp1)
        refine (norm_add_le _ _).trans (add_le_add (hG.Hb t _) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm0]
        nlinarith [norm_nonneg (rank1 (p t (y + c t • S ξ)))])
  -- the four identities
  have I1 : ∀ t y, ∫ ξ, Dh t (y + c t • S ξ) ∂γ =
      m * ∫ ξ, wt m S c g t y ξ * D t (y + c t • S ξ) ∂γ := fun t y => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hDh, wt]; ring
  have I2 : ∀ t y, ∫ ξ, ph t (y + c t • S ξ) ∂γ =
      m • ∫ ξ, wt m S c g t y ξ • p t (y + c t • S ξ) ∂γ := fun t y => by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hph, wt, smul_smul]
  have I4 : ∀ t y, ∫ ξ, Hh t (y + c t • S ξ) ∂γ =
      m • ∫ ξ, wt m S c g t y ξ • (H t (y + c t • S ξ) + m • rank1 (p t (y + c t • S ξ))) ∂γ :=
    fun t y => by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hHh, wt, smul_smul]
  have I3 : ∀ t y, ∫ ξ, trS S (Hh t (y + c t • S ξ)) ∂γ =
      m * trS S (∫ ξ, wt m S c g t y ξ •
        (H t (y + c t • S ξ) + m • rank1 (p t (y + c t • S ξ))) ∂γ) := fun t y => by
    rw [← trSL_apply, ← (trSL S).integral_comp_comm (iX t y), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hHh, wt, trSL_apply, ← smul_smul]
    rw [← trSL_apply, map_smul, trSL_apply, smul_eq_mul]
  have hZdef : ∀ t y, (∫ ξ, h t (y + c t • S ξ) ∂γ) = Zf m S c g t y := fun t y => rfl
  have htrS : ∀ (a : ℝ) (X : Eι →L[ℝ] Eι), trS S (a • X) = a * trS S X := fun a X => by
    rw [← trSL_apply, map_smul, trSL_apply, smul_eq_mul]
  set Me := ∫ ξ, Real.exp ((m * ‖S‖) * ‖ξ‖) ∂γ with hMe
  set Me' := ∫ ξ, Real.exp (-(m * ‖S‖) * ‖ξ‖) ∂γ with hMe'
  have hMepos : 0 < Me := integral_exp_pos (integrable_exp_mul_norm _)
  have hMe'pos : 0 < Me' := integral_exp_pos (integrable_exp_mul_norm _)
  have hMe1 : 1 ≤ Me := by
    have : ∫ ξ, (1 : ℝ) ∂γ ≤ Me :=
      integral_mono (integrable_const _) (integrable_exp_mul_norm _) fun ξ => by
        simp only; exact Real.one_le_exp (by positivity)
    simpa using this
  have hMe'1 : Me' ≤ 1 := by
    have : Me' ≤ ∫ ξ, (1 : ℝ) ∂γ :=
      integral_mono (integrable_exp_mul_norm _) (integrable_const _) fun ξ => by
        simp only
        have := mul_nonneg (mul_nonneg hm0 (norm_nonneg S)) (norm_nonneg ξ)
        exact Real.exp_le_one_iff.2 (by linarith)
    simpa using this
  have hL : 0 ≤ Real.log Me - Real.log Me' := by
    linarith [Real.log_nonneg hMe1, Real.log_nonpos hMe'pos.le hMe'1]
  refine ⟨K + 2 * m + Fintype.card ι * (‖S‖ * ‖S‖) * (K + m) +
    m⁻¹ * (Real.log Me - Real.log Me'), ?_⟩
  have hn : 0 ≤ (Fintype.card ι : ℝ) * (‖S‖ * ‖S‖) * (K + m) := by positivity
  have hL' : 0 ≤ m⁻¹ * (Real.log Me - Real.log Me') := mul_nonneg (inv_nonneg.2 hm0) hL
  refine ⟨fun t y => ?_, fun t y => ?_, fun t y i => ?_, fun t y => ?_, fun t y => ?_,
    fun t y => ?_, fun t y => ?_⟩
  · -- joint derivative
    have hZpos := Zf_pos (S := S) hG hm0 hcb t y
    have e : (fun x : ℝ × Eι => lev m S c g x.1 x.2) =
        fun x => m⁻¹ * Real.log (∫ ξ, h x.1 (x.2 + c x.1 • S ξ) ∂γ) := by
      funext x; rw [lev_pos_apply hm]; rfl
    rw [e]
    have := ((hJ t y).log hZpos.ne').const_mul m⁻¹
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [hZdef, I1, I2, I3]
    simp only [FunLike.coe_smul, Pi.smul_apply, jointL_apply, smul_eq_mul, Df, pf,
      Mf, htrS, real_inner_smul_left]
    field_simp
  · -- Hessian
    have hZpos := Zf_pos (S := S) hG hm0 hcb t y
    have epf : pf m S c g p t =
        fun y' => (m * Zf m S c g t y')⁻¹ • ∫ ξ, ph t (y' + c t • S ξ) ∂γ := by
      funext y'
      rw [I2, smul_smul, pf]
      congr 1
      have := (Zf_pos (S := S) hG hm0 hcb t y').ne'
      field_simp
    rw [epf]
    have hZy : HasFDerivAt (fun y' => m * Zf m S c g t y')
        (m • innerSL ℝ (∫ ξ, ph t (y + c t • S ξ) ∂γ)) y := by
      have := ((hJ t y).comp y (hasFDerivAt_prodMk_right t y)).const_mul m
      refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    have hinv := (hasDerivAt_inv (mul_ne_zero hm.ne' hZpos.ne')).comp_hasFDerivAt y hZy
    have hprod := hinv.smul (hHJ t y)
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [I4, I2]
    simp only [Hf, Mf, pf, add_apply, sub_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      rank1_apply, innerSL_apply_apply, real_inner_smul_left, smul_smul, smul_eq_mul]
    simp only [Function.comp_apply]
    have hZ0 := hZpos.ne'
    have hm' : m ≠ 0 := hm.ne'
    generalize (∫ (ξ : Eι), wt m S c g t y ξ • p t (y + c t • S ξ) ∂γ) = I
    generalize (∫ (ξ : Eι), wt m S c g t y ξ •
      (H t (y + c t • S ξ) + m • rank1 (p t (y + c t • S ξ))) ∂γ) = M
    generalize Zf m S c g t y = Z at hZ0 ⊢
    rw [show (m * Z)⁻¹ * m = Z⁻¹ by field_simp]
    rw [show -((m * Z) ^ 2)⁻¹ * m * (m * ⟪I, v⟫) * m = -(m * (Z⁻¹ * ⟪I, v⟫ * Z⁻¹)) by
      field_simp]
    rw [neg_smul, ← sub_eq_add_neg]
  · exact pf_nonneg hG hm0 hcb t y i
  · exact pf_sum hG hm0 hcb t y
  · have := norm_Hf_le (S := S) hG hm0 hcb t y
    linarith
  · have := abs_Df_le (S := S) (c' := c') hG hm0 hcb (hcc_of hcb hc'b) t y
    linarith
  · -- growth
    rw [lev_pos_apply hm]
    have hZ := Zf_pos (S := S) hG hm0 hcb t y
    have hup : Zf m S c g t y ≤ Real.exp (m * (K + ‖y‖)) * Me := by
      rw [hMe, ← integral_const_mul]
      exact integral_mono (integrable_wt hG hm0 hcb t y)
        ((integrable_exp_mul_norm _).const_mul _) fun ξ => wt_le hG hm0 hcb t y ξ
    have hlo : Real.exp (-(m * (K + ‖y‖))) * Me' ≤ Zf m S c g t y := by
      rw [hMe', ← integral_const_mul]
      exact integral_mono ((integrable_exp_mul_norm _).const_mul _)
        (integrable_wt hG hm0 hcb t y) fun ξ => wt_ge hG hm0 hcb t y ξ
    have l1 : Real.log (Zf m S c g t y) ≤ m * (K + ‖y‖) + Real.log Me := by
      have := Real.log_le_log hZ hup
      rwa [Real.log_mul (Real.exp_pos _).ne' hMepos.ne', Real.log_exp] at this
    have l2 : -(m * (K + ‖y‖)) + Real.log Me' ≤ Real.log (Zf m S c g t y) := by
      have := Real.log_le_log (by positivity) hlo
      rwa [Real.log_mul (Real.exp_pos _).ne' hMe'pos.ne', Real.log_exp] at this
    have hmi : 0 ≤ m⁻¹ := inv_nonneg.2 hm0
    have u1 := mul_le_mul_of_nonneg_left l1 hmi
    have u2 := mul_le_mul_of_nonneg_left l2 hmi
    have e1 : m⁻¹ * (m * (K + ‖y‖) + Real.log Me) = (K + ‖y‖) + m⁻¹ * Real.log Me := by
      field_simp
    have e2 : m⁻¹ * (-(m * (K + ‖y‖)) + Real.log Me') = -(K + ‖y‖) + m⁻¹ * Real.log Me' := by
      field_simp
    rw [e1] at u1
    rw [e2] at u2
    have hlogMe : 0 ≤ Real.log Me := Real.log_nonneg hMe1
    have hlogMe' : Real.log Me' ≤ 0 := Real.log_nonpos hMe'pos.le hMe'1
    have v1 : m⁻¹ * Real.log Me ≤ m⁻¹ * (Real.log Me - Real.log Me') :=
      mul_le_mul_of_nonneg_left (by linarith) hmi
    have v2 : -(m⁻¹ * (Real.log Me - Real.log Me')) ≤ m⁻¹ * Real.log Me' := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) hmi
    rw [abs_le]
    constructor <;> nlinarith

theorem lev_good (hm : 0 ≤ m) (hc : ∀ t, HasDerivAt c (c' t) t) (hcb : ∀ t, |c t| ≤ 1)
    (hc'b : ∀ t, |c' t| ≤ 1) (hG : Good g D p H K) :
    ∃ K', Good (lev m S c g) (Df m S c c' g D p H) (pf m S c g p) (Hf m S c g p H) K' := by
  rcases hm.eq_or_lt with h | h
  · subst h; exact lev_zero_good hc hcb hc'b hG
  · exact lev_pos_good h hc hcb hc'b hG

end Weights

end Levels

/-! ### The innermost function: log-sum-exp -/

section Base

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Eι" => EuclideanSpace ℝ ι

/-- The standard basis vector. -/
def eb (i : ι) : Eι := EuclideanSpace.single i 1

lemma inner_eb (i : ι) (v : Eι) : ⟪eb i, v⟫ = v i := by
  rw [eb, EuclideanSpace.inner_single_left]; simp

lemma norm_eb (i : ι) : ‖(eb i : Eι)‖ = 1 := by simp [eb]

lemma eb_apply (i j : ι) : (eb i : Eι) j = if j = i then 1 else 0 := by
  simp [eb]

lemma sum_smul_eb_apply (a : ι → ℝ) (j : ι) : (∑ i, a i • (eb i : Eι)) j = a j := by
  simp [eb_apply]

lemma hasFDerivAt_coord (i : ι) (y : Eι) :
    HasFDerivAt (fun y : Eι => y i) (innerSL ℝ (eb i)) y := by
  have e : (fun y : Eι => y i) = fun y => innerSL ℝ (eb i) y := funext fun y => by
    rw [innerSL_apply_apply, inner_eb]
  rw [e]
  exact (innerSL ℝ (eb i)).hasFDerivAt

variable (w : ι → ℝ)

def Zs (y : Eι) : ℝ := ∑ i, w i * Real.exp (y i)

def sm (y : Eι) (i : ι) : ℝ := w i * Real.exp (y i) / Zs w y

/-- The softmax vector (the gradient of log-sum-exp). -/
def smx (y : Eι) : Eι := ∑ i, sm w y i • eb i

/-- The diagonal operator `v ↦ (q_i v_i)_i`. -/
def diagC (q : Eι) : Eι →L[ℝ] Eι := ∑ i, q i • (innerSL ℝ (eb i)).smulRight (eb i)

/-- The Hessian of log-sum-exp. -/
def Hlse (y : Eι) : Eι →L[ℝ] Eι := diagC (smx w y) - rank1 (smx w y)

variable {w}

lemma Zs_pos [Nonempty ι] (hw : ∀ i, 0 < w i) (y : Eι) : 0 < Zs w y :=
  Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty

lemma smx_apply (y : Eι) (j : ι) : smx w y j = sm w y j := sum_smul_eb_apply _ j

lemma sm_nonneg (hw : ∀ i, 0 < w i) (y : Eι) (i : ι) : 0 ≤ sm w y i := by
  unfold sm
  exact div_nonneg (mul_pos (hw i) (Real.exp_pos _)).le
    (Finset.sum_nonneg fun j _ => (mul_pos (hw j) (Real.exp_pos _)).le)

lemma sum_sm [Nonempty ι] (hw : ∀ i, 0 < w i) (y : Eι) : ∑ i, sm w y i = 1 := by
  unfold sm
  rw [← Finset.sum_div]
  exact div_self (Zs_pos hw y).ne'

lemma hasFDerivAt_Zs (y : Eι) :
    HasFDerivAt (Zs w) (∑ i, (w i * Real.exp (y i)) • innerSL ℝ (eb i)) y := by
  have : HasFDerivAt (fun y : Eι => ∑ i, w i * Real.exp (y i))
      (∑ i, w i • (Real.exp (y i) • innerSL ℝ (eb i))) y :=
    HasFDerivAt.fun_sum fun i _ => ((hasFDerivAt_coord i y).exp).const_mul (w i)
  refine this.congr_fderiv ?_
  simp only [smul_smul]

lemma Zs_deriv_eq [Nonempty ι] (hw : ∀ i, 0 < w i) (y : Eι) :
    ∑ i, (w i * Real.exp (y i)) • innerSL ℝ (eb i) = Zs w y • innerSL ℝ (smx w y) := by
  rw [smx, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_smul, sm, mul_div_cancel₀ _ (Zs_pos hw y).ne']

lemma hasFDerivAt_lse [Nonempty ι] (hw : ∀ i, 0 < w i) (y : Eι) :
    HasFDerivAt (logSumExpW w) (innerSL ℝ (smx w y)) y := by
  have := (hasFDerivAt_Zs (w := w) y).log (Zs_pos hw y).ne'
  rw [Zs_deriv_eq hw, smul_smul, inv_mul_cancel₀ (Zs_pos hw y).ne', one_smul] at this
  exact this

lemma hasFDerivAt_sm [Nonempty ι] (hw : ∀ i, 0 < w i) (y : Eι) (i : ι) :
    HasFDerivAt (fun y => sm w y i)
      (sm w y i • (innerSL ℝ (eb i) - innerSL ℝ (smx w y))) y := by
  have hZ := (Zs_pos hw y).ne'
  have h1 : HasFDerivAt (fun y : Eι => w i * Real.exp (y i))
      (w i • (Real.exp (y i) • innerSL ℝ (eb i))) y :=
    ((hasFDerivAt_coord i y).exp).const_mul (w i)
  have h2 : HasFDerivAt (fun y : Eι => (Zs w y)⁻¹)
      ((-(Zs w y ^ 2)⁻¹) • (Zs w y • innerSL ℝ (smx w y))) y := by
    have := (hasDerivAt_inv hZ).comp_hasFDerivAt y (hasFDerivAt_Zs (w := w) y)
    rw [Zs_deriv_eq hw] at this
    exact this
  have := h1.mul h2
  have e : (fun y : Eι => sm w y i) = fun y => w i * Real.exp (y i) * (Zs w y)⁻¹ :=
    funext fun y => by rw [sm, div_eq_mul_inv]
  rw [e]
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, sub_apply, sm]
  field_simp
  ring

lemma hasFDerivAt_smx [Nonempty ι] (hw : ∀ i, 0 < w i) (y : Eι) :
    HasFDerivAt (smx w) (Hlse w y) y := by
  have : HasFDerivAt (fun y => ∑ i, sm w y i • (eb i : Eι))
      (∑ i, (sm w y i • (innerSL ℝ (eb i) - innerSL ℝ (smx w y))).smulRight (eb i)) y :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_sm hw y i).smul_const (eb i)
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [Hlse, diagC, sub_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    sub_apply, innerSL_apply_apply, rank1_apply, smul_eq_mul, smx_apply]
  conv_rhs => rw [smx, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, ← sub_smul]
  have e : (∑ i, sm w y i • (eb i : Eι)) = smx w y := rfl
  rw [e]
  congr 1
  ring

lemma norm_diagC_le {q : Eι} (hnn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) : ‖diagC q‖ ≤ 1 := by
  unfold diagC
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖q i • (innerSL ℝ (eb i)).smulRight (eb i)‖ ≤ ∑ i, q i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_eb,
          Real.norm_eq_abs, abs_of_nonneg (hnn i)]
        simp
    _ = 1 := hs

lemma abs_lse_le [Nonempty ι] (hw : ∀ i, 0 < w i) (i₀ : ι) (y : Eι) :
    |logSumExpW w y| ≤ |Real.log (∑ i, w i)| + |Real.log (w i₀)| + ‖y‖ := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hZ := Zs_pos hw y
  have hco : ∀ j, |y j| ≤ ‖y‖ := fun j => by
    have := PiLp.norm_apply_le y j
    rwa [Real.norm_eq_abs] at this
  have hup : Zs w y ≤ (∑ i, w i) * Real.exp ‖y‖ := by
    rw [Zs, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ((le_abs_self _).trans (hco j))) (hw j).le
  have hlo : w i₀ * Real.exp (-‖y‖) ≤ Zs w y := by
    calc w i₀ * Real.exp (-‖y‖) ≤ w i₀ * Real.exp (y i₀) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_abs_le (y i₀), hco i₀]))
            (hw i₀).le
      _ ≤ Zs w y := Finset.single_le_sum (f := fun j => w j * Real.exp (y j))
          (fun j _ => (mul_pos (hw j) (Real.exp_pos _)).le) (Finset.mem_univ i₀)
  have l1 := Real.log_le_log hZ hup
  have l2 := Real.log_le_log (by have := hw i₀; positivity) hlo
  rw [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp] at l1
  rw [Real.log_mul (hw i₀).ne' (Real.exp_pos _).ne', Real.log_exp] at l2
  have : logSumExpW w y = Real.log (Zs w y) := rfl
  rw [this, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (w i₀)), abs_nonneg (Real.log (∑ i, w i))]
  · linarith [le_abs_self (Real.log (∑ i, w i)), abs_nonneg (Real.log (w i₀))]

/-- The innermost function is in the regularity class. -/
theorem good_lse [Nonempty ι] (hw : ∀ i, 0 < w i) (i₀ : ι) :
    Good (fun _ y => logSumExpW w y) (fun _ _ => 0) (fun _ y => smx w y) (fun _ y => Hlse w y)
      (2 + |Real.log (∑ i, w i)| + |Real.log (w i₀)|) := by
  have hp1 : ∀ y, ‖smx w y‖ ≤ 1 := fun y =>
    norm_le_one_of_simplex (fun i => by rw [smx_apply]; exact sm_nonneg hw y i)
      (by simp only [smx_apply]; exact sum_sm hw y)
  refine ⟨fun t y => ?_, fun t y => hasFDerivAt_smx hw y, fun t y i => ?_, fun t y => ?_,
    fun t y => ?_, fun t y => ?_, fun t y => ?_⟩
  · have := (hasFDerivAt_lse hw y).comp (t, y)
      (hasFDerivAt_snd : HasFDerivAt (fun x : ℝ × Eι => x.2) (ContinuousLinearMap.snd ℝ ℝ Eι) (t, y))
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  · rw [smx_apply]; exact sm_nonneg hw y i
  · simp only [smx_apply]; exact sum_sm hw y
  · refine (norm_sub_le _ _).trans ?_
    have h1 := norm_diagC_le (q := smx w y) (fun i => by rw [smx_apply]; exact sm_nonneg hw y i)
      (by simp only [smx_apply]; exact sum_sm hw y)
    have h2 := (norm_rank1_le (smx w y)).trans (mul_le_one_aux (hp1 y) (norm_nonneg _) (hp1 y))
    linarith [abs_nonneg (Real.log (∑ i, w i)), abs_nonneg (Real.log (w i₀))]
  · simp only [abs_zero]; positivity
  · have := abs_lse_le hw i₀ y
    linarith

end Base

/-! ### Pairing with matrices, the invariant step -/

section Pairing

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Eι" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- `pair B X = Σ_{ab} B_ab ⟪e_a, X e_b⟫`. -/
def pair (B : Matrix ι ι ℝ) (X : Eι →L[ℝ] Eι) : ℝ := ∑ a, ∑ b, B a b * ⟪eb a, X (eb b)⟫

def pairL (B : Matrix ι ι ℝ) : (Eι →L[ℝ] Eι) →L[ℝ] ℝ :=
  ∑ a, ∑ b, B a b • (innerSL ℝ (eb a)).comp (ContinuousLinearMap.apply ℝ Eι (eb b))

lemma pairL_apply (B : Matrix ι ι ℝ) (X : Eι →L[ℝ] Eι) : pairL B X = pair B X := by
  simp [pairL, pair]

lemma pair_add_left (B B' : Matrix ι ι ℝ) (X : Eι →L[ℝ] Eι) :
    pair (B + B') X = pair B X + pair B' X := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_smul_left (a : ℝ) (B : Matrix ι ι ℝ) (X : Eι →L[ℝ] Eι) :
    pair (a • B) X = a * pair B X := by
  simp [pair, Finset.mul_sum, mul_assoc]

lemma pair_zero_left (X : Eι →L[ℝ] Eι) : pair 0 X = 0 := by simp [pair]

lemma pair_add_right (B : Matrix ι ι ℝ) (X Y : Eι →L[ℝ] Eι) :
    pair B (X + Y) = pair B X + pair B Y := by
  rw [← pairL_apply, map_add, pairL_apply, pairL_apply]

lemma pair_smul_right (B : Matrix ι ι ℝ) (a : ℝ) (X : Eι →L[ℝ] Eι) :
    pair B (a • X) = a * pair B X := by
  rw [← pairL_apply, map_smul, pairL_apply, smul_eq_mul]

lemma pair_rank1 (B : Matrix ι ι ℝ) (q : Eι) :
    pair B (rank1 q) = ∑ a, ∑ b, B a b * (q a * q b) := by
  simp only [pair, rank1_apply, inner_smul_right, inner_eb]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_comm, inner_eb]; ring

lemma pair_diagC (B : Matrix ι ι ℝ) (q : Eι) : pair B (diagC q) = ∑ a, B a a * q a := by
  have h : ∀ b, diagC q (eb b) = q b • eb b := fun b => by
    simp only [diagC, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_eb, eb_apply, smul_smul]
    simp
  simp only [pair, h, inner_smul_right, inner_eb, eb_apply]
  simp

lemma le_pair_rank1 {B : Matrix ι ι ℝ} {ρ : ℝ} (hB : ∀ a b, ρ ≤ B a b) {q : Eι}
    (hnn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) : ρ ≤ pair B (rank1 q) := by
  rw [pair_rank1]
  calc ρ = ∑ a, ∑ b, ρ * (q a * q b) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hs]; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hB a b) (mul_nonneg (hnn a) (hnn b))

lemma pair_diagC_le {B : Matrix ι ι ℝ} {D0 : ℝ} (hB : ∀ i, B i i ≤ D0) {q : Eι}
    (hnn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) : pair B (diagC q) ≤ D0 := by
  rw [pair_diagC]
  calc ∑ a, B a a * q a ≤ ∑ a, D0 * q a :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hB a) (hnn a)
    _ = D0 := by rw [← Finset.mul_sum, hs, mul_one]

/-- The square-root operator of a covariance matrix, as in `multivariateGaussian`. -/
def sqrtL (Γ : Matrix ι ι ℝ) : Eι →L[ℝ] Eι := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ)

lemma sqrtL_eb (Γ : Matrix ι ι ℝ) (k : ι) :
    sqrtL Γ (eb k) = ∑ a, CFC.sqrt Γ a k • eb a := by
  ext j
  rw [sum_smul_eb_apply, sqrtL, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, eb_apply]

lemma trS_sqrtL {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (X : Eι →L[ℝ] Eι) :
    trS (sqrtL Γ) X = pair Γ X := by
  set R := CFC.sqrt Γ with hR
  have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)).isHermitian
  have hsym : ∀ a b, R a b = R b a := fun a b => by
    have := hRh.apply a b; simpa using this.symm
  have hRR : R * R = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg
  have hk : ∀ k, ⟪sqrtL Γ (EuclideanSpace.basisFun ι ℝ k),
      X (sqrtL Γ (EuclideanSpace.basisFun ι ℝ k))⟫ = ∑ a, ∑ b, R a k * R b k * ⟪eb a, X (eb b)⟫ := by
    intro k
    rw [EuclideanSpace.basisFun_apply, ← eb, sqrtL_eb]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, Finset.mul_sum, ← hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [trS, hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← hRR, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [hsym k b]

variable {m : ℝ} {c c' : ℝ → ℝ} {g D : ℝ → EuclideanSpace ℝ ι → ℝ}
  {p : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {H : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {K : ℝ}

/-- **The invariant step.**  One level transports the Guerra bound from the inner level to the
outer one, with the replica term `(m' - m) ρ`. -/
lemma inv_step (hG : Good g D p H K) (hm : 0 ≤ m) (hcb : ∀ t, |c t| ≤ 1)
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) {θ κ σ : ℝ} (hκ : 0 ≤ κ)
    (hcc : c θ * c' θ = σ * κ) (B B' : Matrix ι ι ℝ) (hB' : B' = B + σ • Γ) {m' R ρ : ℝ}
    (hρ : ∀ z, (m' - m) * ρ ≤ (m' - m) * pair B' (rank1 (p θ z)))
    (hIH : ∀ z, D θ z + κ * pair B' (H θ z + m' • rank1 (p θ z)) ≤ κ * R) (y : Eι) :
    Df m (sqrtL Γ) c c' g D p H θ y +
        κ * pair B (Hf m (sqrtL Γ) c g p H θ y + m • rank1 (pf m (sqrtL Γ) c g p θ y)) ≤
      κ * (R - (m' - m) * ρ) := by
  set S := sqrtL Γ with hS
  set X : Eι → Eι →L[ℝ] Eι := fun ξ =>
    H θ (y + c θ • S ξ) + m • rank1 (p θ (y + c θ • S ξ)) with hX
  have hXb : ∀ ξ, ‖X ξ‖ ≤ K + m := fun ξ => by
    have hp1 := hG.pnorm θ (y + c θ • S ξ)
    have hr := (norm_rank1_le (p θ (y + c θ • S ξ))).trans (mul_le_one_aux hp1 (norm_nonneg _) hp1)
    refine (norm_add_le _ _).trans (add_le_add (hG.Hb θ _) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
    nlinarith [norm_nonneg (rank1 (p θ (y + c θ • S ξ)))]
  have hXm : AEStronglyMeasurable X γ :=
    (((hG.Hmeas θ).comp (by fun_prop)).aestronglyMeasurable).add
      ((continuous_rank1.comp ((hG.pcont θ).comp (by fun_prop))).aestronglyMeasurable.const_smul m)
  have iX : Integrable (fun ξ => wt m S c g θ y ξ • X ξ) γ :=
    integrable_wt_smul hG hm hcb θ y hXm hXb
  have iD : Integrable (fun ξ => wt m S c g θ y ξ * D θ (y + c θ • S ξ)) γ := by
    have := integrable_wt_smul (S := S) hG hm hcb θ y (f := fun ξ => D θ (y + c θ • S ξ))
      (((hG.Dmeas θ).comp (by fun_prop)).aestronglyMeasurable) (C := K)
      (fun ξ => by rw [Real.norm_eq_abs]; exact hG.Db θ _)
    simpa [smul_eq_mul] using this
  have iP : Integrable (fun ξ => wt m S c g θ y ξ * pair B' (X ξ)) γ := by
    have := (pairL B').integrable_comp iX
    refine this.congr (ae_of_all _ fun ξ => ?_)
    simp only [pairL_apply, pair_smul_right]
  have hpairM : pair B' (Mf m S c g p H θ y) =
      (Zf m S c g θ y)⁻¹ * ∫ ξ, wt m S c g θ y ξ * pair B' (X ξ) ∂γ := by
    rw [Mf, pair_smul_right, ← pairL_apply, ← (pairL B').integral_comp_comm iX]
    simp only [pairL_apply, pair_smul_right]
  have e1 : Hf m S c g p H θ y + m • rank1 (pf m S c g p θ y) = Mf m S c g p H θ y :=
    sub_add_cancel _ _
  have e2 : Df m S c c' g D p H θ y + κ * pair B (Mf m S c g p H θ y) =
      (Zf m S c g θ y)⁻¹ * ∫ ξ, wt m S c g θ y ξ *
        (D θ (y + c θ • S ξ) + κ * pair B' (X ξ)) ∂γ := by
    rw [Df, hcc, hS, trS_sqrtL hΓ, ← hS]
    have : σ * κ * pair Γ (Mf m S c g p H θ y) + κ * pair B (Mf m S c g p H θ y) =
        κ * pair B' (Mf m S c g p H θ y) := by
      rw [hB', pair_add_left, pair_smul_left]; ring
    rw [add_assoc, this, hpairM]
    simp only [mul_add]
    rw [integral_add iD (by simpa [mul_left_comm] using iP.const_mul κ)]
    have : ∫ ξ, wt m S c g θ y ξ * (κ * pair B' (X ξ)) ∂γ =
        κ * ∫ ξ, wt m S c g θ y ξ * pair B' (X ξ) ∂γ := by
      rw [← integral_const_mul]; congr 1; funext ξ; ring
    rw [this]; ring
  rw [e1, e2]
  refine avg_le hG hm hcb θ y ?_ fun ξ => ?_
  · refine (iD.add (iP.const_mul κ)).congr (ae_of_all _ fun ξ => ?_)
    simp only [Pi.add_apply]; ring
  · have h1 := hIH (y + c θ • S ξ)
    have h2 := hρ (y + c θ • S ξ)
    have e3 : pair B' (X ξ) = pair B' (H θ (y + c θ • S ξ) + m' • rank1 (p θ (y + c θ • S ξ))) -
        (m' - m) * pair B' (rank1 (p θ (y + c θ • S ξ))) := by
      simp only [hX, pair_add_right, pair_smul_right]; ring
    rw [e3]
    nlinarith

end Pairing

/-! ### The level list: regularity, invariant, endpoints -/

section Lists

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Eι" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The four interpolated objects of a nested function: value, time derivative,
spatial gradient, spatial Hessian. -/
structure Quad (ι : Type) [Fintype ι] where
  g : ℝ → EuclideanSpace ℝ ι → ℝ
  D : ℝ → EuclideanSpace ℝ ι → ℝ
  p : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  H : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι

/-- The innermost function `logSumExpW w` with its derivatives. -/
def qBase (w : ι → ℝ) : Quad ι :=
  ⟨fun _ y => logSumExpW w y, fun _ _ => 0, fun _ y => smx w y, fun _ y => Hlse w y⟩

/-- The interpolated nested functional of a level list `(m, Γ, ρ)` (outermost first),
Gaussian scale `cos θ`. -/
def qY (w : ι → ℝ) : List (ℝ × Matrix ι ι ℝ × ℝ) → Quad ι
  | [] => qBase w
  | e :: L =>
    ⟨lev e.1 (sqrtL e.2.1) Real.cos (qY w L).g,
      Df e.1 (sqrtL e.2.1) Real.cos (fun t => -Real.sin t) (qY w L).g (qY w L).D (qY w L).p
        (qY w L).H,
      pf e.1 (sqrtL e.2.1) Real.cos (qY w L).g (qY w L).p,
      Hf e.1 (sqrtL e.2.1) Real.cos (qY w L).g (qY w L).p (qY w L).H⟩

/-- The mass of the outermost level of a list (`1` for the empty list). -/
def headM : List (ℝ × Matrix ι ι ℝ × ℝ) → ℝ
  | [] => 1
  | e :: _ => e.1

/-- The Guerra remainder `D0 - Σ (m_{l+1} - m_l) ρ_l` of a list. -/
def Rv (D0 : ℝ) : List (ℝ × Matrix ι ι ℝ × ℝ) → ℝ
  | [] => D0
  | e :: L => Rv D0 L - (headM L - e.1) * e.2.2

/-- Admissibility of the running covariance `B` along the list. -/
def Adm (D0 : ℝ) : List (ℝ × Matrix ι ι ℝ × ℝ) → Matrix ι ι ℝ → Prop
  | [], B => ∀ i, B i i ≤ D0
  | e :: L, B => (∀ a b, e.2.2 ≤ (B - e.2.1) a b) ∧ Adm D0 L (B - e.2.1)

/-- Monotone masses in `[0, 1]` and PSD covariances. -/
def Valid : List (ℝ × Matrix ι ι ℝ × ℝ) → Prop
  | [] => True
  | e :: L => 0 ≤ e.1 ∧ e.1 ≤ headM L ∧ e.2.1.PosSemidef ∧ Valid L

/-- `κ(θ) = sin θ cos θ`. -/
def kap (θ : ℝ) : ℝ := Real.sin θ * Real.cos θ

theorem good_list [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ L : List (ℝ × Matrix ι ι ℝ × ℝ), Valid L →
      ∃ K, Good (qY w L).g (qY w L).D (qY w L).p (qY w L).H K
  | [], _ => ⟨_, good_lse (w := w) hw (Classical.arbitrary ι)⟩
  | e :: L, hV => by
    obtain ⟨K, hK⟩ := good_list hw L hV.2.2.2
    exact lev_good (S := sqrtL e.2.1) hV.1 (fun t => Real.hasDerivAt_cos t)
      (fun t => Real.abs_cos_le_one t) (fun t => by rw [abs_neg]; exact Real.abs_sin_le_one t) hK

theorem inv_list [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (D0 : ℝ) :
    ∀ L : List (ℝ × Matrix ι ι ℝ × ℝ), Valid L → ∀ θ, 0 ≤ kap θ → ∀ B, Adm D0 L B → ∀ y,
      (qY w L).D θ y + kap θ * pair B ((qY w L).H θ y + headM L • rank1 ((qY w L).p θ y)) ≤
        kap θ * Rv D0 L
  | [], _, θ, hκ, B, hB, y => by
    have hG := good_lse (w := w) hw (Classical.arbitrary ι)
    show 0 + kap θ * pair B (Hlse w y + (1 : ℝ) • rank1 (smx w y)) ≤ kap θ * D0
    rw [one_smul, Hlse, sub_add_cancel, zero_add]
    exact mul_le_mul_of_nonneg_left (pair_diagC_le hB (hG.pnn θ y) (hG.psum θ y)) hκ
  | e :: L, hV, θ, hκ, B, hB, y => by
    obtain ⟨K, hK⟩ := good_list hw L hV.2.2.2
    have hIH := inv_list hw D0 L hV.2.2.2 θ hκ (B - e.2.1) hB.2
    refine inv_step (c := Real.cos) (c' := fun t => -Real.sin t) hK hV.1
      (fun t => Real.abs_cos_le_one t) hV.2.2.1 hκ (σ := -1) (by simp [kap]; ring) B (B - e.2.1)
      (by rw [neg_one_smul, sub_eq_add_neg]) (m' := headM L) (fun z => ?_) hIH y
    exact mul_le_mul_of_nonneg_left (le_pair_rank1 hB.1 (hK.pnn θ z) (hK.psum θ z))
      (sub_nonneg.2 hV.2.1)

lemma lev_cos_pi2 (m : ℝ) (S : Eι →L[ℝ] Eι) (g : ℝ → Eι → ℝ) (y : Eι) :
    lev m S Real.cos g (π / 2) y = g (π / 2) y := by
  unfold lev
  simp only [Real.cos_pi_div_two, zero_smul, add_zero, integral_const, probReal_univ,
    one_smul]
  split_ifs with h
  · rfl
  · rw [Real.log_exp]; field_simp

lemma qY_g_pi2 (w : ι → ℝ) : ∀ L : List (ℝ × Matrix ι ι ℝ × ℝ),
    (qY w L).g (π / 2) = fun y => logSumExpW w y
  | [] => rfl
  | e :: L => by
    funext y
    show lev e.1 (sqrtL e.2.1) Real.cos (qY w L).g (π / 2) y = _
    rw [lev_cos_pi2, qY_g_pi2 w L]

lemma mvGauss_eq_map (Γ : Matrix ι ι ℝ) :
    multivariateGaussian 0 Γ = Measure.map (fun x => sqrtL Γ x) γ := by
  simp only [multivariateGaussian, sqrtL, zero_add]

lemma lev_cos_zero (m : ℝ) (Γ : Matrix ι ι ℝ) (g : ℝ → Eι → ℝ) (hgc : Continuous (g 0))
    (y : Eι) : lev m (sqrtL Γ) Real.cos g 0 y = nestStep m Γ (g 0) y := by
  unfold lev nestStep
  simp only [Real.cos_zero, one_smul]
  rw [mvGauss_eq_map]
  have hφ : AEMeasurable (fun x => sqrtL Γ x) γ := (sqrtL Γ).continuous.aemeasurable
  split_ifs with h
  · rw [integral_map hφ (f := fun z => g 0 (y + z))
      (hgc.comp (continuous_const.add continuous_id) :
        Continuous fun z => g 0 (y + z)).aestronglyMeasurable]
  · rw [integral_map hφ (f := fun z => Real.exp (m * g 0 (y + z)))
      (Real.continuous_exp.comp (continuous_const.mul
        (hgc.comp (continuous_const.add continuous_id))) :
        Continuous fun z => Real.exp (m * g 0 (y + z))).aestronglyMeasurable]

lemma qY_g_zero [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ L : List (ℝ × Matrix ι ι ℝ × ℝ), Valid L →
      (qY w L).g 0 = nestList (L.map fun e => (e.1, e.2.1)) (logSumExpW w)
  | [], _ => rfl
  | e :: L, hV => by
    obtain ⟨K, hK⟩ := good_list hw L hV.2.2.2
    funext y
    show lev e.1 (sqrtL e.2.1) Real.cos (qY w L).g 0 y = nestStep e.1 e.2.1 _ y
    rw [lev_cos_zero _ _ _ (hK.cont 0), qY_g_zero hw L hV.2.2.2]

/-! #### The concrete list `l ↦ (m_l, Γ_l, ρ_l)` -/

variable (mm : ℕ → ℝ) (Γ : ℕ → Matrix ι ι ℝ) (ρ : ℕ → ℝ) (k : ℕ)

lemma headM_range' (hm1 : mm (k + 1) = 1) : ∀ n a, a + n = k + 1 →
    headM ((List.range' a n).map fun l => (mm l, Γ l, ρ l)) = mm a
  | 0, a, h => by
    obtain rfl : a = k + 1 := by omega
    simp [headM, hm1]
  | n + 1, a, _ => by simp [List.range'_succ, headM]

lemma Rv_range' (D0 : ℝ) (hm1 : mm (k + 1) = 1) : ∀ n a, a + n = k + 1 →
    Rv D0 ((List.range' a n).map fun l => (mm l, Γ l, ρ l)) =
      D0 - ∑ l ∈ Finset.Ico a (k + 1), (mm (l + 1) - mm l) * ρ l
  | 0, a, h => by
    obtain rfl : a = k + 1 := by omega
    simp [Rv]
  | n + 1, a, h => by
    simp only [List.range'_succ, List.map_cons, Rv]
    rw [Rv_range' D0 hm1 n (a + 1) (by omega), headM_range' mm Γ ρ k hm1 n (a + 1) (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show a < k + 1 by omega)]
    ring

lemma valid_range' (hm0 : mm 0 = 0) (hmpos : ∀ l, 1 ≤ l → 0 < mm l)
    (hmm : ∀ l, l ≤ k → mm l ≤ mm (l + 1)) (hm1 : mm (k + 1) = 1)
    (hΓ : ∀ l, l ≤ k → (Γ l).PosSemidef) : ∀ n a, a + n = k + 1 →
    Valid ((List.range' a n).map fun l => (mm l, Γ l, ρ l))
  | 0, a, _ => by simp [Valid]
  | n + 1, a, h => by
    simp only [List.range'_succ, List.map_cons, Valid]
    refine ⟨?_, ?_, hΓ a (by omega), valid_range' hm0 hmpos hmm hm1 hΓ n (a + 1) (by omega)⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [hm0]
      · exact (hmpos a ha).le
    · rw [headM_range' mm Γ ρ k hm1 n (a + 1) (by omega)]
      exact hmm a (by omega)

lemma adm_range' (C : Matrix ι ι ℝ) (D0 : ℝ)
    (hdiag : ∀ i, C i i - ∑ l ∈ Finset.range (k + 1), Γ l i i ≤ D0)
    (hpair : ∀ l, l ≤ k → ∀ i j, ρ l ≤ C i j - ∑ l' ∈ Finset.range (l + 1), Γ l' i j) :
    ∀ n a, a + n = k + 1 →
      Adm D0 ((List.range' a n).map fun l => (mm l, Γ l, ρ l)) (C - ∑ l ∈ Finset.range a, Γ l)
  | 0, a, h => by
    obtain rfl : a = k + 1 := by omega
    simp only [List.range'_zero, List.map_nil, Adm]
    intro i
    simpa [Matrix.sub_apply, Matrix.sum_apply] using hdiag i
  | n + 1, a, h => by
    simp only [List.range'_succ, List.map_cons, Adm]
    refine ⟨fun i j => ?_, ?_⟩
    · have := hpair a (by omega) i j
      rw [Finset.sum_range_succ] at this
      simp only [Matrix.sub_apply, Matrix.sum_apply]
      linarith
    · have := adm_range' C D0 hdiag hpair n (a + 1) (by omega)
      rwa [Finset.sum_range_succ, ← sub_sub] at this

end Lists

end LFPPSmallDisorder.U3

namespace LFPPSmallDisorder

open LFPPSmallDisorder.U3

/-- **U3** (`ext:guerra-rsb`): Guerra's replica-symmetry-breaking bound at finite index. -/
theorem P_U3_guerra_finite {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (k : ℕ) (mm : ℕ → ℝ) (Γ : ℕ → Matrix ι ι ℝ)
    (hΓ : ∀ l, l ≤ k → (Γ l).PosSemidef) (hm0 : mm 0 = 0) (hmpos : ∀ l, 1 ≤ l → 0 < mm l)
    (hmm : ∀ l, l ≤ k → mm l ≤ mm (l + 1)) (hm1 : mm (k + 1) = 1) (D0 : ℝ) (ρ : ℕ → ℝ)
    (hdiag : ∀ i, C i i - ∑ l ∈ Finset.range (k + 1), Γ l i i ≤ D0)
    (hpair : ∀ l, l ≤ k → ∀ i j, ρ l ≤ C i j - ∑ l' ∈ Finset.range (l + 1), Γ l' i j) :
    ∫ x, logSumExpW w x ∂(multivariateGaussian 0 C)
      ≤ nestList ((List.range (k + 1)).map fun l => (mm l, Γ l)) (logSumExpW w) 0
        + (D0 - ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) * ρ l) / 2 := by
  set L := (List.range (k + 1)).map fun l => (mm l, Γ l, ρ l) with hL
  have hL' : L = (List.range' 0 (k + 1)).map fun l => (mm l, Γ l, ρ l) := by
    rw [hL, List.range_eq_range']
  have hV : Valid L := hL' ▸ valid_range' mm Γ ρ k hm0 hmpos hmm hm1 hΓ (k + 1) 0 (by omega)
  have hH : headM L = 0 := by rw [hL', headM_range' mm Γ ρ k hm1 (k + 1) 0 (by omega), hm0]
  have hA : Adm D0 L C := by
    have := adm_range' mm Γ ρ k C D0 hdiag hpair (k + 1) 0 (by omega)
    rw [Finset.sum_range_zero, sub_zero] at this
    rwa [hL']
  set R := D0 - ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) * ρ l with hR
  have hRv : Rv D0 L = R := by
    rw [hL', Rv_range' mm Γ ρ k D0 hm1 (k + 1) 0 (by omega), hR, Finset.range_eq_Ico]
  obtain ⟨K, hK⟩ := good_list hw L hV
  set q := qY w L with hq
  obtain ⟨K1, hT⟩ := lev_good (m := 0) (S := sqrtL C) (c := Real.sin) (c' := Real.cos) le_rfl
    (fun t => Real.hasDerivAt_sin t) (fun t => Real.abs_sin_le_one t)
    (fun t => Real.abs_cos_le_one t) hK
  set φ : ℝ → ℝ := fun θ => lev 0 (sqrtL C) Real.sin q.g θ 0 with hφ
  have hder : ∀ θ, HasDerivAt φ (Df 0 (sqrtL C) Real.sin Real.cos q.g q.D q.p q.H θ 0) θ := by
    intro θ
    have := (hT.joint θ 0).comp_hasDerivAt θ
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : EuclideanSpace ℝ ι)))
    exact this.congr_deriv (by simp)
  have hbd : ∀ θ, 0 ≤ kap θ →
      Df 0 (sqrtL C) Real.sin Real.cos q.g q.D q.p q.H θ 0 ≤ kap θ * R := by
    intro θ hκ
    have := inv_step (c := Real.sin) (c' := Real.cos) hK le_rfl
      (fun t => Real.abs_sin_le_one t) hC hκ (σ := 1) (by simp [kap]) 0 C (by simp)
      (m' := headM L) (ρ := 0) (R := Rv D0 L) (fun z => by simp [hH])
      (inv_list hw D0 L hV θ hκ C hA) 0
    rw [pair_zero_left, mul_zero, add_zero, hH, hRv] at this
    simpa using this
  -- ψ = φ - R sin² / 2 is antitone on [0, π/2]
  set ψ : ℝ → ℝ := fun θ => φ θ - R * Real.sin θ ^ 2 / 2 with hψ
  have hψd : ∀ θ, HasDerivAt ψ (Df 0 (sqrtL C) Real.sin Real.cos q.g q.D q.p q.H θ 0 -
      R * (2 * Real.sin θ * Real.cos θ) / 2) θ := by
    intro θ
    have h2 := ((Real.hasDerivAt_sin θ).pow 2).const_mul R |>.div_const 2
    have := (hder θ).sub h2
    exact this.congr_deriv (by norm_num)
  have hanti : AntitoneOn ψ (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun θ _ => (hψd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hψd θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hψd θ).deriv]
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hκ : 0 ≤ kap θ := mul_nonneg hs hc
    have := hbd θ hκ
    simp only [kap] at this
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨le_rfl, by positivity⟩
  have h1 : π / 2 ∈ Set.Icc 0 (π / 2) := ⟨by positivity, le_rfl⟩
  have key := hanti h0 h1 (by positivity)
  have eφ1 : φ (π / 2) = ∫ x, logSumExpW w x ∂(multivariateGaussian 0 C) := by
    simp only [hφ, lev_zero_apply, Real.sin_pi_div_two, one_smul, zero_add, hq, qY_g_pi2]
    rw [mvGauss_eq_map, integral_map (sqrtL C).continuous.aemeasurable
      ((good_lse (w := w) hw (Classical.arbitrary ι)).cont 0).aestronglyMeasurable]
  have eφ0 : φ 0 = nestList ((List.range (k + 1)).map fun l => (mm l, Γ l)) (logSumExpW w) 0 := by
    simp only [hφ, lev_zero_apply, Real.sin_zero, zero_smul, add_zero, integral_const,
      probReal_univ, one_smul]
    rw [hq, qY_g_zero hw L hV, hL, List.map_map]
    rfl
  simp only [hψ, Real.sin_pi_div_two, Real.sin_zero] at key
  rw [eφ1, eφ0] at key
  linarith

end LFPPSmallDisorder
