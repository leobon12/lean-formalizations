import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import BouRabeeGwynne.Harmonic
import ParameterizedWalk.Analysis.FundamentalSolution

/-!
# The weak maximum principle for `C²` subharmonic functions (missing item M2 of the W5 notes)

Paper/blueprint: the "classical weak maximum principle" used in Lemma 9.2, (G3), and Corollary 9.11.

* `laplacian_nonpos_of_isLocalMax`: at a local maximum of a function that is `C²` near the point, `Δu ≤ 0`
  (second-derivative test along the coordinate lines, from Mathlib's `isLocalMin_of_deriv_deriv_pos`).
* `le_of_laplacian_nonneg`: if `U` is bounded and open, `u ∈ C²(U) ∩ C(Ū)`, `Δu ≥ 0` in `U` and `u ≤ M` on
  `∂U`, then `u ≤ M` on `Ū` (perturbation `u + ε‖x‖²`, `Δ(ε‖x‖²) = 2dε > 0`).
* Corollaries: minimum principle, two-sided bound for harmonic functions, comparison principle.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- One-dimensional second-derivative test: at a local maximum `deriv (deriv g) a ≤ 0`. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt g a)
    (hmax : IsLocalMax g a) : deriv (deriv g) a ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hd : deriv g a = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin g a := isLocalMin_of_deriv_deriv_pos h hd hc
  have hconst : g =ᶠ[𝓝 a] fun _ => g a := by
    filter_upwards [hmin, hmax] with y h1 h2 using le_antisymm h2 h1
  have h0 : deriv g =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
    simp
  rw [h0.deriv_eq] at h
  simp at h

/-- Along a line, the second derivative of a function that is `C²` near `x` is the Hessian. -/
theorem deriv_deriv_line_eq {u : Euc d → ℝ} {x : Euc d} {W : Set (Euc d)} (hW : IsOpen W)
    (hxW : x ∈ W) (hu : ContDiffOn ℝ 2 u W) (e : Euc d) :
    deriv (deriv fun t : ℝ => u (x + t • e)) 0 = fderiv ℝ (fun y => fderiv ℝ u y e) x e := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have hcont : Continuous fun t : ℝ => x + t • e := by fun_prop
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ W :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hxW)
  have hdiff : ∀ y ∈ W, DifferentiableAt ℝ u y := fun y hy =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hW.mem_nhds hy)
  have h1 : deriv (fun t : ℝ => u (x + t • e)) =ᶠ[𝓝 0] fun t => fderiv ℝ u (x + t • e) e := by
    filter_upwards [hnhds] with t ht
    exact ((hdiff _ ht).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [h1.deriv_eq]
  have hC1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ u y e) W :=
    (hu.fderiv_of_isOpen hW (by norm_num)).clm_apply contDiffOn_const
  have hk : DifferentiableAt ℝ (fun y => fderiv ℝ u y e) x :=
    (hC1.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hxW)
  have hk' : HasFDerivAt (fun y => fderiv ℝ u y e) (fderiv ℝ (fun y => fderiv ℝ u y e) x)
      ((fun t : ℝ => x + t • e) 0) := by simpa using hk.hasFDerivAt
  have := hk'.comp_hasDerivAt (0 : ℝ) (hline 0)
  exact this.deriv

/-- **Second-derivative test**: at a local maximum of a function that is `C²` on an open neighbourhood,
the Laplacian is nonpositive. -/
theorem laplacian_nonpos_of_isLocalMax {u : Euc d → ℝ} {x : Euc d} {W : Set (Euc d)} (hW : IsOpen W)
    (hxW : x ∈ W) (hu : ContDiffOn ℝ 2 u W) (hmax : IsLocalMax u x) : Δ u x ≤ 0 := by
  rw [laplacian_eq_sum_coordinate_second hW hu hxW]
  refine Finset.sum_nonpos fun i _ => ?_
  set e := EuclideanSpace.basisFun (Fin d) ℝ i
  rw [← deriv_deriv_line_eq hW hxW hu e]
  have hcx : ContinuousAt (fun t : ℝ => x + t • e) 0 := by fun_prop
  have hux : ContinuousAt u x := hu.continuousOn.continuousAt (hW.mem_nhds hxW)
  have hmax' : IsLocalMax u ((fun t : ℝ => x + t • e) 0) := by simpa using hmax
  exact deriv_deriv_nonpos_of_isLocalMax (hux.comp_of_eq hcx (by simp))
    (IsLocalMax.comp_continuous (g := fun t : ℝ => x + t • e) (b := 0) hmax' hcx)

/-- `Δ‖x‖² = 2d`. -/
theorem laplacian_norm_sq (x : Euc d) : Δ (fun y : Euc d => ‖y‖ ^ 2) x = 2 * d := by
  rw [laplacian_eq_sum_coordinate_second isOpen_univ (contDiff_norm_sq ℝ).contDiffOn (mem_univ x)]
  have h : ∀ i : Fin d, fderiv ℝ (fun y : Euc d => fderiv ℝ (fun y : Euc d => ‖y‖ ^ 2) y
      (EuclideanSpace.basisFun (Fin d) ℝ i)) x (EuclideanSpace.basisFun (Fin d) ℝ i) = 2 := by
    intro i
    set e := EuclideanSpace.basisFun (Fin d) ℝ i
    have hf : (fun y : Euc d => fderiv ℝ (fun y : Euc d => ‖y‖ ^ 2) y e) =
        fun y => 2 * ⟪e, y⟫_ℝ := by
      funext y
      rw [fderiv_norm_sq_apply]
      simp [real_inner_comm]
    rw [hf]
    have : HasFDerivAt (fun y : Euc d => 2 * ⟪e, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ e) x :=
      ((innerSL ℝ e).hasFDerivAt).const_mul 2
    rw [this.fderiv]
    simp [e]
  simp_rw [h]
  simp
  ring

/-- **Weak maximum principle.** Let `U` be bounded and open in `ℝ^d` (`d ≥ 1`), `u ∈ C²(U)` continuous
on `Ū` with `Δu ≥ 0` in `U`. If `u ≤ M` on `∂U`, then `u ≤ M` on `Ū`. -/
theorem le_of_laplacian_nonneg (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hc : ContinuousOn u (closure U)) (hΔ : ∀ x ∈ U, 0 ≤ Δ u x) {M : ℝ}
    (hM : ∀ x ∈ frontier U, u x ≤ M) : ∀ x ∈ closure U, u x ≤ M := by
  intro x₀ hx₀
  by_contra hlt
  rw [not_le] at hlt
  have hcpt : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨R, hR⟩ : ∃ R, ∀ y ∈ closure U, ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
    exact ⟨R, fun y hy => by simpa using hR hy⟩
  have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (hR x₀ hx₀)
  set ε : ℝ := (u x₀ - M) / (2 * (R ^ 2 + 1)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  set v : Euc d → ℝ := fun y => u y + ε * ‖y‖ ^ 2 with hv
  have hvc : ContinuousOn v (closure U) := hc.add (by fun_prop)
  obtain ⟨x₁, hx₁, hmax⟩ := hcpt.exists_isMaxOn ⟨x₀, hx₀⟩ hvc
  have hv₀ : u x₀ ≤ v x₁ := by
    have := hmax hx₀
    simp only [hv, mem_ofPred_eq] at this
    nlinarith [sq_nonneg ‖x₀‖]
  have hεR : ε * R ^ 2 < u x₀ - M := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg R]
  by_cases hx₁U : x₁ ∈ U
  · -- interior maximum: contradiction with `Δv > 0`
    have hloc : IsLocalMax v x₁ := by
      filter_upwards [hU.mem_nhds hx₁U] with y hy using hmax (subset_closure hy)
    have hnonpos := laplacian_nonpos_of_isLocalMax hU hx₁U
      (hu.add (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn)) hloc
    have hsum : Δ v x₁ = Δ u x₁ + ε * (2 * d) := by
      have h1 : ContDiffAt ℝ 2 u x₁ := hu.contDiffAt (hU.mem_nhds hx₁U)
      have h2 : ContDiffAt ℝ 2 (fun y : Euc d => ε * ‖y‖ ^ 2) x₁ :=
        contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt
      have := h1.laplacian_add h2
      rw [show v = u + fun y : Euc d => ε * ‖y‖ ^ 2 from rfl, this]
      congr 1
      have h3 : (fun y : Euc d => ε * ‖y‖ ^ 2) = ε • fun y : Euc d => ‖y‖ ^ 2 := by
        funext y; simp [smul_eq_mul]
      rw [h3, laplacian_smul ε (contDiff_norm_sq ℝ).contDiffAt, smul_eq_mul, laplacian_norm_sq]
    have : (0 : ℝ) < ε * (2 * d) := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    linarith [hΔ x₁ hx₁U]
  · -- boundary maximum
    have hfr : x₁ ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hx₁, hx₁U⟩
    have h1 := hM x₁ hfr
    have h2 : ‖x₁‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR x₁ hx₁) 2
    have : v x₁ ≤ M + ε * R ^ 2 := by
      simp only [hv]
      nlinarith
    linarith

/-- **Weak minimum principle** for `Δu ≤ 0`. -/
theorem ge_of_laplacian_nonpos (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hc : ContinuousOn u (closure U)) (hΔ : ∀ x ∈ U, Δ u x ≤ 0) {m : ℝ}
    (hm : ∀ x ∈ frontier U, m ≤ u x) : ∀ x ∈ closure U, m ≤ u x := by
  intro x hx
  have h := le_of_laplacian_nonneg hd hU hUb (u := fun y => -u y) hu.neg hc.neg
    (fun y hy => by
      have : Δ (fun y => -u y) y = -Δ u y := by
        rw [show (fun y => -u y) = -u from rfl, laplacian_neg]
        rfl
      rw [this]; linarith [hΔ y hy]) (M := -m) (fun y hy => by linarith [hm y hy]) x hx
  linarith

/-- **Maximum principle for harmonic functions**: `|u| ≤ M` on `∂U` implies `|u| ≤ M` on `Ū`. -/
theorem abs_le_of_isHarmonicOn (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : Euc d → ℝ} (hu : IsHarmonicOn u U)
    (hc : ContinuousOn u (closure U)) {M : ℝ} (hM : ∀ x ∈ frontier U, |u x| ≤ M) :
    ∀ x ∈ closure U, |u x| ≤ M := by
  intro x hx
  rw [abs_le]
  constructor
  · exact ge_of_laplacian_nonpos hd hU hUb hu.1 hc (fun y hy => (hu.2 y hy).le)
      (fun y hy => (abs_le.1 (hM y hy)).1) x hx
  · exact le_of_laplacian_nonneg hd hU hUb hu.1 hc (fun y hy => (hu.2 y hy).ge)
      (fun y hy => (abs_le.1 (hM y hy)).2) x hx

/-- **Comparison principle**: if `Δu ≥ Δv` in `U` and `u ≤ v` on `∂U` then `u ≤ v` on `Ū`. -/
theorem le_of_laplacian_le (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u v : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U) (huc : ContinuousOn u (closure U))
    (hvc : ContinuousOn v (closure U)) (hΔ : ∀ x ∈ U, Δ v x ≤ Δ u x)
    (hb : ∀ x ∈ frontier U, u x ≤ v x) : ∀ x ∈ closure U, u x ≤ v x := by
  intro x hx
  have h := le_of_laplacian_nonneg hd hU hUb (u := fun y => u y - v y) (hu.sub hv) (huc.sub hvc)
    (fun y hy => by
      have h1 : ContDiffAt ℝ 2 u y := hu.contDiffAt (hU.mem_nhds hy)
      have h2 : ContDiffAt ℝ 2 v y := hv.contDiffAt (hU.mem_nhds hy)
      rw [show (fun y => u y - v y) = u - v from rfl, h1.laplacian_sub h2]
      linarith [hΔ y hy]) (M := 0) (fun y hy => by linarith [hb y hy]) x hx
  linarith

end ParameterizedWalk
