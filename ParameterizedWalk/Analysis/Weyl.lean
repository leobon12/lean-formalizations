import ParameterizedWalk.Analysis.LaplacianProduct
import ParameterizedWalk.Analysis.Representation
import ParameterizedWalk.Analysis.NewtonianPotential
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weyl's lemma for continuous weakly harmonic functions (Paper Cor 9.7.A, blueprint W5 §9)

A function `h` continuous on an open set `O ⊆ ℝ^d` with `∫ h Δφ = 0` for every `φ ∈ C_c^∞(O)`
(`IsWeaklyHarmonicOn h O`) is smooth and harmonic in `O` (`contDiffOn_of_isWeaklyHarmonicOn`,
`isHarmonicOn_of_isWeaklyHarmonicOn`).

Route (no mean value property is needed). Fix `closedBall x₀ r ⊆ O`, a cutoff `χ ∈ C_c^∞(B_r(x₀))`
with `χ = 1` near `closedBall x₀ (3r/4)`, and `x ∈ B_{r/2}(x₀)`. Testing the weak equation with
`φ_ε = χ · Γ^ε(· - x)` (`Γ^ε` the smooth regularisation of the fundamental solution, `-ΔΓ^ε = ψ_ε`) and
the product rule for the Laplacian give
`∫ ψ_ε(y - x) h(y) χ(y) dy = ∫ h(y) (2⟨∇χ(y), ∇Γ^ε(y - x)⟩ + Γ^ε(y - x) Δχ(y)) dy`;
as `ε → 0` (approximate identity on the left, dominated convergence on the right, where `|y - x| ≥ r/4`)
`h(x) = ∫ h(y) (2⟨∇χ(y), ∇Γ(y - x)⟩ + Γ(y - x) Δχ(y)) dy` (`eq_integral_cutoffKernel`). The kernel is
only evaluated on the annulus `r/4 ≤ |x - y| ≤ 3r/2`, where `Γ`, `∇Γ` agree with smooth compactly
supported kernels; so on `B_{r/2}(x₀)` the function `h` is a sum of two convolutions of compactly
supported integrable functions with `C_c^∞` kernels, hence smooth (Mathlib
`HasCompactSupport.contDiff_convolution_right`).
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `h` is weakly harmonic in `O`: `∫ h Δφ = 0` for every `φ ∈ C_c^∞(O)`. -/
def IsWeaklyHarmonicOn (h : Euc d → ℝ) (O : Set (Euc d)) : Prop :=
  ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, h x * Δ φ x = 0

/-! ### Small facts about cutoffs and kernels -/

theorem continuous_regularizedLaplacian_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (regularizedLaplacian d ε) := by
  have he : 0 < ε ^ 2 := by positivity
  unfold regularizedLaplacian
  exact continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
    fun x => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne')

theorem continuous_gradient_of_contDiff {χ : Euc d → ℝ} {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ)
    (hn : 1 ≤ n) : Continuous (gradient χ) :=
  (toDual ℝ (Euc d)).symm.continuous.comp (hχ.continuous_fderiv (by
    intro h; rw [h] at hn; exact absurd hn (by simp)))

theorem support_gradient_subset (χ : Euc d → ℝ) : support (gradient χ) ⊆ tsupport χ := by
  intro y hy
  by_contra h
  exact hy (gradient_eq_zero_of_notMem_tsupport h)

theorem support_laplacian_subset (χ : Euc d → ℝ) : support (Δ χ) ⊆ tsupport χ := by
  intro y hy
  by_contra h
  exact hy (laplacian_eq_zero_of_notMem_tsupport h)

theorem gradient_eq_zero_of_eqOn_one {χ : Euc d → ℝ} {V : Set (Euc d)} (hV : IsOpen V)
    (hχ1 : EqOn χ 1 V) {y : Euc d} (hy : y ∈ V) : gradient χ y = 0 := by
  have : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact hχ1 hz
  rw [gradient, this.fderiv_eq]
  simp

theorem laplacian_eq_zero_of_eqOn_one {χ : Euc d → ℝ} {V : Set (Euc d)} (hV : IsOpen V)
    (hχ1 : EqOn χ 1 V) {y : Euc d} (hy : y ∈ V) : Δ χ y = 0 := by
  have : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact hχ1 hz
  rw [(laplacian_congr_nhds this).eq_of_nhds]
  simp

/-- `‖∇Γ(z)‖ ≤ 1/(a^{d-1} σ_d)` for `‖z‖ ≥ a > 0`. -/
theorem norm_fundamentalGradient_le_of_le (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) {z : Euc d}
    (hz : a ≤ ‖z‖) : ‖fundamentalGradient d z‖ ≤ 1 / (a ^ (d - 1) * unitSphereArea d) := by
  have hσ := unitSphereArea_pos hd
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha hz
  rw [norm_fundamentalGradient hd]
  have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have : a ^ (d - 1) ≤ ‖z‖ ^ (d - 1) := pow_le_pow_left₀ ha.le hz _
  nlinarith [mul_le_mul_of_nonneg_left this hz0.le, mul_pos hz0 hσ]

/-- `Γ^ε(z) → Γ(z)` as `ε → 0⁺`, for `z ≠ 0`. -/
theorem tendsto_regularizedFundamental (hd : 2 ≤ d) {z : Euc d} (hz : z ≠ 0) :
    Tendsto (fun ε => regularizedFundamental d ε z) (𝓝[>] 0) (𝓝 (fundamentalSolution d z)) := by
  have hs : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  have h1 : Tendsto (fun ε : ℝ => ‖z‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
    have : Tendsto (fun ε : ℝ => ‖z‖ ^ 2 + ε ^ 2) (𝓝 0) (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
      (continuous_const.add (continuous_pow 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact (continuousAt_newtonProfile hd hs).tendsto.comp h1

/-- `Δ(χ Γ^ε(· - x)) = -χ ψ_ε(· - x) + 2⟨∇χ, ∇Γ^ε(· - x)⟩ + Γ^ε(· - x) Δχ`. -/
theorem laplacian_mul_regularizedFundamental (hd : 2 ≤ d) {χ : Euc d → ℝ} (hχ : ContDiff ℝ 2 χ)
    {ε : ℝ} (hε : ε ≠ 0) (x y : Euc d) :
    Δ (fun z => χ z * regularizedFundamental d ε (z - x)) y =
      -(χ y * regularizedLaplacian d ε (y - x)) +
        (2 * ⟪gradient χ y, regularizedGradient d ε (y - x)⟫_ℝ +
          regularizedFundamental d ε (y - x) * Δ χ y) := by
  have hg : ContDiff ℝ 2 (fun z => regularizedFundamental d ε (z - x)) :=
    contDiff_regularizedFundamental_sub hd hε x
  rw [laplacian_mul isOpen_univ hχ.contDiffOn hg.contDiffOn (mem_univ y),
    laplacian_regularizedFundamental_sub hd hε x y,
    gradient_eq_of_hasFDerivAt (hasFDerivAt_regularizedFundamental_sub hd hε x y)]
  ring

/-! ### The representation formula -/

/-- The kernel `2⟨∇χ(y), ∇Γ^ε(y - x)⟩ + Γ^ε(y - x) Δχ(y)` (regularised). -/
noncomputable def regularizedCutoffKernel (d : ℕ) (χ : Euc d → ℝ) (ε : ℝ) (x y : Euc d) : ℝ :=
  2 * ⟪gradient χ y, regularizedGradient d ε (y - x)⟫_ℝ + regularizedFundamental d ε (y - x) * Δ χ y

/-- The kernel `2⟨∇χ(y), ∇Γ(y - x)⟩ + Γ(y - x) Δχ(y)` of the representation formula. -/
noncomputable def cutoffKernel (d : ℕ) (χ : Euc d → ℝ) (x y : Euc d) : ℝ :=
  2 * ⟪gradient χ y, fundamentalGradient d (y - x)⟫_ℝ + fundamentalSolution d (y - x) * Δ χ y

theorem support_regularizedCutoffKernel_subset (χ : Euc d → ℝ) (ε : ℝ) (x : Euc d) :
    support (regularizedCutoffKernel d χ ε x) ⊆ tsupport χ := by
  intro y hy
  by_contra h
  apply hy
  simp [regularizedCutoffKernel, gradient_eq_zero_of_notMem_tsupport h,
    laplacian_eq_zero_of_notMem_tsupport h]

theorem continuous_regularizedCutoffKernel (hd : 2 ≤ d) {χ : Euc d → ℝ} (hχ : ContDiff ℝ 2 χ)
    {ε : ℝ} (hε : ε ≠ 0) (x : Euc d) : Continuous (regularizedCutoffKernel d χ ε x) := by
  have hgc : Continuous (gradient χ) := continuous_gradient_of_contDiff hχ (by norm_num)
  unfold regularizedCutoffKernel
  exact (continuous_const.mul (hgc.inner ((continuous_regularizedGradient hε).comp
    (continuous_sub_right x)))).add (((continuous_regularizedFundamental hd hε).comp
      (continuous_sub_right x)).mul (continuous_laplacian hχ))

/-- **Representation of a continuous weakly harmonic function** (step of Weyl's lemma). Let
`χ ∈ C_c^∞(O)` with `χ = 1` on an open `V ⊇ B_a(x)`. Then
`h(x) = ∫ h(y) (2⟨∇χ(y), ∇Γ(y - x)⟩ + Γ(y - x) Δχ(y)) dy`. -/
theorem eq_integral_cutoffKernel (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O) {h : Euc d → ℝ}
    (hh : ContinuousOn h O) (hw : IsWeaklyHarmonicOn h O) {χ : Euc d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O) {V : Set (Euc d)} (hV : IsOpen V)
    (hχ1 : EqOn χ 1 V) {x : Euc d} {a : ℝ} (ha : 0 < a) (hxV : ball x a ⊆ V) :
    h x = ∫ y, h y * cutoffKernel d χ x y := by
  have hd1 : 1 ≤ d := by omega
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hgc : Continuous (gradient χ) := continuous_gradient_of_contDiff hχ (by simp)
  have hΔc : Continuous (Δ χ) := continuous_laplacian hχ2
  have hxV' : x ∈ V := hxV (mem_ball_self ha)
  have hvan : ∀ y, (y ∉ tsupport χ ∨ y ∈ ball x a) → gradient χ y = 0 ∧ Δ χ y = 0 := by
    rintro y (hy | hy)
    · exact ⟨gradient_eq_zero_of_notMem_tsupport hy, laplacian_eq_zero_of_notMem_tsupport hy⟩
    · exact ⟨gradient_eq_zero_of_eqOn_one hV hχ1 (hxV hy),
        laplacian_eq_zero_of_eqOn_one hV hχ1 (hxV hy)⟩
  have hhχ : Continuous fun y => h y * χ y := continuous_mul_of_continuousOn hO hh hχ.continuous hχO
  have hhχc : HasCompactSupport fun y => h y * χ y := hχc.mul_left
  -- the identity for each `ε > 0`
  have hid : ∀ ε : ℝ, 0 < ε → ∫ y, regularizedLaplacian d ε (y - x) * (h y * χ y) =
      ∫ y, h y * regularizedCutoffKernel d χ ε x y := by
    intro ε hε
    have hε0 : ε ≠ 0 := hε.ne'
    have hφ : ContDiff ℝ ∞ (fun z => χ z * regularizedFundamental d ε (z - x)) :=
      hχ.mul (contDiff_regularizedFundamental_sub hd hε0 x)
    have hφc : HasCompactSupport (fun z => χ z * regularizedFundamental d ε (z - x)) :=
      hχc.mul_right
    have hφO : tsupport (fun z => χ z * regularizedFundamental d ε (z - x)) ⊆ O :=
      (tsupport_mul_subset_left).trans hχO
    have h0 := hw _ hφ hφc hφO
    have hfun : (fun y => h y * Δ (fun z => χ z * regularizedFundamental d ε (z - x)) y) =
        fun y => -(regularizedLaplacian d ε (y - x) * (h y * χ y)) +
          h y * regularizedCutoffKernel d χ ε x y := by
      funext y
      rw [laplacian_mul_regularizedFundamental hd hχ2 hε0 x y, regularizedCutoffKernel]
      ring
    have hkc := continuous_regularizedCutoffKernel hd hχ2 hε0 x
    have hksupp := support_regularizedCutoffKernel_subset (d := d) χ ε x
    have hkcs : HasCompactSupport (regularizedCutoffKernel d χ ε x) := hχc.mono' hksupp
    have hI1 : Integrable fun y => regularizedLaplacian d ε (y - x) * (h y * χ y) :=
      (((continuous_regularizedLaplacian_of_ne_zero hε0).comp (continuous_sub_right x)).mul
        hhχ).integrable_of_hasCompactSupport hhχc.mul_left
    have hI2 : Integrable fun y => h y * regularizedCutoffKernel d χ ε x y :=
      integrable_mul_of_continuousOn hO hh hkc hkcs
        ((closure_minimal hksupp (isClosed_tsupport χ)).trans hχO)
    rw [hfun, integral_add (f := fun y => -(regularizedLaplacian d ε (y - x) * (h y * χ y)))
      hI1.neg hI2, integral_neg] at h0
    linarith
  -- the left side converges to `h x`
  obtain ⟨M, hM⟩ := hhχ.bounded_above_of_compact_support hhχc
  have hL : Tendsto (fun ε => ∫ y, regularizedLaplacian d ε (y - x) * (h y * χ y)) (𝓝[>] 0)
      (𝓝 (h x)) := by
    have := tendsto_integral_regularizedLaplacian_mul hd1 hhχ
      (M := M) (fun y => by rw [← Real.norm_eq_abs]; exact hM y) x
    simpa [hχ1 hxV'] using this
  -- the right side converges by dominated convergence
  obtain ⟨b, hb⟩ : ∃ b, tsupport χ ⊆ closedBall x b := hχc.isCompact.isBounded.subset_closedBall x
  set c₁ : ℝ := 1 / (a ^ (d - 1) * unitSphereArea d) with hc₁
  set c₂ : ℝ := |newtonProfile d (a ^ 2)| + |newtonProfile d (b ^ 2 + 1)| with hc₂
  set bnd : Euc d → ℝ := fun y => |h y| * (2 * ‖gradient χ y‖ * c₁ + |Δ χ y| * c₂) with hbnd
  have hbndc : Continuous fun y => 2 * ‖gradient χ y‖ * c₁ + |Δ χ y| * c₂ :=
    ((continuous_const.mul hgc.norm).mul continuous_const).add (hΔc.abs.mul continuous_const)
  have hbndsupp : support (fun y => 2 * ‖gradient χ y‖ * c₁ + |Δ χ y| * c₂) ⊆ tsupport χ := by
    intro y hy
    by_contra h'
    apply hy
    simp [gradient_eq_zero_of_notMem_tsupport h', laplacian_eq_zero_of_notMem_tsupport h']
  have hbndI : Integrable bnd :=
    integrable_mul_of_continuousOn hO hh.abs hbndc (hχc.mono' hbndsupp)
      ((closure_minimal hbndsupp (isClosed_tsupport χ)).trans hχO)
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ y,
      ‖h y * regularizedCutoffKernel d χ ε x y‖ ≤ bnd y := by
    intro ε hε hε1 y
    by_cases hy : y ∈ tsupport χ ∧ y ∉ ball x a
    · have hya : a ≤ ‖y - x‖ := by
        have := hy.2; rw [mem_ball, not_lt, dist_eq_norm] at this; exact this
      have hyb : ‖y - x‖ ≤ b := by
        have := hb hy.1; rw [mem_closedBall, dist_eq_norm] at this; exact this
      have hg : ‖regularizedGradient d ε (y - x)‖ ≤ c₁ :=
        (norm_regularizedGradient_le hd1 ε (y - x)).trans
          (norm_fundamentalGradient_le_of_le hd1 ha hya)
      have hF : |regularizedFundamental d ε (y - x)| ≤ c₂ := by
        have ha2 : 0 < a ^ 2 := by positivity
        refine abs_newtonProfile_add_le hd ha2 ?_ ?_
        · nlinarith [sq_nonneg ε]
        · have : ε ^ 2 ≤ 1 := by nlinarith
          nlinarith
      rw [norm_mul, Real.norm_eq_abs, regularizedCutoffKernel]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |2 * ⟪gradient χ y, regularizedGradient d ε (y - x)⟫_ℝ +
            regularizedFundamental d ε (y - x) * Δ χ y|
          ≤ 2 * (‖gradient χ y‖ * ‖regularizedGradient d ε (y - x)‖) +
            |regularizedFundamental d ε (y - x)| * |Δ χ y| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
            rw [abs_mul, abs_two]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
        _ ≤ 2 * (‖gradient χ y‖ * c₁) + c₂ * |Δ χ y| := by
            gcongr
        _ = 2 * ‖gradient χ y‖ * c₁ + |Δ χ y| * c₂ := by ring
    · have hy' : y ∉ tsupport χ ∨ y ∈ ball x a := (not_and_or.1 hy).imp_right not_not.1
      obtain ⟨h1, h2⟩ := hvan y hy'
      have : regularizedCutoffKernel d χ ε x y = 0 := by simp [regularizedCutoffKernel, h1, h2]
      rw [this, mul_zero, norm_zero]
      have hc₁0 : 0 ≤ c₁ :=
        div_nonneg zero_le_one (mul_nonneg (pow_nonneg ha.le _) (unitSphereArea_pos hd1).le)
      exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg two_pos.le
        (norm_nonneg _)) hc₁0) (mul_nonneg (abs_nonneg _) (by positivity)))
  have hlim : ∀ y, Tendsto (fun ε => h y * regularizedCutoffKernel d χ ε x y) (𝓝[>] 0)
      (𝓝 (h y * cutoffKernel d χ x y)) := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨h1, h2⟩ := hvan y (Or.inr (mem_ball_self ha))
      simp only [regularizedCutoffKernel, cutoffKernel, h1, h2, inner_zero_left, mul_zero,
        add_zero]
      exact tendsto_const_nhds
    · have hz : y - x ≠ 0 := sub_ne_zero.2 hyx
      refine Tendsto.const_mul (h y) ?_
      exact ((tendsto_const_nhds.inner (tendsto_regularizedGradient hz)).const_mul 2).add
        ((tendsto_regularizedFundamental hd hz).mul_const _)
  have hR : Tendsto (fun ε => ∫ y, h y * regularizedCutoffKernel d χ ε x y) (𝓝[>] 0)
      (𝓝 (∫ y, h y * cutoffKernel d χ x y)) := by
    refine tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_ hbndI
      (Eventually.of_forall hlim)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (integrable_mul_of_continuousOn hO hh
        (continuous_regularizedCutoffKernel hd hχ2 (ne_of_gt hε) x)
        (hχc.mono' (support_regularizedCutoffKernel_subset χ ε x))
        ((closure_minimal (support_regularizedCutoffKernel_subset χ ε x)
          (isClosed_tsupport χ)).trans hχO)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      exact Eventually.of_forall (hbound ε hε.1 hε.2)
  have hR' : Tendsto (fun ε => ∫ y, regularizedLaplacian d ε (y - x) * (h y * χ y)) (𝓝[>] 0)
      (𝓝 (∫ y, h y * cutoffKernel d χ x y)) :=
    hR.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hid ε hε).symm)
  exact tendsto_nhds_unique hL hR'

/-! ### Smoothness -/

/-- **Local smoothness** (core of Weyl's lemma): if `closedBall x₀ r ⊆ O`, then a continuous weakly
harmonic `h` agrees on `B_{r/2}(x₀)` with a function in `C^∞(ℝ^d)` (a sum of two convolutions of
compactly supported integrable functions with `C_c^∞` kernels). -/
theorem exists_contDiff_eqOn_of_isWeaklyHarmonicOn (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {h : Euc d → ℝ} (hh : ContinuousOn h O) (hw : IsWeaklyHarmonicOn h O) {x₀ : Euc d} {r : ℝ}
    (hr : 0 < r) (hrO : closedBall x₀ r ⊆ O) :
    ∃ H : Euc d → ℝ, ContDiff ℝ ∞ H ∧ EqOn h H (ball x₀ (r / 2)) := by
  -- the cutoff `χ`
  obtain ⟨χ, V, hχ, hχc, hχW, hV, hKV, hχ1⟩ := exists_cutoff_eq_one
    (isCompact_closedBall x₀ (3 * r / 4)) isOpen_ball
    (closedBall_subset_ball (by linarith : 3 * r / 4 < r))
  have hχO : tsupport χ ⊆ O := hχW.trans (ball_subset_closedBall.trans hrO)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  -- the kernel cutoff `κ`, equal to `1` on the annulus `r/4 ≤ ‖z‖ ≤ 3r/2`
  have hAnnc : IsCompact (closedBall (0 : Euc d) (3 * r / 2) \ ball 0 (r / 4)) :=
    (isCompact_closedBall 0 _).diff isOpen_ball
  have hAnn0 : closedBall (0 : Euc d) (3 * r / 2) \ ball 0 (r / 4) ⊆ {0}ᶜ := by
    intro z hz hz0
    rw [mem_singleton_iff] at hz0
    exact hz.2 (by rw [hz0]; exact mem_ball_self (by positivity))
  obtain ⟨κ, V', hκ, hκc, hκW, hV', hAV', hκ1⟩ :=
    exists_cutoff_eq_one hAnnc isOpen_compl_singleton hAnn0
  -- the smooth kernels
  have hΓs : ContDiffOn ℝ ∞ (fundamentalSolution d) {0}ᶜ := fun z hz => by
    have := contDiffAt_fundamentalSolution_sub hd (n := ∞) (0 : Euc d) (x := z) hz
    simp only [sub_zero] at this
    exact this.contDiffWithinAt
  have hK₀s : ContDiff ℝ ∞ (fun z => κ z • fundamentalSolution d z) :=
    contDiff_smul_of_tsupport_subset isOpen_compl_singleton hκ hκW hΓs
  have hK₁s : ContDiff ℝ ∞ (fun z => κ z • fundamentalGradient d z) :=
    contDiff_smul_of_tsupport_subset isOpen_compl_singleton hκ hκW fun z hz =>
      (contDiffAt_fundamentalGradient hz).contDiffWithinAt
  have hK₀c : HasCompactSupport (fun z => κ z • fundamentalSolution d z) := hκc.smul_right
  have hK₁c : HasCompactSupport (fun z => κ z • fundamentalGradient d z) := hκc.smul_right
  -- the densities
  have hgc : Continuous (gradient χ) := continuous_gradient_of_contDiff hχ (by simp)
  have hgsupp : tsupport (gradient χ) ⊆ tsupport χ :=
    closure_minimal (support_gradient_subset χ) (isClosed_tsupport χ)
  have hΔsupp : tsupport (Δ χ) ⊆ tsupport χ :=
    closure_minimal (support_laplacian_subset χ) (isClosed_tsupport χ)
  have hg₀c : Continuous fun y => h y * Δ χ y :=
    continuous_mul_of_continuousOn hO hh (continuous_laplacian hχ2) (hΔsupp.trans hχO)
  have hg₀cs : HasCompactSupport fun y => h y * Δ χ y :=
    (hχc.mono' (support_laplacian_subset χ)).mul_left
  have hg₁c : Continuous fun y => (-2 * h y) • gradient χ y :=
    continuous_smul_of_continuousOn hO (continuousOn_const.mul hh) hgc (hgsupp.trans hχO)
  have hg₁cs : HasCompactSupport fun y => (-2 * h y) • gradient χ y := by
    refine hχc.mono' fun y hy => ?_
    by_contra h'
    apply hy
    simp [gradient_eq_zero_of_notMem_tsupport h']
  refine ⟨convolution (fun y => h y * Δ χ y) (fun z => κ z • fundamentalSolution d z)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume +
    convolution (fun y => (-2 * h y) • gradient χ y) (fun z => κ z • fundamentalGradient d z)
      (innerSL ℝ) volume, ?_, ?_⟩
  · exact (hK₀c.contDiff_convolution_right _
      (hg₀c.integrable_of_hasCompactSupport hg₀cs).locallyIntegrable hK₀s).add
      (hK₁c.contDiff_convolution_right _
        (hg₁c.integrable_of_hasCompactSupport hg₁cs).locallyIntegrable hK₁s)
  · intro x hx
    rw [mem_ball] at hx
    have hball : ball x (r / 4) ⊆ V := by
      intro y hy
      apply hKV
      rw [mem_closedBall]
      rw [mem_ball] at hy
      linarith [dist_triangle y x x₀]
    rw [eq_integral_cutoffKernel hd hO hh hw hχ hχc hχO hV hχ1 (by positivity) hball]
    have hin : ∀ v w : Euc d, (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) v w = ⟪v, w⟫_ℝ :=
      fun v w => rfl
    simp only [Pi.add_apply, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hin]
    have hI₀ : Integrable fun t => h t * Δ χ t * (κ (x - t) * fundamentalSolution d (x - t)) :=
      (hg₀c.mul (hK₀s.continuous.comp (continuous_sub_left x))).integrable_of_hasCompactSupport
        hg₀cs.mul_right
    have hI₁ : Integrable fun t =>
        ⟪(-2 * h t) • gradient χ t, κ (x - t) • fundamentalGradient d (x - t)⟫_ℝ := by
      refine (hg₁c.inner (hK₁s.continuous.comp (continuous_sub_left x))).integrable_of_hasCompactSupport
        (hg₁cs.mono' ?_)
      intro t ht
      by_contra h'
      apply ht
      have h0 : (-2 * h t) • gradient χ t = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => (-2 * h y) • gradient χ y) h'
      simp only [h0, inner_zero_left]
    rw [← integral_add hI₀ hI₁]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport χ ∧ y ∉ V
    · have hy1 : dist y x₀ < r := by
        have := hχW hy.1; rwa [mem_ball] at this
      have hy2 : 3 * r / 4 < dist y x₀ := by
        by_contra h'
        exact hy.2 (hKV (by rw [mem_closedBall]; linarith))
      have hxy : x - y ∈ closedBall (0 : Euc d) (3 * r / 2) \ ball 0 (r / 4) := by
        rw [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt, ← dist_eq_norm]
        constructor
        · linarith [dist_triangle x x₀ y, dist_comm y x₀]
        · linarith [dist_triangle y x x₀, dist_comm x y]
      have hκ1' : κ (x - y) = 1 := hκ1 (hAV' hxy)
      have hΓ : fundamentalSolution d (y - x) = fundamentalSolution d (x - y) :=
        fundamentalSolution_sub_comm y x
      have hG : fundamentalGradient d (y - x) = -fundamentalGradient d (x - y) := by
        rw [← fundamentalGradient_neg, neg_sub]
      simp only [cutoffKernel, hκ1', one_smul, one_mul, hΓ, hG, inner_neg_right,
        real_inner_smul_left]
      ring
    · obtain ⟨h1, h2⟩ : gradient χ y = 0 ∧ Δ χ y = 0 := by
        rcases (not_and_or.1 hy).imp_right not_not.1 with hy' | hy'
        · exact ⟨gradient_eq_zero_of_notMem_tsupport hy', laplacian_eq_zero_of_notMem_tsupport hy'⟩
        · exact ⟨gradient_eq_zero_of_eqOn_one hV hχ1 hy', laplacian_eq_zero_of_eqOn_one hV hχ1 hy'⟩
      simp [cutoffKernel, h1, h2]

/-- **Weyl's lemma** (continuous form; Paper Cor 9.7.A, blueprint W5 §9): a function continuous on an
open set `O` and weakly harmonic there is smooth in `O`. -/
theorem contDiffOn_of_isWeaklyHarmonicOn (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {h : Euc d → ℝ} (hh : ContinuousOn h O) (hw : IsWeaklyHarmonicOn h O) : ContDiffOn ℝ ∞ h O := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨H, hH, hEq⟩ := exists_contDiff_eqOn_of_isWeaklyHarmonicOn hd hO hh hw (r := ε / 2)
    (by positivity) ((closedBall_subset_ball (by linarith)).trans hεO)
  exact ⟨ball x (ε / 2 / 2), isOpen_ball, mem_ball_self (by positivity),
    hH.contDiffOn.congr fun y hy => hEq hy.2⟩

/-- **Weyl's lemma** (continuous form): a continuous weakly harmonic function is harmonic
(BRG's `IsHarmonicOn`: `C²` with `Δh = 0`). -/
theorem isHarmonicOn_of_isWeaklyHarmonicOn (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsOpen O)
    {h : Euc d → ℝ} (hh : ContinuousOn h O) (hw : IsWeaklyHarmonicOn h O) : IsHarmonicOn h O := by
  have hs := contDiffOn_of_isWeaklyHarmonicOn hd hO hh hw
  have hs2 : ContDiffOn ℝ 2 h O := hs.of_le (by simp)
  refine ⟨hs2, ?_⟩
  have hΔcont : ContinuousOn (Δ h) O := by
    intro x hx
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
    obtain ⟨H, hH, hEq⟩ := exists_contDiff_eqOn_of_isWeaklyHarmonicOn hd hO hh hw (r := ε / 2)
      (by positivity) ((closedBall_subset_ball (by linarith)).trans hεO)
    have hev : h =ᶠ[𝓝 x] H := Filter.eventuallyEq_of_mem (ball_mem_nhds x (by positivity)) hEq
    exact ((continuous_laplacian (hH.of_le (by simp))).continuousAt.congr
      (laplacian_congr_nhds hev).symm).continuousWithinAt
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hΔcont.locallyIntegrableOn hO.measurableSet) fun g hg hgc hgO => by
      have h1 := integral_mul_laplacian_eq_integral_laplacian_mul hO hs2 (hg.of_le (by simp)) hgc hgO
      have h2 := hw g hg hgc hgO
      simp only [smul_eq_mul]
      rw [show (fun x => g x * Δ h x) = fun x => Δ h x * g x by funext x; ring, ← h1, h2]
  have heq : EqOn (Δ h) 0 O := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO hΔcont continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' hO.measurableSet]
    filter_upwards [hae] with x hx hxO using hx hxO
  exact fun x hx => heq hx

end ParameterizedWalk
