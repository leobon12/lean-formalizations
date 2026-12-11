import ParameterizedWalk.Joint.ExitLaplace

/-!
# The Laplace transform of the exit time of a ball, in every dimension (revised Lemma 6.8)

Packet PW2-S6. Revised paper of 7 Dec 2026, Lemma 6.8 (PDF p. 41): for the speed-2 Brownian motion `B` and
`T_r = inf{t ≥ 0 : |B_t| = r}`, there is `C_d > 0` with `E_0[e^{-λ T_r}] ≤ C_d e^{-r√λ/2}` when `r√λ ≥ 1/64` (6.13). The paper
uses Bessel functions (6.14); the existing elementary bound `integral_exp_neg_mul_pathExitTime_ball_le` (rate `r√(λ/d)`,
coordinate directions) gives (6.13) only for `d ≤ 4`. Here the same discounted Dynkin argument is run over a finite set `N` of
unit vectors such that every unit vector `u` has `⟨θ, u⟩ > 1/2` for some `θ ∈ N` (a finite subcover of the sphere by open
caps): `E_x[e^{-λ T}] ≤ |N| e^{-r√λ/2}`, for every `r > 0`, `λ ≥ 0` (no lower bound on `r√λ` is needed).

* `exists_finset_capCover`: the finite set `N`;
* `integral_exp_neg_mul_pathExitTime_ball_le_capCover`: `E_x[e^{-λ T_{B_r(x)}}] ≤ |N| e^{-r√λ/2}`;
* `integral_exp_neg_mul_pathExitTime_le_capCover_of_ball_subset`: the same for the exit time of any bounded open set
  containing `B_r(x)`;
* `levelTime`, `levelTime_eq_pathExitTime`: the printed `T_r = inf{t ≥ 0 : |B_t| = r}` is the exit time of `B_r(0)` for a
  continuous path starting at `0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk.Revised.S6

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ## A finite cover of the sphere by caps -/

/-- A finite set of unit vectors such that every unit vector `u` has `⟨θ, u⟩ > 1/2` for some `θ` in the set (compactness of
the unit sphere; the open caps `{u : ⟨θ, u⟩ > 1/2}`, `θ` a unit vector, cover it). -/
theorem exists_finset_capCover (d : ℕ) :
    ∃ N : Finset (Euc d), (∀ θ ∈ N, ‖θ‖ = 1) ∧ ∀ u : Euc d, ‖u‖ = 1 → ∃ θ ∈ N, 1 / 2 < ⟪θ, u⟫ := by
  have hK : IsCompact (Metric.sphere (0 : Euc d) 1) := isCompact_sphere 0 1
  obtain ⟨t, hts, hcov⟩ := hK.elim_nhds_subcover (fun θ => {u : Euc d | 1 / 2 < ⟪θ, u⟫}) (fun θ hθ => by
    refine IsOpen.mem_nhds (isOpen_lt continuous_const (continuous_const.inner continuous_id)) ?_
    have h1 : ‖θ‖ = 1 := by simpa using hθ
    change 1 / 2 < ⟪θ, θ⟫
    rw [real_inner_self_eq_norm_sq, h1]
    norm_num)
  refine ⟨t, fun θ hθ => by simpa using hts θ hθ, fun u hu => ?_⟩
  have hmem : u ∈ Metric.sphere (0 : Euc d) 1 := by simpa using hu
  obtain ⟨θ, hθt, hθu⟩ := mem_iUnion₂.1 (hcov hmem)
  exact ⟨θ, hθt, hθu⟩

/-- The finite cap cover of the sphere of `ℝ^d` used in Lemma 6.8 (a fixed choice). -/
noncomputable def capCover (d : ℕ) : Finset (Euc d) := (exists_finset_capCover d).choose

lemma norm_of_mem_capCover {θ : Euc d} (hθ : θ ∈ capCover d) : ‖θ‖ = 1 :=
  (exists_finset_capCover d).choose_spec.1 θ hθ

lemma exists_mem_capCover {u : Euc d} (hu : ‖u‖ = 1) : ∃ θ ∈ capCover d, 1 / 2 < ⟪θ, u⟫ :=
  (exists_finset_capCover d).choose_spec.2 u hu

/-! ## The bound -/

/-- **Lemma 6.8 for every dimension** (elementary): for the Brownian motion of speed 2 from `x`, the exit time `T` of
`B_r(x)` satisfies `E_x[e^{-λ T}] ≤ |N| e^{-r√λ/2}`, `N = capCover d`. Proof: for a unit vector `θ`,
`E_x[e^{-λT} e^{√λ ⟨θ, B_T - x⟩}] = 1` (discounted Dynkin formula, `Δ e^{a·y} = |a|² e^{a·y}`); at the exit `|B_T - x| = r`, and
some `θ ∈ N` has `⟨θ, B_T - x⟩ > r/2`; sum over `N`. -/
theorem integral_exp_neg_mul_pathExitTime_ball_le_capCover (hd : 1 ≤ d) (x : Euc d) {r lam : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * (pathExitTime (Metric.ball x r) (startAt x ω)).toReal) ∂euclideanWienerLaw d ≤
      (capCover d).card * Real.exp (-(r * Real.sqrt lam / 2)) := by
  have hU : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have hUb : Bornology.IsBounded (Metric.ball x r) := Metric.isBounded_ball
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime (Metric.ball x r) (startAt x ω) with hτdef
  have hτ : IsStoppingTime (speedTwoFiltration d) τ := isStoppingTime_pathExitTime hU x
  have hτm : Measurable τ := hτ.measurable'
  set s := Real.sqrt lam with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam
  -- one exponential
  have hone : ∀ a : Euc d, ‖a‖ ^ 2 = lam → ∫ ω, Real.exp (-lam * (τ ω).toReal) *
      Real.exp ⟪a, startAt x ω (τ ω).toNNReal - x⟫ ∂euclideanWienerLaw d = 1 := by
    intro a ha
    have hC : ContDiff ℝ 2 fun z : Euc d => Real.exp ⟪a, z - x⟫ :=
      (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).exp
    have := integral_exp_neg_mul_exit_eq hd hU hUb isOpen_univ (subset_univ _) hC.contDiffOn hlam
      (fun y _ => by rw [laplacian_exp_inner, ha]) hx
    simpa using this
  have hnorm : ∀ θ ∈ capCover d, ‖s • θ‖ ^ 2 = lam := fun θ hθ => by
    rw [norm_smul, norm_of_mem_capCover hθ, mul_one, Real.norm_eq_abs, sq_abs, hs2]
  let term : Euc d → BrownianPath d → ℝ := fun a ω =>
    Real.exp (-lam * (τ ω).toReal) * Real.exp ⟪a, startAt x ω (τ ω).toNNReal - x⟫
  have hint : ∀ a : Euc d, ‖a‖ ^ 2 = lam → Integrable (term a) (euclideanWienerLaw d) := by
    intro a ha
    by_contra hni
    have h0 := integral_undef hni
    have h1 := hone a ha
    simp only [term] at h0
    rw [h0] at h1
    exact zero_ne_one h1
  let Z : BrownianPath d → ℝ := fun ω => ∑ θ ∈ capCover d, term (s • θ) ω
  have hZint : Integrable Z (euclideanWienerLaw d) :=
    integrable_finsetSum _ fun θ hθ => hint _ (hnorm θ hθ)
  have hZ : ∫ ω, Z ω ∂euclideanWienerLaw d = (capCover d).card := by
    simp only [Z]
    rw [integral_finsetSum _ fun θ hθ => hint _ (hnorm θ hθ)]
    rw [Finset.sum_congr rfl fun θ hθ => hone _ (hnorm θ hθ)]
    simp
  have hE : Integrable (fun ω => Real.exp (-lam * (τ ω).toReal)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (hτm.ennreal_toReal.const_mul _).exp.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [ENNReal.toReal_nonneg (a := τ ω)]
  set ρ := r * s / 2 with hρ
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂euclideanWienerLaw d, Real.exp ρ * Real.exp (-lam * (τ ω).toReal) ≤ Z ω := by
    filter_upwards [ae_startAt_exit_mem_frontier hd hU hUb hx] with ω hω
    rw [frontier_ball x hr.ne', mem_sphere_iff_norm] at hω
    set z := startAt x ω (τ ω).toNNReal - x with hz
    have hzr : ‖z‖ = r := hω
    have hu : ‖r⁻¹ • z‖ = 1 := by
      rw [norm_smul, hzr, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    obtain ⟨θ, hθN, hθu⟩ := exists_mem_capCover hu
    have hinner : ρ ≤ ⟪s • θ, z⟫ := by
      have h1 : ⟪θ, r⁻¹ • z⟫ = r⁻¹ * ⟪θ, z⟫ := real_inner_smul_right _ _ _
      rw [h1] at hθu
      have h2 : r / 2 < ⟪θ, z⟫ := by
        rw [lt_inv_mul_iff₀ hr] at hθu
        linarith
      rw [real_inner_smul_left, hρ]
      have : s * (r / 2) ≤ s * ⟪θ, z⟫ := mul_le_mul_of_nonneg_left h2.le hs0
      linarith
    have htermpos : ∀ a ω', 0 ≤ term a ω' := fun a ω' => by
      simp only [term]
      positivity
    calc Real.exp ρ * Real.exp (-lam * (τ ω).toReal)
        ≤ Real.exp ⟪s • θ, z⟫ * Real.exp (-lam * (τ ω).toReal) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hinner) (Real.exp_pos _).le
      _ = term (s • θ) ω := by simp only [term, hz]; ring
      _ ≤ Z ω := Finset.single_le_sum (f := fun θ => term (s • θ) ω) (fun i _ => htermpos _ _) hθN
  have hmono := integral_mono_ae (hE.const_mul (Real.exp ρ)) hZint hpt
  rw [integral_const_mul, hZ] at hmono
  have hρ' : -(r * Real.sqrt lam / 2) = -ρ := by rw [hρ]
  rw [hρ', Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Lemma 6.8 (every dimension) for the exit time of a bounded open set `W ⊇ B_r(x)`: `T_W` dominates the exit time of the
ball. -/
theorem integral_exp_neg_mul_pathExitTime_le_capCover_of_ball_subset (hd : 1 ≤ d) (x : Euc d) {r lam : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) {W : Set (Euc d)} (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hsub : Metric.ball x r ⊆ W) :
    ∫ ω, Real.exp (-lam * (pathExitTime W (startAt x ω)).toReal) ∂euclideanWienerLaw d ≤
      (capCover d).card * Real.exp (-(r * Real.sqrt lam / 2)) := by
  refine le_trans (integral_mono_ae ?_ ?_ ?_) (integral_exp_neg_mul_pathExitTime_ball_le_capCover hd x hr hlam)
  · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
    · exact ((isStoppingTime_pathExitTime hW x).measurable'.ennreal_toReal.const_mul _).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [ENNReal.toReal_nonneg (a := pathExitTime W (startAt x ω))]
  · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
    · exact ((isStoppingTime_pathExitTime Metric.isOpen_ball x).measurable'.ennreal_toReal.const_mul _).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [ENNReal.toReal_nonneg (a := pathExitTime (Metric.ball x r) (startAt x ω))]
  · filter_upwards [ae_pathExitTime_ne_top hd hWb x] with ω hω
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith))
    exact ENNReal.toReal_mono hω (pathExitTime_le_of_subset hsub _)

/-! ## The printed `T_r` -/

/-- The printed `T_r = inf{t ≥ 0 : |f_t| = r}` of a path (`∞` if `|f|` never takes the value `r`). -/
noncomputable def levelTime (r : ℝ) (f : BrownianPath d) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // ‖f t‖ = r}, ((t : ℝ≥0) : ℝ≥0∞)

/-- For a continuous path starting at `0` and `r > 0`, the printed `T_r` is the exit time of `B_r(0)`: a time with
`|f_t| ≥ r` is preceded by a time with `|f_s| = r` (intermediate values on `[0, t]`). -/
theorem levelTime_eq_pathExitTime {f : BrownianPath d} (hf : f 0 = 0) {r : ℝ} (hr : 0 < r) :
    levelTime r f = pathExitTime (Metric.ball 0 r) f := by
  apply le_antisymm
  · refine le_iInf fun t => ?_
    have ht : ¬ ‖f t.1‖ < r := by
      have := t.2
      simpa [mem_ball_iff_norm] using this
    rw [not_lt] at ht
    -- intermediate values of `s ↦ ‖f s‖` on `[0, t]`
    have hcont : ContinuousOn (fun s : ℝ≥0 => ‖f s‖) (Icc 0 t.1) := (continuous_norm.comp f.continuous).continuousOn
    have hivt := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t.1) hcont
    have hmem : r ∈ Icc (‖f 0‖) (‖f t.1‖) := ⟨by rw [hf, norm_zero]; exact hr.le, ht⟩
    obtain ⟨s, hs, hfs⟩ := hivt hmem
    exact (iInf_le_of_le ⟨s, hfs⟩ le_rfl).trans (ENNReal.coe_le_coe.2 hs.2)
  · refine le_iInf fun t => ?_
    refine continuousExitTime_le_of_not_mem ?_
    simp [t.2]

end ParameterizedWalk.Revised.S6
