import SmallParameterAllDim.R2.UE2.CanonCross
import SmallParameterAllDim.R2.Continuum.InvCross
import HigherDimLQGContinuity.Continuum.Moments
import HigherDimLQGMetric.Sec4.Lemma45Geom
import HigherDimLQGMetric.Sec4.Lemma41Uniform
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# Inverse annulus-crossing moments of every order on ONE window at `d = 2` (packet RB-UE2, parts 3–4)

`invCrossAll_two`: there is `ξ_I > 0` such that for **every** annulus `A(z; a, c)` and **every** order `q > 0` the
inverse `q`-th moment of the `ρ^D`-crossing is bounded uniformly over `ξ ∈ (0, ξ_I]` and every strong `D` at
`(ξ, Q(ξ))` (`normLGFLaw 2`). The window does not depend on `q` (contrast RB-FAT2's `invCross_two`, whose window
`ξ_q` shrinks with `q`; this is the repair RB.md §4 (b) asked for by RB-WIN-1).

1. `unitRho` (part 3): `ρ^D_g = e^{ξ X - L} D^γ_{pinG g}` (`Continuum.rho_repr`) maps the annulus
   `A(c₀; 1/2, 11/5)`, `c₀ = cToR2 ((1+i)/2)`, isometrically onto the annulus of `crossC`; the factor `e^{-qξX}` splits
   off by `ab ≤ a² + b²` (`Continuum.lintegral_exp_mul_le`) and `canonCross_all` bounds `E crossC(D^γ)^{-2q}` on one
   window, for every `q`.
2. `cross_translate`: recentring at `c₀` (`l2_across_scaling` with `r = 1`, `l2_lintegral_recentre`, Cauchy–Schwarz)
   moves the unit annulus to the centre `0`.
3. `cross_scaled_moment_ab`: HDLC's `l2_cross_scaled_moment` for general radii `(a, b)` gives every
   `A(w; r/2, 11r/5)`; the deterministic factor `r^{-qξQ(ξ)}` is at most `1 + r^{-3q}` because `ξ Q(ξ) ∈ [0, 3]`.
4. `across_inv_rpow_le_sum` (deterministic, length metrics): cover `∂B_a(z)` by finitely many balls `B(w, r/2)`,
   `r = 5(c-a)/11`; every crossing of `A(z; a, c)` crosses some `A(w; r/2, 11r/5)`
   (`acrossDist_le_internal'`, the general-radii form of HDLM's `l9b_acrossDist_le_internal`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.UE2

open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd e₁ cToR2)

/-! ### Deterministic covering -/

/-- A path from `B_{ρ₁}(u)` to the outside of `B_{ρ₂}(u)` (`ρ₁ ≤ ρ₂`) has internal length at least the across
distance of `A(u; ρ₁, ρ₂)` (general radii; HDLM's `l9b_acrossDist_le_internal` is `ρ₁ = ρ₂/2`). -/
theorem acrossDist_le_internal' {d : ℕ} (D₀ : ContMetric d) (V : Set (Rd d)) {u x y : Rd d} {ρ₁ ρ₂ : ℝ}
    (h12 : ρ₁ ≤ ρ₂) (hx : ‖x - u‖ < ρ₁) (hy : ρ₂ ≤ ‖y - u‖) : acrossDist D₀ u ρ₁ ρ₂ ≤ D₀.internal V x y := by
  rw [D₀.internal_eq_iInf_len]
  refine le_iInf fun P => le_iInf fun hP => le_iInf fun hP0 => le_iInf fun hP1 => le_iInf fun _ => ?_
  have hcont : ContinuousOn (fun t => ‖P t - u‖) (Icc 0 1) := (hP.sub continuousOn_const).norm
  have hmem : ρ₂ ∈ Icc ((fun t => ‖P t - u‖) 0) ((fun t => ‖P t - u‖) 1) := by
    simp only [hP0, hP1]
    exact ⟨by linarith, hy⟩
  obtain ⟨b, hb, hbu⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hcont' : ContinuousOn (fun t => ‖P t - u‖) (Icc 0 b) := hcont.mono (Icc_subset_Icc le_rfl hb.2)
  have hbu' : ‖P b - u‖ = ρ₂ := hbu
  have hmem' : ρ₁ ∈ Icc ((fun t => ‖P t - u‖) 0) ((fun t => ‖P t - u‖) b) := by
    simp only [hP0, hbu']
    exact ⟨hx.le, h12⟩
  obtain ⟨a', ha', ha'u⟩ := intermediate_value_Icc hb.1 hcont' hmem'
  have hm1 : P a' ∈ sphere u ρ₁ := by rw [mem_sphere, dist_eq_norm]; exact ha'u
  have hm2 : P b ∈ sphere u ρ₂ := by rw [mem_sphere, dist_eq_norm]; exact hbu'
  calc acrossDist D₀ u ρ₁ ρ₂ ≤ ENNReal.ofReal (D₀.1 (P a', P b)) :=
        (iInf₂_le _ hm1).trans (iInf₂_le _ hm2)
    _ ≤ D₀.len P a' b := D₀.ofReal_le_len P ha'.2
    _ ≤ D₀.len P 0 b := D₀.len_mono P ha'.1 le_rfl
    _ ≤ D₀.len P 0 1 := D₀.len_mono P le_rfl hb.2

/-- A finite cover of a sphere by balls of radius `ρ` centred on the sphere. -/
theorem exists_cover_sphere {d : ℕ} (z : Rd d) (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Finset (Rd d), (∀ w ∈ T, ‖w - z‖ = a) ∧ ∀ u ∈ sphere z a, ∃ w ∈ T, ‖u - w‖ < ρ := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_sphere z a) hρ
  refine ⟨htf.toFinset, fun w hw => ?_, fun u hu => ?_⟩
  · have := hts ((Set.Finite.mem_toFinset htf).1 hw)
    rwa [mem_sphere, dist_eq_norm] at this
  · obtain ⟨w, hw, hu'⟩ := mem_iUnion₂.1 (hcov hu)
    exact ⟨w, (Set.Finite.mem_toFinset htf).2 hw, by rwa [mem_ball, dist_eq_norm] at hu'⟩

/-- **Covering an annulus crossing by small crossings** (length metrics): with `r = 5(c-a)/11` and a cover of `∂B_a(z)`
by the balls `B(w, r/2)`, `w ∈ T ⊆ ∂B_a(z)`, `crossing(A(z;a,c))^{-q} ≤ Σ_w crossing(A(w; r/2, 11r/5))^{-q}`. -/
theorem across_inv_rpow_le_sum {d : ℕ} (G : ContMetric d) (hG : G.IsLength) {z : Rd d} {a c q : ℝ}
    (hac : a < c) (hq : 0 < q) (T : Finset (Rd d)) (hTs : ∀ w ∈ T, ‖w - z‖ = a)
    (hT : ∀ u ∈ sphere z a, ∃ w ∈ T, ‖u - w‖ < 5 * (c - a) / 11 * (1 / 2)) :
    (acrossDist G z a c)⁻¹ ^ q ≤
      ∑ w ∈ T, (acrossDist G w (5 * (c - a) / 11 * (1 / 2)) (5 * (c - a) / 11 * (11 / 5)))⁻¹ ^ q := by
  set r : ℝ := 5 * (c - a) / 11
  have hr : 0 < r := by simp only [r]; linarith
  have hle : ⨅ w ∈ T, acrossDist G w (r * (1 / 2)) (r * (11 / 5)) ≤ acrossDist G z a c := by
    refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
    obtain ⟨w, hwT, huw⟩ := hT u hu
    have hvw : r * (11 / 5) ≤ ‖v - w‖ := by
      have h1 : ‖v - z‖ = c := by rw [mem_sphere, dist_eq_norm] at hv; exact hv
      have h2 := norm_sub_norm_le (v - z) (w - z)
      have e : v - z - (w - z) = v - w := by abel
      rw [e, h1, hTs w hwT] at h2
      have : r * (11 / 5) = c - a := by simp only [r]; ring
      linarith
    have h := acrossDist_le_internal' G univ (by nlinarith) huw hvw
    rw [G.internal_univ_of_isLength hG] at h
    exact (iInf₂_le w hwT).trans h
  calc (acrossDist G z a c)⁻¹ ^ q ≤ (⨅ w ∈ T, acrossDist G w (r * (1 / 2)) (r * (11 / 5)))⁻¹ ^ q :=
        ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 hle) hq.le
    _ = (1 / ⨅ w ∈ T, acrossDist G w (r * (1 / 2)) (r * (11 / 5))) ^ q := by rw [← one_div]
    _ ≤ ∑ w ∈ T, (1 / acrossDist G w (r * (1 / 2)) (r * (11 / 5))) ^ q :=
        GaussianLQG.Uniform.InvMom.div_biInf_rpow_le_sum T _ 1 hq
    _ = _ := by simp only [one_div]

/-! ### Scaling and recentring (Cauchy–Schwarz) -/

/-- HDLC's `l2_cross_scaled_moment` for general radii `(a, b)`. -/
theorem cross_scaled_moment_ab {d : ℕ} (hd : 2 ≤ d)
    {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {r : ℝ} (hr : 0 < r) (z : Rd d) (a b : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ g, (acrossDist (rho D g) z (r * a) (r * b))⁻¹ ^ q ∂(normLGFLaw d)) ≤
      (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
        (ENNReal.ofReal
          (Real.exp (Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] *
            (-2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
        (∫⁻ g, (acrossDist (rho D g) 0 a b)⁻¹ ^ (2 * q) ∂(normLGFLaw d)) ^
          (1 / 2 : ℝ) := by
  let f : DistRd d → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (Real.exp (-q * ξ * sphereAvg g r z))
  let h : DistRd d → ℝ≥0∞ := fun g =>
    (acrossDist (rho D (recentre 1 r z g)) 0 a b)⁻¹ ^ q
  have hf : Measurable f := by
    dsimp [f]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_sphereAvg_left r z)))
  have hh : Measurable h := by
    dsimp [h]
    exact (l2_measurable_invCrossPow hD.measurable 0 a b q).comp
      (measurable_recentre 1 r z)
  have hscale := l2_across_scaling hd hξ hD hr z a b
  have hpoint : ∀ᵐ g ∂(normLGFLaw d),
      (acrossDist (rho D g) z (r * a) (r * b))⁻¹ ^ q =
        (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q * f g * h g := by
    filter_upwards [hscale] with g hg
    have hs : ENNReal.ofReal (scaleS d ξ 1 r z g) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (scaleS_pos d ξ 1 hr z g)).ne'
    rw [hg, ENNReal.mul_inv (Or.inl hs) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ hq.le, l2_scaleS_inv_rpow ξ q hξ hq.le hr z g]
  calc
    (∫⁻ g, (acrossDist (rho D g) z (r * a) (r * b))⁻¹ ^ q ∂(normLGFLaw d)) =
        ∫⁻ g, (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q * f g * h g
          ∂(normLGFLaw d) := lintegral_congr_ae hpoint
    _ = (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
        (∫⁻ g, f g * h g ∂(normLGFLaw d)) := by
      simpa only [Pi.mul_apply, mul_assoc] using
        (lintegral_const_mul
          ((ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q) (hf.mul hh))
    _ ≤ (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
        ((∫⁻ g, f g ^ (2 : ℝ) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) *
        (∫⁻ g, h g ^ (2 : ℝ) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ)) := by
      gcongr
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq (normLGFLaw d)
        Real.HolderConjugate.two_two hf.aemeasurable hh.aemeasurable
    _ = _ := by
      rw [l2_lintegral_gauss_factor_sq hd hr z ξ q]
      have hrec : (∫⁻ g, h g ^ (2 : ℝ) ∂(normLGFLaw d)) =
          ∫⁻ g, (acrossDist (rho D g) 0 a b)⁻¹ ^ (2 * q) ∂(normLGFLaw d) := by
        have heq (g : DistRd d) : h g ^ (2 : ℝ) =
            (acrossDist (rho D (recentre 1 r z g)) 0 a b)⁻¹ ^ (2 * q) := by
          dsimp [h]
          rw [← ENNReal.rpow_mul]
          congr 1
          ring
        simp_rw [heq]
        exact l2_lintegral_recentre hd hr z _
          (l2_measurable_invCrossPow hD.measurable 0 a b (2 * q))
      rw [hrec]
      exact (mul_assoc _ _ _).symm

/-- **Recentring** (reverse direction, `r = 1`): the crossing of `A(0; a, b)` is controlled by that of `A(z; a, b)`. -/
theorem cross_translate {d : ℕ} (hd : 2 ≤ d)
    {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) (z : Rd d) (a b : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ g, (acrossDist (rho D g) 0 a b)⁻¹ ^ q ∂(normLGFLaw d)) ≤
      (ENNReal.ofReal
          (Real.exp (Var[fun g : DistRd d => sphereAvg g 1 z; normLGFLaw d] *
            (2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
        (∫⁻ g, (acrossDist (rho D g) z a b)⁻¹ ^ (2 * q) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) := by
  let F : DistRd d → ℝ≥0∞ := fun g => (acrossDist (rho D g) 0 a b)⁻¹ ^ q
  have hFm : Measurable F := l2_measurable_invCrossPow hD.measurable 0 a b q
  let f : DistRd d → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (q * ξ * sphereAvg g 1 z))
  let h : DistRd d → ℝ≥0∞ := fun g => (acrossDist (rho D g) z a b)⁻¹ ^ q
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left 1 z)))
  have hh : Measurable h := l2_measurable_invCrossPow hD.measurable z a b q
  have hscale := l2_across_scaling hd hξ hD one_pos z a b
  have hpoint : ∀ᵐ g ∂(normLGFLaw d), F (recentre 1 1 z g) = f g * h g := by
    filter_upwards [hscale] with g hg
    simp only [one_mul] at hg
    set s : ℝ≥0∞ := ENNReal.ofReal (scaleS d ξ 1 1 z g)
    have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.mpr (scaleS_pos d ξ 1 one_pos z g)).ne'
    have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
    set Y := acrossDist (rho D (recentre 1 1 z g)) 0 a b
    have hY : Y⁻¹ = s * (acrossDist (rho D g) z a b)⁻¹ := by
      rw [hg, ENNReal.mul_inv (Or.inl hs0) (Or.inl hst), ← mul_assoc,
        ENNReal.mul_inv_cancel hs0 hst, one_mul]
    have hsq : s ^ q = f g := by
      simp only [s, f, scaleS, phiXi_of_pos hξ, Real.one_rpow, one_mul, mul_one]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul]
      congr 2
      ring
    show Y⁻¹ ^ q = f g * h g
    rw [hY, ENNReal.mul_rpow_of_nonneg _ _ hq.le, hsq]
  have hf2 : ∫⁻ g, f g ^ (2 : ℝ) ∂(normLGFLaw d) = ENNReal.ofReal
      (Real.exp (Var[fun g : DistRd d => sphereAvg g 1 z; normLGFLaw d] * (2 * q * ξ) ^ 2 / 2)) := by
    have heq (g : DistRd d) : f g ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2 * q * ξ) * sphereAvg g 1 z)) := by
      simp only [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_mul]
      congr 2
      ring
    simp_rw [heq]
    exact l2_lintegral_exp_sphereAvg hd one_pos z (2 * q * ξ)
  have hh2 : ∫⁻ g, h g ^ (2 : ℝ) ∂(normLGFLaw d) =
      ∫⁻ g, (acrossDist (rho D g) z a b)⁻¹ ^ (2 * q) ∂(normLGFLaw d) := by
    refine lintegral_congr fun g => ?_
    simp only [h]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  calc (∫⁻ g, (acrossDist (rho D g) 0 a b)⁻¹ ^ q ∂(normLGFLaw d))
      = ∫⁻ g, F (recentre 1 1 z g) ∂(normLGFLaw d) := (l2_lintegral_recentre hd one_pos z F hFm).symm
    _ = ∫⁻ g, f g * h g ∂(normLGFLaw d) := lintegral_congr_ae hpoint
    _ ≤ (∫⁻ g, f g ^ (2 : ℝ) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) *
        (∫⁻ g, h g ^ (2 : ℝ) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq (normLGFLaw d)
        Real.HolderConjugate.two_two hf.aemeasurable hh.aemeasurable
    _ = _ := by rw [hf2, hh2]

/-! ### Part 3: the unit annulus `A(c₀; 1/2, 11/5)` for `ρ^D`, every order on one window -/

/-- The centre `c₀ = cToR2 ((1+i)/2)` of the unit annulus in `ℝ²`. -/
def cR : Rd 2 := cToR2 cz

theorem norm_symm_sub_cz (u : Rd 2) : ‖cToR2.symm u - cz‖ = ‖u - cR‖ := by
  have : cz = cToR2.symm cR := by simp [cR]
  rw [this, Continuum.norm_cToR2_symm_sub]

/-- Deterministic: a metric `G(x, y) = e^s D(x̄, ȳ)` crosses `A(c₀; 1/2, 11/5)` at least `e^s crossC(D)`. -/
theorem across_ge_crossC {G : ContMetric 2} {D : LQGMetric.ContMetric} {s : ℝ}
    (h : ∀ x y : Rd 2, G.1 (x, y) = Real.exp s * D.1 (cToR2.symm x, cToR2.symm y)) :
    ENNReal.ofReal (Real.exp s) * crossC D.1 ≤ acrossDist G cR (1 / 2) (11 / 5) := by
  unfold acrossDist
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  rw [h, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  rw [mem_sphere, dist_eq_norm] at hu hv
  refine crossC_le_ofReal ?_ ?_
  · rw [mem_sphere, dist_eq_norm, norm_symm_sub_cz]; exact hu
  · rw [mem_sphere, dist_eq_norm, norm_symm_sub_cz]; exact hv

/-- **The unit annulus, every order, one window.** -/
theorem unitRho : ∃ ξ₂ : ℝ, 0 < ξ₂ ∧ ξ₂ ≤ 1 / 6 ∧ ∀ q : ℝ, 0 < q → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
      ∫⁻ g, (acrossDist (rho D g) cR (1 / 2) (11 / 5))⁻¹ ^ q ∂(normLGFLaw 2) ≤ C := by
  obtain ⟨γ₁, hγ₁, hγ₁2, M, hM, Hrep⟩ := Continuum.rho_repr
  obtain ⟨γ₂, hγ₂, hγ₂2, Hc⟩ := canonCross_all
  obtain ⟨ξs, hξs, hξs6, Hw⟩ := Continuum.exists_gamma_window (lt_min hγ₁ hγ₂)
  refine ⟨ξs, hξs, hξs6, fun q hq => ?_⟩
  set p : ℝ := max (2 * q) 1
  obtain ⟨Cp, hCp, HCp⟩ := Hc p (le_max_right _ _)
  set v : ℝ := Var[Continuum.pinX; normLGFLaw 2]
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q * M)) *
    (ENNReal.ofReal (Real.exp (2 * v * q ^ 2)) + (1 + Cp))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCp⟩⟩)
  refine ⟨B, hB, fun ξ hξ D hD => ?_⟩
  obtain ⟨γ, hγ0, hγs, hγ2, rfl⟩ := Hw ξ hξ
  obtain ⟨-, L, hL, hae⟩ := Hrep γ ⟨hγ0, hγs.trans (min_le_left _ _)⟩ D hD
  have hIp := HCp γ ⟨hγ0, hγs.trans (min_le_right _ _)⟩
  set ξ := LQGMetric.xiGamma γ
  have hξ1 : ξ ≤ 1 := hξ.2.trans (hξs6.trans (by norm_num))
  have hξ0 : 0 < ξ := hξ.1
  set S : LQGMetric.DistC → ℝ≥0∞ := fun h => crossC (Continuum.canon γ h).1
  have hSm : Measurable S := measurable_crossC_contMetric.comp (Continuum.measurable_canon hγ0 hγ2)
  set F : LQGMetric.DistC → ℝ≥0∞ := fun h => (S h)⁻¹ ^ q
  have hFm : Measurable F := (hSm.inv).pow_const q
  have hpt : ∀ᵐ g ∂(normLGFLaw 2), (acrossDist (rho D g) cR (1 / 2) (11 / 5))⁻¹ ^ q ≤
      ENNReal.ofReal (Real.exp (q * L)) *
        (ENNReal.ofReal (Real.exp ((-q * ξ) * Continuum.pinX g)) * F (Continuum.pinG g)) := by
    filter_upwards [hae] with g hg
    have hlow := across_ge_crossC hg
    have hne0 : ENNReal.ofReal (Real.exp (ξ * Continuum.pinX g - L)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    calc (acrossDist (rho D g) cR (1 / 2) (11 / 5))⁻¹ ^ q
        ≤ (ENNReal.ofReal (Real.exp (ξ * Continuum.pinX g - L)) * S (Continuum.pinG g))⁻¹ ^ q :=
          ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 hlow) hq.le
      _ = (ENNReal.ofReal (Real.exp (ξ * Continuum.pinX g - L)))⁻¹ ^ q * F (Continuum.pinG g) := by
          rw [ENNReal.mul_inv (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      _ = ENNReal.ofReal (Real.exp (q * L)) *
            (ENNReal.ofReal (Real.exp ((-q * ξ) * Continuum.pinX g)) * F (Continuum.pinG g)) := by
          rw [Continuum.inv_ofReal_exp_rpow _ _ hq.le, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add]
          congr 3; ring
  have hF2 : ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw ≤ 1 + Cp := by
    have := Continuum.isProbabilityMeasure_normGFFLaw
    calc ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw ≤ ∫⁻ h, (1 + (S h)⁻¹ ^ p) ∂LQGMetric.normGFFLaw := by
          refine lintegral_mono fun h => ?_
          have e : F h ^ 2 = (S h)⁻¹ ^ (q * 2) := by
            show ((S h)⁻¹ ^ q) ^ 2 = (S h)⁻¹ ^ (q * 2)
            rw [ENNReal.rpow_mul, ENNReal.rpow_two]
          rw [e]
          exact Continuum.rpow_le_one_add_rpow _ (by positivity) (by rw [mul_comm]; exact le_max_left _ _)
      _ = 1 + ∫⁻ h, (S h)⁻¹ ^ p ∂LQGMetric.normGFFLaw := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + Cp := add_le_add le_rfl hIp
  calc ∫⁻ g, (acrossDist (rho D g) cR (1 / 2) (11 / 5))⁻¹ ^ q ∂(normLGFLaw 2)
      ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (q * L)) *
          (ENNReal.ofReal (Real.exp ((-q * ξ) * Continuum.pinX g)) * F (Continuum.pinG g))
            ∂(normLGFLaw 2) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (q * L)) *
          ∫⁻ g, ENNReal.ofReal (Real.exp ((-q * ξ) * Continuum.pinX g)) * F (Continuum.pinG g)
            ∂(normLGFLaw 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ B := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
          ((Continuum.lintegral_exp_mul_le hFm _).trans
            (add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hF2))
        · exact mul_le_mul_of_nonneg_left ((le_abs_self L).trans hL) hq.le
        · have hv : 0 ≤ v := variance_nonneg _ _
          have h1 : (-q * ξ) ^ 2 ≤ q ^ 2 := by
            rw [neg_mul, neg_sq, mul_pow]
            have : ξ ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg q]
          nlinarith

/-! ### Part 4: every annulus -/

theorem ofReal_rpow_inv_le {r t q : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht3 : t ≤ 3) (hq : 0 ≤ q) :
    (ENNReal.ofReal (r ^ t))⁻¹ ^ q ≤ 1 + (ENNReal.ofReal r)⁻¹ ^ (3 * q) := by
  rw [← ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.inv_rpow, ← ENNReal.rpow_mul]
  exact Continuum.rpow_le_one_add_rpow _ (mul_nonneg ht0 hq) (mul_le_mul_of_nonneg_right ht3 hq)

theorem ofReal_exp_var_le {V x y : ℝ} (hV : 0 ≤ V) (h : x ^ 2 ≤ y ^ 2) :
    (ENNReal.ofReal (Real.exp (V * x ^ 2 / 2))) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (Real.exp (V * y ^ 2 / 2))) ^ (1 / 2 : ℝ) :=
  ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hV) (by norm_num)))) (by norm_num)

/-- **Every scaled unit annulus `A(w; r/2, 11r/5)`, every order, one window.** -/
theorem scaledRho : ∃ ξ₂ : ℝ, 0 < ξ₂ ∧ ξ₂ ≤ 1 / 6 ∧ ∀ (w : Rd 2) (r : ℝ), 0 < r → ∀ q : ℝ, 0 < q →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        ∫⁻ g, (acrossDist (rho D g) w (r * (1 / 2)) (r * (11 / 5)))⁻¹ ^ q ∂(normLGFLaw 2) ≤ C := by
  obtain ⟨ξ₂, hξ₂, hξ₂6, HU⟩ := unitRho
  refine ⟨ξ₂, hξ₂, hξ₂6, fun w r hr q hq => ?_⟩
  obtain ⟨C₄, hC₄, H₄⟩ := HU (2 * (2 * q)) (by positivity)
  set V₁ : ℝ := Var[fun g : DistRd 2 => sphereAvg g 1 cR; normLGFLaw 2]
  set Vr : ℝ := Var[fun g : DistRd 2 => sphereAvg g r w; normLGFLaw 2]
  set C₀ : ℝ≥0∞ := (ENNReal.ofReal (Real.exp (V₁ * (2 * (2 * q)) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
    C₄ ^ (1 / 2 : ℝ)
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₄)
  refine ⟨(1 + (ENNReal.ofReal r)⁻¹ ^ (3 * q)) *
      (ENNReal.ofReal (Real.exp (Vr * (2 * q) ^ 2 / 2))) ^ (1 / 2 : ℝ) * C₀ ^ (1 / 2 : ℝ), ?_,
    fun ξ hξ D hD => ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.2 ?_)⟩)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₀)
    exact (ENNReal.ofReal_pos.2 hr).ne'
  have hξ0 : 0 < ξ := hξ.1
  have hξ1 : ξ ≤ 1 := hξ.2.trans (hξ₂6.trans (by norm_num))
  have hξ6 : ξ ≤ 1 / 6 := hξ.2.trans hξ₂6
  obtain ⟨hQ1, hQ2⟩ := Continuum.phiXi_two_bounds hξ0
  have hsq : ∀ x : ℝ, 0 ≤ x → (x * ξ) ^ 2 ≤ x ^ 2 := fun x hx => by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg x) (by nlinarith)
  -- the unit annulus at the centre `0`, order `2q`
  have h0 : ∫⁻ g, (acrossDist (rho D g) 0 (1 / 2) (11 / 5))⁻¹ ^ (2 * q) ∂(normLGFLaw 2) ≤ C₀ := by
    refine (cross_translate le_rfl hξ0 hD cR (1 / 2) (11 / 5) (by positivity : 0 < 2 * q)).trans ?_
    refine mul_le_mul' (ofReal_exp_var_le (variance_nonneg _ _) (hsq (2 * (2 * q)) (by positivity)))
      (ENNReal.rpow_le_rpow (H₄ ξ hξ D hD) (by norm_num))
  refine (cross_scaled_moment_ab le_rfl hξ0 hD hr w (1 / 2) (11 / 5) hq).trans ?_
  have e : (-2 * q * ξ) ^ 2 = (2 * q * ξ) ^ 2 := by ring
  refine mul_le_mul' (mul_le_mul' (ofReal_rpow_inv_le hr (by linarith) (by linarith) hq.le)
    (ofReal_exp_var_le (variance_nonneg _ _) (e ▸ hsq (2 * q) (by positivity))))
    (ENNReal.rpow_le_rpow h0 (by norm_num))

/-- **Inverse annulus-crossing moments of every order on ONE window at `d = 2`** (the repaired form of
`invCross_two` required by RB-WIN-1; RB.md §4 (b)). -/
theorem invCrossAll_two : ∃ ξI : ℝ, 0 < ξI ∧ ξI ≤ 1 / 6 ∧
    ∀ (z : Rd 2) (a c q : ℝ), 0 < a → a < c → 0 < q → ∃ C : ℝ, ∀ ξ ∈ Ioc (0 : ℝ) ξI,
      ∀ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        ∫⁻ g, (acrossDist (rho D g) z a c)⁻¹ ^ q ∂(normLGFLaw 2) ≤ ENNReal.ofReal C := by
  obtain ⟨ξ₂, hξ₂, hξ₂6, HS⟩ := scaledRho
  refine ⟨ξ₂, hξ₂, hξ₂6, fun z a c q ha hac hq => ?_⟩
  set r : ℝ := 5 * (c - a) / 11
  have hr : 0 < r := by simp only [r]; linarith
  obtain ⟨T, hTs, hT⟩ := exists_cover_sphere z a (show 0 < r * (1 / 2) by positivity)
  have hS : ∀ w : Rd 2, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        ∫⁻ g, (acrossDist (rho D g) w (r * (1 / 2)) (r * (11 / 5)))⁻¹ ^ q ∂(normLGFLaw 2) ≤ C :=
    fun w => HS w r hr q hq
  choose Cw hCw HCw using hS
  have hsum : (∑ w ∈ T, Cw w) ≠ ⊤ := ENNReal.sum_ne_top.2 fun w _ => hCw w
  refine ⟨(∑ w ∈ T, Cw w).toReal, fun ξ hξ D hD => ?_⟩
  rw [ENNReal.ofReal_toReal hsum]
  have := l9b_normLGFLaw_prob (d := 2) le_rfl
  have hlgf := l9b_normLGFLaw_normalized (d := 2) le_rfl
  have hlen : ∀ᵐ g ∂(normLGFLaw 2), (rho D g).IsLength := by
    filter_upwards [hD.length (normLGFLaw 2) id hlgf.1.isLGFPlusCont] with g hg
    exact ContMetric.isLength_smul (Real.exp_pos _) hg
  have hpt : ∀ᵐ g ∂(normLGFLaw 2), (acrossDist (rho D g) z a c)⁻¹ ^ q ≤
      ∑ w ∈ T, (acrossDist (rho D g) w (r * (1 / 2)) (r * (11 / 5)))⁻¹ ^ q := by
    filter_upwards [hlen] with g hg
    exact across_inv_rpow_le_sum (rho D g) hg hac hq T hTs hT
  calc ∫⁻ g, (acrossDist (rho D g) z a c)⁻¹ ^ q ∂(normLGFLaw 2)
      ≤ ∫⁻ g, ∑ w ∈ T, (acrossDist (rho D g) w (r * (1 / 2)) (r * (11 / 5)))⁻¹ ^ q ∂(normLGFLaw 2) :=
        lintegral_mono_ae hpt
    _ = ∑ w ∈ T, ∫⁻ g, (acrossDist (rho D g) w (r * (1 / 2)) (r * (11 / 5)))⁻¹ ^ q ∂(normLGFLaw 2) :=
        lintegral_finsetSum _ fun w _ => l2_measurable_invCrossPow hD.measurable w _ _ q
    _ ≤ ∑ w ∈ T, Cw w := Finset.sum_le_sum fun w _ => HCw w ξ hξ D hD

end SmallParameterAllDim.R2.UE2
