import ConformalDimension.BallMass.Prop62
import HigherDimLQGMetric.Metric.WeylBasic
import LBMHigherDim.Frozen.GmcAddFun

/-!
# Proposition 6.2 under continuous perturbations of the field (packet PC3, optional clause; blueprint C §C.6.2.4)

**`prop62_weyl`.** In the setting of `prop62`: for every compact `K`, almost surely, simultaneously for every continuous
`f`, the pair `(D(h + f), e^{γ f} µ)` (`e^{γ f} µ = gmcAddFun γ h̄ f`, LBM's GMC of `h̄ + f`) satisfies the same
ball-mass bound, with constants depending on `f`.

Proof (deterministic part `ballMass_weyl`). On the a.s. Weyl event (property (III) of strong metrics, simultaneous in `f`),
`D' := D(h + f) = e^{ξ f}·D`. Let `U` be the `1`-thickening of `K`, `|f| ≤ Λ` on `U` (`Λ ≥ 0`), `b = ξΛ`, and `r' > 0` a
uniform radius with `{D(x, ·) < r'} ⊆ U` for `x ∈ K` (`exists_uniform_radius`: finite subcover by `D`-balls of
half the radii given by the Euclidean-topology property of `ContMetric`). For `x ∈ K` and `D(x, y) < r'`:
`D'(x, y) = (e^{ξf}·D)(x, y) ≤ (e^{ξf}·D)_U(x, y) ≤ e^b D(x, y; U) = e^b D(x, y)` (locality of the internal metric of a
length metric). Hence `B^{D}_{r e^{-b}}(x) ⊆ B^{D'}_r(x)` for `r e^{-b} ≤ r'`, and on that ball (inside `U`)
`e^{γ f} ≥ e^{-γΛ}`, so `(e^{γf}µ)(B^{D'}_r(x)) ≥ e^{-γΛ} c (r e^{-b})^{q₀}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open LBMHigherDim (canonGMC)

namespace ConformalDimension.BallMass

variable {d : ℕ}

/-- A uniform `D`-radius: for compact `K` there is `r' > 0` with `{y | D(x, y) < r'} ⊆ thickening 1 K` for all
`x ∈ K`. -/
theorem exists_uniform_radius (D : ContMetric d) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ r' > 0, ∀ x ∈ K, ∀ y, D.1 (x, y) < r' → y ∈ thickening 1 K := by
  choose δ hδ hδ' using fun x => D.2.euclidean_of_small x (1 / 2) (by norm_num)
  have hopen : ∀ i : Rd d, IsOpen {y | D.1 (i, y) < δ i / 2} := fun i =>
    isOpen_lt (D.continuous_apply.comp (Continuous.prodMk continuous_const continuous_id)) continuous_const
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : Rd d => {y | D.1 (i, y) < δ i / 2}) hopen
    (fun x _ => mem_iUnion.2 ⟨x, by simp only [mem_ofPred_eq, D.apply_self]; linarith [hδ x]⟩)
  rcases t.eq_empty_or_nonempty with rfl | htne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := ht hx
    simp at this
  refine ⟨t.inf' htne fun i => δ i / 2, (Finset.lt_inf'_iff htne).2 fun i _ => by linarith [hδ i],
    fun x hx y hy => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  simp only [mem_ofPred_eq] at hxi
  have hle : t.inf' htne (fun i => δ i / 2) ≤ δ i / 2 := Finset.inf'_le _ hi
  have h1 : D.1 (i, y) < δ i := by
    have := D.apply_triangle i x y
    linarith
  have h2 : ‖i - y‖ < 1 / 2 := hδ' i y h1
  have h3 : ‖i - x‖ < 1 / 2 := hδ' i x (by linarith [hδ i])
  rw [mem_thickening_iff]
  refine ⟨x, hx, ?_⟩
  rw [dist_eq_norm]
  calc ‖y - x‖ = ‖(i - x) - (i - y)‖ := by congr 1; abel
    _ ≤ ‖i - x‖ + ‖i - y‖ := norm_sub_le _ _
    _ < 1 := by linarith

/-- **Ball masses under Weyl scaling** (deterministic part of `prop62_weyl`). -/
theorem ballMass_weyl {D D' : ContMetric d} (hL : D.IsLength) {μ : Measure (Rd d)} {K : Set (Rd d)}
    (hK : IsCompact K) {ξ γ q₀ : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) (f : C(Rd d, ℝ))
    (hW : ∀ z w, weylScale ξ f D z w = ENNReal.ofReal (D'.1 (z, w)))
    (hH : ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ μ {y | D.1 (x, y) < r}) :
    ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤
        (μ.withDensity fun y => ENNReal.ofReal (Real.exp (γ * f y))) {y | D'.1 (x, y) < r} := by
  obtain ⟨c, hc, r₀, hr₀, hH⟩ := hH
  obtain ⟨r', hr', hU⟩ := exists_uniform_radius D hK
  obtain ⟨Λ₀, hΛ₀⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn f.continuous.continuousOn
  set Λ : ℝ := max Λ₀ 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  have hfU : ∀ y ∈ thickening 1 K, |f y| ≤ Λ := fun y hy =>
    (Real.norm_eq_abs (f y) ▸ hΛ₀ y (thickening_subset_cthickening 1 K hy)).trans (le_max_left _ _)
  have hcmp : ∀ x ∈ K, ∀ y, D.1 (x, y) < r' → D'.1 (x, y) ≤ Real.exp (ξ * Λ) * D.1 (x, y) := by
    intro x hx y hy
    have h1 := weylScale_le_weylScaleOn (ξ := ξ) (f := f) (D := D) (U := thickening 1 K) (z := x) (w := y)
    have h2 := weylScaleOn_le_of_le (ξ := ξ) (f := f) (D := D) (U := thickening 1 K) (z := x) (w := y)
      (b := ξ * Λ) fun z hz => mul_le_mul_of_nonneg_left (le_of_abs_le (hfU z hz)) hξ.le
    have h3 := D.internal_eq_of_ball_subset hL (fun y' hy' => hU x hx y' hy') hy
    rw [hW] at h1
    rw [h3, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (D.nonneg x y))).1 (h1.trans h2)
  refine ⟨c * Real.exp (-(γ * Λ)) * Real.exp (-(ξ * Λ * q₀)), by positivity,
    min (r₀ * Real.exp (ξ * Λ)) (r' * Real.exp (ξ * Λ)), lt_min (by positivity) (by positivity),
    fun x hx r hr hrr => ?_⟩
  set s : ℝ := r * Real.exp (-(ξ * Λ)) with hs
  have hs0 : 0 < s := by positivity
  have hes : s * Real.exp (ξ * Λ) = r := by
    rw [hs, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsr₀ : s < r₀ := by
    have h := (lt_min_iff.1 hrr).1
    rw [← hes] at h
    exact lt_of_mul_lt_mul_right h (Real.exp_pos _).le
  have hsr' : s < r' := by
    have h := (lt_min_iff.1 hrr).2
    rw [← hes] at h
    exact lt_of_mul_lt_mul_right h (Real.exp_pos _).le
  set S : Set (Rd d) := {y | D.1 (x, y) < s} with hS
  have hSmeas : MeasurableSet S :=
    (isOpen_lt (D.continuous_apply.comp (Continuous.prodMk continuous_const continuous_id))
      continuous_const).measurableSet
  have hSsub : S ⊆ {y | D'.1 (x, y) < r} := by
    intro y hy
    simp only [hS, mem_ofPred_eq] at hy ⊢
    have h1 := hcmp x hx y (hy.trans hsr')
    have h2 : Real.exp (ξ * Λ) * D.1 (x, y) < Real.exp (ξ * Λ) * s :=
      mul_lt_mul_of_pos_left hy (Real.exp_pos _)
    linarith
  have hSU : S ⊆ thickening 1 K := fun y hy => hU x hx y (lt_trans hy hsr')
  have hmass : ENNReal.ofReal (Real.exp (-(γ * Λ))) * μ S ≤
      (μ.withDensity fun y => ENNReal.ofReal (Real.exp (γ * f y))) S := by
    rw [withDensity_apply _ hSmeas, ← setLIntegral_const]
    refine setLIntegral_mono' hSmeas fun y hy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := neg_abs_le (f y)
    have := hfU y (hSU hy)
    nlinarith
  have hpow : c * r ^ q₀ * (Real.exp (-(γ * Λ)) * Real.exp (-(ξ * Λ * q₀))) =
      Real.exp (-(γ * Λ)) * (c * s ^ q₀) := by
    rw [hs, Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  calc ENNReal.ofReal (c * Real.exp (-(γ * Λ)) * Real.exp (-(ξ * Λ * q₀)) * r ^ q₀)
      = ENNReal.ofReal (Real.exp (-(γ * Λ))) * ENNReal.ofReal (c * s ^ q₀) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← hpow]; ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (-(γ * Λ))) * μ S := by gcongr; exact hH x hx s hs0 hsr₀
    _ ≤ _ := hmass
    _ ≤ _ := measure_mono hSsub

/-- **Proposition 6.2, perturbed** (the paper's "persistence" clause): for every compact `K`, almost surely,
simultaneously for every continuous `f`, the ball masses of `(D(h + f), e^{γ f} µ)` (`gmcAddFun γ h̄ f`) obey the
bound of `prop62` with constants depending on `f`. -/
theorem prop62_weyl (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < √(2 * (d : ℝ))) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) {q₀ : ℝ} (hq₀ : γ / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ,
      0 < r → r < r₀ → ENNReal.ofReal (c * r ^ q₀) ≤
        LBMHigherDim.gmcAddFun γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) f
          {y | (D (addFun (h ω) f)).1 (x, y) < r} := by
  intro K hK
  filter_upwards [prop62 hd hγ hγd hξ hD P h hh hq₀ K hK, hD.length P h hh.isLGFPlusCont,
    hD.weyl P h hh.isLGFPlusCont] with ω hH hL hW f
  exact ballMass_weyl hL hK hξ hγ f (hW f) hH

end ConformalDimension.BallMass
