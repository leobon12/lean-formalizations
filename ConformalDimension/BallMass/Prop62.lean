import ConformalDimension.BallMass.Chaining

/-!
# Proposition 6.2: uniform lower bound for the mass of metric balls (packet PC3; blueprint C §C.6.2.4)

**`prop62`.** For `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`, `Q = d/γ + γ/2`, a strong metric `D` at `(ξ, Q)` (no relation
between `ξ` and `Q` is used, ruling C6), a whole-space LGF `h` on any probability space (`Ω : Type`),
`h̄ = h − h₁(0)`, `µ ω = canonGMC γ (h̄ ω)` and every `q₀ > γ/ξ`: for every compact `K`, almost surely there are
`c, r₀ > 0` with `µ(B^{D_h}_r(x)) ≥ c r^{q₀}` for all `x ∈ K`, `0 < r < r₀` — exactly the hypothesis of
`ConformalDimension.Graph.ae_ballMassLower` with `M ω = D (h ω)`.

Proof. `ϑ = 1/q₀ < ξ/γ`. A.s. `D(h)` is a length metric (property (I)), `µ` is locally finite, and the grid bounds
`GridBound` hold on the box of half-width `R = R_K + 2` (`ae_gridBound`); then the cone estimate
`dist_le_of_gridBound` gives `D(c, x) ≤ B µ(B(c, ρ))^ϑ` for `c ∈ K`, `x ∈ B(c, ρ)`, `ρ < ρ₀`, and
`ballMass_of_dist_le` (blueprint C.6.2.4) turns it into the ball-mass bound: for `x ∈ K` and `r < 2m(ρ₀/2)`
(`m(δ) = min{D(x, y) : x ∈ K, |y − x| = δ} > 0`), the Euclidean radius `ρ = min{|y − x| : |y − x| ≤ ρ₀/2,
D(x, y) ≥ r/2}` satisfies `B(x, ρ) ⊆ {D(x, ·) < r/2}` and some `y*` with `|y* − x| = ρ` has `D(x, y*) ≥ r/2`; so
`r/2 ≤ D(x, y*) ≤ B µ(B(x, ρ))^ϑ ≤ B µ(B^D_r(x))^ϑ`.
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

/-- **From the cone estimate to the ball mass** (blueprint C.6.2.4, deterministic). -/
theorem ballMass_of_dist_le (hd : 0 < d) {D : ContMetric d} {μ : Measure (Rd d)} {K : Set (Rd d)}
    (hK : IsCompact K) {ρ₀ B ϑ : ℝ} (hρ₀ : 0 < ρ₀) (hB : 0 < B) (hϑ : 0 < ϑ)
    (hdist : ∀ c ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ x ∈ ball c ρ,
      D.1 (c, x) ≤ B * (μ (ball c ρ)).toReal ^ ϑ) :
    ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ ϑ⁻¹) ≤ μ {y | D.1 (x, y) < r} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  have hδ : 0 < ρ₀ / 2 := by positivity
  set T : Set (Rd d × Rd d) := (fun p : Rd d × Rd d => (p.1, p.1 + p.2)) '' (K ×ˢ sphere 0 (ρ₀ / 2)) with hT
  have hTc : IsCompact T := (hK.prod (isCompact_sphere 0 (ρ₀ / 2))).image (by fun_prop)
  obtain ⟨u₀, hu₀⟩ := (sphere_nontrivial hd hδ).nonempty
  obtain ⟨x₀, hx₀⟩ := hKne
  have hTne : T.Nonempty := ⟨_, (x₀, u₀), ⟨hx₀, hu₀⟩, rfl⟩
  obtain ⟨p, hpT, hpmin⟩ := hTc.exists_isMinOn hTne D.continuous_apply.continuousOn
  have hmm : 0 < D.1 p := by
    obtain ⟨⟨x', u'⟩, ⟨hx', hu'⟩, rfl⟩ := hpT
    refine D.apply_pos fun he => ?_
    have hu0 : u' = 0 := by
      have := congrArg (· - x') he
      simpa using this.symm
    rw [hu0, mem_sphere_zero_iff_norm, norm_zero] at hu'
    linarith
  refine ⟨((2 * B) ^ ϑ⁻¹)⁻¹, by positivity, 2 * D.1 p, by positivity, fun x hx r hr hrr => ?_⟩
  set S' : Set (Rd d) := closedBall x (ρ₀ / 2) ∩ {y | r / 2 ≤ D.1 (x, y)} with hS'
  have hS'c : IsCompact S' := (isCompact_closedBall x (ρ₀ / 2)).inter_right
    (isClosed_le continuous_const (D.continuous_apply.comp (Continuous.prodMk continuous_const continuous_id)))
  have hy₁ : x + u₀ ∈ S' := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_sphere_zero_iff_norm.1 hu₀).le
    · have := isMinOn_iff.1 hpmin (x, x + u₀) ⟨(x, u₀), ⟨hx, hu₀⟩, rfl⟩
      show r / 2 ≤ D.1 (x, x + u₀)
      linarith
  obtain ⟨ys, hysS, hysmin⟩ := hS'c.exists_isMinOn (f := fun y => dist y x) ⟨_, hy₁⟩
    (continuous_id.dist continuous_const).continuousOn
  have hysmin' : ∀ y ∈ S', dist ys x ≤ dist y x := fun y hy => isMinOn_iff.1 hysmin y hy
  set ρ : ℝ := dist ys x with hρ
  have hys_ne : ys ≠ x := by
    intro he
    have h2 := hysS.2
    simp only [mem_ofPred_eq] at h2
    rw [he, D.apply_self] at h2
    linarith
  have hρpos : 0 < ρ := dist_pos.2 hys_ne
  have hρδ : ρ ≤ ρ₀ / 2 := mem_closedBall.1 hysS.1
  have hball : ball x ρ ⊆ {y | D.1 (x, y) < r / 2} := by
    intro y hy
    by_contra hcon
    have hcon' : ¬ D.1 (x, y) < r / 2 := hcon
    have hyS : y ∈ S' := ⟨mem_closedBall.2 ((mem_ball.1 hy).le.trans hρδ), not_lt.1 hcon'⟩
    exact absurd (mem_ball.1 hy) (not_lt.2 (hysmin' y hyS))
  have hDys : D.1 (x, ys) ≤ B * (μ (ball x ρ)).toReal ^ ϑ := by
    have hcl : closure (ball x ρ) ⊆ {y | D.1 (x, y) ≤ B * (μ (ball x ρ)).toReal ^ ϑ} :=
      closure_minimal (fun y hy => hdist x hx ρ hρpos (by linarith) y hy)
        (isClosed_le (D.continuous_apply.comp (Continuous.prodMk continuous_const continuous_id))
          continuous_const)
    rw [closure_ball x hρpos.ne'] at hcl
    exact hcl (mem_closedBall.2 le_rfl)
  have hr2 : r / 2 ≤ B * (μ (ball x ρ)).toReal ^ ϑ := hysS.2.trans hDys
  have hsub : ball x ρ ⊆ {y | D.1 (x, y) < r} := by
    intro y hy
    have h := hball hy
    simp only [mem_ofPred_eq] at h ⊢
    linarith
  by_cases htop : μ {y | D.1 (x, y) < r} = ⊤
  · rw [htop]; exact le_top
  have hmono : (μ (ball x ρ)).toReal ≤ (μ {y | D.1 (x, y) < r}).toReal :=
    ENNReal.toReal_mono htop (measure_mono hsub)
  set M' : ℝ := (μ {y | D.1 (x, y) < r}).toReal with hM'
  have hM'0 : 0 ≤ M' := ENNReal.toReal_nonneg
  have h1 : r / (2 * B) ≤ M' ^ ϑ := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.rpow_le_rpow ENNReal.toReal_nonneg hmono hϑ.le
    have h3 : B * (μ (ball x ρ)).toReal ^ ϑ ≤ B * M' ^ ϑ := mul_le_mul_of_nonneg_left this hB.le
    linarith
  have h2 : (r / (2 * B)) ^ ϑ⁻¹ ≤ M' := by
    have := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hϑ.le)
    rwa [Real.rpow_rpow_inv hM'0 hϑ.ne'] at this
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((2 * B) ^ ϑ⁻¹)⁻¹ * r ^ ϑ⁻¹ = (r / (2 * B)) ^ ϑ⁻¹ := by
        rw [Real.div_rpow hr.le (by positivity)]; ring
    _ ≤ M' := h2

/-- **Proposition 6.2** (subcritical, every `d ≥ 2`; blueprint C §C.6.2.4) in the shape of the hypothesis of
`ConformalDimension.Graph.ae_ballMassLower` (with `M ω = D (h ω)`, `µ ω = canonGMC γ (h ω − h₁(0))`): for every
`q₀ > γ/ξ` and every compact `K`, almost surely there are `c, r₀ > 0` with `µ(B^{D_h}_r(x)) ≥ c r^{q₀}` for all
`x ∈ K` and `0 < r < r₀`. -/
theorem prop62 (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < √(2 * (d : ℝ))) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) {q₀ : ℝ} (hq₀ : γ / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤
        canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) {y | (D (h ω)).1 (x, y) < r} := by
  intro K hK
  have hq0 : 0 < q₀ := lt_trans (div_pos hγ hξ) hq₀
  have hϑ : 0 < q₀⁻¹ := inv_pos.2 hq0
  have hϑξ : q₀⁻¹ * γ < ξ := by
    rw [inv_mul_lt_iff₀ hq0]
    rwa [div_lt_iff₀ hξ] at hq₀
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  have hR : (0 : ℝ) ≤ max R₀ 0 + 2 := by positivity
  obtain ⟨η, hη, hae⟩ := ae_gridBound hd hγ hγd hξ hD P h hh hϑ hϑξ hR
  filter_upwards [hae, hD.length P h hh.isLGFPlusCont] with ω hω hL
  obtain ⟨C, hC, m₁, hG⟩ := hω
  have := Chaos.chaos_isLocallyFinite hd γ (addConst (h ω) (-sphereAvg (h ω) 1 0))
  have h1g : 0 < 1 - (2 : ℝ) ^ (-η) := by linarith [two_rpow_neg_lt_one hη]
  have hB0 : 0 ≤ 2055 * C / (1 - (2 : ℝ) ^ (-η)) ^ 2 := by positivity
  have hB : 0 < 2055 * C / (1 - (2 : ℝ) ^ (-η)) ^ 2 + 1 := by linarith
  have hρ₀ : 0 < min 1 (8 * sc m₁) := lt_min one_pos (by have := sc_pos m₁; linarith)
  have hdist : ∀ c ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ < min 1 (8 * sc m₁) → ∀ x ∈ ball c ρ,
      (D (h ω)).1 (c, x) ≤ (2055 * C / (1 - (2 : ℝ) ^ (-η)) ^ 2 + 1) *
        (canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) (ball c ρ)).toReal ^ q₀⁻¹ := by
    intro c hc ρ hρ hρ' x hx
    have hcR : ‖c‖ + 2 ≤ max R₀ 0 + 2 := by
      have h1 := mem_closedBall_zero_iff.1 (hR₀ hc)
      have h2 := le_max_left R₀ 0
      linarith
    refine (dist_le_of_gridBound hd hL hϑ hη hC hG hcR hρ (lt_min_iff.1 hρ').1.le
      (lt_min_iff.1 hρ').2.le hx).trans ?_
    have hM := Real.rpow_nonneg
      (ENNReal.toReal_nonneg (a := canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) (ball c ρ))) q₀⁻¹
    calc 2055 * C * (canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) (ball c ρ)).toReal ^ q₀⁻¹ /
          (1 - (2 : ℝ) ^ (-η)) ^ 2
        = (2055 * C / (1 - (2 : ℝ) ^ (-η)) ^ 2) *
            (canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) (ball c ρ)).toReal ^ q₀⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hM
  obtain ⟨c, hc, r₀, hr₀, hball⟩ := ballMass_of_dist_le (by omega) hK hρ₀ hB hϑ hdist
  refine ⟨c, hc, r₀, hr₀, fun x hx r hr hrr => ?_⟩
  simpa only [inv_inv] using hball x hx r hr hrr

end ConformalDimension.BallMass
