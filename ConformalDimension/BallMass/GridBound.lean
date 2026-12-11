import ConformalDimension.BallMass.Tails
import ConformalDimension.ConfDimAPI.Parameters
import HigherDimLQGMetric.WNSplit.LawUnique
import HigherDimLQGMetric.Field.LGFPlusCont

/-!
# Grid comparisons for Proposition 6.2 (packet PC3; blueprint C §C.6.2.1–C.6.2.2, dyadic form)

`GridBound D µ R ϑ η C m₁`: at every dyadic level `m ≥ m₁` and every point `w` of the level-`m` grid of `[-R, R]^d`,
both shell costs of the multiscale chaining lemma (crossing `D(∂B(w, s/8), ∂B(w, s); A(w, s/16, 2s))` and connection
`aroundDist(D, w, 3s/16, 3s/8)`, `s = 2^{-m}`) are at most `C µ(B(w, s))^ϑ s^η`.

**`ae_gridBound`** (blueprint (6.10)–(6.11), unconditional form): for `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`,
`Q = d/γ + γ/2`, a strong metric `D` at `(ξ, Q)`, a whole-space LGF `h` (any probability space), `µ = canonGMC γ h̄`
(`h̄ = h − h₁(0)`), `0 < ϑ < ξ/γ` and `R ≥ 0`, there is `η > 0` such that a.s. `GridBound (D h) µ R ϑ η C m₁` for some
`C ≥ 0` (namely `e^{ξ h₁(0)}`) and `m₁`.

Proof. With `c = (Q − √(2d))/2`, `a' = Q − c`, `α = ξ − ϑγ`, `η = αc/2`, `ε = αc/(2(1 + ϑ))`, `p = (d + 1)/ε` and
`t = m log 2`: Borel–Cantelli (`ae_eventually_forall_mem`, `#grid ≤ A 2^{dm}`) over four families of events, each of
probability `≤ K r^m` with `2^d r < 1` (`Tails.lean`): (1)–(2) the costs exceed `e^{εt} 𝔰_s(w)` (tails at `A = e^{εt}`,
order `p`); (3) the rescaled mass `canonGMC γ (h̄^{s,w})(B(0,1))` is below `e^{-εt}` (Markov, order `p`); (4)
`h̄_s(w) > a't` (Gaussian; `a'²/2 > d`). Off these events, exact scaling `µ(B(w,s)) = s^{γQ} e^{γ h̄_s(w)} ·
canonGMC γ (h̄^{s,w})(B(0,1))` (`chaos_scale`, `γQ = d + γ²/2`) and `h_s(w) = h̄_s(w) + h₁(0)` give
`cost ≤ e^{εt} s^{ξQ} e^{ξ(h̄_s(w) + h₁(0))} ≤ e^{ξ h₁(0)} µ(B(w,s))^ϑ s^η` (`combine_bound`: the exponents compare
because `α h̄_s(w) ≤ α a' t` and `(1 + ϑ)ε + η = α(Q − a')`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open LBMHigherDim (canonGMC simNorm)

namespace ConformalDimension.BallMass

variable {d : ℕ}

/-- **Grid bounds**: at every level `m ≥ m₁` and grid point `w ∈ bmGrid d R m`, both shell costs of the multiscale
lemma at scale `s = 2^{-m}` are at most `C µ(B(w, s))^ϑ s^η`. -/
def GridBound (D : ContMetric d) (μ : Measure (Rd d)) (R ϑ η C : ℝ) (m₁ : ℕ) : Prop :=
  ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
    setDistIn D (ann w (sc m / 16) (2 * sc m)) (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
        ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * sc m ^ η) ∧
      aroundDist D w (3 * sc m / 16) (3 * sc m / 8) ≤
        ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * sc m ^ η)

/-- The deterministic exponent comparison behind `ae_gridBound`. -/
theorem combine_bound {ξ γ Q ϑ ε η a' t hb H₁ M : ℝ} (ht : 0 ≤ t) (hϑ : 0 ≤ ϑ) (hα : 0 ≤ ξ - ϑ * γ)
    (hpar : (1 + ϑ) * ε + η ≤ (ξ - ϑ * γ) * (Q - a')) (hdef : hb ≤ a' * t)
    (hM : Real.exp (-(t * (γ * Q)) + γ * hb - ε * t) ≤ M) :
    Real.exp (ε * t) * (Real.exp (-t * (ξ * Q)) * Real.exp (ξ * (hb + H₁))) ≤
      Real.exp (ξ * H₁) * M ^ ϑ * Real.exp (-t * η) := by
  have h1 : Real.exp (ϑ * (-(t * (γ * Q)) + γ * hb - ε * t)) ≤ M ^ ϑ := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hM hϑ
  have h2 : Real.exp (ε * t) * (Real.exp (-t * (ξ * Q)) * Real.exp (ξ * (hb + H₁))) ≤
      Real.exp (ξ * H₁) * Real.exp (ϑ * (-(t * (γ * Q)) + γ * hb - ε * t)) * Real.exp (-t * η) := by
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : (ξ - ϑ * γ) * hb ≤ (ξ - ϑ * γ) * (a' * t) := mul_le_mul_of_nonneg_left hdef hα
    have e2 : ((1 + ϑ) * ε + η) * t ≤ (ξ - ϑ * γ) * (Q - a') * t := mul_le_mul_of_nonneg_right hpar ht
    nlinarith
  refine h2.trans ?_
  gcongr

/-- **Grid comparisons, a.s.** (blueprint (6.10)–(6.11), unconditional dyadic form; see the module docstring). -/
theorem ae_gridBound (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < √(2 * (d : ℝ))) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsWholeSpaceLGF h P) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * γ < ξ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
      GridBound (D (h ω)) (canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0))) R ϑ η C m₁ := by
  have : NeZero d := ⟨by omega⟩
  have hQ : √(2 * (d : ℝ)) < (d : ℝ) / γ + γ / 2 :=
    ConformalDimension.sqrt_lt_div_add_half (Nat.cast_nonneg d) hγ hγd
  have hγQ : γ * ((d : ℝ) / γ + γ / 2) = d + γ ^ 2 / 2 := ConformalDimension.mul_div_add_half _ hγ.ne'
  generalize hQdef : (d : ℝ) / γ + γ / 2 = Q at hD hQ hγQ
  have hγ2 : γ ^ 2 < 2 * d := by
    have hs : √(2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
    nlinarith [hγ.le]
  have hs0 : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
  have h2d : √(2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Q - √(2 * (d : ℝ))) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = Q - c := ⟨_, rfl⟩
  have ha'0 : 0 ≤ a' := by rw [ha', hc]; linarith
  have had : (d : ℝ) < a' ^ 2 / 2 := by
    have : √(2 * (d : ℝ)) < a' := by rw [ha', hc]; linarith
    nlinarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ξ - ϑ * γ := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = α * c / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = α * c / (2 * (1 + ϑ)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((d : ℝ) + 1) / ε := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hεp : ε * p = d + 1 := by rw [hp]; field_simp
  have hpar : (1 + ϑ) * ε + η ≤ (ξ - ϑ * γ) * (Q - a') := by
    have e1 : (1 + ϑ) * ε = α * c / 2 := by rw [hε]; field_simp
    rw [e1, hη, ← hα, show Q - a' = c by rw [ha']; ring]
    linarith
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the tails
  have hT := strong_metricTails hd hξ hQ hD
  obtain ⟨C₁, hC₁⟩ := MetricTails.shell_cross_tail hT hd hp0
  obtain ⟨C₂, hC₂⟩ := MetricTails.shell_around_tail hT hp0
  obtain ⟨hn, -⟩ := hh.wns_normalize hd
  obtain ⟨K₃, hK₃0, hK₃⟩ := mass_tail hd hγ hγ2 hn hp0
  -- grid counting
  have hA0 : (0 : ℝ) ≤ (256 * R * √(d : ℝ) + 1) ^ d := by positivity
  have hB0 : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hcard : ∀ m, ((bmGrid d R m).card : ℝ) ≤ (256 * R * √(d : ℝ) + 1) ^ d * ((2 : ℝ) ^ d) ^ m :=
    card_bmGrid_le hR
  have h2d' : (2 : ℝ) ^ d = Real.exp (d * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hBr₁ : (2 : ℝ) ^ d * Real.exp (-(((d : ℝ) + 1) * Real.log 2)) < 1 := by
    rw [h2d', ← Real.exp_add]
    exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hBr₄ : (2 : ℝ) ^ d * Real.exp (-(a' ^ 2 / 2 * Real.log 2)) < 1 := by
    rw [h2d', ← Real.exp_add]
    exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hpow : ∀ m : ℕ, Real.exp (ε * (m * Real.log 2)) ^ (-p) = Real.exp (-(((d : ℝ) + 1) * Real.log 2)) ^ m := by
    intro m
    rw [← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    linear_combination (-((m : ℝ) * Real.log 2)) * hεp
  have hpow' : ∀ m : ℕ, Real.exp (-(ε * (m * Real.log 2))) ^ p =
      Real.exp (-(((d : ℝ) + 1) * Real.log 2)) ^ m := by
    intro m
    rw [← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    linear_combination (-((m : ℝ) * Real.log 2)) * hεp
  -- Borel–Cantelli for the four families
  have BC1 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ w ∈ bmGrid d R m, ω ∉ {ω | ENNReal.ofReal
      (Real.exp (ε * (m * Real.log 2)) * sNorm ξ Q (h ω) (sc m) w) < setDistIn (D (h ω))
        (ann w (sc m / 16) (2 * sc m)) (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m))} := by
    refine ae_eventually_forall_mem (fun m => bmGrid d R m) (fun m w => {ω | ENNReal.ofReal
      (Real.exp (ε * (m * Real.log 2)) * sNorm ξ Q (h ω) (sc m) w) < setDistIn (D (h ω))
        (ann w (sc m / 16) (2 * sc m)) (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m))})
      hA0 hB0 (le_max_right C₁ 0) (Real.exp_pos _).le hBr₁ hcard fun m w _ => ?_
    refine (hC₁ P h hh (sc m) (sc_pos m) w _ (Real.one_le_exp (by positivity))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hpow m]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.exp_pos _).le _)
  have BC2 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ w ∈ bmGrid d R m, ω ∉ {ω | ENNReal.ofReal
      (Real.exp (ε * (m * Real.log 2)) * sNorm ξ Q (h ω) (sc m) w) <
        aroundDist (D (h ω)) w (3 * sc m / 16) (3 * sc m / 8)} := by
    refine ae_eventually_forall_mem (fun m => bmGrid d R m) (fun m w => {ω | ENNReal.ofReal
      (Real.exp (ε * (m * Real.log 2)) * sNorm ξ Q (h ω) (sc m) w) <
        aroundDist (D (h ω)) w (3 * sc m / 16) (3 * sc m / 8)})
      hA0 hB0 (le_max_right C₂ 0) (Real.exp_pos _).le hBr₁ hcard fun m w _ => ?_
    refine (hC₂ P h hh (sc m) (sc_pos m) w _ (Real.one_le_exp (by positivity))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hpow m]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.exp_pos _).le _)
  have BC3 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ w ∈ bmGrid d R m, ω ∉ {ω |
      canonGMC γ (simNorm (sc m) (LinearIsometryEquiv.refl ℝ (Rd d)) w (addConst (h ω) (-sphereAvg (h ω) 1 0)))
        (ball 0 1) < ENNReal.ofReal (Real.exp (-(ε * (m * Real.log 2))))} := by
    refine ae_eventually_forall_mem (fun m => bmGrid d R m) (fun m w => {ω |
      canonGMC γ (simNorm (sc m) (LinearIsometryEquiv.refl ℝ (Rd d)) w (addConst (h ω) (-sphereAvg (h ω) 1 0)))
        (ball 0 1) < ENNReal.ofReal (Real.exp (-(ε * (m * Real.log 2))))})
      hA0 hB0 hK₃0 (Real.exp_pos _).le hBr₁ hcard fun m w _ => ?_
    refine (hK₃ (sc m) (sc_pos m) w _ (Real.exp_pos _)).trans (le_of_eq ?_)
    rw [hpow' m]
  have BC4 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ w ∈ bmGrid d R m, ω ∉ {ω |
      a' * (m * Real.log 2) < sphereAvg (addConst (h ω) (-sphereAvg (h ω) 1 0)) (sc m) w} := by
    refine ae_eventually_forall_mem (fun m => bmGrid d R m) (fun m w => {ω |
      a' * (m * Real.log 2) < sphereAvg (addConst (h ω) (-sphereAvg (h ω) 1 0)) (sc m) w})
      hA0 hB0 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (a' ^ 2 * Chaos.sphVarConst d (√(d : ℝ) * R) / 2))
      (Real.exp_pos _).le hBr₄ hcard fun m w hw => ?_
    have hwR : ‖w‖ ≤ √(d : ℝ) * R := by
      have h1 := HigherDimLFPP.Osc.grid_subset_box 0 hR (bmMesh_pos m) hw
      have h2 := HigherDimLFPP.Osc.norm_sub_le_of_mem_box hR h1
      rwa [sub_zero] at h2
    exact deficit_tail hd hn ha'0 (by positivity) m hwR
  -- exact scaling at the grid points and the constant shift of sphere averages
  have hS : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ w ∈ bmGrid d R m,
      canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0)) (ball w (sc m)) =
        ENNReal.ofReal (sc m ^ ((d : ℝ) + γ ^ 2 / 2) *
          Real.exp (γ * sphereAvg (addConst (h ω) (-sphereAvg (h ω) 1 0)) (sc m) w)) *
        canonGMC γ (simNorm (sc m) (LinearIsometryEquiv.refl ℝ (Rd d)) w (addConst (h ω) (-sphereAvg (h ω) 1 0)))
          (ball 0 1) := by
    refine ae_all_iff.2 fun m => ?_
    refine (Filter.eventually_all_finset _).2 fun w _ => ?_
    filter_upwards [Chaos.chaos_scale hd hγ hγ2 hn (sc_pos m) w] with ω hω
    have himg : (fun y : Rd d => w + sc m • y) '' ball 0 1 = ball w (sc m) := by
      simpa using LBMHigherDim.image_dilation_ball_one w (sc_pos m)
    rw [← himg]
    exact hω _ measurableSet_ball
  have hA := hh.ae_sphereAvg_addConst hd
  refine ⟨η, hη0, ?_⟩
  filter_upwards [BC1, BC2, BC3, BC4, hS, hA] with ω h1 h2 h3 h4 hSω hAω
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (((h1.and h2).and h3).and h4)
  refine ⟨Real.exp (ξ * sphereAvg (h ω) 1 0), (Real.exp_pos _).le, m₁, fun m hm w hw => ?_⟩
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hm₁ m hm
  have n1 := g1 w hw
  have n2 := g2 w hw
  have n3 := g3 w hw
  have n4 := g4 w hw
  simp only [not_lt] at n1 n2 n3 n4
  set H : ℝ := sphereAvg (h ω) 1 0 with hH
  set hb : ℝ := sphereAvg (addConst (h ω) (-H)) (sc m) w with hhb
  have hsh : sphereAvg (h ω) (sc m) w = hb + H := by
    have := hAω (sc m) (sc_pos m) w (-H)
    rw [hhb, this]; ring
  -- the mass of `B(w, s)` from below
  have hY : canonGMC γ (simNorm (sc m) (LinearIsometryEquiv.refl ℝ (Rd d)) w (addConst (h ω) (-H)))
      (ball 0 1) ≠ ⊤ := by
    have := Chaos.chaos_isLocallyFinite hd γ
      (simNorm (sc m) (LinearIsometryEquiv.refl ℝ (Rd d)) w (addConst (h ω) (-H)))
    exact measure_ball_lt_top.ne
  have hM : Real.exp (-(((m : ℝ) * Real.log 2) * (γ * Q)) + γ * hb - ε * ((m : ℝ) * Real.log 2)) ≤
      (canonGMC γ (addConst (h ω) (-H)) (ball w (sc m))).toReal := by
    rw [hSω m w hw, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (sc_pos m).le _) (Real.exp_pos _).le), sc_rpow, hγQ,
      ← hhb]
    have hY' : Real.exp (-(ε * ((m : ℝ) * Real.log 2))) ≤
        (canonGMC γ (simNorm (sc m) (LinearIsometryEquiv.refl ℝ (Rd d)) w (addConst (h ω) (-H)))
          (ball 0 1)).toReal := (ENNReal.ofReal_le_iff_le_toReal hY).1 n3
    calc Real.exp (-((m : ℝ) * Real.log 2 * ((d : ℝ) + γ ^ 2 / 2)) + γ * hb - ε * ((m : ℝ) * Real.log 2))
        = Real.exp (-((m : ℝ) * Real.log 2) * ((d : ℝ) + γ ^ 2 / 2)) * Real.exp (γ * hb) *
            Real.exp (-(ε * ((m : ℝ) * Real.log 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hY' (by positivity)
  have hkey : Real.exp (ε * ((m : ℝ) * Real.log 2)) * sNorm ξ Q (h ω) (sc m) w ≤
      Real.exp (ξ * H) * (canonGMC γ (addConst (h ω) (-H)) (ball w (sc m))).toReal ^ ϑ * sc m ^ η := by
    rw [sNorm, sc_rpow, sc_rpow, hsh]
    exact combine_bound (by positivity) hϑ.le (by linarith) hpar (by rw [hhb]; exact n4) hM
  exact ⟨n1.trans (ENNReal.ofReal_le_ofReal hkey), n2.trans (ENNReal.ofReal_le_ofReal hkey)⟩

end ConformalDimension.BallMass
