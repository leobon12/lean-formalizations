import ConformalDimension.Chaos.Deficit

/-!
# The inward integral `J_X` (blueprint C §C.6.12, paper (6.12); packet PC1 item 4)

For a continuous version `H` of the band field, `ξ > 0` and `Q > √(2d)`:
`J_X(x) = ∫_0^∞ e^{ξ(H_t(x) − Qt)} dt` (`jX`). Almost surely, for every `x` the integrand is integrable, `J_X(x) > 0`,
`x ↦ J_X(x)` is continuous, the tails `∫_m^∞` vanish uniformly on compacts (at an exponential rate), and
`0 < inf_K J_X ≤ sup_K J_X < ∞` on every nonempty compact `K` (`IsBandField.ae_jX`); `(ω, x) ↦ J_X(x)` is jointly
measurable (`measurable_jX`). Proof: Lemma 6.1 (subcritical) with `η = ξ`, `c = (Q − √(2d))/2` (domination by
`e^{ξC₀} e^{−ξct}` on compacts), dominated convergence for continuity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace ConformalDimension.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

/-- **The inward integral** `J_X(x) = ∫_0^∞ e^{ξ(H_t(x) − Qt)} dt` (paper (6.12)). -/
def jX (H : ℝ → Rd d → Ω → ℝ) (ξ Q : ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  ∫ t in Ioi 0, Real.exp (ξ * (H t x ω - Q * t))

/-- `(ω, x) ↦ J_X(x)` is jointly measurable (Tonelli for the jointly measurable integrand). -/
theorem measurable_jX (hH : IsBandField P W H) (ξ Q : ℝ) :
    Measurable fun p : Ω × Rd d => jX H ξ Q p.2 p.1 := by
  have hm : Measurable fun q : (Ω × Rd d) × ℝ => Real.exp (ξ * (H q.2 q.1.2 q.1.1 - Q * q.2)) := by
    have h1 : Measurable fun q : (Ω × Rd d) × ℝ => H q.2 q.1.2 q.1.1 :=
      hH.measurable_uncurry.comp ((measurable_snd.prodMk measurable_fst.snd).prodMk measurable_fst.fst)
    exact Real.measurable_exp.comp (measurable_const.mul (h1.sub (measurable_const.mul measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem continuous_jX_integrand (hH : IsBandField P W H) (ξ Q : ℝ) (x : Rd d) (ω : Ω) :
    Continuous fun t => Real.exp (ξ * (H t x ω - Q * t)) :=
  Real.continuous_exp.comp (continuous_const.mul ((hH.continuous_time x ω).sub
    (continuous_const.mul continuous_id)))

/-- **`J_X` is finite, positive and continuous, with uniformly vanishing tails on compacts** (blueprint C.6.12). -/
theorem IsBandField.ae_jX [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {ξ Q : ℝ} (hξ : 0 < ξ)
    (hQ : √(2 * d) < Q) :
    ∀ᵐ ω ∂P, (∀ x, IntegrableOn (fun t => Real.exp (ξ * (H t x ω - Q * t))) (Ioi 0)) ∧
      (∀ x, 0 < jX H ξ Q x ω) ∧ Continuous (fun x => jX H ξ Q x ω) ∧
      (∀ K : Set (Rd d), IsCompact K → ∃ C c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ m : ℝ, 0 ≤ m →
        ∫ t in Ioi m, Real.exp (ξ * (H t x ω - Q * t)) ≤ C * Real.exp (-c * m)) ∧
      (∀ K : Set (Rd d), IsCompact K → ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ jX H ξ Q x ω ∧ jX H ξ Q x ω ≤ b) := by
  set c : ℝ := (Q - √(2 * d)) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hcQ : c < Q - √(2 * d) := by rw [hc]; linarith
  filter_upwards [hH.ae_lemma61 hW Q, hH.ae_deficit hW Q] with ω h61 hdef
  have e : ∀ t x, Real.exp (-ξ * (Q * t - H t x ω)) = Real.exp (ξ * (H t x ω - Q * t)) := fun t x => by
    congr 1; ring
  -- tails on compacts
  have htail : ∀ K : Set (Rd d), IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ m : ℝ, 0 ≤ m →
      IntegrableOn (fun t => Real.exp (ξ * (H t x ω - Q * t))) (Ioi m) ∧
        ∫ t in Ioi m, Real.exp (ξ * (H t x ω - Q * t)) ≤ C * Real.exp (-ξ * c * m) := by
    intro K hK
    obtain ⟨C, hC⟩ := h61 K hK ξ hξ c hc0 hcQ
    refine ⟨C, fun x hx m hm => ?_⟩
    have h := (hC x hx).2 m hm
    simp only [e] at h
    exact h
  have hint : ∀ x, IntegrableOn (fun t => Real.exp (ξ * (H t x ω - Q * t))) (Ioi 0) := fun x => by
    obtain ⟨C, hC⟩ := htail {x} isCompact_singleton
    exact (hC x rfl 0 le_rfl).1
  have hpos : ∀ x, 0 < jX H ξ Q x ω := fun x => by
    rw [jX, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (Real.exp_pos _).le)
      (hint x)]
    have hsupp : Function.support (fun t => Real.exp (ξ * (H t x ω - Q * t))) = univ :=
      Function.support_eq_univ fun t => (Real.exp_pos _).ne'
    rw [hsupp, univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hcont : Continuous fun x => jX H ξ Q x ω := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨C₀, hC₀⟩ := hdef (closedBall x₀ 1) (isCompact_closedBall x₀ 1) c hcQ
    have hbound_int : IntegrableOn (fun t => Real.exp (ξ * C₀) * Real.exp (-(ξ * c) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
    refine continuousAt_of_dominated (bound := fun t => Real.exp (ξ * C₀) * Real.exp (-(ξ * c) * t))
      (Eventually.of_forall fun x => (continuous_jX_integrand hH ξ Q x ω).aestronglyMeasurable) ?_ hbound_int ?_
    · filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      have h := hC₀ x hx t (le_of_lt ht)
      exact Real.exp_le_exp.2 (by nlinarith)
    · exact Eventually.of_forall fun t =>
        (Real.continuous_exp.comp (continuous_const.mul (((hH.continuous_space t ω).sub continuous_const)))).continuousAt
  refine ⟨hint, hpos, hcont, fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨C, hC⟩ := htail K hK
    exact ⟨C, ξ * c, by positivity, fun x hx m hm => by
      have h := (hC x hx m hm).2
      rwa [show -ξ * c * m = -(ξ * c) * m by ring] at h⟩
  · rcases K.eq_empty_or_nonempty with hK0 | hKne
    · exact ⟨1, 1, one_pos, fun x hx => by rw [hK0] at hx; exact absurd hx (notMem_empty x)⟩
    obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    obtain ⟨x₂, hx₂, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
    exact ⟨jX H ξ Q x₁ ω, jX H ξ Q x₂ ω, hpos x₁, fun x hx => ⟨hmin hx, hmax hx⟩⟩

end ConformalDimension.Chaos
