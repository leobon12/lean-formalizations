import ConformalDimension.Graph.TheoremA
import ConformalDimension.ConfDimAPI.Assembly

/-!
# Corollary C and the interfaces of Theorem A for Theorem 1.2 (blueprint A §A9.4–§A9.6; packet PA-5)

Deterministic setting `D : ContMetric d` with (SH) `D.IsLength`, `[ProperSpace D.Space]`.

* **(H2) from summability** (`productDecay_of_tsum_ne_top`): the summability form of Proposition 7.2 (blueprint A
  §A9.6 (I3), `Σ_{n ≥ 1} α^{−q₀ n} ∫⁻_K (∏_{j=1}^n v_j)^p dμ < ∞` for every compact `K`) implies (H2).
* **Corollary C** (`confDim_eq_of_theoremA`): if for a sequence `p_n → d` (`p_n ≥ 0`) the hypotheses of Theorem A hold
  at `p_n` (measure and parameters depending on `n`), then `Cdim(ℝ^d, D) = d` (Theorem A for the upper bound,
  Theorem B `natCast_le_confDim` for the lower bound); `confDim_eq_of_forall_theoremA` is the form "for every `p > d`".
* **The "more precisely" form for Theorem 1.2** (`theorem12_conclusion_of_theoremA`): for random metrics
  `M : Ω → ContMetric d`, if a.s. (SH) holds and, for each `p > d`, a.s. the hypotheses of Theorem A hold at `p`,
  then the conclusion of the frozen `theorem12` holds verbatim (with `M ω = D (h ω)`), through PD1's
  `theorem12_conclusion_of_upper`; its second conjunct is exactly `exists_metricOn_of_theoremA`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ}

/-- **(H2) from summability** (blueprint A §A9.6 (I3) with `q' = q₀`): if for every compact `K`
`Σ_{n ≥ 1} α^{−q₀ n} ∫⁻_K (∏_{j=1}^n v_j)^p dμ < ∞`, then (H2) holds (terms of a convergent series tend to `0`). -/
theorem productDecay_of_tsum_ne_top {D : ContMetric d} {μ : Measure (Rd d)} {α ζ η q₀ p : ℝ}
    (h : ∀ K : Set (Rd d), IsCompact K →
      ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
        ∫⁻ x in K, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1), vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ ≠ ∞) :
    ProductDecay D μ α ζ η q₀ p := fun K hK =>
  (tendsto_add_atTop_iff_nat 1).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (h K hK))

/-- (H1) from the closed Euclidean balls `B̄(0, n)`, `n ∈ ℕ` (every compact set lies in one of them). -/
theorem ballMassLower_of_closedBall {D : ContMetric d} {μ : Measure (Rd d)} {q₀ : ℝ}
    (h : ∀ n : ℕ, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ Metric.closedBall (0 : Rd d) n, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ μ {y | D.1 (x, y) < r}) :
    BallMassLower D μ q₀ := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  obtain ⟨c, hc, r₀, hr₀, hball⟩ := h n
  exact ⟨c, hc, r₀, hr₀, fun x hx => hball x (Metric.closedBall_subset_closedBall hn (hR hx))⟩

/-- **(I2) → (H1) almost surely**: Proposition 6.2's quantifier order (`∀ K compact, ∀ᵐ ω, ∃ c r₀, …`) gives, a.s.,
(H1) for every compact set (countably many balls `B̄(0, n)`). -/
theorem ae_ballMassLower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ContMetric d)
    (μ : Ω → Measure (Rd d)) {q₀ : ℝ}
    (h : ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ μ ω {y | (M ω).1 (x, y) < r}) :
    ∀ᵐ ω ∂P, BallMassLower (M ω) (μ ω) q₀ := by
  have h' : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ Metric.closedBall (0 : Rd d) n, ∀ r : ℝ, 0 < r →
      r < r₀ → ENNReal.ofReal (c * r ^ q₀) ≤ μ ω {y | (M ω).1 (x, y) < r} :=
    ae_all_iff.2 fun n => h _ (isCompact_closedBall _ _)
  filter_upwards [h'] with ω hω
  exact ballMassLower_of_closedBall hω

/-- (H2) from the closed Euclidean balls `B̄(0, n)`, `n ∈ ℕ` (the integrals are monotone in the set). -/
theorem productDecay_of_closedBall {D : ContMetric d} {μ : Measure (Rd d)} {α ζ η q₀ p : ℝ}
    (h : ∀ n : ℕ, Tendsto (fun N : ℕ => ENNReal.ofReal (α ^ (-(q₀ * N))) *
      ∫⁻ x in Metric.closedBall (0 : Rd d) n,
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ) atTop (𝓝 0)) :
    ProductDecay D μ α ζ η q₀ p := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h n) (fun _ => zero_le) fun N => ?_
  exact mul_le_mul_right (lintegral_mono_set fun x hx => Metric.closedBall_subset_closedBall hn (hR hx)) _

/-- **Corollary C** (blueprint A §A9.4): if `p_n → d`, `p_n ≥ 0`, and for each `n` the hypotheses of Theorem A hold at
`p_n` (for some Borel measure and parameters depending on `n`), then `Cdim(ℝ^d, D) = d`. -/
theorem confDim_eq_of_theoremA (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space] (p : ℕ → ℝ)
    (hp0 : ∀ n, 0 ≤ p n) (hlim : Tendsto p atTop (𝓝 d))
    (hyp : ∀ n, ∃ (μ : Measure (Rd d)) (α ζ η q₀ : ℝ), ParamsA α ζ η ∧ BallMassLower D μ q₀ ∧
      ProductDecay D μ α ζ η q₀ (p n)) :
    confDim D.Space = d := by
  refine le_antisymm ?_ (natCast_le_confDim D)
  have hup : ∀ n, confDim D.Space ≤ ENNReal.ofReal (p n) := fun n => by
    obtain ⟨μ, α, ζ, η, q₀, hP, h1, h2⟩ := hyp n
    obtain ⟨δ, hδ, hμ⟩ := exists_metricOn_of_theoremA hL hP (hp0 n) h1 h2
    exact confDim_le_of_hausdorffMeasure_eq_zero δ hδ (hp0 n) hμ
  have h := ge_of_tendsto (ENNReal.tendsto_ofReal hlim) (Eventually.of_forall hup)
  rwa [ENNReal.ofReal_natCast] at h

/-- **Corollary C**, form "for every `p > d`": if for each `p > d` the hypotheses of Theorem A hold at `p`, then
`Cdim(ℝ^d, D) = d`. -/
theorem confDim_eq_of_forall_theoremA (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space]
    (hyp : ∀ p : ℝ, (d : ℝ) < p → ∃ (μ : Measure (Rd d)) (α ζ η q₀ : ℝ), ParamsA α ζ η ∧ BallMassLower D μ q₀ ∧
      ProductDecay D μ α ζ η q₀ p) :
    confDim D.Space = d := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine confDim_eq_of_theoremA D hL (fun n => (d : ℝ) + 1 / ((n : ℝ) + 1))
    (fun n => by positivity) ?_ fun n => hyp _ (by linarith [hpos n])
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (d : ℝ)
  rwa [add_zero] at h

/-- **Theorem 1.2, "more precisely" form, from Theorem A**: for random metrics `M : Ω → ContMetric d`, if a.s. (SH)
holds and, for each `p > d`, a.s. the hypotheses of Theorem A hold at `p` (measure and parameters may depend on `ω`
and `p`), then a.s. `Cdim = d`, and for each `p > d` a.s. some `δ : MetricOn (M ω).Space` has `IsQuasisymmetric δ.pt`
and `μH[p] univ = 0` — the conclusion of the frozen `theorem12` with `M ω = D (h ω)`. -/
theorem theorem12_conclusion_of_theoremA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ContMetric d)
    (hSH : ∀ᵐ ω ∂P, (M ω).IsLength ∧ ProperSpace (M ω).Space)
    (hyp : ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ (μ : Measure (Rd d)) (α ζ η q₀ : ℝ), ParamsA α ζ η ∧
      BallMassLower (M ω) μ q₀ ∧ ProductDecay (M ω) μ α ζ η q₀ p) :
    (∀ᵐ ω ∂P, confDim (M ω).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (M ω).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  refine theorem12_conclusion_of_upper P M fun p hp => ?_
  have hp0 : 0 ≤ p := (Nat.cast_nonneg d).trans hp.le
  filter_upwards [hSH, hyp p hp] with ω hω hω'
  obtain ⟨hL, hprop⟩ := hω
  obtain ⟨μ, α, ζ, η, q₀, hP, h1, h2⟩ := hω'
  exact exists_metricOn_of_theoremA hL hP hp0 h1 h2

end ConformalDimension.Graph
