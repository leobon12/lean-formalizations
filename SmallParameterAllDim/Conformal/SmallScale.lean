import SmallParameterAllDim.Conformal.SmallScale.Zoom
import SmallParameterAllDim.G.Dispatch

/-!
# The one-sided small-scale comparison (packet C9 of the conformal input; [C] Prop 3.4 + Cor 3.5, pp. 9–10)

Source: `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, Proposition 3.4 (near-similarity
comparison), (3.10)–(3.11) and Corollary 3.5 (uniform comparison on small annuli); blueprint `blueprint/C.md`; packet C9
of `planning/reports/SV-C.md` §3.

**Statement** (`MobSmallScaleLE`, proved for every `d ≥ 2` and `ξ ∈ subcritSet d` in `mobSmallScaleLE_holds`): for `ϕ` in
the class on `V`, a compact `K₀ ⊆ V`, a bounded open `A` (the annulus `W` of [C]) and a compact `K ⊆ A`, for all
`δ, η > 0` there is `r₀ > 0` such that for **every** coupling `(h, h̄, f)` of `ϕ` on `V` (any probability space), every
centre `z ∈ K₀` and every `r ∈ (0, r₀]`: `closure (z + rA) ⊆ V` and

  `P(∃ u, v ∈ K : D^ϕ(z + ru, z + rv; z + rA) > D_h(z + ru, z + rv; z + rA) + δ r^{ξQ} e^{ξ h_r(z)}) ≤ η`.

This is the **upper half** of [C] (3.12) (SV-C finding C-F3: the note claims two-sided closeness but proves, and uses,
only this half), uniform over couplings (C-F8), centres and small radii, with `A` any bounded open set.

**Proof.** By contradiction and compactness of `K₀`: a failing sequence `(z_n, r_n, couplings)` with `z_n → z₀ ∈ K₀`,
`r_n → 0` contradicts `zoom_seq` (`SmallScale/Zoom.lean`), which reduces through the zoom identities of PR-C5 to the core
comparison `core_seq` (`SmallScale/Core.lean`) and the uniform exhaustion `exists_exhaust_prob`
(`SmallScale/Exhaust.lean`).

Files: `SmallScale/SimField.lean` (the similarity `S = λO`, its pullback, the field `h∘S⁻¹`, similarity covariance with
rotation part as `SimCovRd`), `SmallScale/Theta.lean` (the bounded transform `θ(x) = 1 − 1/(1+x)` on `[0, ∞]`, modulus
and near-one events), `SmallScale/Prob.lean` (pairings of LGFs with small test functions are small in probability),
`SmallScale/CoreTools.lean` (deterministic tools), `SmallScale/Core.lean`, `SmallScale/Exhaust.lean`,
`SmallScale/Zoom.lean`, and this file.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **[C] Prop 3.4 + Cor 3.5, upper half, uniform form** (packet C9): the one-sided small-scale comparison, uniformly over
couplings, centres in a compact `K₀ ⊆ V` and radii `r ∈ (0, r₀]`; `A` a bounded open set (the annulus of [C]), `K ⊆ A`
compact, the error `δ s_r(z)` with `s_r(z) = r^{ξQ} e^{ξ h_r(z)}`. -/
def MobSmallScaleLE (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
  ∀ K₀ : Set (Rd d), IsCompact K₀ → K₀ ⊆ V →
  ∀ A : Set (Rd d), IsOpen A → Bornology.IsBounded A →
  ∀ K : Set (Rd d), IsCompact K → K ⊆ A →
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    ∀ z ∈ K₀, ∀ r ∈ Ioc (0 : ℝ) r₀,
      closure ((fun a => z + r • a) '' A) ⊆ V ∧
      P {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
          mobMetric D ϕ ((fun a => z + r • a) '' A) (hbar ω) (f ω) (z + r • u) (z + r • v) ≤
            (D (h ω)).internal ((fun a => z + r • a) '' A) (z + r • u) (z + r • v) +
              ENNReal.ofReal (δ * (r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z)))}
        ≤ ENNReal.ofReal η

/-- Similarity covariance with rotation part (`SimCovRd`) for every `d ≥ 2` (PG-SIM's `ae_similarity_eq_all`). -/
theorem simCovRd_all (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) : SimCovRd d ξ (distExp d ξ) D :=
  fun P _ _ hh z _ hr O => SmallParameterAllDim.G.ae_similarity_eq_all hd hξ hD P hh z hr O

/-- `MobSmallScaleLE` for every strong assignment with similarity covariance (any `Q`). -/
theorem mobSmallScaleLE_of_simCov (hd : 2 ≤ d) {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hsim : SimCovRd d ξ Q D) : MobSmallScaleLE d ξ Q D := by
  intro ϕ σ W V hϕ K₀ hK₀ hK₀V A hA hAb K hK hKA δ hδ η hη
  -- the deterministic radius for the domain inclusion
  obtain ⟨ε, hε, hεV⟩ := hK₀.exists_cthickening_subset_open hϕ.isOpen_V hK₀V
  obtain ⟨R, hR⟩ := hAb.subset_closedBall 0
  set R' : ℝ := max R 1 with hR'def
  have hR' : A ⊆ closedBall 0 R' := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r₁ : ℝ := ε / R' with hr₁def
  have hr₁ : 0 < r₁ := div_pos hε hR'0
  have hclos : ∀ z ∈ K₀, ∀ r : ℝ, 0 < r → r ≤ r₁ → closure ((fun a => z + r • a) '' A) ⊆ V := by
    intro z hz r hr hrr
    refine (closure_minimal (image_affine_subset_closedBall hR' z hr.le) isClosed_closedBall).trans ?_
    refine ((closedBall_subset_cthickening hz _).trans (cthickening_mono ?_ K₀)).trans hεV
    calc r * R' ≤ r₁ * R' := mul_le_mul_of_nonneg_right hrr hR'0.le
      _ = ε := by rw [hr₁def]; field_simp
  by_contra hcon
  -- a failing sequence
  have hseq : ∀ n : ℕ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)), IsWholeSpaceLGF h P ∧ IsWholeSpaceLGF hbar P ∧
      Measurable f ∧ (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) ∧
      ∃ z ∈ K₀, ∃ r ∈ Ioc (0 : ℝ) (r₁ / ((n : ℝ) + 1)), ENNReal.ofReal η <
        P {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
          mobMetric D ϕ ((fun a => z + r • a) '' A) (hbar ω) (f ω) (z + r • u) (z + r • v) ≤
            (D (h ω)).internal ((fun a => z + r • a) '' A) (z + r • u) (z + r • v) +
              ENNReal.ofReal (δ * (r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z)))} := by
    intro n
    by_contra hn
    apply hcon
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨r₁ / ((n : ℝ) + 1), div_pos hr₁ (by linarith), ?_⟩
    intro Ω _ P _ h hbar f hh hhb hf hc z hz r hr
    refine ⟨hclos z hz r hr.1 (hr.2.trans (div_le_self hr₁.le hn1)), ?_⟩
    by_contra hlt
    exact hn ⟨Ω, inferInstance, P, inferInstance, h, hbar, f, hh, hhb, hf, hc, z, hz, r, hr, not_le.1 hlt⟩
  choose Ω inst P hP h hbar f hh hhb hf hc z hz r hr hbad using hseq
  obtain ⟨z₀, hz₀, φ, hφ, hlim⟩ := hK₀.tendsto_subseq hz
  have hr0 : Tendsto (fun n : ℕ => r₁ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r₁
    simpa only [mul_one_div, mul_zero] using this
  have hrs : Tendsto (fun k => r (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (hr (φ k)).1.le) (fun k => (hr (φ k)).2) (hr0.comp hφ.tendsto_atTop)
  have hlimP := zoom_seq (Ω := fun k => Ω (φ k)) (P := fun k => P (φ k)) (h := fun k => h (φ k))
    (hbar := fun k => hbar (φ k)) (f := fun k => f (φ k)) hd hD hsim hϕ hA hAb hK hKA (hK₀V hz₀) hlim
    (fun k => (hr (φ k)).1) hrs (fun k => hh (φ k)) (fun k => hhb (φ k)) (fun k => hf (φ k))
    (fun k => hc (φ k)) hδ
  obtain ⟨k, hk⟩ := (hlimP.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact lt_asymm (hbad (φ k)) hk

/-- **Packet C9, the named target**: the one-sided small-scale comparison for every `d ≥ 2`, every `ξ ∈ subcritSet d`
and every strong assignment `D` at `(ξ, distExp d ξ)`. -/
theorem mobSmallScaleLE_holds (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobSmallScaleLE d ξ (distExp d ξ) D :=
  mobSmallScaleLE_of_simCov hd hD (simCovRd_all hd hξ hD)

/-- the same in the `d ≥ 3` form of the hypotheses (`0 < ξ`, `√(2d) < Q`) -/
theorem mobSmallScaleLE_holds_of_three (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobSmallScaleLE d ξ (distExp d ξ) D :=
  mobSmallScaleLE_of_simCov (by omega) hD (simCovRd_of_three hd hξ hgap hD)

end SmallParameterAllDim.Mob
