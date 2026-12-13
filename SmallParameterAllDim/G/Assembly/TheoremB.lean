import SmallParameterAllDim.G.Height.TheoremB
import SmallParameterAllDim.G.Assembly.Scalar
import SmallParameterAllDim.G.Assembly.Gamma
import SmallParameterAllDim.G.Assembly.GeodesicAeUnique

/-!
# G: the Theorem-B family of frozen targets (packet PG-A1 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`: Theorem B (1.11) (p. 4, txt l. 183–186), (1.6)
(Theorem A p. 3 l. 147–149, Theorem B l. 184–186), the upper half of (1.8) (p. 4 l. 155–160; proof p. 31: Markov from
(1.6)), and the γ-parameterization (p. 3 l. 128–137, p. 4 l. 176–177).

One theorem per frozen anchor, each with the anchor's statement word for word (same `open`s; text from `∀ (d : ℕ)` to
`:=`), preceded by the two hypotheses for the inputs of G2-P7f still open:
`h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d` (Proposition 7.2, G2-P7c) and `h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d`
(Lemma 7.4, G2-P7e), both defined in `SmallParameterAllDim/G/Height/TheoremB.lean`.

| here (`SmallParameterAllDim.G.Assembly.`) | frozen anchor (`SmallParameterAllDim.STG.`) | route |
|---|---|---|
| `exponent_bound` | `exponent_bound` | `G.theoremB_exponent_bound` (G2-P7f) |
| `moment_bound` | `moment_bound` | `G.theoremB_moment_bound` (G2-P7f) |
| `moment_bound_gamma` | `moment_bound_gamma` | `G.Gamma.moment_bound_gamma_of_xi` (G2-P10d) |
| `tight_separation_upper` | `tight_separation_upper` | (1.6) at `p = 1` + Markov `G.Scalar.measure_lt_div_le` (G2-P10a); AEMeasurable from `G.Assembly.geodesic_ae_unique` (PG-A2) |
| `tight_separation_gamma_upper` | `tight_separation_gamma_upper` | `G.Gamma.tight_separation_gamma_upper_of_xi` (G2-P10d) |

Markov needs `AEMeasurable (maxDev d ∘ η ξ)` (for a non-measurable `η` the lower Lebesgue integral does not control the
outer measure); the anchors quantify over every a.s. geodesic family `η`, so this comes from a.s. uniqueness of the
geodesic (third conjunct of `geodesic_ae_unique`) and continuity of `maxDev d` (`G.continuous_maxDevTB`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Assembly

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open SmallParameterAllDim.STG (aXi maxDev)
open SmallParameterAllDim.G (Prop72Stmt Lemma74Stmt)

/-- **Theorem B, (1.11)** (the distance exponent to second order), from Prop 7.2 and Lemma 7.4.
Statement of the frozen anchor `SmallParameterAllDim.STG.exponent_bound` after the two hypotheses. -/
theorem exponent_bound (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      -C * ξ ^ 2 ≤ 1 - aXi d ξ ∧ 1 - aXi d ξ ≤ C * ξ ^ (4 / 3 : ℝ) :=
  SmallParameterAllDim.G.theoremB_exponent_bound h72 h74

/-- **(1.6)** (moment bound; Theorem A and Theorem B), from Prop 7.2 and Lemma 7.4.
Statement of the frozen anchor `SmallParameterAllDim.STG.moment_bound` after the two hypotheses. -/
theorem moment_bound (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3)) :=
  SmallParameterAllDim.G.theoremB_moment_bound h72 h74

/-- **(1.6), γ-parameterization**, from Prop 7.2 and Lemma 7.4.
Statement of the frozen anchor `SmallParameterAllDim.STG.moment_bound_gamma` after the two hypotheses. -/
theorem moment_bound_gamma (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η (ξγ γ) ω)) ^ p ∂P ≤ ENNReal.ofReal (C * γ ^ (2 * p / 3)) :=
  SmallParameterAllDim.G.Gamma.moment_bound_gamma_of_xi (moment_bound h72 h74)

/-- **(1.8), upper half** (tightness from above in probability), from Prop 7.2 and Lemma 7.4: Markov's inequality
applied to (1.6) at `p = 1`, with `A = max C 1 / ε`.
Statement of the frozen anchor `SmallParameterAllDim.STG.tight_separation_upper` after the two hypotheses. -/
theorem tight_separation_upper (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      P {ω | A < maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal ε := by
  intro d hd ε hε
  obtain ⟨C, hC⟩ := moment_bound h72 h74 d hd 1 one_pos
  obtain ⟨hApos, hAε⟩ := SmallParameterAllDim.G.Scalar.div_max_le (C := C) hε
  refine ⟨max C 1 / ε, hApos, fun ξ₀ hξ₀ D hD => ?_⟩
  obtain ⟨ξ₁, hξ₁, H⟩ := hC ξ₀ hξ₀ D hD
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  refine ⟨min ξ₀ (min ξ₁ ξ₂), lt_min hξ₀ (lt_min hξ₁ hξ₂), ?_⟩
  intro Ω _ P _ h hh η hη ξ hξ
  have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  have hξ1 : ξ ∈ Ioo (0 : ℝ) ξ₁ :=
    ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hξ2 : ξ ∈ Ioo (0 : ℝ) ξ₂ :=
    ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- AEMeasurability of the deviation (a.s. uniqueness of the geodesic, PG-A2)
  have hmeas : AEMeasurable (fun ω => maxDev d (η ξ ω)) P :=
    (SmallParameterAllDim.G.continuous_maxDevTB (d := d)).measurable.comp_aemeasurable
      ((HU P h hh).2.2 η ξ hξ2 (hη ξ hξ0))
  -- (1.6) at `p = 1`
  have hmom : ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω)) ∂P ≤
      ENNReal.ofReal (C * ξ ^ (2 / 3 : ℝ)) := by
    have h1 := H P h hh η hη ξ hξ1
    simp only [ENNReal.rpow_one] at h1
    have he : (2 * (1 : ℝ) / 3) = (2 / 3 : ℝ) := by norm_num
    rwa [he] at h1
  exact (SmallParameterAllDim.G.Scalar.measure_lt_div_le hmeas (Real.rpow_pos_of_pos hξ.1 _) hApos
    hmom).trans (ENNReal.ofReal_le_ofReal hAε)

/-- **(1.8), upper half, γ-parameterization**, from Prop 7.2 and Lemma 7.4.
Statement of the frozen anchor `SmallParameterAllDim.STG.tight_separation_gamma_upper` after the two hypotheses. -/
theorem tight_separation_gamma_upper (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d)
    (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      P {ω | A < maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal ε :=
  SmallParameterAllDim.G.Gamma.tight_separation_gamma_upper_of_xi (tight_separation_upper h72 h74)

/-! ## Checks -/

#print axioms exponent_bound
#print axioms moment_bound
#print axioms moment_bound_gamma
#print axioms tight_separation_upper
#print axioms tight_separation_gamma_upper

end SmallParameterAllDim.G.Assembly
