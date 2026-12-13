import SmallParameterAllDim.G.Height.UpperTail
import SmallParameterAllDim.G.Assembly.Scalar
import SmallParameterAllDim.G.Assembly.Gamma
import SmallParameterAllDim.G.Assembly.GeodesicAeUnique
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# G: upper tails, upper limit-law bounds, exponent selection `s < 2/3`, existence of subsequential limits
(packet PG-A3 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`: Theorem A (1.9) upper bound (p. 4, txt l. 162–168),
(1.10) upper tail (l. 170–176; proof p. 31 l. 1646–1655), the remark after (1.10) (`s < 2/3`, l. 177, 180–182), the
γ-parameterization (p. 3 l. 128–137, p. 4 l. 176–177), and the non-vacuity of "every weak subsequential limit"
((1.10) l. 170, (1.14) l. 200).

One theorem per frozen anchor, each with the anchor's statement word for word (same `open`s; text from `∀ (d : ℕ)` to
`:=`), preceded by the hypotheses for the inputs still open:
* `h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d` — G2-P7g's planned (7.10) (`SmallParameterAllDim.G.Prop75Stmt`,
  `G/Height/UpperTail.lean`); every theorem below uses it;
* `hPT : PathTightnessStmt` — the statement of the frozen anchor `SmallParameterAllDim.STG.path_tightness` (Theorem C
  tightness, PG-A4 via G2-P8e), word for word; used only by `subseqLawLimit_exists` (its path clause).

| here (`SmallParameterAllDim.G.Assembly.`) | frozen anchor (`SmallParameterAllDim.STG.`) | route |
|---|---|---|
| `upper_tail_limsup` | `upper_tail_limsup` | `G.upperTail_of_momentGrowth` (G2-P7h) |
| `upper_tail_gamma_limsup` | `upper_tail_gamma_limsup` | `G.Gamma.upper_tail_gamma_limsup_of_xi` (G2-P10d) |
| `limit_laws_upper` | `limit_laws_upper` | Portmanteau `G.Scalar.limitLaw_Ioi_le` (G2-P10a); AEMeasurable from `geodesic_ae_unique` (PG-A2) |
| `limit_laws_gamma_upper` | `limit_laws_gamma_upper` | same, window `G.Gamma.exists_window` |
| `exponent_selection_lt` | `exponent_selection_lt` | the γ upper tail at a fixed large `A` (no moment needed) |
| `subseqLawLimit_exists` | `subseqLawLimit_exists` | Prokhorov (`isCompact_closure_of_isTightMeasureSet`) + metrizability of `ProbabilityMeasure`; tightness of `M/ξ^{2/3}` from the upper tail (`isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt`), of the paths from `hPT` |
| `subseqLawLimit_exists_gamma` | `subseqLawLimit_exists_gamma` | same, γ upper tail |
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Assembly

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open SmallParameterAllDim.STG (maxDev IsSubseqLawLimit rescaledPath)
open SmallParameterAllDim.G (Prop75Stmt)

/-- **The statement of the frozen anchor `SmallParameterAllDim.STG.path_tightness`** (Theorem C, tightness of the
rescaled paths; provider PG-A4), word for word, as a proposition: the open input of the path clause of
`subseqLawLimit_exists`. -/
def PathTightnessStmt : Prop :=
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) P) ∧
      ∀ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) → Tendsto ξs atTop (𝓝 0) →
        IsTightMeasureSet (range fun n =>
          P.map (fun ω => rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω)))

/-! ## Generic: Prokhorov along a sequence -/

section Prokhorov

/-- **Existence of a subsequential law limit from tightness** (Prokhorov, Mathlib
`isCompact_closure_of_isTightMeasureSet`, `Measure/Prokhorov.lean`; `ProbabilityMeasure E` is metrizable for `E`
pseudo-metrizable and separable, `Measure/LevyProkhorovMetric.lean`). If `u n → 0`, `u n > 0`, each `Y (u n)` is
a.e.-measurable and the laws `P.map (Y (u n))` form a tight set, some subsequence of these laws converges weakly. -/
theorem exists_isSubseqLawLimit_of_tight {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.SeparableSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E]
    {Y : ℝ → Ω → E} {u : ℕ → ℝ} (hu0 : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝 0))
    (hmeas : ∀ n, AEMeasurable (Y (u n)) P)
    (htight : IsTightMeasureSet (range fun n => P.map (Y (u n)))) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ IsSubseqLawLimit P Y ν := by
  let μ : ℕ → ProbabilityMeasure E := fun n =>
    ⟨P.map (Y (u n)), inferInstance⟩
  have hS : IsTightMeasureSet {x | ∃ m ∈ range μ, ((m : ProbabilityMeasure E) : Measure E) = x} := by
    refine htight.subset ?_
    rintro x ⟨m, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hK := isCompact_closure_of_isTightMeasureSet hS
  obtain ⟨μl, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := μ) fun n => subset_closure ⟨n, rfl⟩
  refine ⟨(μl : Measure E), inferInstance, u ∘ φ, fun n => hu0 _, hu.comp hφ.tendsto_atTop, fun g => ?_⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g
  refine h1.congr fun n => ?_
  show ∫ x, g x ∂(P.map (Y (u (φ n)))) = ∫ ω, g (Y (u (φ n)) ω) ∂P
  exact integral_map (hmeas _) g.continuous.aestronglyMeasurable

/-- **Tightness of `M_ξ / σ_ξ` on `ℝ` from an upper tail that vanishes as `A → ∞`**: for any `u n → 0⁺`, if
`limsup_{ξ→0⁺} P{A σ_ξ < M_ξ} ≤ ofReal (C e^{−cA³})` for `A ≥ 1` (`c > 0`), `M ≥ 0`, `σ > 0` on a window containing
every `u n`, and `M (u n)` is a.e.-measurable, then the laws of `M (u n) / σ (u n)` are tight. -/
theorem isTight_div_of_upperTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ → Ω → ℝ} {σ : ℝ → ℝ} {u : ℕ → ℝ} (hM0 : ∀ ξ ω, 0 ≤ M ξ ω) (hσ : ∀ n, 0 < σ (u n))
    (hu : Tendsto u atTop (𝓝[>] (0 : ℝ))) (hmeas : ∀ n, AEMeasurable (M (u n)) P) {c C : ℝ} (hc : 0 < c)
    (htail : ∀ A : ℝ, 1 ≤ A →
      limsup (fun ξ : ℝ => P {ω | A * σ ξ < M ξ ω}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) :
    IsTightMeasureSet (range fun n => P.map (fun ω => M (u n) ω / σ (u n))) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  -- the majorant `A ↦ ofReal (C e^{−cA³}) → 0`
  have hmaj : Tendsto (fun A : ℝ => ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun A : ℝ => -c * A ^ 3) atTop atBot := by
      have := (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).const_mul_atTop hc
      refine (tendsto_neg_atTop_atBot.comp this).congr fun A => ?_
      simp [neg_mul]
    have h4 : Tendsto (fun A : ℝ => C * Real.exp (-c * A ^ 3)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h3).const_mul C
    simpa using ENNReal.tendsto_ofReal h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
  refine le_trans ?_ (htail A hA)
  have heq : ∀ n, P.map (fun ω => M (u n) ω / σ (u n)) {x : ℝ | A < ‖x‖} =
      (fun ξ : ℝ => P {ω | A * σ ξ < M ξ ω}) (u n) := by
    intro n
    rw [Measure.map_apply_of_aemeasurable ((hmeas n).div_const _)
      (measurableSet_lt measurable_const measurable_norm)]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hM0 _ ω) (hσ n).le)]
    exact lt_div_iff₀ (hσ n)
  simp_rw [heq]
  exact hu.limsup_comp_le_limsup (u := fun ξ : ℝ => P {ω | A * σ ξ < M ξ ω})

/-- **A subsequential law limit of `M_ξ/σ_ξ` exists**, from the measurability window and the vanishing upper tail. -/
theorem exists_isSubseqLawLimit_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ → Ω → ℝ} {σ : ℝ → ℝ} (hM0 : ∀ ξ ω, 0 ≤ M ξ ω) {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁)
    (hσ : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, 0 < σ ξ) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (M ξ) P)
    {c C : ℝ} (hc : 0 < c)
    (htail : ∀ A : ℝ, 1 ≤ A →
      limsup (fun ξ : ℝ => P {ω | A * σ ξ < M ξ ω}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsSubseqLawLimit P (fun ξ ω => M ξ ω / σ ξ) ν := by
  set u : ℕ → ℝ := fun n => ξ₁ / ((n : ℝ) + 2) with hudef
  have hu0 : ∀ n, 0 < u n := fun n => div_pos hξ₁ (by positivity)
  have huw : ∀ n, u n ∈ Ioo (0 : ℝ) ξ₁ := fun n => by
    refine ⟨hu0 n, ?_⟩
    rw [hudef, div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hu : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hudef, div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul ξ₁
  have hu' : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hu0⟩
  have hmeas' : ∀ n, AEMeasurable (M (u n)) P := fun n => hmeas _ (huw n)
  have hσ' : ∀ n, 0 < σ (u n) := fun n => hσ _ (huw n)
  exact exists_isSubseqLawLimit_of_tight (Y := fun ξ ω => M ξ ω / σ ξ) hu0 hu
    (fun n => (hmeas' n).div_const _) (isTight_div_of_upperTail hM0 hσ' hu' hmeas' hc htail)

end Prokhorov

/-! ## The frozen anchors' statements -/

/-- **(1.9), upper bound** (cubic-exponential upper tail), from (7.10) via (7.11) (G2-P7h).
Statement of the frozen anchor `SmallParameterAllDim.STG.upper_tail_limsup` after the hypothesis. -/
theorem upper_tail_limsup (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      limsup (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by
  intro d hd
  obtain ⟨c, K, hc, hK, H⟩ := SmallParameterAllDim.G.upperTail_of_momentGrowth hd (h75 d hd)
  refine ⟨c, K, hc, hK, ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη A _
  obtain ⟨ξ₁, hξ₁, H1⟩ := H A
  refine SmallParameterAllDim.G.Scalar.limsup_measure_le_of_eventually ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hξ₀ hξ₁)] with ξ hξ
  have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  have he : (2 / 3 : ℝ) = (2 : ℝ) / 3 := rfl
  rw [he]
  exact H1 ξ ⟨hξ.1, (hξ.2.trans_le (min_le_right _ _)).le⟩ (D ξ) (hD ξ hξ0) P h hh (η ξ) (hη ξ hξ0)

/-- **(1.9), upper bound, γ-parameterization**, from (7.10).
Statement of the frozen anchor `SmallParameterAllDim.STG.upper_tail_gamma_limsup` after the hypothesis. -/
theorem upper_tail_gamma_limsup (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      limsup (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) :=
  SmallParameterAllDim.G.Gamma.upper_tail_gamma_limsup_of_xi (upper_tail_limsup h75)

/-- **(1.10), tail upper bound** for every weak subsequential limit of `M_ξ/ξ^{2/3}`, from (7.10): open-set
Portmanteau (G2-P10a) applied to (1.9); measurability of `M_ξ` from a.s. uniqueness of the geodesic (PG-A2).
Statement of the frozen anchor `SmallParameterAllDim.STG.limit_laws_upper` after the hypothesis. -/
theorem limit_laws_upper (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν →
      ∀ A : ℝ, 1 ≤ A → ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by
  intro d hd
  obtain ⟨c, C, hc, hC, H⟩ := upper_tail_limsup h75 d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη ν hν hlim A hA
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  have hmeas : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ ξ₂), AEMeasurable (fun ω => maxDev d (η ξ ω)) P := by
    intro ξ hξ
    exact (SmallParameterAllDim.G.continuous_maxDevTB (d := d)).measurable.comp_aemeasurable
      ((HU P h hh).2.2 η ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
        (hη ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩))
  exact SmallParameterAllDim.G.Scalar.limitLaw_Ioi_le (M := fun ξ ω => maxDev d (η ξ ω))
    (σ := fun ξ => ξ ^ (2 / 3 : ℝ)) hlim (lt_min hξ₀ hξ₂) hmeas
    (fun ξ hξ => Real.rpow_pos_of_pos hξ.1 _) (H ξ₀ hξ₀ D hD P h hh η hη A hA)

/-- AEMeasurability of `M_{ξ_γ}` on a γ-window (a.s. uniqueness of the geodesic, PG-A2, pulled back along `ξ_γ`). -/
theorem exists_gamma_window_aemeasurable {d : ℕ} (hd : 2 ≤ d) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {D : ℝ → DistRd d → ContMetric d}
    (hD : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : ℝ → Ω → C(unitInterval, Rd d))
    (hη : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₁, AEMeasurable (fun ω => maxDev d (η (ξγ γ) ω)) P := by
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  refine SmallParameterAllDim.G.Gamma.forall_window hd hξγ (lt_min hξ₀ hξ₂)
    (Q := fun ξ => AEMeasurable (fun ω => maxDev d (η ξ ω)) P) fun ξ hξ => ?_
  exact (SmallParameterAllDim.G.continuous_maxDevTB (d := d)).measurable.comp_aemeasurable
    ((HU P h hh).2.2 η ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
      (hη ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩))

/-- **(1.10), tail upper bound, γ-parameterization**, from (7.10).
Statement of the frozen anchor `SmallParameterAllDim.STG.limit_laws_gamma_upper` after the hypothesis. -/
theorem limit_laws_gamma_upper (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν →
      ∀ A : ℝ, 1 ≤ A → ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by
  intro d hd
  obtain ⟨c, C, hc, hC, H⟩ := upper_tail_gamma_limsup h75 d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη ν hν hlim A hA
  obtain ⟨γ₁, hγ₁, hmeas⟩ := exists_gamma_window_aemeasurable hd hξ₀ hD hξγ P h hh η hη
  exact SmallParameterAllDim.G.Scalar.limitLaw_Ioi_le (M := fun γ ω => maxDev d (η (ξγ γ) ω))
    (σ := fun γ => γ ^ (2 / 3 : ℝ)) hlim hγ₁ hmeas
    (fun γ hγ => Real.rpow_pos_of_pos hγ.1 _) (H ξ₀ hξ₀ D hD ξγ hξγ P h hh η hη A hA)

/-- **Selection of the exponent 2/3, `s < 2/3`** (γ-parameterization), from (7.10): for `s < 2/3` and `ε > 0`,
eventually `{ε ≤ M_γ/γ^s} ⊆ {A γ^{2/3} < M_γ}` for any fixed `A`, so the limsup of the probability is at most
`C e^{−cA³}` for every `A ≥ 1`, i.e. `0`.
Statement of the frozen anchor `SmallParameterAllDim.STG.exponent_selection_lt` after the hypothesis. -/
theorem exponent_selection_lt (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ s : ℝ, s < 2 / 3 →
        TendstoInMeasure P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ s) (𝓝[>] (0 : ℝ)) (fun _ => 0) := by
  intro d hd ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη s hs
  obtain ⟨c, C, hc, -, H⟩ := upper_tail_gamma_limsup h75 d hd
  have HT := H ξ₀ hξ₀ D hD ξγ hξγ P h hh η hη
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  -- a fixed `A ≥ 1` with `C e^{−cA³} < e`
  have hmaj : Tendsto (fun A : ℝ => ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun A : ℝ => -c * A ^ 3) atTop atBot := by
      have := (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).const_mul_atTop hc
      refine (tendsto_neg_atTop_atBot.comp this).congr fun A => ?_
      simp [neg_mul]
    have h4 : Tendsto (fun A : ℝ => C * Real.exp (-c * A ^ 3)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h3).const_mul C
    simpa using ENNReal.tendsto_ofReal h4
  obtain ⟨A, hAe, hA1⟩ := ((hmaj.eventually (gt_mem_nhds he)).and (eventually_ge_atTop (1 : ℝ))).exists
  -- eventually the probability of `{A γ^{2/3} < M}` is below `e`
  have hev := eventually_lt_of_limsup_lt ((HT A hA1).trans_lt hAe)
  -- eventually `A γ^{2/3 - s} < ε`
  have hts : 0 < 2 / 3 - s := sub_pos.2 hs
  have hlim : Tendsto (fun γ : ℝ => A * γ ^ (2 / 3 - s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (SmallGammaGeodesics.Scalar.tendsto_rpow_nhdsGT_zero hts).const_mul A
  filter_upwards [hev, hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with γ hγ hγε hγ0
  have hγ0' : (0 : ℝ) < γ := hγ0
  have hgs : 0 < γ ^ s := Real.rpow_pos_of_pos hγ0' s
  refine le_trans (measure_mono fun ω hω => ?_) hγ.le
  have hω' : ε ≤ dist (maxDev d (η (ξγ γ) ω) / γ ^ s) 0 := hω
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (SmallParameterAllDim.G.GoodEvent.maxDev_nonneg _) hgs.le)] at hω'
  have h1 : ε * γ ^ s ≤ maxDev d (η (ξγ γ) ω) := (le_div_iff₀ hgs).1 hω'
  show A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)
  have h2 : A * γ ^ (2 / 3 : ℝ) = A * γ ^ (2 / 3 - s) * γ ^ s := by
    rw [mul_assoc, ← Real.rpow_add hγ0', sub_add_cancel]
  rw [h2]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hγε hgs) h1

/-- **Non-vacuity of the limit-law statements: weak subsequential limits exist**, from (7.10) (the scalar clause:
tightness of `M_ξ/ξ^{2/3}` from (1.9)) and Theorem C's tightness (the path clause, `hPT`), by Prokhorov.
Statement of the frozen anchor `SmallParameterAllDim.STG.subseqLawLimit_exists` after the hypotheses. -/
theorem subseqLawLimit_exists (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) (hPT : PathTightnessStmt) :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν) ∧
      ∃ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ ∧
        IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ := by
  intro d hd ξ₀ hξ₀ D hD Ω _ P _ h hh η hη
  refine ⟨?_, ?_⟩
  · -- the scalar clause
    obtain ⟨c, C, hc, -, H⟩ := upper_tail_limsup h75 d hd
    obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
    refine exists_isSubseqLawLimit_div (M := fun ξ ω => maxDev d (η ξ ω))
      (σ := fun ξ => ξ ^ (2 / 3 : ℝ)) (fun _ _ => SmallParameterAllDim.G.GoodEvent.maxDev_nonneg _)
      (lt_min hξ₀ hξ₂) (fun ξ hξ => Real.rpow_pos_of_pos hξ.1 _) (fun ξ hξ => ?_) hc
      (H ξ₀ hξ₀ D hD P h hh η hη)
    exact (SmallParameterAllDim.G.continuous_maxDevTB (d := d)).measurable.comp_aemeasurable
      ((HU P h hh).2.2 η ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
        (hη ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩))
  · -- the path clause (Theorem C tightness + Prokhorov)
    obtain ⟨ξ₁, hξ₁, H⟩ := hPT d hd ξ₀ hξ₀ D hD
    obtain ⟨hmeas, htight⟩ := H P h hh η hη
    set u : ℕ → ℝ := fun n => ξ₁ / ((n : ℝ) + 2) with hudef
    have hu0 : ∀ n, 0 < u n := fun n => div_pos hξ₁ (by positivity)
    have huw : ∀ n, u n ∈ Ioo (0 : ℝ) ξ₁ := fun n => by
      refine ⟨hu0 n, ?_⟩
      rw [hudef, div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hu : Tendsto u atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      simpa [hudef, div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul ξ₁
    exact exists_isSubseqLawLimit_of_tight
      (Y := fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) hu0 hu
      (fun n => hmeas _ (huw n)) (htight u hu0 hu)

/-- **Non-vacuity, γ-parameterization**: a weak subsequential limit of `M_{ξ_γ}/γ^{2/3}` exists, from (7.10).
Statement of the frozen anchor `SmallParameterAllDim.STG.subseqLawLimit_exists_gamma` after the hypothesis. -/
theorem subseqLawLimit_exists_gamma (h75 : ∀ d : ℕ, 2 ≤ d → Prop75Stmt d) :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν := by
  intro d hd ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη
  obtain ⟨c, C, hc, -, H⟩ := upper_tail_gamma_limsup h75 d hd
  obtain ⟨γ₁, hγ₁, hmeas⟩ := exists_gamma_window_aemeasurable hd hξ₀ hD hξγ P h hh η hη
  exact exists_isSubseqLawLimit_div (M := fun γ ω => maxDev d (η (ξγ γ) ω))
    (σ := fun γ => γ ^ (2 / 3 : ℝ)) (fun _ _ => SmallParameterAllDim.G.GoodEvent.maxDev_nonneg _)
    hγ₁ (fun γ hγ => Real.rpow_pos_of_pos hγ.1 _) hmeas hc (H ξ₀ hξ₀ D hD ξγ hξγ P h hh η hη)

/-! ## Checks -/

#print axioms exists_isSubseqLawLimit_of_tight
#print axioms upper_tail_limsup
#print axioms upper_tail_gamma_limsup
#print axioms limit_laws_upper
#print axioms limit_laws_gamma_upper
#print axioms exponent_selection_lt
#print axioms subseqLawLimit_exists
#print axioms subseqLawLimit_exists_gamma

end SmallParameterAllDim.G.Assembly
