import SmallGammaGeodesics.Assembly.Scalar
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# G §10: the scalar consequences (1.7)–(1.10) (packet G2-P10a of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, proof of Theorem A (p. 31) and of the remaining
assertions of Theorem C (p. 31). This file contains the bookkeeping that turns the moment bound (1.6), the small-ball
bound (1.7) and the tail bounds (7.11)/(9.9) into the clauses of Theorem A and Theorem C. Everything here is
dimension-free and geodesic-free: the deviation `M ξ ω` (later `maxDev d (η ξ ω)`) and the scale `σ ξ` (later
`ξ ^ (2/3)` or `γ ^ (2/3)`) are arbitrary real functions, and the law-limit hypothesis is the body of
`SmallParameterAllDim.STG.IsSubseqLawLimit` written out (definitionally equal, so a proof of `IsSubseqLawLimit P Y ν`
can be passed directly).

Contents:
* Markov: `measure_le_le_of_lintegral_rpow` (p-th moment form), `measure_lt_div_le` (the upper half of (1.8));
* small ball: `exists_small_a` and `measure_div_lt_le` (the lower half of (1.8)), `lintegral_div_rpow_neg_le`
  (negative moments, by the layer-cake lemma `SmallGammaGeodesics.Scalar.lintegral_ofReal_rpow_neg_le`);
* exponent selection: `tendstoInMeasure_div_rpow` (s < t from the first moment), `tendsto_measure_div_rpow_le`
  (s > t from the small-ball bound);
* Portmanteau for subsequential law limits, for any metric space `E` and continuous `F : E → ℝ`:
  `measure_open_le_limsup`, `liminf_le_measure_closed`, and the clause forms `measure_le_le_of_limsup`
  (small ball of the limit), `measure_lt_le_of_limsup` (upper tail of the limit), `le_measure_lt_of_liminf`
  (lower bound of the upper tail of the limit);
* the same for `E = ℝ` and `Y = M / σ` (the shape of `limit_laws_*`): `limitLaw_Iic_le`, `limitLaw_Ioi_le`,
  `le_limitLaw_Ioi`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Scalar

/-! ### Markov's inequality: the upper half of (1.8) -/

/-- **Markov's inequality with a `p`-th moment.** If `∫⁻ (ofReal f)^p ≤ B` with `p > 0`, then
`P{t ≤ f} ≤ B / t^p` for `t > 0`. -/
theorem measure_le_le_of_lintegral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f P) {p B t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hB : ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P ≤ ENNReal.ofReal B) :
    P {ω | t ≤ f ω} ≤ ENNReal.ofReal (B / t ^ p) := by
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (f ω) ^ p) P :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hf).pow_const p
  calc P {ω | t ≤ f ω} ≤ P {ω | ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (f ω) ^ p} := by
        refine measure_mono fun ω hω => ?_
        have hω' : t ≤ f ω := hω
        show ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (f ω) ^ p
        rw [← ENNReal.ofReal_rpow_of_pos ht]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω') hp.le
    _ ≤ (∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P) / ENNReal.ofReal (t ^ p) :=
        meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 htp).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal (t ^ p) := ENNReal.div_le_div_right hB _
    _ = ENNReal.ofReal (B / t ^ p) := (ENNReal.ofReal_div_of_pos htp).symm

/-- **(1.8), upper half (Markov at `p = 1`).** If `E M ≤ C σ` with `σ > 0`, then `P{A < M/σ} ≤ C/A` for `A > 0`. -/
theorem measure_lt_div_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ}
    (hM : AEMeasurable M P) {σ C A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (hB : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P ≤ ENNReal.ofReal (C * σ)) :
    P {ω | A < M ω / σ} ≤ ENNReal.ofReal (C / A) := by
  have hAσ : 0 < A * σ := mul_pos hA hσ
  calc P {ω | A < M ω / σ} ≤ P {ω | A * σ ≤ M ω} :=
        measure_mono fun ω hω => ((lt_div_iff₀ hσ).1 hω).le
    _ ≤ ENNReal.ofReal (C * σ / (A * σ)) :=
        SmallGammaGeodesics.Scalar.measure_le_le_ofReal_div hM hAσ hB
    _ = ENNReal.ofReal (C / A) := by rw [mul_div_mul_right _ _ hσ.ne']

/-- The constant of the upper half of (1.8): with `A = max C 1 / ε`, `C / A ≤ ε`. -/
theorem div_max_le {C ε : ℝ} (hε : 0 < ε) : 0 < max C 1 / ε ∧ C / (max C 1 / ε) ≤ ε := by
  have h1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨div_pos h1 hε, ?_⟩
  rw [div_div_eq_mul_div, div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le |>.trans_eq (mul_comm _ _)

/-! ### Small ball: the lower half of (1.8) and negative moments -/

/-- The constant of the lower half of (1.8): for `κ > 0`, `ε > 0` there is `a ∈ (0,1]` with `C a^κ ≤ ε`. -/
theorem exists_small_a (C : ℝ) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ C * a ^ κ ≤ ε := by
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < ε / C' := div_pos hε hC'pos
  refine ⟨min 1 ((ε / C') ^ κ⁻¹), lt_min one_pos (Real.rpow_pos_of_pos hq _), min_le_left _ _, ?_⟩
  have ha0 : 0 ≤ min 1 ((ε / C') ^ κ⁻¹) := (lt_min one_pos (Real.rpow_pos_of_pos hq _)).le
  have hpow : (min 1 ((ε / C') ^ κ⁻¹)) ^ κ ≤ ε / C' := by
    calc (min 1 ((ε / C') ^ κ⁻¹)) ^ κ ≤ ((ε / C') ^ κ⁻¹) ^ κ :=
          Real.rpow_le_rpow ha0 (min_le_right _ _) hκ.le
      _ = ε / C' := by rw [← Real.rpow_mul hq.le, inv_mul_cancel₀ hκ.ne', Real.rpow_one]
  calc C * (min 1 ((ε / C') ^ κ⁻¹)) ^ κ ≤ C' * (min 1 ((ε / C') ^ κ⁻¹)) ^ κ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha0 _)
    _ ≤ C' * (ε / C') := mul_le_mul_of_nonneg_left hpow hC'pos.le
    _ = ε := by field_simp

/-- **(1.8), lower half.** If `P{M ≤ a σ} ≤ C a^κ` for every `a ∈ (0,1]` and `σ > 0`, then
`P{M/σ < a} ≤ C a^κ` for every `a ∈ (0,1]` (combine with `exists_small_a`). -/
theorem measure_div_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ} {σ C κ : ℝ}
    (hσ : 0 < σ) (hsmall : ∀ a ∈ Ioc (0 : ℝ) 1, P {ω | M ω ≤ a * σ} ≤ ENNReal.ofReal (C * a ^ κ))
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    P {ω | M ω / σ < a} ≤ ENNReal.ofReal (C * a ^ κ) :=
  le_trans (measure_mono fun _ hω => ((div_lt_iff₀ hσ).1 hω).le) (hsmall a ha)

/-- **Negative moments (G p. 31, layer cake).** If `M ≥ 0`, `σ > 0` and `P{M ≤ a σ} ≤ C a^κ` for every
`a ∈ (0,1]`, then `E (M/σ)^{-q} ≤ 1 + max C 0 · q/(κ − q)` for `0 < q < κ`. -/
theorem lintegral_div_rpow_neg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → ℝ} (hM : AEMeasurable M P) (hM0 : ∀ ω, 0 ≤ M ω) {σ C κ q : ℝ} (hσ : 0 < σ)
    (hq : 0 < q) (hqκ : q < κ)
    (hsmall : ∀ a ∈ Ioc (0 : ℝ) 1, P {ω | M ω ≤ a * σ} ≤ ENNReal.ofReal (C * a ^ κ)) :
    ∫⁻ ω, ENNReal.ofReal (M ω / σ) ^ (-q) ∂P ≤ ENNReal.ofReal (1 + max C 0 * (q / (κ - q))) := by
  refine SmallGammaGeodesics.Scalar.lintegral_ofReal_rpow_neg_le (Y := fun ω => M ω / σ)
    (hM.div_const σ) (fun ω => div_nonneg (hM0 ω) hσ.le) (le_max_right C 0) hq hqκ fun a ha => ?_
  refine (measure_mono fun ω hω => ?_).trans ((hsmall a ha).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg ha.1.le _))))
  exact (div_le_iff₀ hσ).1 hω

/-! ### Exponent selection (the remark after Theorem A, p. 4) -/

/-- **`M_γ / γ^s → 0` in probability for `s < t`** (from the first moment `E M_γ ≤ C γ^t` for small `γ`). -/
theorem tendstoInMeasure_div_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ → Ω → ℝ}
    (hM0 : ∀ γ ω, 0 ≤ M γ ω) {C t : ℝ}
    (hmom : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      AEMeasurable (M γ) P ∧ ∫⁻ ω, ENNReal.ofReal (M γ ω) ∂P ≤ ENNReal.ofReal (C * γ ^ t))
    {s : ℝ} (hst : s < t) :
    TendstoInMeasure P (fun γ ω => M γ ω / γ ^ s) (𝓝[>] (0 : ℝ)) (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hlim := SmallGammaGeodesics.Scalar.tendsto_ofReal_mul_rpow_nhdsGT_zero (C / ε) (sub_pos.2 hst)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmom, self_mem_nhdsWithin] with γ hγ hγ0
  obtain ⟨hmeas, hint⟩ := hγ
  have hγ0' : (0 : ℝ) < γ := hγ0
  have hgs : 0 < γ ^ s := Real.rpow_pos_of_pos hγ0' s
  have hεg : 0 < ε * γ ^ s := mul_pos hε hgs
  calc P {ω | ε ≤ dist (M γ ω / γ ^ s) 0} ≤ P {ω | ε * γ ^ s ≤ M γ ω} := by
        refine measure_mono fun ω hω => ?_
        have hω' : ε ≤ dist (M γ ω / γ ^ s) 0 := hω
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hM0 γ ω) hgs.le)] at hω'
        exact (le_div_iff₀ hgs).1 hω'
    _ ≤ ENNReal.ofReal (C * γ ^ t / (ε * γ ^ s)) :=
        SmallGammaGeodesics.Scalar.measure_le_le_ofReal_div hmeas hεg hint
    _ = ENNReal.ofReal (C / ε * γ ^ (t - s)) := by
        rw [Real.rpow_sub hγ0']
        congr 1
        field_simp

/-- **`P{M_γ / γ^s ≤ K} → 0` for `s > t`** (from the small-ball bound `P{M_γ ≤ a γ^t} ≤ C a^κ`, `κ > 0`, for small `γ`
and every `a ∈ (0,1]`). -/
theorem tendsto_measure_div_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ → Ω → ℝ}
    {C κ t : ℝ} (hκ : 0 < κ)
    (hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | M γ ω ≤ a * γ ^ t} ≤ ENNReal.ofReal (C * a ^ κ))
    {s : ℝ} (hts : t < s) (K : ℝ) :
    Tendsto (fun γ : ℝ => P {ω | M γ ω / γ ^ s ≤ K}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set K' := |K| + 1 with hK'
  have hK'pos : 0 < K' := by positivity
  have hst : 0 < s - t := sub_pos.2 hts
  -- `a(γ) = K' γ^{s-t} → 0`
  have ha_lim : Tendsto (fun γ : ℝ => K' * γ ^ (s - t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (SmallGammaGeodesics.Scalar.tendsto_rpow_nhdsGT_zero hst).const_mul K'
  have hlim : Tendsto (fun γ : ℝ => ENNReal.ofReal (C * K' ^ κ * γ ^ ((s - t) * κ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    SmallGammaGeodesics.Scalar.tendsto_ofReal_mul_rpow_nhdsGT_zero _ (mul_pos hst hκ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsmall, self_mem_nhdsWithin, ha_lim.eventually (Iic_mem_nhds one_pos)] with
    γ hγ hγ0 ha1
  have hγ0' : (0 : ℝ) < γ := hγ0
  have hgs : 0 < γ ^ s := Real.rpow_pos_of_pos hγ0' s
  have hga : 0 < γ ^ (s - t) := Real.rpow_pos_of_pos hγ0' _
  have ha : K' * γ ^ (s - t) ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hK'pos hga, ha1⟩
  calc P {ω | M γ ω / γ ^ s ≤ K} ≤ P {ω | M γ ω ≤ K' * γ ^ (s - t) * γ ^ t} := by
        refine measure_mono fun ω hω => ?_
        have hω' : M γ ω / γ ^ s ≤ K := hω
        show M γ ω ≤ K' * γ ^ (s - t) * γ ^ t
        rw [mul_assoc, ← Real.rpow_add hγ0', sub_add_cancel]
        have hKK : K ≤ K' := (le_abs_self K).trans (by linarith)
        exact ((div_le_iff₀ hgs).1 hω').trans (mul_le_mul_of_nonneg_right hKK hgs.le)
    _ ≤ ENNReal.ofReal (C * (K' * γ ^ (s - t)) ^ κ) := hγ _ ha
    _ = ENNReal.ofReal (C * K' ^ κ * γ ^ ((s - t) * κ)) := by
        rw [Real.mul_rpow hK'pos.le hga.le, ← Real.rpow_mul hγ0'.le, mul_assoc]

/-! ### Portmanteau for subsequential law limits: (1.10) and (1.14)

The hypothesis `hlim` below is the body of `SmallParameterAllDim.STG.IsSubseqLawLimit P Y ν` (frozen definition,
`Frozen/G/Defs/IsSubseqLawLimit.lean`), written out. The integrals there are Bochner integrals, so measurability of
`Y ξ` for small `ξ` is a separate hypothesis (`hmeas`); without it the Bochner integral is `0` (ST-G's note R7). -/

section Portmanteau

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Y : ℝ → Ω → E} {ν : Measure E} [IsProbabilityMeasure ν]

/-- A probability measure as an element of `ProbabilityMeasure` (bundling helper). -/
def toPM {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] : ProbabilityMeasure X :=
  ⟨μ, inferInstance⟩

@[simp] theorem coe_toPM {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ((toPM μ : ProbabilityMeasure X) : Measure X) = μ := rfl

/-- A subsequential law limit, with `Y ξ` a.e.-measurable for small `ξ`, is a limit in `ProbabilityMeasure E` of the
laws of `Y (u n)` along a sequence `u n → 0⁺`. -/
theorem exists_tendsto_probabilityMeasure
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (Y ξ) P) :
    ∃ u : ℕ → ℝ, (∀ n, AEMeasurable (Y (u n)) P) ∧ Tendsto u atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto (fun n => toPM (P.map (Y (u n))))
        atTop (𝓝 (toPM ν)) := by
  obtain ⟨ξs, hpos, hto, hint⟩ := hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hto.eventually (Iio_mem_nhds hξ₁))
  have hu : ∀ n, AEMeasurable (Y (ξs (n + N))) P := fun n =>
    hmeas _ ⟨hpos _, hN _ (Nat.le_add_left N n)⟩
  refine ⟨fun n => ξs (n + N), hu, ?_, ?_⟩
  · exact tendsto_nhdsWithin_iff.2 ⟨hto.comp (tendsto_add_atTop_nat N),
      Eventually.of_forall fun n => hpos _⟩
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    have h := (hint g).comp (tendsto_add_atTop_nat N)
    refine h.congr fun n => ?_
    show ∫ ω, g (Y (ξs (n + N)) ω) ∂P = ∫ x, g x ∂(P.map (Y (ξs (n + N))))
    rw [integral_map (hu n) g.continuous.aestronglyMeasurable]

/-- **Portmanteau, open sets.** `ν G ≤ limsup_{ξ → 0⁺} P{Y ξ ∈ G}`. -/
theorem measure_open_le_limsup
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (Y ξ) P)
    {G : Set E} (hG : IsOpen G) :
    ν G ≤ limsup (fun ξ => P (Y ξ ⁻¹' G)) (𝓝[>] (0 : ℝ)) := by
  obtain ⟨u, hu, hu0, hμ⟩ := exists_tendsto_probabilityMeasure hlim hξ₁ hmeas
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG
  have heq : ∀ n, P.map (Y (u n)) G = P (Y (u n) ⁻¹' G) := fun n =>
    Measure.map_apply_of_aemeasurable (hu n) hG.measurableSet
  simp only [coe_toPM, heq] at h1
  calc ν G ≤ liminf (fun n => P (Y (u n) ⁻¹' G)) atTop := h1
    _ ≤ limsup (fun n => P (Y (u n) ⁻¹' G)) atTop := liminf_le_limsup
    _ = limsup ((fun ξ => P (Y ξ ⁻¹' G)) ∘ u) atTop := rfl
    _ ≤ limsup (fun ξ => P (Y ξ ⁻¹' G)) (𝓝[>] (0 : ℝ)) := hu0.limsup_comp_le_limsup

/-- **Portmanteau, closed sets.** `liminf_{ξ → 0⁺} P{Y ξ ∈ F} ≤ ν F`. -/
theorem liminf_le_measure_closed
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (Y ξ) P)
    {F : Set E} (hF : IsClosed F) :
    liminf (fun ξ => P (Y ξ ⁻¹' F)) (𝓝[>] (0 : ℝ)) ≤ ν F := by
  obtain ⟨u, hu, hu0, hμ⟩ := exists_tendsto_probabilityMeasure hlim hξ₁ hmeas
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF
  have heq : ∀ n, P.map (Y (u n)) F = P (Y (u n) ⁻¹' F) := fun n =>
    Measure.map_apply_of_aemeasurable (hu n) hF.measurableSet
  simp only [coe_toPM, heq] at h1
  calc liminf (fun ξ => P (Y ξ ⁻¹' F)) (𝓝[>] (0 : ℝ))
      ≤ liminf ((fun ξ => P (Y ξ ⁻¹' F)) ∘ u) atTop := hu0.liminf_le_liminf_comp
    _ = liminf (fun n => P (Y (u n) ⁻¹' F)) atTop := rfl
    _ ≤ limsup (fun n => P (Y (u n) ⁻¹' F)) atTop := liminf_le_limsup
    _ ≤ ν F := h1

/-- **Small ball of a limit law** ((1.10) first clause, (1.14)). If `limsup_{ξ→0⁺} P{F(Y ξ) ≤ b} ≤ φ(b)` for `b`
slightly above `a` and `φ` is right-continuous at `a`, then `ν{F ≤ a} ≤ φ(a)`. -/
theorem measure_le_le_of_limsup
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (Y ξ) P)
    {F : E → ℝ} (hF : Continuous F) {a : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousWithinAt φ (Ioi a) a)
    (hb : ∀ᶠ b in 𝓝[>] a,
      limsup (fun ξ => P {ω | F (Y ξ ω) ≤ b}) (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal (φ b)) :
    ν {x | F x ≤ a} ≤ ENNReal.ofReal (φ a) := by
  refine ge_of_tendsto (ENNReal.tendsto_ofReal hφ) ?_
  filter_upwards [hb, self_mem_nhdsWithin] with b hb hab
  have hab' : a < b := hab
  calc ν {x | F x ≤ a} ≤ ν {x | F x < b} := measure_mono fun x hx => lt_of_le_of_lt hx hab'
    _ ≤ limsup (fun ξ => P (Y ξ ⁻¹' {x | F x < b})) (𝓝[>] (0 : ℝ)) :=
        measure_open_le_limsup hlim hξ₁ hmeas (isOpen_lt hF continuous_const)
    _ ≤ limsup (fun ξ => P {ω | F (Y ξ ω) ≤ b}) (𝓝[>] (0 : ℝ)) :=
        limsup_le_limsup (Eventually.of_forall fun ξ => measure_mono fun ω hω =>
          show F (Y ξ ω) ≤ b from le_of_lt hω)
    _ ≤ ENNReal.ofReal (φ b) := hb

/-- **Upper tail of a limit law, upper bound** ((1.10) last clause, Theorem C). -/
theorem measure_lt_le_of_limsup
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (Y ξ) P)
    {F : E → ℝ} (hF : Continuous F) {A : ℝ} {B : ℝ≥0∞}
    (h : limsup (fun ξ => P {ω | A < F (Y ξ ω)}) (𝓝[>] (0 : ℝ)) ≤ B) :
    ν {x | A < F x} ≤ B :=
  (measure_open_le_limsup hlim hξ₁ hmeas (isOpen_lt continuous_const hF)).trans h

/-- **Upper tail of a limit law, lower bound** ((1.10) middle clause, Theorem C). If
`g(A') ≤ liminf_{ξ→0⁺} P{A' < F(Y ξ)}` for `A'` slightly above `A` and `g` is right-continuous at `A`, then
`g(A) ≤ ν{A < F}` (closed-set Portmanteau on `{A' ≤ F}`, then `A' ↓ A`). -/
theorem le_measure_lt_of_liminf
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (Y ξ) P)
    {F : E → ℝ} (hF : Continuous F) {A : ℝ} {g : ℝ → ℝ} (hg : ContinuousWithinAt g (Ioi A) A)
    (h : ∀ᶠ A' in 𝓝[>] A,
      ENNReal.ofReal (g A') ≤ liminf (fun ξ => P {ω | A' < F (Y ξ ω)}) (𝓝[>] (0 : ℝ))) :
    ENNReal.ofReal (g A) ≤ ν {x | A < F x} := by
  refine le_of_tendsto (ENNReal.tendsto_ofReal hg) ?_
  filter_upwards [h, self_mem_nhdsWithin] with A' hA' hAA'
  have hAA'' : A < A' := hAA'
  calc ENNReal.ofReal (g A') ≤ liminf (fun ξ => P {ω | A' < F (Y ξ ω)}) (𝓝[>] (0 : ℝ)) := hA'
    _ ≤ liminf (fun ξ => P (Y ξ ⁻¹' {x | A' ≤ F x})) (𝓝[>] (0 : ℝ)) :=
        liminf_le_liminf (Eventually.of_forall fun ξ => measure_mono fun ω hω =>
          show A' ≤ F (Y ξ ω) from le_of_lt hω)
    _ ≤ ν {x | A' ≤ F x} :=
        liminf_le_measure_closed hlim hξ₁ hmeas (isClosed_le continuous_const hF)
    _ ≤ ν {x | A < F x} := measure_mono fun x hx => lt_of_lt_of_le hAA'' hx

end Portmanteau

/-! ### The clauses of (1.10) for `Y = M / σ` on `ℝ` (the shape of `limit_laws_lower` / `limit_laws_upper`) -/

section Ratio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : ℝ → Ω → ℝ} {σ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **(1.10), small ball of a limit law.** If `P{M_ξ ≤ a σ_ξ} ≤ C a^κ` for `ξ ∈ (0, ξ₁)`, `a ∈ (0,1]` (any real `κ`), then
every subsequential law limit `ν` of `M_ξ/σ_ξ` has `ν(-∞, a] ≤ max C 1 · a^κ` for `a ∈ (0,1]`. (The `max C 1` covers
`a = 1`, where (1.7) is not available above `a`; G F10.6.) -/
theorem limitLaw_Iic_le
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ ω, g (M (ξs n) ω / σ (ξs n)) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (M ξ) P)
    (hσ : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, 0 < σ ξ) {C κ : ℝ}
    (hsmall : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | M ξ ω ≤ a * σ ξ} ≤ ENNReal.ofReal (C * a ^ κ)) :
    ∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (max C 1 * a ^ κ) := by
  intro a ha
  rcases eq_or_lt_of_le ha.2 with h1 | h1
  · -- `a = 1`
    subst h1
    rw [Real.one_rpow, mul_one]
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (le_max_right _ _))
  · have hmeas' : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => M ξ ω / σ ξ) P := fun ξ hξ =>
      (hmeas ξ hξ).div_const _
    have hφ : ContinuousWithinAt (fun b : ℝ => C * b ^ κ) (Ioi a) a :=
      ((Real.continuousAt_rpow_const a κ (Or.inl ha.1.ne')).const_mul C).continuousWithinAt
    have key := measure_le_le_of_limsup (Y := fun ξ ω => M ξ ω / σ ξ) (F := id) hlim hξ₁ hmeas'
      continuous_id hφ ?_
    · refine (key.trans_eq' rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.1.le _)
    · filter_upwards [Ioo_mem_nhdsGT h1] with b hb
      refine limsup_le_of_le (h := ?_)
      filter_upwards [Ioo_mem_nhdsGT hξ₁] with ξ hξ
      refine (measure_mono fun ω hω => ?_).trans (hsmall ξ hξ b ⟨ha.1.trans hb.1, hb.2.le⟩)
      exact (div_le_iff₀ (hσ ξ hξ)).1 hω

/-- **(1.10), upper tail of a limit law, upper bound**, from `limsup_{ξ→0⁺} P{A σ_ξ < M_ξ} ≤ B`. -/
theorem limitLaw_Ioi_le
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ ω, g (M (ξs n) ω / σ (ξs n)) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (M ξ) P)
    (hσ : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, 0 < σ ξ) {A : ℝ} {B : ℝ≥0∞}
    (h : limsup (fun ξ => P {ω | A * σ ξ < M ξ ω}) (𝓝[>] (0 : ℝ)) ≤ B) :
    ν (Ioi A) ≤ B := by
  have hmeas' : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => M ξ ω / σ ξ) P := fun ξ hξ =>
    (hmeas ξ hξ).div_const _
  refine measure_lt_le_of_limsup (Y := fun ξ ω => M ξ ω / σ ξ) (F := id) hlim hξ₁ hmeas'
    continuous_id (h.trans_eq' (limsup_congr ?_))
  filter_upwards [Ioo_mem_nhdsGT hξ₁] with ξ hξ
  congr 1
  ext ω
  exact (lt_div_iff₀ (hσ ξ hξ)).symm

/-- **(1.10), upper tail of a limit law, lower bound**, from `g(A') ≤ liminf_{ξ→0⁺} P{A' σ_ξ < M_ξ}` for all `A' > A`
and `g` right-continuous at `A`. -/
theorem le_limitLaw_Ioi
    (hlim : ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
      ∀ g : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ ω, g (M (ξs n) ω / σ (ξs n)) ∂P) atTop (𝓝 (∫ x, g x ∂ν)))
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hmeas : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (M ξ) P)
    (hσ : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, 0 < σ ξ) {A : ℝ} {g : ℝ → ℝ} (hg : ContinuousWithinAt g (Ioi A) A)
    (h : ∀ A' : ℝ, A < A' →
      ENNReal.ofReal (g A') ≤ liminf (fun ξ => P {ω | A' * σ ξ < M ξ ω}) (𝓝[>] (0 : ℝ))) :
    ENNReal.ofReal (g A) ≤ ν (Ioi A) := by
  have hmeas' : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => M ξ ω / σ ξ) P := fun ξ hξ =>
    (hmeas ξ hξ).div_const _
  refine le_measure_lt_of_liminf (Y := fun ξ ω => M ξ ω / σ ξ) (F := id) hlim hξ₁ hmeas'
    continuous_id hg ?_
  filter_upwards [self_mem_nhdsWithin] with A' hA'
  refine (h A' hA').trans_eq (liminf_congr ?_)
  filter_upwards [Ioo_mem_nhdsGT hξ₁] with ξ hξ
  congr 1
  ext ω
  exact (lt_div_iff₀ (hσ ξ hξ)).symm

/-- `limsup` of an eventual bound (convenience for the `upper_tail_limsup` assembly). -/
theorem limsup_measure_le_of_eventually {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), f ξ ≤ B) : limsup f (𝓝[>] (0 : ℝ)) ≤ B :=
  limsup_le_of_le (h := h)

/-- `liminf` of an eventual lower bound (convenience for the `upper_tail_liminf` assembly). -/
theorem le_liminf_measure_of_eventually {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), B ≤ f ξ) : B ≤ liminf f (𝓝[>] (0 : ℝ)) :=
  le_liminf_of_le (h := h)

end Ratio

end SmallParameterAllDim.G.Scalar
