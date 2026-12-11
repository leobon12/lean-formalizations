import ConformalDimension.Radial.DecayGauss

/-!
# Adaptive radial anchors (blueprint B, §B7): the forward filtration and the strong Markov property under `P_*`

* `lintegral_mul_realShift_stopping_driftBMLaw`: **strong Markov property of the drifted Brownian motion** at a finite
  stopping time `σ` of the natural filtration: `E[h(V) F(V_{σ+·} − V_σ)] = E[h] E[F]` for `𝓕_σ`-measurable `h`
  (LBMHigherDim's `realWiener_map_hist_shift` transported by the drift map, as PB3 did at deterministic times).
* `fwdFilt d`: the **forward filtration** `𝔊_t = σ(𝔉₀, w|_{[0,t]})` of the environment (`𝔉₀ = σ(pastMap)`).
* `glue`: reassembling an environment from a forward path and past data; `P_* = (driftBMLaw a 0 ⊗ ν) ∘ glue⁻¹`
  (Lemma B2.3(a)).
* `lintegral_mul_realShift_fwdFilt`: **strong Markov property under `P_*`** at a finite `𝔊`-stopping time `S`:
  `E_*[X · F(w(S + ·) − w(S))] = E_*[X] · E[F(V)]` for `𝔊_S`-measurable `X`, `V ~ driftBMLaw a 0`
  (fibrewise in the past data).
* `measurable_stopAt_stopping`: the forward path stopped at `S` is `𝔊_S`-measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

/-! ### Stopping-time σ-algebras -/

/-- A set is `𝓕_τ`-measurable as soon as its traces on `{τ ≤ t}` are `𝓕_t`-measurable and its trace on `{τ = ∞}` is
`⨆_t 𝓕_t`-measurable. -/
theorem measurableSet_stopping_of_inter {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime f τ) {s : Set Ω}
    (hs : ∀ t : ℝ≥0, MeasurableSet[f t] (s ∩ {ω | τ ω ≤ t}))
    (htop : MeasurableSet[⨆ t, f t] (s ∩ {ω | τ ω = ⊤})) : MeasurableSet[hτ.measurableSpace] s := by
  refine ⟨?_, hs⟩
  have e : s = (⋃ n : ℕ, (s ∩ {ω | τ ω ≤ ((n : ℝ≥0) : ℝ≥0∞)})) ∪ (s ∩ {ω | τ ω = ⊤}) := by
    ext ω
    simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      rcases eq_or_ne (τ ω) ⊤ with htop' | hfin
      · exact Or.inr ⟨h, htop'⟩
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
        exact Or.inl ⟨n, h, by exact_mod_cast hn.le⟩
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [e]
  exact (MeasurableSet.iUnion fun n : ℕ => le_iSup (fun t => f t) (n : ℝ≥0) _ (hs n)).union htop

/-- The event `{τ = ∞}` is `⨆_t 𝓕_t`-measurable. -/
theorem measurableSet_eq_top_iSup {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime f τ) : MeasurableSet[⨆ t, f t] {ω | τ ω = ⊤} := by
  have e : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : ℝ≥0∞)})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le]
    constructor
    · intro h n; rw [h]; exact ENNReal.coe_lt_top
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact (h n).not_ge (by exact_mod_cast hn.le)
  rw [e]
  exact (MeasurableSet.iUnion fun n : ℕ => le_iSup (fun t => f t) (n : ℝ≥0) _ (hτ n)).compl

/-! ### Strong Markov property of the drifted Brownian motion -/

theorem isStoppingTime_comp_driftPath (a : ℝ) {σ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hσ : IsStoppingTime realFilt σ) :
    IsStoppingTime realFilt (fun w => σ (driftPath a 0 w)) := fun t =>
  (measurable_driftPath_realFilt a 0 t) (hσ t)

/-- **Strong Markov property of `driftBMLaw a 0`** at a finite stopping time of the natural filtration. -/
theorem measurable_driftPath_iSup (a : ℝ) :
    Measurable[⨆ t, realFilt t, ⨆ t, realFilt t] (driftPath a 0) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  exact iSup_mono fun t => (measurable_driftPath_realFilt a 0 t).comap_le

theorem lintegral_mul_realShift_stopping_driftBMLaw (a : ℝ) {σ : C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hσ : IsStoppingTime realFilt σ) (hfin : ∀ᵐ V ∂(driftBMLaw a 0), σ V ≠ ⊤) {h : C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hh : Measurable[hσ.measurableSpace] h) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, h V * F (realShift (σ V).toNNReal V) ∂(driftBMLaw a 0) =
      (∫⁻ V, h V ∂(driftBMLaw a 0)) * ∫⁻ V, F V ∂(driftBMLaw a 0) := by
  set W := BouRabeeGwynne.realWienerLaw
  set D := driftPath a 0
  have hD : Measurable D := measurable_driftPath a 0
  have hτ := isStoppingTime_comp_driftPath a hσ
  have hσm : Measurable σ := hσ.measurable'
  have hhm : Measurable h := hh.mono hσ.measurableSpace_le le_rfl
  have hshift : Measurable fun V : C(ℝ≥0, ℝ) => realShift (σ V).toNNReal V := measurable_realShift_toNNReal hσm
  have e : ∀ w, realShift (σ (D w)).toNNReal (D w) = D (realShift (σ (D w)).toNNReal w) := fun w =>
    realShift_driftPath a _ w
  have step1 : ∫⁻ V, h V * F (realShift (σ V).toNNReal V) ∂(driftBMLaw a 0) =
      ∫⁻ w, h (D w) * F (D (realShift (σ (D w)).toNNReal w)) ∂W := by
    rw [driftBMLaw, lintegral_map (f := fun V => h V * F (realShift (σ V).toNNReal V)) (hhm.mul (hF.comp hshift)) hD]
    exact lintegral_congr fun w => by rw [e w]
  have step2 : ∫⁻ V, h V ∂(driftBMLaw a 0) = ∫⁻ w, h (D w) ∂W := by rw [driftBMLaw, lintegral_map hhm hD]
  have step3 : ∫⁻ V, F V ∂(driftBMLaw a 0) = ∫⁻ v, F (D v) ∂W := by rw [driftBMLaw, lintegral_map hF hD]
  rw [step1, step2, step3]
  have hhist : Measurable[hτ.measurableSpace] fun w => h (D w) := fun B hB =>
    ⟨measurable_driftPath_iSup a (hh hB).1, fun t => (measurable_driftPath_realFilt a 0 t) ((hh hB).2 t)⟩
  have key := realWiener_map_hist_shift hτ hhist
  have hae : ∀ᵐ w ∂W, w ∈ {w : C(ℝ≥0, ℝ) | σ (driftPath a 0 w) < ⊤} := by
    have h1 : ∀ᵐ w ∂W, σ (driftPath a 0 w) ≠ ⊤ := by
      rw [driftBMLaw] at hfin
      exact ae_of_ae_map hD.aemeasurable hfin
    filter_upwards [h1] with w hw using lt_top_iff_ne_top.2 hw
  rw [Measure.restrict_eq_self_of_ae_mem hae] at key
  have hFD : Measurable fun v => F (D v) := hF.comp hD
  have hpair : Measurable fun w => (h (D w), realShift (σ (D w)).toNNReal w) :=
    (hhm.comp hD).prodMk (measurable_realShift_toNNReal (hσm.comp hD))
  have hG : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => p.1 * F (D p.2) :=
    measurable_fst.mul (hFD.comp measurable_snd)
  calc ∫⁻ w, h (D w) * F (D (realShift (σ (D w)).toNNReal w)) ∂W
      = ∫⁻ p, p.1 * F (D p.2) ∂(W.map fun w => (h (D w), realShift (σ (D w)).toNNReal w)) := by
        rw [lintegral_map hG hpair]
    _ = ∫⁻ p, p.1 * F (D p.2) ∂((W.map fun w => h (D w)).prod W) := by rw [key]
    _ = ∫⁻ x, ∫⁻ v, x * F (D v) ∂W ∂(W.map fun w => h (D w)) := lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ x, x * ∫⁻ v, F (D v) ∂W ∂(W.map fun w => h (D w)) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ hFD]
    _ = (∫⁻ x, x ∂(W.map fun w => h (D w))) * ∫⁻ v, F (D v) ∂W := lintegral_mul_const _ measurable_id
    _ = (∫⁻ w, h (D w) ∂W) * ∫⁻ v, F (D v) ∂W := by
        rw [lintegral_map (f := fun x : ℝ≥0∞ => x) (g := fun w => h (D w)) measurable_id (hhm.comp hD)]

/-! ### The forward filtration of the environment -/

variable {d : ℕ}

theorem stopAt_stopAt {s t : ℝ≥0} (hst : s ≤ t) (V : C(ℝ≥0, ℝ)) : stopAt s (stopAt t V) = stopAt s V := by
  ext r
  simp only [stopAt_apply]
  rw [min_eq_left ((min_le_right r s).trans hst)]

theorem measurable_stopAt' (t : ℝ≥0) : Measurable (stopAt t) :=
  (measurable_stopAt t).mono (realFilt.le t) le_rfl

/-- `Φ_t ω = (w⁺ stopped at t, past data)`. -/
def fwdStop (t : ℝ≥0) (ω : envSpace d) : C(ℝ≥0, ℝ) × envSpace d := (stopAt t (fwdPath ω.1), pastMap ω)

theorem measurable_fwdStop (t : ℝ≥0) : Measurable (fwdStop (d := d) t) :=
  ((measurable_stopAt' t).comp (measurable_fwdPath.comp measurable_fst)).prodMk measurable_pastMap

/-- **The forward filtration** `𝔊_t = σ(𝔉₀, w|_{[0,t]})` of the environment (blueprint B7.1). -/
noncomputable def fwdFilt (d : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (envSpace d)) where
  seq t := MeasurableSpace.comap (fwdStop (d := d) t) inferInstance
  mono' s t hst := by
    have e : fwdStop (d := d) s = (fun p : C(ℝ≥0, ℝ) × envSpace d => (stopAt s p.1, p.2)) ∘ fwdStop t := by
      funext ω; simp [fwdStop, stopAt_stopAt hst]
    have hm : Measurable fun p : C(ℝ≥0, ℝ) × envSpace d => (stopAt s p.1, p.2) :=
      ((measurable_stopAt' s).comp measurable_fst).prodMk measurable_snd
    show MeasurableSpace.comap (fwdStop s) _ ≤ MeasurableSpace.comap (fwdStop t) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  le' t := (measurable_fwdStop t).comap_le

theorem fwdFilt_apply (t : ℝ≥0) :
    fwdFilt d t = MeasurableSpace.comap (fwdStop (d := d) t) inferInstance := rfl

theorem measurable_stopAt_fwdFilt (t : ℝ≥0) :
    Measurable[fwdFilt d t] fun ω : envSpace d => stopAt t (fwdPath ω.1) :=
  measurable_fst.comp (comap_measurable (fwdStop (d := d) t))

theorem measurable_pastMap_fwdFilt (t : ℝ≥0) : Measurable[fwdFilt d t] (pastMap (d := d)) :=
  measurable_snd.comp (comap_measurable (fwdStop (d := d) t))

/-! ### Gluing a forward path to past data -/

/-- `t ↦ w(min t 0) + V(max t 0) − V(0)`. -/
def gluePath (V : C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => w (min t 0) + V (max t 0).toNNReal - V 0, by fun_prop⟩

/-- The environment with forward path `V` (recentred at the past value `w(0)`) and past data `η`. -/
def glue (p : C(ℝ≥0, ℝ) × envSpace d) : envSpace d := (gluePath p.1 p.2.1, p.2.2)

theorem measurable_glue : Measurable (glue (d := d)) := by
  refine (ContinuousMap.measurable_iff_eval.2 fun t => ?_).prodMk (measurable_snd.snd)
  exact (((continuous_eval_const (min t 0)).measurable.comp measurable_snd.fst).add
    ((continuous_eval_const _).measurable.comp measurable_fst)).sub
    ((continuous_eval_const _).measurable.comp measurable_fst)

theorem glue_fwd_past (ω : envSpace d) : glue (fwdPath ω.1, pastMap ω) = ω := by
  refine Prod.ext ?_ rfl
  ext t
  show ω.1 (min (min t 0) 0) + ω.1 ((max t 0).toNNReal : ℝ) - ω.1 ((0 : ℝ≥0) : ℝ) = ω.1 t
  rw [Real.coe_toNNReal _ (le_max_right t 0), min_eq_left (min_le_right t 0), NNReal.coe_zero]
  rcases le_total t 0 with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

theorem pastMap_glue (p : C(ℝ≥0, ℝ) × envSpace d) : pastMap (glue p) = pastMap p.2 := by
  refine Prod.ext ?_ rfl
  ext s
  show p.2.1 (min (min s 0) 0) + p.1 (max (min s 0) 0).toNNReal - p.1 0 = p.2.1 (min s 0)
  rw [max_eq_right (min_le_right s 0), Real.toNNReal_zero, min_eq_left (min_le_right s 0)]
  ring

/-- `c + V − V(0)`. -/
def recentre (c : ℝ) (V : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun r => c + V r - V 0, by fun_prop⟩

theorem measurable_recentre_uncurry : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => recentre q.1 q.2 :=
  ContinuousMap.measurable_iff_eval.2 fun r =>
    (measurable_fst.add ((continuous_eval_const r).measurable.comp measurable_snd)).sub
      ((continuous_eval_const 0).measurable.comp measurable_snd)

theorem fwdPath_glue (p : C(ℝ≥0, ℝ) × envSpace d) : fwdPath (glue p).1 = recentre (p.2.1 0) p.1 := by
  ext r
  show p.2.1 (min (r : ℝ) 0) + p.1 (max (r : ℝ) 0).toNNReal - p.1 0 = p.2.1 0 + p.1 r - p.1 0
  rw [min_eq_right (NNReal.coe_nonneg r), max_eq_left (NNReal.coe_nonneg r), Real.toNNReal_coe]

theorem realShift_recentre (s : ℝ≥0) (c : ℝ) (V : C(ℝ≥0, ℝ)) : realShift s (recentre c V) = realShift s V := by
  ext r; simp only [realShift_apply, recentre, ContinuousMap.coe_mk]; ring

theorem stopAt_recentre (t : ℝ≥0) (c : ℝ) (V : C(ℝ≥0, ℝ)) : stopAt t (recentre c V) = recentre c (stopAt t V) := by
  ext r; simp only [stopAt_apply, recentre, ContinuousMap.coe_mk, zero_le, min_eq_left]

theorem fwdStop_glue (t : ℝ≥0) (p : C(ℝ≥0, ℝ) × envSpace d) :
    fwdStop t (glue p) = (recentre (p.2.1 0) (stopAt t p.1), pastMap p.2) := by
  rw [fwdStop, fwdPath_glue, pastMap_glue, stopAt_recentre]

/-- **Fibres of `𝔊_t`-measurable sets**: if `A ∈ 𝔊_t` then `{V | glue (V, η) ∈ A} ∈ 𝓕_t` for every past `η`. -/
theorem measurableSet_glue_fwdFilt {t : ℝ≥0} {A : Set (envSpace d)} (hA : MeasurableSet[fwdFilt d t] A)
    (η : envSpace d) : MeasurableSet[realFilt t] {V : C(ℝ≥0, ℝ) | glue (V, η) ∈ A} := by
  obtain ⟨B, hB, rfl⟩ := hA
  have e : {V : C(ℝ≥0, ℝ) | glue (V, η) ∈ fwdStop t ⁻¹' B} =
      stopAt t ⁻¹' {V' | ((recentre (η.1 0) V', pastMap η) : C(ℝ≥0, ℝ) × envSpace d) ∈ B} := by
    ext V; simp only [mem_preimage, mem_ofPred_eq, fwdStop_glue]
  rw [e]
  have hm : Measurable fun V' : C(ℝ≥0, ℝ) => ((recentre (η.1 0) V', pastMap η) : C(ℝ≥0, ℝ) × envSpace d) :=
    (measurable_recentre_uncurry.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const
  exact (measurable_stopAt t) (hm hB)

/-- Fibres of `⨆_t 𝔊_t`-measurable sets are `⨆_t 𝓕_t`-measurable. -/
theorem measurable_glue_iSup (η : envSpace d) :
    Measurable[⨆ t, realFilt t, ⨆ t, fwdFilt d t] fun V : C(ℝ≥0, ℝ) => glue (V, η) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_mono fun t => ?_
  rintro _ ⟨A, hA, rfl⟩
  exact measurableSet_glue_fwdFilt hA η

/-! ### Strong Markov property under `P_*` -/

section StrongMarkov

variable {a ξ : ℝ} {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]

/-- **Lemma B2.3(a), gluing form**: `P_* = (driftBMLaw a 0 ⊗ P_* ∘ pastMap⁻¹) ∘ glue⁻¹`. -/
theorem map_glue_palmLaw (ξ : ℝ) :
    ((driftBMLaw a 0).prod ((palmLaw d a ξ μG).map pastMap)).map glue = palmLaw d a ξ μG := by
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  rw [← map_fwd_past_palmLaw ξ, Measure.map_map measurable_glue hΞ]
  have e : (glue ∘ fun ω : envSpace d => (fwdPath ω.1, pastMap ω)) = id := funext glue_fwd_past
  rw [e, Measure.map_id]

/-- **Strong Markov property under `P_*`** at a finite stopping time `S` of the forward filtration:
`E_*[X · F(w⁺(S + ·) − w⁺(S))] = E_*[X] E[F(V)]` for `𝔊_S`-measurable `X ≥ 0` and measurable `F ≥ 0`. -/
theorem lintegral_mul_realShift_fwdFilt (hξ : 0 < ξ) (ha : 0 < a) {S : envSpace d → ℝ≥0∞}
    (hS : IsStoppingTime (fwdFilt d) S) (hfin : ∀ᵐ ω ∂(palmLaw d a ξ μG), S ω ≠ ⊤) {X : envSpace d → ℝ≥0∞}
    (hX : Measurable[hS.measurableSpace] X) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, X ω * F (realShift (S ω).toNNReal (fwdPath ω.1)) ∂(palmLaw d a ξ μG) =
      (∫⁻ ω, X ω ∂(palmLaw d a ξ μG)) * ∫⁻ V, F V ∂(driftBMLaw a 0) := by
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  set ν := (palmLaw d a ξ μG).map pastMap
  have hXm : Measurable X := hX.mono hS.measurableSpace_le le_rfl
  have hSm : Measurable S := hS.measurable'
  have hint : Measurable fun ω : envSpace d => X ω * F (realShift (S ω).toNNReal (fwdPath ω.1)) :=
    hXm.mul (hF.comp (measurable_realShift_uncurry.comp
      ((ENNReal.measurable_toNNReal.comp hSm).prodMk (measurable_fwdPath.comp measurable_fst))))
  -- fibrewise stopping times and histories
  have hσ : ∀ η : envSpace d, IsStoppingTime realFilt fun V => S (glue (V, η)) := fun η t =>
    measurableSet_glue_fwdFilt (hS t) η
  have hh : ∀ η : envSpace d, Measurable[(hσ η).measurableSpace] fun V => X (glue (V, η)) := fun η B hB =>
    ⟨measurable_glue_iSup η (hX hB).1, fun t => measurableSet_glue_fwdFilt ((hX hB).2 t) η⟩
  -- fibrewise finiteness
  have hfinν : ∀ᵐ η ∂ν, ∀ᵐ V ∂(driftBMLaw a 0), S (glue (V, η)) ≠ ⊤ := by
    have h1 : ∀ᵐ p ∂((driftBMLaw a 0).prod ν), S (glue p) ≠ ⊤ := by
      have := hfin
      rw [← map_glue_palmLaw (μG := μG) (a := a) ξ] at this
      exact ae_of_ae_map measurable_glue.aemeasurable this
    have h2 := Measure.ae_ae_of_ae_prod h1
    exact (Measure.ae_ae_comm (p := fun V η => S (glue (V, η)) ≠ ⊤)
      ((measurableSet_singleton ⊤).compl.preimage (hSm.comp measurable_glue))).1 h2
  have hfib : ∀ᵐ η ∂ν, ∫⁻ V, X (glue (V, η)) * F (realShift (S (glue (V, η))).toNNReal V)
      ∂(driftBMLaw a 0) = (∫⁻ V, X (glue (V, η)) ∂(driftBMLaw a 0)) * ∫⁻ V, F V ∂(driftBMLaw a 0) :=
    hfinν.mono fun η hη => lintegral_mul_realShift_stopping_driftBMLaw a (hσ η) hη (hh η) hF
  have hglue_int : Measurable fun p : C(ℝ≥0, ℝ) × envSpace d =>
      X (glue p) * F (realShift (S (glue p)).toNNReal (fwdPath (glue p).1)) := hint.comp measurable_glue
  have e1 : ∀ p : C(ℝ≥0, ℝ) × envSpace d,
      X (glue p) * F (realShift (S (glue p)).toNNReal (fwdPath (glue p).1)) =
        X (glue p) * F (realShift (S (glue p)).toNNReal p.1) := fun p => by
    rw [fwdPath_glue, realShift_recentre]
  calc ∫⁻ ω, X ω * F (realShift (S ω).toNNReal (fwdPath ω.1)) ∂(palmLaw d a ξ μG)
      = ∫⁻ p, X (glue p) * F (realShift (S (glue p)).toNNReal p.1) ∂((driftBMLaw a 0).prod ν) := by
        conv_lhs => rw [← map_glue_palmLaw (μG := μG) (a := a) ξ]
        rw [lintegral_map hint measurable_glue]
        exact lintegral_congr fun p => e1 p
    _ = ∫⁻ η, ∫⁻ V, X (glue (V, η)) * F (realShift (S (glue (V, η))).toNNReal V) ∂(driftBMLaw a 0) ∂ν := by
        rw [lintegral_prod_symm _ (by
          have := hglue_int
          simp_rw [e1] at this
          exact this.aemeasurable)]
    _ = ∫⁻ η, (∫⁻ V, X (glue (V, η)) ∂(driftBMLaw a 0)) * ∫⁻ V, F V ∂(driftBMLaw a 0) ∂ν :=
        lintegral_congr_ae hfib
    _ = (∫⁻ η, ∫⁻ V, X (glue (V, η)) ∂(driftBMLaw a 0) ∂ν) * ∫⁻ V, F V ∂(driftBMLaw a 0) :=
        lintegral_mul_const _ ((hXm.comp measurable_glue).lintegral_prod_left')
    _ = (∫⁻ ω, X ω ∂(palmLaw d a ξ μG)) * ∫⁻ V, F V ∂(driftBMLaw a 0) := by
        congr 1
        conv_rhs => rw [← map_glue_palmLaw (μG := μG) (a := a) ξ]
        rw [lintegral_map hXm measurable_glue,
          lintegral_prod_symm (fun p => X (glue p)) (hXm.comp measurable_glue).aemeasurable]

end StrongMarkov

/-! ### Stopped paths at stopping times -/

theorem measurable_stopAt_uncurry : Measurable fun q : ℝ≥0 × C(ℝ≥0, ℝ) => stopAt q.1 q.2 :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    measurable_eval_uncurry.comp (measurable_snd.prodMk (measurable_const.min measurable_fst))

/-- `(min (S ω) t).toNNReal` is `𝔊_t`-measurable. -/
theorem measurable_min_toNNReal_fwdFilt {S : envSpace d → ℝ≥0∞} (hS : IsStoppingTime (fwdFilt d) S)
    (t : ℝ≥0) : Measurable[fwdFilt d t] fun ω => (min (S ω) (t : ℝ≥0∞)).toNNReal := by
  refine measurable_of_Iic fun r => ?_
  rcases le_or_gt t r with htr | hrt
  · have : (fun ω => (min (S ω) (t : ℝ≥0∞)).toNNReal) ⁻¹' Iic r = univ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans ?_
      rw [ENNReal.toNNReal_coe]; exact htr
    rw [this]; exact MeasurableSet.univ
  · have : (fun ω => (min (S ω) (t : ℝ≥0∞)).toNNReal) ⁻¹' Iic r = {ω | S ω ≤ r} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      have hfin : min (S ω) (t : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin, min_le_iff]
      have : ¬ ((t : ℝ≥0∞) ≤ r) := by exact_mod_cast not_le.2 hrt
      simp only [this, or_false]
    rw [this]
    exact (fwdFilt d).mono hrt.le _ (hS r)

/-- **The forward path stopped at a stopping time `S` is `𝔊_S`-measurable** (`S ω = ∞` gives the path stopped at `0`). -/
theorem measurable_stopAt_stopping {S : envSpace d → ℝ≥0∞} (hS : IsStoppingTime (fwdFilt d) S) :
    Measurable[hS.measurableSpace] fun ω : envSpace d => stopAt (S ω).toNNReal (fwdPath ω.1) := by
  intro B hB
  have htrace : ∀ t : ℝ≥0, MeasurableSet[fwdFilt d t]
      ((fun ω : envSpace d => stopAt (S ω).toNNReal (fwdPath ω.1)) ⁻¹' B ∩ {ω | S ω ≤ t}) := by
    intro t
    have e : (fun ω : envSpace d => stopAt (S ω).toNNReal (fwdPath ω.1)) ⁻¹' B ∩ {ω | S ω ≤ t} =
        (fun ω : envSpace d => stopAt (min (S ω) (t : ℝ≥0∞)).toNNReal (stopAt t (fwdPath ω.1))) ⁻¹' B ∩
          {ω | S ω ≤ t} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have hle : (S ω).toNNReal ≤ t := by
          have hf : S ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h2
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hf]; exact h2
        rw [min_eq_left h2, stopAt_stopAt hle]; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hle : (S ω).toNNReal ≤ t := by
          have hf : S ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h2
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hf]; exact h2
        rw [min_eq_left h2, stopAt_stopAt hle] at h1; exact ⟨h1, h2⟩
    rw [e]
    refine MeasurableSet.inter ?_ (hS t)
    exact (measurable_stopAt_uncurry.comp ((measurable_min_toNNReal_fwdFilt hS t).prodMk
      (measurable_stopAt_fwdFilt t))) hB
  refine measurableSet_stopping_of_inter hS htrace ?_
  have e : (fun ω : envSpace d => stopAt (S ω).toNNReal (fwdPath ω.1)) ⁻¹' B ∩ {ω | S ω = ⊤} =
      (fun ω : envSpace d => stopAt 0 (fwdPath ω.1)) ⁻¹' B ∩ {ω | S ω = ⊤} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2, ENNReal.toNNReal_top] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, ENNReal.toNNReal_top]; exact h1, h2⟩
  rw [e]
  exact (le_iSup (fun t => fwdFilt d t) 0 _ ((measurable_stopAt_fwdFilt 0) hB)).inter
    (measurableSet_eq_top_iSup hS)

/-- A finite stopping time is measurable for its own σ-algebra (`toNNReal` form). -/
theorem measurable_toNNReal_stopping {S : envSpace d → ℝ≥0∞} (hS : IsStoppingTime (fwdFilt d) S) :
    Measurable[hS.measurableSpace] fun ω => (S ω).toNNReal :=
  ENNReal.measurable_toNNReal.comp hS.measurable

end ConformalDimension.Radial
