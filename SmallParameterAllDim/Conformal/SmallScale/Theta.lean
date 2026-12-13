import HigherDimLQGMetric.Metric.Internal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Deterministic tools for the one-sided small-scale comparison (packet C9)

The comparison of `blueprint/C.md` Prop 3.4 (website note [C], p. 9) is run on a fixed image domain `T`, where the internal
metrics may be infinite (points of different components of `T`). To compare two internal metrics through a functional
with values in a metric space we use the bounded transform

  `thetaE x = 1 − (1 + x)⁻¹ ∈ [0, 1]`,  `thetaE ⊤ = 1`,

which is continuous on `[0, ∞]`. This file contains:

* `thetaE` and its basic properties; the **pointwise inequality** `le_add_of_thetaE_le`: if `θ(a) ≤ θ(b) + Δ`,
  `θ(b) ≤ 1 − κ` and `Δ ≤ κ/2`, then `b < ∞`, `b ≤ 1/κ` and `a ≤ b + 2Δ/κ²`;
* `exists_thetaE_internal_le`: for a length metric, the finite values of an internal metric on a compact subset of the
  domain are bounded (the set where it is finite is closed, by local finiteness and the triangle inequality);
* the open sets `modSet ρ ω` (oscillation `> ω` at distance `≤ ρ`) and `nearOneSet κ` (a value in `(1 − κ, 1)`) of
  `C(Y, ℝ)`, `Y` compact, with the limits used for the fixed-law events of the comparison.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-! ## 1. The bounded transform -/

/-- **The bounded transform** `θ(x) = 1 − (1 + x)⁻¹` of `[0, ∞]` onto `[0, 1]`, `θ(∞) = 1`. -/
def thetaE (x : ℝ≥0∞) : ℝ := 1 - ((1 + x)⁻¹).toReal

theorem thetaE_top : thetaE ⊤ = 1 := by simp [thetaE]

theorem thetaE_ofReal {t : ℝ} (ht : 0 ≤ t) : thetaE (ENNReal.ofReal t) = 1 - 1 / (1 + t) := by
  have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal t = ENNReal.ofReal (1 + t) := by
    rw [ENNReal.ofReal_add zero_le_one ht, ENNReal.ofReal_one]
  rw [thetaE, h1, ← ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.toReal_ofReal (by positivity), one_div]

theorem inv_one_add_le_one (x : ℝ≥0∞) : (1 + x)⁻¹ ≤ 1 :=
  ENNReal.inv_le_one.2 le_self_add

theorem thetaE_nonneg (x : ℝ≥0∞) : 0 ≤ thetaE x := by
  have h : ((1 + x)⁻¹).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (inv_one_add_le_one x)
    simpa using this
  rw [thetaE]
  linarith

theorem thetaE_le_one (x : ℝ≥0∞) : thetaE x ≤ 1 := by
  rw [thetaE]
  linarith [ENNReal.toReal_nonneg (a := (1 + x)⁻¹)]

theorem thetaE_lt_one_iff {x : ℝ≥0∞} : thetaE x < 1 ↔ x ≠ ⊤ := by
  constructor
  · intro h hx
    rw [hx, thetaE_top] at h
    exact lt_irrefl _ h
  · intro hx
    rw [← ENNReal.ofReal_toReal hx, thetaE_ofReal ENNReal.toReal_nonneg]
    have : 0 < 1 / (1 + x.toReal) := by positivity
    linarith

theorem continuous_thetaE : Continuous thetaE := by
  have h0 : Continuous fun x : ℝ≥0∞ => 1 + x := by fun_prop
  have h1 : Continuous fun x : ℝ≥0∞ => (1 + x)⁻¹ := h0.inv
  have h2 : Continuous fun x : ℝ≥0∞ => ((1 + x)⁻¹).toReal := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (inv_one_add_le_one x))).comp
      h1.continuousAt
  exact continuous_const.sub h2

theorem measurable_thetaE : Measurable thetaE := continuous_thetaE.measurable

/-- the real inequality behind `le_add_of_thetaE_le` -/
theorem le_add_of_inv_sub_le {a b Δ κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ : 0 < κ) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ κ / 2) (hq : κ ≤ 1 / (1 + b)) (h : 1 / (1 + b) - 1 / (1 + a) ≤ Δ) :
    a ≤ b + 2 * Δ / κ ^ 2 := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have e : a - b = (1 + a) * (1 + b) * (1 / (1 + b) - 1 / (1 + a)) := by
    field_simp
    ring
  have hp : κ / 2 ≤ 1 / (1 + a) := by linarith
  have h2 : 1 + a ≤ 2 / κ := by
    rw [le_div_iff₀ hκ]
    rw [le_div_iff₀ ha1] at hp
    linarith
  have h3 : 1 + b ≤ 1 / κ := by
    rw [le_div_iff₀ hκ]
    rw [le_div_iff₀ hb1] at hq
    linarith
  have h1 : (1 + a) * (1 + b) * (1 / (1 + b) - 1 / (1 + a)) ≤ (1 + a) * (1 + b) * Δ :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : (1 + a) * (1 + b) * Δ ≤ (2 / κ) * (1 / κ) * Δ := by
    apply mul_le_mul_of_nonneg_right _ hΔ0
    exact mul_le_mul h2 h3 hb1.le (by positivity)
  have h5 : (2 / κ) * (1 / κ) * Δ = 2 * Δ / κ ^ 2 := by
    field_simp
  linarith

/-- **The pointwise inequality** for the bounded transform: if `θ(a) ≤ θ(b) + Δ` with `θ(b) ≤ 1 − κ` and `0 ≤ Δ ≤ κ/2`,
then `b` is finite, `b ≤ 1/κ`, and `a ≤ b + 2Δ/κ²`. -/
theorem le_add_of_thetaE_le {a b : ℝ≥0∞} {Δ κ : ℝ} (hκ : 0 < κ) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ κ / 2)
    (hb : thetaE b ≤ 1 - κ) (hab : thetaE a ≤ thetaE b + Δ) :
    b ≠ ⊤ ∧ b.toReal ≤ 1 / κ ∧ a ≤ b + ENNReal.ofReal (2 * Δ / κ ^ 2) := by
  have hbt : b ≠ ⊤ := thetaE_lt_one_iff.1 (by linarith)
  have hat : a ≠ ⊤ := thetaE_lt_one_iff.1 (by linarith)
  have hb' := hb
  have hab' := hab
  rw [← ENNReal.ofReal_toReal hbt, thetaE_ofReal ENNReal.toReal_nonneg] at hb'
  rw [← ENNReal.ofReal_toReal hbt, ← ENNReal.ofReal_toReal hat, thetaE_ofReal ENNReal.toReal_nonneg,
    thetaE_ofReal ENNReal.toReal_nonneg] at hab'
  have hq : κ ≤ 1 / (1 + b.toReal) := by linarith
  have hb1 : 0 < 1 + b.toReal := by linarith [ENNReal.toReal_nonneg (a := b)]
  refine ⟨hbt, ?_, ?_⟩
  · rw [le_div_iff₀ hb1] at hq
    rw [le_div_iff₀ hκ]
    nlinarith [ENNReal.toReal_nonneg (a := b)]
  · have key := le_add_of_inv_sub_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hκ hΔ0 hΔ hq (by linarith)
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hat).symm
      _ ≤ ENNReal.ofReal (b.toReal + 2 * Δ / κ ^ 2) := ENNReal.ofReal_le_ofReal key
      _ = b + ENNReal.ofReal (2 * Δ / κ ^ 2) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hbt]

/-! ## 2. Finite values of internal metrics on compact sets are bounded -/

/-- **Finite values of an internal metric on a compact set are bounded** (in the transformed scale): for a length metric
`X`, an open `T` and a compact `K₁ ⊆ T` there is `c < 1` with `θ(X(u, v; T)) ≤ c` whenever `X(u, v; T) < ∞`,
`u, v ∈ K₁`. The set where `X(·,·;T)` is finite is closed (local finiteness and the triangle inequality), hence
compact, and `θ ∘ X(·,·;T)` is continuous. -/
theorem exists_thetaE_internal_le {d : ℕ} {X : ContMetric d} (hX : X.IsLength) {T K₁ : Set (Rd d)} (hT : IsOpen T)
    (hK₁ : IsCompact K₁) (hK₁T : K₁ ⊆ T) :
    ∃ c < 1, ∀ u ∈ K₁, ∀ v ∈ K₁, thetaE (X.internal T u v) < 1 → thetaE (X.internal T u v) ≤ c := by
  set g : Rd d × Rd d → ℝ := fun p => thetaE (X.internal T p.1 p.2) with hgdef
  have hgc : ContinuousOn g (K₁ ×ˢ K₁) :=
    continuous_thetaE.comp_continuousOn ((X.continuousOn_internal hX hT).mono (prod_mono hK₁T hK₁T))
  -- local finiteness
  have hloc : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, X.internal T x y ≠ ⊤ := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT x hx
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact ne_top_of_le_ne_top
      (X.internal_ne_top_of_isPreconnected hX Metric.isOpen_ball (convex_ball x r).isPreconnected
        (Metric.mem_ball_self hr) hy) (X.internal_anti hball x y)
  set S : Set (Rd d × Rd d) := {p | p ∈ K₁ ×ˢ K₁ ∧ X.internal T p.1 p.2 ≠ ⊤} with hSdef
  have hSsub : S ⊆ K₁ ×ˢ K₁ := fun p hp => hp.1
  have hScl : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have hpK : p ∈ K₁ ×ˢ K₁ := (hK₁.prod hK₁).isClosed.closure_subset (closure_mono hSsub hp)
    refine ⟨hpK, ?_⟩
    have h1 : ∀ᶠ q : Rd d × Rd d in 𝓝 p, X.internal T p.1 q.1 ≠ ⊤ :=
      (continuous_fst.tendsto p).eventually (hloc p.1 (hK₁T hpK.1))
    have h2 : ∀ᶠ q : Rd d × Rd d in 𝓝 p, X.internal T p.2 q.2 ≠ ⊤ :=
      (continuous_snd.tendsto p).eventually (hloc p.2 (hK₁T hpK.2))
    obtain ⟨q, ⟨hq1, hq2⟩, hqS⟩ := mem_closure_iff_nhds.1 hp _ (h1.and h2)
    have htri : X.internal T p.1 p.2 ≤ X.internal T p.1 q.1 + X.internal T q.1 q.2 + X.internal T q.2 p.2 :=
      (X.internal_triangle T p.1 q.2 p.2).trans
        (add_le_add (X.internal_triangle T p.1 q.1 q.2) le_rfl)
    rw [X.internal_comm T q.2 p.2] at htri
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hq1, hqS.2⟩, hq2⟩) htri
  have hScpt : IsCompact S := (hK₁.prod hK₁).of_isClosed_subset hScl hSsub
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · refine ⟨0, zero_lt_one, fun u hu v hv hlt => ?_⟩
    have : (u, v) ∈ S := ⟨⟨hu, hv⟩, thetaE_lt_one_iff.1 hlt⟩
    rw [hS0] at this
    exact this.elim
  · obtain ⟨p₀, hp₀, hmax⟩ := hScpt.exists_isMaxOn hSne (hgc.mono hSsub)
    refine ⟨g p₀, thetaE_lt_one_iff.2 hp₀.2, fun u hu v hv hlt => ?_⟩
    have hmem : (u, v) ∈ S := ⟨⟨hu, hv⟩, thetaE_lt_one_iff.1 hlt⟩
    exact isMaxOn_iff.1 hmax (u, v) hmem

/-! ## 3. Open sets of continuous functions on a compact space -/

section Sets

variable {Y : Type*} [PseudoMetricSpace Y]

/-- **Oscillation `> ω` at distance `≤ ρ`** (the bad set of the modulus-of-continuity event). -/
def modSet (ρ ω : ℝ) : Set C(Y, ℝ) := {G | ∃ p q : Y, dist p q ≤ ρ ∧ ω < |G p - G q|}

theorem isOpen_modSet (ρ ω : ℝ) : IsOpen (modSet (Y := Y) ρ ω) := by
  have e : modSet (Y := Y) ρ ω = ⋃ p : Y, ⋃ q : Y, ⋃ (_ : dist p q ≤ ρ), {G : C(Y, ℝ) | ω < |G p - G q|} := by
    ext G
    simp [modSet]
  rw [e]
  refine isOpen_iUnion fun p => isOpen_iUnion fun q => isOpen_iUnion fun _ => ?_
  exact isOpen_lt continuous_const
    (((continuous_eval_const p).sub (continuous_eval_const q)).abs)

theorem measurableSet_modSet (ρ ω : ℝ) : MeasurableSet (modSet (Y := Y) ρ ω) :=
  (isOpen_modSet ρ ω).measurableSet

theorem modSet_mono {ρ ρ' ω : ℝ} (h : ρ ≤ ρ') : modSet (Y := Y) ρ ω ⊆ modSet ρ' ω := by
  rintro G ⟨p, q, hpq, hlt⟩
  exact ⟨p, q, hpq.trans h, hlt⟩

/-- every continuous function on a compact space is uniformly continuous: the oscillation sets shrink to `∅`. -/
theorem iInter_modSet_eq_empty [CompactSpace Y] {ω : ℝ} (hω : 0 < ω) :
    ⋂ m : ℕ, modSet (Y := Y) (1 / ((m : ℝ) + 1)) ω = ∅ := by
  ext G
  simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨ε, hε, hG⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous G.continuous) ω hω
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m, ?_⟩
  rintro ⟨p, q, hpq, hlt⟩
  have h := hG (lt_of_le_of_lt hpq hm)
  rw [Real.dist_eq] at h
  linarith

theorem modSet_antitone (ω : ℝ) : Antitone fun m : ℕ => modSet (Y := Y) (1 / ((m : ℝ) + 1)) ω := by
  intro m m' hmm'
  apply modSet_mono
  gcongr

/-- **A value in `(1 − κ, 1)`** (the bad set of the "finite values are bounded" event). -/
def nearOneSet (κ : ℝ) : Set C(Y, ℝ) := {G | ∃ p : Y, 1 - κ < G p ∧ G p < 1}

theorem isOpen_nearOneSet (κ : ℝ) : IsOpen (nearOneSet (Y := Y) κ) := by
  have e : nearOneSet (Y := Y) κ = ⋃ p : Y, ({G : C(Y, ℝ) | 1 - κ < G p} ∩ {G | G p < 1}) := by
    ext G
    simp [nearOneSet]
  rw [e]
  exact isOpen_iUnion fun p => (isOpen_lt continuous_const (continuous_eval_const p)).inter
    (isOpen_lt (continuous_eval_const p) continuous_const)

theorem measurableSet_nearOneSet (κ : ℝ) : MeasurableSet (nearOneSet (Y := Y) κ) :=
  (isOpen_nearOneSet κ).measurableSet

theorem nearOneSet_mono {κ κ' : ℝ} (h : κ ≤ κ') : nearOneSet (Y := Y) κ ⊆ nearOneSet κ' := by
  rintro G ⟨p, h1, h2⟩
  exact ⟨p, by linarith, h2⟩

theorem nearOneSet_antitone : Antitone fun m : ℕ => nearOneSet (Y := Y) (1 / ((m : ℝ) + 1)) := by
  intro m m' hmm'
  apply nearOneSet_mono
  gcongr

theorem notMem_iInter_nearOneSet {G : C(Y, ℝ)} (hG : ∃ c < 1, ∀ p, G p < 1 → G p ≤ c) :
    G ∉ ⋂ m : ℕ, nearOneSet (Y := Y) (1 / ((m : ℝ) + 1)) := by
  obtain ⟨c, hc, hcG⟩ := hG
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
  intro hmem
  obtain ⟨p, h1, h2⟩ := mem_iInter.1 hmem m
  have := hcG p h2
  linarith

end Sets

/-- **Fixed-law events**: for a finite measure and an antitone sequence of measurable sets with null intersection, the
measures eventually drop below any `η > 0`. -/
theorem exists_measure_lt_of_antitone {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {E : ℕ → Set α} (hE : ∀ m, MeasurableSet (E m)) (hanti : Antitone E) (h0 : μ (⋂ m, E m) = 0) {η : ℝ≥0∞}
    (hη : 0 < η) : ∃ m, μ (E m) < η := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun m => (hE m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at h
  exact (h.eventually (gt_mem_nhds hη)).exists

end SmallParameterAllDim.Mob
