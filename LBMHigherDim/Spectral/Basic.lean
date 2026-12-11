import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.TimeChange.Bundle
import LBMHigherDim.Brownian.BridgeDensity
import LBMHigherDim.Prototype.TierB
import LBMHigherDim.GMC.Ident.Bridge

/-!
# Block SPEC, part 1: basic facts on the clock as a function of the measure (blueprint L3, §Conventions)

* `IsAdmissible ν` (blueprint L3, §Definitions 2.7–2.9): `ν ∈ 𝒦_pb` and the clock is strictly increasing from every start.
* The clock is monotone and subadditive in the measure, for every path (`pcafClock_mono_measure`, `pcafClock_add_le`).
* `measurable_pcafClock_family'`: for a measurable family of measures `M`, `(p, ω) ↦ F^{M p}_t(ω)` is jointly measurable,
  with no local finiteness of the members (blueprint L3, paragraph "Clocks", F5(iv)): the mollified density is
  `(∫⁻ ρ_ε(z − ·) dM_p).toReal` for every measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Admissible measures** (blueprint L3, §Definitions 2.7–2.9): `ν ∈ 𝒦_pb` and, for every `x`, `P_x`-a.s. the clock
`F^ν` is strictly increasing. -/
def IsAdmissible (ν : Measure (Euc d)) : Prop :=
  IsKatoPB ν ∧ ∀ x : Euc d, ∀ᵐ b ∂(bm x), StrictMono (pcafClock ν b)

attribute [local irreducible] GMCTilings.mollTest

theorem integrable_mollTest_of_isLocallyFinite (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (ε : ℝ)
    (z : Euc d) : Integrable (fun y => GMCTilings.mollTest ε z y) ν :=
  (GMCTilings.mollTest ε z).continuous.integrable_of_hasCompactSupport (GMCTilings.mollTest ε z).hasCompactSupport

/-- `(ν * ρ_ε)(z) ≤ (ν' * ρ_ε)(z)` for `ν ≤ ν'`, `ν'` locally finite. -/
theorem mollDens_mono_measure {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν'] (h : ν ≤ ν') {ε : ℝ}
    (hε : 0 < ε) (z : Euc d) : GMCTilings.mollDens ν ε z ≤ GMCTilings.mollDens ν' ε z :=
  integral_mono_measure h (Eventually.of_forall fun y => GMCTilings.mollTest_nonneg hε z y)
    (integrable_mollTest_of_isLocallyFinite ν' ε z)

theorem mollDens_add_measure (ν₁ ν₂ : Measure (Euc d)) [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂]
    (ε : ℝ) (z : Euc d) :
    GMCTilings.mollDens (ν₁ + ν₂) ε z = GMCTilings.mollDens ν₁ ε z + GMCTilings.mollDens ν₂ ε z :=
  integral_add_measure (integrable_mollTest_of_isLocallyFinite ν₁ ε z)
    (integrable_mollTest_of_isLocallyFinite ν₂ ε z)

theorem clockApprox_eq_integral_mollDens (ν : Measure (Euc d)) (ε : ℝ) (ω : BrownianPath d) (t : ℝ≥0) :
    GMCTilings.clockApprox ν ε ω t = ∫ u in (0 : ℝ)..t, GMCTilings.mollDens ν ε (ω u.toNNReal) := rfl

theorem intervalIntegrable_mollDens (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (ω : BrownianPath d) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => GMCTilings.mollDens ν ε (ω u.toNNReal)) volume a b :=
  ((GMCTilings.continuous_mollDens ν hε).comp (ω.continuous.comp continuous_real_toNNReal)).intervalIntegrable a b

/-- The approximate clock is monotone in the measure. -/
theorem clockApprox_mono_measure {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν'] (h : ν ≤ ν') {ε : ℝ}
    (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ≥0) :
    GMCTilings.clockApprox ν ε ω t ≤ GMCTilings.clockApprox ν' ε ω t := by
  have : IsLocallyFiniteMeasure ν := MeasureTheory.Measure.isLocallyFiniteMeasure_of_le h
  rw [clockApprox_eq_integral_mollDens, clockApprox_eq_integral_mollDens]
  exact intervalIntegral.integral_mono_on t.coe_nonneg (intervalIntegrable_mollDens ν hε ω _ _)
    (intervalIntegrable_mollDens ν' hε ω _ _) fun u _ => mollDens_mono_measure h hε _

/-- The approximate clock is additive in the measure. -/
theorem clockApprox_add_measure (ν₁ ν₂ : Measure (Euc d)) [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂]
    {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ≥0) :
    GMCTilings.clockApprox (ν₁ + ν₂) ε ω t = GMCTilings.clockApprox ν₁ ε ω t + GMCTilings.clockApprox ν₂ ε ω t := by
  rw [clockApprox_eq_integral_mollDens, clockApprox_eq_integral_mollDens, clockApprox_eq_integral_mollDens,
    ← intervalIntegral.integral_add (intervalIntegrable_mollDens ν₁ hε ω _ _)
      (intervalIntegrable_mollDens ν₂ hε ω _ _)]
  exact intervalIntegral.integral_congr fun u _ => mollDens_add_measure ν₁ ν₂ ε _

/-- **The clock is monotone in the measure, for every path.** -/
theorem pcafClock_mono_measure {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν'] (h : ν ≤ ν')
    (ω : BrownianPath d) (t : ℝ≥0) : pcafClock ν ω t ≤ pcafClock ν' ω t :=
  limsup_le_limsup (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal
    (clockApprox_mono_measure h (GMCTilings.dyadic_pos k) ω t))

/-- `limsup (u + v) ≤ limsup u + limsup v` in `ℝ≥0∞` along `atTop` on `ℕ`. -/
theorem ennreal_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  have hu : Antitone fun n => ⨆ m ≥ n, u m := fun a b hab => iSup₂_mono' fun m hm => ⟨m, hab.trans hm, le_rfl⟩
  have hv : Antitone fun n => ⨆ m ≥ n, v m := fun a b hab => iSup₂_mono' fun m hm => ⟨m, hab.trans hm, le_rfl⟩
  rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add (hu (le_max_left i j)) (hv (le_max_right i j))⟩]
  exact iInf_mono fun n => iSup₂_le fun m hm => add_le_add (le_iSup₂ (f := fun m (_ : m ≥ n) => u m) m hm)
    (le_iSup₂ (f := fun m (_ : m ≥ n) => v m) m hm)

/-- **The clock is subadditive in the measure, for every path.** -/
theorem pcafClock_add_le (ν₁ ν₂ : Measure (Euc d)) [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂]
    (ω : BrownianPath d) (t : ℝ≥0) : pcafClock (ν₁ + ν₂) ω t ≤ pcafClock ν₁ ω t + pcafClock ν₂ ω t := by
  have e : (fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox (ν₁ + ν₂) ((1 / 2) ^ k) ω t)) =
      (fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox ν₁ ((1 / 2) ^ k) ω t)) +
        fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox ν₂ ((1 / 2) ^ k) ω t) := by
    funext k
    simp only [Pi.add_apply]
    rw [clockApprox_add_measure ν₁ ν₂ (GMCTilings.dyadic_pos k),
      ENNReal.ofReal_add (GMCTilings.clockApprox_nonneg _ (GMCTilings.dyadic_pos k) _ _)
        (GMCTilings.clockApprox_nonneg _ (GMCTilings.dyadic_pos k) _ _)]
  unfold pcafClock
  rw [e]
  exact ennreal_limsup_add_le _ _

/-! ### Joint measurability in a measurable family of measures -/

section Family

variable {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)}

theorem measurable_mollDens_locFin (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) {ε : ℝ}
    (hε : 0 < ε) : Measurable fun p : X × Euc d => GMCTilings.mollDens (M p.1) ε p.2 :=
  GMCTilings.measurable_uncurry_swap (g := fun x y => GMCTilings.mollDens (M x) ε y)
    (fun x => by have := hlf x; exact GMCTilings.continuous_mollDens (M x) hε)
    (fun y => measurable_integral_of_measurable hM hlf (GMCTilings.mollTest ε y).continuous
      (GMCTilings.mollTest ε y).hasCompactSupport)

/-- `(p, ω) ↦ A^{ε, M p}_t(ω)` is jointly measurable for a measurable family of locally finite measures. -/
theorem measurable_clockApprox_locFin (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) : Measurable fun p : X × BrownianPath d => GMCTilings.clockApprox (M p.1) ε p.2 t := by
  have h1 : Measurable fun r : (X × BrownianPath d) × ℝ => r.1.2 r.2.toNNReal :=
    GMCTilings.measurable_comp_toNNReal (Z := fun r : (X × BrownianPath d) × ℝ => r.1.2) (T := fun r => r.2)
      (measurable_snd.comp measurable_fst) measurable_snd
  have hf : Measurable fun r : (X × BrownianPath d) × ℝ => GMCTilings.mollDens (M r.1.1) ε (r.1.2 r.2.toNNReal) :=
    Measurable.comp (g := fun p : X × Euc d => GMCTilings.mollDens (M p.1) ε p.2)
      (f := fun r : (X × BrownianPath d) × ℝ => (r.1.1, r.1.2 r.2.toNNReal)) (measurable_mollDens_locFin hM hlf hε)
      ((measurable_fst.comp measurable_fst).prodMk h1)
  have h2 : Measurable fun p : X × BrownianPath d =>
      ∫ u in Set.Ioc (0 : ℝ) t, GMCTilings.mollDens (M p.1) ε (p.2 u.toNNReal) :=
    (hf.stronglyMeasurable.integral_prod_right').measurable
  convert h2 using 1
  funext p
  rw [clockApprox_eq_integral_mollDens, intervalIntegral.integral_of_le t.coe_nonneg]

/-- `(p, ω) ↦ F^{M p}_t(ω)` is jointly measurable for a measurable family of locally finite measures (F5(iv)). -/
theorem measurable_pcafClock_locFin (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) (t : ℝ≥0) :
    Measurable fun p : X × BrownianPath d => pcafClock (M p.1) p.2 t :=
  Measurable.limsup fun k => (measurable_clockApprox_locFin hM hlf (GMCTilings.dyadic_pos k) t).ennreal_ofReal

/-- A measure on `ℝ^d` is locally finite iff it is finite on the balls `B(0, n+1)`. -/
theorem isLocallyFiniteMeasure_iff_ball (ν : Measure (Euc d)) :
    IsLocallyFiniteMeasure ν ↔ ∀ n : ℕ, ν (Metric.ball (0 : Euc d) (n + 1)) < ⊤ := by
  refine ⟨fun h n => measure_ball_lt_top, fun h => ?_⟩
  have : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Euc d)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    exact (measure_mono (hR.trans (Metric.ball_subset_ball (by linarith)))).trans_lt (h n)
  infer_instance

open Classical in
/-- The cutoff `M x` if `M x` is locally finite, `0` otherwise (blueprint L3, Lemma L3.0c(c): `µ̄ 1_{Ω̄_K}`). -/
noncomputable def locFinCut (M : X → Measure (Euc d)) (x : X) : Measure (Euc d) :=
  if IsLocallyFiniteMeasure (M x) then M x else 0

theorem measurableSet_isLocallyFinite (hM : Measurable M) :
    MeasurableSet {x | IsLocallyFiniteMeasure (M x)} := by
  have e : {x | IsLocallyFiniteMeasure (M x)} =
      ⋂ n : ℕ, {x | M x (Metric.ball (0 : Euc d) (n + 1)) < ⊤} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]; exact isLocallyFiniteMeasure_iff_ball (M x)
  rw [e]
  exact MeasurableSet.iInter fun n =>
    measurableSet_lt ((Measure.measurable_coe measurableSet_ball).comp hM) measurable_const

theorem measurable_locFinCut (hM : Measurable M) : Measurable (locFinCut M) := by
  classical
  exact Measurable.ite (measurableSet_isLocallyFinite hM) hM measurable_const

instance isLocallyFiniteMeasure_locFinCut (M : X → Measure (Euc d)) (x : X) :
    IsLocallyFiniteMeasure (locFinCut M x) := by
  classical
  unfold locFinCut
  split_ifs with h
  · exact h
  · infer_instance

omit [MeasurableSpace X] in
theorem locFinCut_of_isLocallyFinite {x : X} (h : IsLocallyFiniteMeasure (M x)) : locFinCut M x = M x := by
  classical
  simp [locFinCut, h]

/-- `(p, ω) ↦ F^{(M p)_cut}_t(ω)` is jointly measurable, for every measurable family `M`. -/
theorem measurable_pcafClock_locFinCut (hM : Measurable M) (t : ℝ≥0) :
    Measurable fun p : X × BrownianPath d => pcafClock (locFinCut M p.1) p.2 t :=
  measurable_pcafClock_locFin (measurable_locFinCut hM) (isLocallyFiniteMeasure_locFinCut M) t

end Family

end LBMHigherDim
