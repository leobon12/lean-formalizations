import LBMHigherDim.Spectral.Estimates.TheoremB

/-!
# Joint measurability in time (packet LBM-SPEC3; blueprint L3, Lemma L3.0c(c), F5(iv), (Br4))

* `measurable_pcafClock_locFin_uncurry`: `(t, p, ω) ↦ F^{M p}_t(ω)` is jointly measurable for a measurable family of
  locally finite measures (each `A^{ε}` is continuous in `t` and measurable in `(p, ω)`; the clock is their `limsup`);
* `measurable_lintegral_bridge_param`: `(t, p) ↦ E_{x,y,t}[F(t,p,·)]` is measurable for jointly measurable `F ≥ 0`
  (`P_{x,y,t}` is the image of the Wiener law under `Γ_{x,y,t}`, jointly measurable by `measurable_bridgePath_uncurry`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

section Family

variable {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)}

/-- `(t, p, ω) ↦ A^{ε, M p}_t(ω)` is jointly measurable (continuous in `t`, measurable in `(p, ω)`). -/
theorem measurable_clockApprox_locFin_uncurry (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) {ε : ℝ}
    (hε : 0 < ε) :
    Measurable fun q : ℝ≥0 × (X × BrownianPath d) => GMCTilings.clockApprox (M q.2.1) ε q.2.2 q.1 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ≥0) (p : X × BrownianPath d) => GMCTilings.clockApprox (M p.1) ε p.2 t)
    (fun p => by have := hlf p.1; exact GMCTilings.continuous_clockApprox (M p.1) hε p.2)
    (fun t => measurable_clockApprox_locFin hM hlf hε t)
  exact h

/-- **F5(iv), jointly in time**: `(t, p, ω) ↦ F^{M p}_t(ω)` is jointly measurable. -/
theorem measurable_pcafClock_locFin_uncurry (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) :
    Measurable fun q : ℝ≥0 × (X × BrownianPath d) => pcafClock (M q.2.1) q.2.2 q.1 :=
  Measurable.limsup fun k =>
    (measurable_clockApprox_locFin_uncurry hM hlf (GMCTilings.dyadic_pos k)).ennreal_ofReal

/-- `(t, p, ω) ↦ F^{(M p)_cut}_t(ω)` is jointly measurable for every measurable family `M`. -/
theorem measurable_pcafClock_locFinCut_uncurry (hM : Measurable M) :
    Measurable fun q : ℝ≥0 × (X × BrownianPath d) => pcafClock (locFinCut M q.2.1) q.2.2 q.1 :=
  measurable_pcafClock_locFin_uncurry (measurable_locFinCut hM) (isLocallyFiniteMeasure_locFinCut M)

end Family

/-- **(Br4)**: `(t, p) ↦ E_{x,y,t}[F(t, p, ·)]` is measurable for a jointly measurable `F ≥ 0`. -/
theorem measurable_lintegral_bridge_param {X : Type*} [MeasurableSpace X] (x y : Euc d)
    {F : ℝ≥0 × X → BrownianPath d → ℝ≥0∞} (hF : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => F q.1 q.2) :
    Measurable fun p : ℝ≥0 × X => ∫⁻ ω, F p ω ∂(bridge x y p.1) := by
  have e : ∀ p : ℝ≥0 × X, ∫⁻ ω, F p ω ∂(bridge x y p.1) =
      ∫⁻ W, F p (bridgePath x y p.1 W) ∂(euclideanWienerLaw d) := fun p => by
    have hFp : Measurable (F p) := hF.comp (measurable_prodMk_left (x := p))
    rw [bridge, lintegral_map hFp (measurable_bridgePath x y p.1)]
  simp_rw [e]
  have hB : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => bridgePath x y q.1.1 q.2 := by
    refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
    have heval : Measurable (fun q : BrownianPath d × ℝ≥0 => q.1 q.2) := by fun_prop
    have ht : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => q.1.1 := measurable_fst.comp measurable_fst
    have hc : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => ((min s q.1.1 : ℝ≥0) : ℝ) / (q.1.1 : ℝ) :=
      (measurable_coeff s).comp ht
    have hw1 : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => q.2 (min s q.1.1) :=
      heval.comp (measurable_snd.prodMk (measurable_const.min ht))
    have hw2 : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => q.2 q.1.1 :=
      heval.comp (measurable_snd.prodMk ht)
    change Measurable fun q : (ℝ≥0 × X) × BrownianPath d =>
      x + (((min s q.1.1 : ℝ≥0) : ℝ) / q.1.1) • (y - x) + q.2 (min s q.1.1) - (((min s q.1.1 : ℝ≥0) : ℝ) / q.1.1) • q.2 q.1.1
    exact ((measurable_const.add (hc.smul measurable_const)).add hw1).sub (hc.smul hw2)
  have h3 : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => ((q.1, bridgePath x y q.1.1 q.2) :
      (ℝ≥0 × X) × BrownianPath d) := measurable_fst.prodMk hB
  have h4 : Measurable fun q : (ℝ≥0 × X) × BrownianPath d => F q.1 (bridgePath x y q.1.1 q.2) :=
    Measurable.comp (g := fun q : (ℝ≥0 × X) × BrownianPath d => F q.1 q.2) hF h3
  exact h4.lintegral_prod_right'

end LBMHigherDim
