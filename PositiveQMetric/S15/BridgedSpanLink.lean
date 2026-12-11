import PositiveQMetric.S15.BridgedUniformChain

/-!
# From one shell chain to the per-centre window statement

`BridgedSpanAssembly` reduces SV-18.5's capped span envelope to `ChainSpanDensityInput` (per-centre
window statements). `BridgedUniformChain` proves Lemma 13.14 on one chain of nested boxes for
constrained geodesics, with a cap uniform over chains. This file links the two for one centre:

* `constrainedTimeGeodesic_of_constrained`: an S18 constrained unit-speed geodesic is a
  constrained geodesic in time form.
* `chainGoodLevel_of_chain` (deterministic): a good chain level at the box `cbox x' (4·64^j)`,
  with units below the site units `s_{64^j}(z)`, gives `ChainGoodLevel` at window level `j`
  for every S18 capped geodesic.
* `window_bad_subset_chain_bad` (counting): if window levels inject into chain levels, a window
  with more than a sixteenth bad levels forces more than `δ n` bad chain levels, once
  `16 δ n ≤ |Win|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- An S18 constrained unit-speed geodesic is a constrained geodesic in time form. -/
theorem constrainedTimeGeodesic_of_constrained {A : ExtMetric (Space d)} {K : Set (Space d)}
    {Q : ℝ → K} {L : ℝ} (hgeo : ConstrainedGeodesic A K Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L)) :
    ConstrainedTimeGeodesic A K (fun t => (Q t : Space d)) L := by
  intro u v hu huv hv γ e f hγ hγK hγe hγf
  have hL0 : 0 ≤ L := hgeo.1.1
  have hfin : A.internal K (Q 0, Q L) ≠ ∞ := by
    rw [← hgeo.2, len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have hsub := constrained_geodesic_subconstraint A (le_refl _) Q hgeo hfin hu huv hv
  have hint := A.internal_le_len K hγ hγK
  have he : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : K) = Q u := Subtype.ext hγe
  have hf : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : K) = Q v := Subtype.ext hγf
  rw [he, hf, ← hsub.2] at hint
  rw [← len_eq_of_hasUnitSpeedOn hunit hu huv hv]
  exact hint

/-- A point of an open box is Euclidean-close to its centre. -/
theorem dist_lt_of_mem_obox {x z : Space d} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ HigherDimLFPP.DGZ.obox x r) : dist z x < Real.sqrt d * r + r := by
  have h1 := cubicalRadius_lt_of_mem_obox hr hz
  rw [dist_eq_norm]
  have h2 := norm_le_sqrt_mul_cubicalRadius (z - x)
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- **A good chain level gives a good window level** for every S18 capped geodesic. -/
theorem chainGoodLevel_of_chain {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {s : ℝ → Space d → ℝ} {AH Lcap ρ R sR : ℝ} {x' : Space d} {ρc : ℕ → ℝ} {top capv : ℝ}
    {j : ℤ} {k : ℕ} (hρc : ρc (k + 1) = 4 * (64 : ℝ) ^ j) (hρcpos : ∀ m, 0 < ρc m)
    (hρcR : ∀ m, Real.sqrt d * ρc m + ρc m ≤ ρ * R / 2) (htop : Lcap * sR ≤ top)
    (hunits : ∀ z : Space d, cubicalRadius (z - x') < (64 : ℝ) ^ j → capv ≤ AH * s ((64 : ℝ) ^ j) z)
    (hchain : ∀ (P : ℝ → Space d) (L : ℝ),
      ChainAdmissible A (cappedConstraint (0 : Space d) R) x' ρc top P L →
      visitSpan P L (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) ≤ capv) :
    ChainGoodLevel A s AH Lcap ρ R sR x' j := by
  intro L Q hgeo hunit hL hclear hsep0 hsepL z hz
  have hL0 : 0 ≤ L := hgeo.1.1
  have hend : ∀ m, (Q 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x' (ρc m) ∧
      (Q L : Space d) ∉ HigherDimLFPP.DGZ.obox x' (ρc m) := by
    intro m
    refine ⟨fun hin => ?_, fun hin => ?_⟩
    · have := dist_lt_of_mem_obox (hρcpos m) hin
      linarith [hρcR m]
    · have := dist_lt_of_mem_obox (hρcpos m) hin
      linarith [hρcR m]
  have hadm : ChainAdmissible A (cappedConstraint (0 : Space d) R) x' ρc top
      (fun t => (Q t : Space d)) L :=
    ⟨hgeo.1, hval.comp_continuousOn hgeo.1.2,
      fun u v hu huv hv => len_eq_of_hasUnitSpeedOn hunit hu huv hv,
      constrainedTimeGeodesic_of_constrained hgeo hunit, hend,
      ((visitSpan_le _ hL0 _).trans hL).trans htop, fun t _ => (Q t).2⟩
  have h := hchain _ L hadm
  rw [hρc] at h
  exact h.trans (hunits z hz)

/-- **Window counting.** If window levels inject into chain levels and every good chain level
gives a good window level, a window with more than a sixteenth bad levels has more than `δ n` bad
chain levels, once `16 δ n ≤ |Win|`. -/
theorem window_bad_subset_chain_bad {Ω : Type*} {good : Ω → ℤ → Prop}
    {chainGood : Ω → ℕ → Prop} [∀ ω, DecidablePred (chainGood ω)] {W : Set ℤ}
    (kOf : ℤ → ℕ) (hinj : Set.InjOn kOf W) (n : ℕ) (hkn : ∀ j ∈ W, kOf j < n)
    (himp : ∀ ω j, j ∈ W → chainGood ω (kOf j) → good ω j) {δ : ℝ}
    (hn : 16 * δ * n ≤ (W.ncard : ℝ)) :
    {ω | ¬ 16 * {j ∈ W | ¬ good ω j}.ncard ≤ W.ncard} ⊆
      {ω | δ * n < (((Finset.range n).filter (fun k => ¬ chainGood ω k)).card : ℝ)} := by
  intro ω hω
  simp only [mem_ofPred_eq, not_le] at hω ⊢
  by_contra hle
  push Not at hle
  have hcount : {j ∈ W | ¬ good ω j}.ncard ≤
      ((Finset.range n).filter (fun k => ¬ chainGood ω k)).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn kOf (fun j hj => ?_) (hinj.mono fun j hj => hj.1)
      (Finset.finite_toSet _)
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
    exact ⟨hkn j hj.1, fun hc => hj.2 (himp ω j hj.1 hc)⟩
  have h1 : (16 : ℝ) * ({j ∈ W | ¬ good ω j}.ncard : ℝ) ≤ 16 * (δ * n) := by
    have : ({j ∈ W | ¬ good ω j}.ncard : ℝ) ≤
        (((Finset.range n).filter (fun k => ¬ chainGood ω k)).card : ℝ) := by
      exact_mod_cast hcount
    linarith
  have h2 : ((16 * {j ∈ W | ¬ good ω j}.ncard : ℕ) : ℝ) > (W.ncard : ℝ) := by exact_mod_cast hω
  push_cast at h2
  linarith

open Classical in
/-- **The per-centre window bound from one chain.** With the uniform-cap chain theorem's data for
the chain about `x` (radii `ρ_k`, units `v_k` below the site units at the matching window level)
and window levels injected into chain levels, the window at `x` has at most a sixteenth bad
levels outside probability `Cinit^{1/3} e^a e^{-(aδ - (κV+1)/3) n}`. -/
theorem chainWindow_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (D : Ω → ExtMetric (Space d)) (hval : ∀ ω, Continuous (D ω).val)
    (ξ ε : ℝ) (hε : 0 ≤ ε) (hqa : ε / (1 + ε) ≤ Real.exp (-a))
    (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (x : Space d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k)
    (Rr : ℝ) (U : ℕ → Set (Space d)) (hUK : ∀ k, U k ⊆ cappedConstraint (0 : Space d) Rr)
    (hKU : ∀ k, annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr ⊆ U k)
    (F : ℕ → Ω → S) (hF : ∀ k, Measurable[localSigma k] (F k))
    (hloc : ∀ k, ∀ᵐ ω ∂μ, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr,
      ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr,
        ev (F k ω) y z = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) * localRho (D ω) (U k) y z)
    (Yret : ℕ → Ω → ℝ≥0∞) (hYretm : ∀ k, AEMeasurable (Yret k) μ)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, localCoreExcess (localRho (D ω) (U k))
      (annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr)
      (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω)
    (hret1 : ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂μ ≤ M)
    {Mt : ℝ≥0∞} (hretM : ∀ k, ∫⁻ ω, Yret k ω ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt)
    {b : ℝ} (hb : 0 ≤ b)
    (hbcap : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))))
    (R : ℕ → Ω → ℝ) (hR : ∀ k, Measurable (R k)) (hR0 : ∀ k ω, 0 < R k ω)
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    (A₀ : Ω → ℝ) (hA₀ : Measurable A₀) (hA₀0 : ∀ ω, 0 ≤ A₀ ω) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂μ ≤ Cinit)
    (v : ℕ → Ω → ℝ) (hv0 : ∀ k ω, 0 ≤ v k ω)
    (hvu : ∀ k ω, c k * Real.exp (ξ * avg k ω) ≤ v (k + 1) ω)
    (hvR : ∀ k ω, v k ω ≤ v (k + 1) ω * R (k + 1) ω)
    -- S18's side: units, margin, cap and window
    (s : ℝ → Space d → Ω → ℝ) {AH Lcap ρm εw : ℝ} (hAH : AH = Real.exp (b + a) - 1)
    (hρpos : ∀ m, 0 < ρ m) (hρR : ∀ m, Real.sqrt d * ρ m + ρ m ≤ ρm * Rr / 2)
    (htop : ∀ ω, Lcap * s Rr 0 ω ≤ v 0 ω * A₀ ω)
    (kOf : ℤ → ℕ) (hinj : Set.InjOn kOf (HigherDimLQGMetric.scaleWin εw Rr)) (n : ℕ)
    (hkn : ∀ j ∈ HigherDimLQGMetric.scaleWin εw Rr, kOf j < n)
    (hρk : ∀ j ∈ HigherDimLQGMetric.scaleWin εw Rr, ρ (kOf j + 1) = 4 * (64 : ℝ) ^ j)
    (hvs : ∀ j ∈ HigherDimLQGMetric.scaleWin εw Rr, ∀ ω (z : Space d),
      cubicalRadius (z - x) < (64 : ℝ) ^ j → v (kOf j + 1) ω ≤ s ((64 : ℝ) ^ j) z ω)
    (hn : 16 * δ * n ≤ ((HigherDimLQGMetric.scaleWin εw Rr).ncard : ℝ)) :
    μ {ω | ¬ 16 * {j ∈ HigherDimLQGMetric.scaleWin εw Rr |
        ¬ ChainGoodLevel (D ω) (fun r z => s r z ω) AH Lcap ρm Rr (s Rr 0 ω) x j}.ncard ≤
          (HigherDimLQGMetric.scaleWin εw Rr).ncard} ≤
      Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
        ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  have hchain := constrained_lemma_13_14_chain_of_cap (δ := δ) (Cinit := Cinit) localSigma hSigma
    hℓ color hp ha hblock ev hev D (Filter.Eventually.of_forall hval) ξ ε hε hqa avg c hc x ρ hρ
    (cappedConstraint (0 : Space d) Rr) (isCompact_cappedConstraint Rr).isClosed U hUK hKU F hF hloc Yret hYretm hdom hret1 hretM hb
    hbcap R hR hR0 hVlocal hgauss A₀ hA₀ hA₀0 hinit v hv0 hvu hvR n
  have he : 0 ≤ Real.exp (b + a) - 1 := by
    have := Real.add_one_le_exp (b + a)
    linarith
  refine (measure_mono (window_bad_subset_chain_bad
    (chainGood := fun ω k => ∀ (P : ℝ → Space d) (L : ℝ),
      ChainAdmissible (D ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) P L →
      visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
        v (k + 1) ω * (Real.exp (b + a) - 1))
    kOf hinj n hkn (fun ω j hj hc => ?_) hn)).trans hchain
  refine chainGoodLevel_of_chain (hval ω) (hρk j hj) hρpos hρR (htop ω) (fun z hz => ?_) hc
  rw [hAH]
  have := hvs j hj ω z hz
  nlinarith

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.constrainedTimeGeodesic_of_constrained
#print axioms PositiveQMetric.S15.chainGoodLevel_of_chain
#print axioms PositiveQMetric.S15.window_bad_subset_chain_bad
#print axioms PositiveQMetric.S15.chainWindow_bound
