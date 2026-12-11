import LBMHigherDim.PCAF.Reversal

/-!
# Theorem L2.10: the PCAF of a Kato-class measure (block PCAF; components of `KatoPCAFInput d`)

Main results in namespace `LBMHigherDim`, under the named input `PCAFBMFacts d` (`PCAF/Inputs.lean`):
* `clock_eq_pcafClock_of_clockExists` (prototype `clock_eq_pcafClock`; no input);
* `isStrictPCAF_pcafClock_of_facts` (prototype `isStrictPCAF_pcafClock`: Theorem L2.10 (b), (c), (d));
* `pcafClock_uniqueness` (L2.10(c)), `pcafClock_stability` (L2.10(e)), `pcafClock_locality` (L2.10(f)),
  `pcafClock_density` (L2.10(f′)), `pcafClock_isoPath`/`pcafClock_smul`/`pcafClock_scale` (L2.10(g)),
  `pcafClock_reversal` (L2.10(h)), `pcafClock_rate` (L2.10(a)).
The open statement of Lemma L2.12 for general path functionals is `RevuzPathFunctionalStatement d` (not proved here; the
case `Φ(u,ω) = η(u)` is the Revuz formula of `isStrictPCAF_pcafClock_of_facts`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Bridge to GMCTilings' `clock`** (prototype `clock_eq_pcafClock`; ruling L7): on `Λ = ClockExists ν` they agree. -/
theorem clock_eq_pcafClock_of_clockExists (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ω : BrownianPath d}
    (hω : GMCTilings.ClockExists ν ω) (t : ℝ≥0) : (GMCTilings.clock ν ω t : ℝ≥0∞) = pcafClock ν ω t :=
  PCAF.coe_clock_eq_pcafClock hω t

/-- **Theorem L2.10 (b), (c), (d)** (prototype `isStrictPCAF_pcafClock`): for `ν ∈ 𝒦_pb` the clock is a strict PCAF with the
Revuz formula from every start, characterized by (5.6). -/
theorem isStrictPCAF_pcafClock_of_facts (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) :
    IsStrictPCAF (pcafClock ν) ∧ HasRevuzFormula (pcafClock ν) ν ∧ HasGreenMartingale (pcafClock ν) ν :=
  ⟨PCAF.isStrictPCAF_pcafClock_of hd hBM.1 hBM.2.1 hBM.2.2.1 hν,
    PCAF.hasRevuzFormula_pcafClock_of hd hBM.1 hBM.2.1 hBM.2.2.1 hν,
    PCAF.hasGreenMartingale_pcafClock_of hd hBM.1 hBM.2.1 hBM.2.2.1 hν⟩

/-- **Theorem L2.10(a), rate**: `E_x sup_t |A^ε_{t∧τ_R} − F^ν_{t∧τ_R}|² ≤ C ε^c`, `ε ∈ (0,1]`, `x ∈ B(0,R)`. -/
theorem pcafClock_rate (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ}
    (hR : 0 < R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ ball (0 : Euc d) R,
      ∫⁻ ω, ⨆ t, ENNReal.ofReal (((PCAF.killedClock ν ε R ω t).toReal - (PCAF.killedF ν R ω t).toReal) ^ 2) ∂(bm x) ≤
        ENNReal.ofReal (C * ε ^ c) :=
  PCAF.exists_lintegral_iSup_sq_killedClock_sub_killedF_le hd hBM.1 hBM.2.1 hBM.2.2.1 hν hR

/-- **Theorem L2.10(c), uniqueness**: a killed CAF on `B(0,R)` (hypotheses of Lemma L2.8) with potential `g_R[ν]` agrees
`P_x`-a.s. with `F^ν_{·∧τ_R}`. -/
theorem pcafClock_uniqueness (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ}
    (hR : 0 < R) {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) {A : BrownianPath d → ℝ≥0 → ℝ≥0∞} {c : ℝ≥0}
    (hA : PCAF.IsEnergyPair (PCAF.plusFiltration d) (bm x) A (PCAF.greenKilled ν R) c) :
    ∀ᵐ ω ∂(bm x), ∀ t, A ω t = pcafClock ν ω (stopTimeAt R t ω) :=
  PCAF.ae_eq_killedF_of_isEnergyPair hd hBM.1 hBM.2.1 hBM.2.2.1 hν hR hx hA

/-- **Theorem L2.10(e), stability** under vague convergence with uniform Kato control. -/
theorem pcafClock_stability (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {νs : ℕ → Measure (Euc d)} {ν : Measure (Euc d)}
    (hνs : ∀ k, IsKatoPB (νs k)) (hν : IsKatoPB ν) (hv : IsVagueLimitSeq νs ν) (hunif : HasUniformKato νs)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k => ⨆ x ∈ ball (0 : Euc d) R, ∫⁻ ω, ⨆ t, ENNReal.ofReal
      (((pcafClock (νs k) ω (stopTimeAt R t ω)).toReal - (pcafClock ν ω (stopTimeAt R t ω)).toReal) ^ 2) ∂(bm x))
      atTop (𝓝 0) :=
  PCAF.tendsto_stability hd hBM.1 hBM.2.1 hBM.2.2.1 hνs hν hv hunif hR

/-- **Theorem L2.10(f), locality**: if `ν = ν'` on the open set `U`, then on `Λ(ν) ∩ Λ(ν')` the measures
`1_{U₁}(B_u) dF^ν_u` and `1_{U₁}(B_u) dF^{ν'}_u` agree, `U₁ = {dist(·, Uᶜ) > 1}`. -/
theorem pcafClock_locality {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ν']
    {U : Set (Euc d)} (hU : IsOpen U) (h : ν.restrict U = ν'.restrict U) {ω : BrownianPath d}
    (hω : GMCTilings.ClockExists ν ω) (hω' : GMCTilings.ClockExists ν' ω) :
    (clockMeasure (pcafClock ν ω)).withDensity (fun u => {y | 1 < infDist y Uᶜ}.indicator 1 (ω u.toNNReal)) =
      (clockMeasure (pcafClock ν' ω)).withDensity (fun u => {y | 1 < infDist y Uᶜ}.indicator 1 (ω u.toNNReal)) :=
  PCAF.clockMeasure_withDensity_locality hU h hω hω'

/-- **Theorem L2.10(f′), Borel densities**. -/
theorem pcafClock_density (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {ϱ : Euc d → ℝ≥0∞} (hϱ : Measurable ϱ)
    (hν : IsKatoPB (volume.withDensity ϱ)) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0, (∫⁻ s in Ioc (0 : ℝ) t, ϱ (ω s.toNNReal)) ≠ ⊤ ∧
      pcafClock (volume.withDensity ϱ) ω t = ∫⁻ s in Ioc (0 : ℝ) t, ϱ (ω s.toNNReal) :=
  PCAF.ae_pcafClock_eq_density hd hBM.1 hBM.2.1 hBM.2.2.1 hϱ hν x

/-- **Theorem L2.10(g), translation and rotation** (every path). -/
theorem pcafClock_isoPath (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ν : Measure (Euc d)) (ω : BrownianPath d) (t : ℝ≥0) :
    pcafClock ν (PCAF.isoPath z O ω) t = pcafClock (ν.map fun y => O.symm (y - z)) ω t :=
  PCAF.pcafClock_isoPath z O ν ω t

/-- **Theorem L2.10(g), linearity** (every path). -/
theorem pcafClock_smul {c : ℝ≥0∞} (hc : c ≠ ⊤) (ν : Measure (Euc d)) (ω : BrownianPath d) (t : ℝ≥0) :
    pcafClock (c • ν) ω t = c * pcafClock ν ω t :=
  PCAF.pcafClock_smul hc ν ω t

/-- **Theorem L2.10(g), scaling**: `P_x`-a.s., `F^ν_{c²t}(ω) = F^{ν^{[c]}}_t(c⁻¹(ω(c²·) − z))` for all `t`. -/
theorem pcafClock_scale (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {c : ℝ≥0}
    (hc : 0 < c) (z x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0,
      pcafClock ν ω (c ^ 2 * t) = pcafClock (GMCTilings.scaleMeasure z c ν) (GMCTilings.scalePath z c ω) t :=
  PCAF.ae_pcafClock_scale hd hBM.1 hBM.2.1 hBM.2.2.1 hν hc z x

/-- **Theorem L2.10(h), time reversal** (`P_Leb`-a.e.). -/
theorem pcafClock_reversal (hd : 2 ≤ d) (hBM : PCAFBMFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (T : ℝ≥0) :
    ∀ᵐ x ∂(volume : Measure (Euc d)), ∀ᵐ ω ∂(bm x), ∀ s ≤ T,
      pcafClock ν ω T - pcafClock ν ω (T - s) = pcafClock ν (PCAF.revPath T ω) s :=
  PCAF.ae_pcafClock_reversal hd hBM.1 hBM.2.1 hBM.2.2.1 hBM.2.2.2.2 hν T

/-- **Open statement (Lemma L2.12, general path functionals; not proved here)**: for every `x`, Borel `g ≥ 0` and
`B(ℝ) ⊗ 𝓕⁰_∞`-measurable `Φ ≥ 0`, `E_x ∫ g(B_u) Φ(u, θ_u ω) dF^ν_u = ∫_0^∞ ∫ p_u(x,y) g(y) E_y[Φ(u,·)] ν(dy) du`. -/
def RevuzPathFunctionalStatement (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsKatoPB ν → ∀ (x : Euc d) (g : Euc d → ℝ≥0∞) (Φ : ℝ × BrownianPath d → ℝ≥0∞),
    Measurable g → Measurable Φ →
      ∫⁻ ω, ∫⁻ u, g (ω u.toNNReal) * Φ (u, shiftPath u.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal (heat u x y) * g y * ∫⁻ ω', Φ (u, ω') ∂(bm y) ∂ν

end LBMHigherDim
