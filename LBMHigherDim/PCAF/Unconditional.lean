import LBMHigherDim.PCAF.Main
import LBMHigherDim.Brownian.PCAFFacts

/-!
# Theorem L2.10 without inputs (the named input `PCAFBMFacts d` discharged by the block BM)

The block BM (packet LBM-BM) proves `pcafBMFacts (hd : 2 ≤ d) : PCAFBMFacts d` (`Brownian/PCAFFacts.lean`). With it, the main
results of the PCAF block hold unconditionally for every `d ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Theorem L2.10 (b), (c), (d)** (the prototype statement `isStrictPCAF_pcafClock`, proved): for `ν ∈ 𝒦_pb` the clock is a
PCAF in the strict sense with the Revuz formula from every start, characterized by (5.6). -/
theorem kato_isStrictPCAF (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) :
    IsStrictPCAF (pcafClock ν) ∧ HasRevuzFormula (pcafClock ν) ν ∧ HasGreenMartingale (pcafClock ν) ν :=
  isStrictPCAF_pcafClock_of_facts hd (pcafBMFacts hd) hν

/-- **Theorem L2.10(a), rate**, unconditional. -/
theorem kato_rate (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 < R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ ball (0 : Euc d) R,
      ∫⁻ ω, ⨆ t, ENNReal.ofReal (((PCAF.killedClock ν ε R ω t).toReal - (PCAF.killedF ν R ω t).toReal) ^ 2) ∂(bm x) ≤
        ENNReal.ofReal (C * ε ^ c) :=
  pcafClock_rate hd (pcafBMFacts hd) hν hR

/-- **Theorem L2.10(c), uniqueness**, unconditional. -/
theorem kato_uniqueness (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 < R) {x : Euc d}
    (hx : x ∈ ball (0 : Euc d) R) {A : BrownianPath d → ℝ≥0 → ℝ≥0∞} {c : ℝ≥0}
    (hA : PCAF.IsEnergyPair (PCAF.plusFiltration d) (bm x) A (PCAF.greenKilled ν R) c) :
    ∀ᵐ ω ∂(bm x), ∀ t, A ω t = pcafClock ν ω (stopTimeAt R t ω) :=
  pcafClock_uniqueness hd (pcafBMFacts hd) hν hR hx hA

/-- **Theorem L2.10(e), stability**, unconditional. -/
theorem kato_stability (hd : 2 ≤ d) {νs : ℕ → Measure (Euc d)} {ν : Measure (Euc d)} (hνs : ∀ k, IsKatoPB (νs k))
    (hν : IsKatoPB ν) (hv : IsVagueLimitSeq νs ν) (hunif : HasUniformKato νs) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k => ⨆ x ∈ ball (0 : Euc d) R, ∫⁻ ω, ⨆ t, ENNReal.ofReal
      (((pcafClock (νs k) ω (stopTimeAt R t ω)).toReal - (pcafClock ν ω (stopTimeAt R t ω)).toReal) ^ 2) ∂(bm x))
      atTop (𝓝 0) :=
  pcafClock_stability hd (pcafBMFacts hd) hνs hν hv hunif hR

/-- **Theorem L2.10(f′), Borel densities**, unconditional. -/
theorem kato_density (hd : 2 ≤ d) {ϱ : Euc d → ℝ≥0∞} (hϱ : Measurable ϱ) (hν : IsKatoPB (volume.withDensity ϱ))
    (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0, (∫⁻ s in Ioc (0 : ℝ) t, ϱ (ω s.toNNReal)) ≠ ⊤ ∧
      pcafClock (volume.withDensity ϱ) ω t = ∫⁻ s in Ioc (0 : ℝ) t, ϱ (ω s.toNNReal) :=
  pcafClock_density hd (pcafBMFacts hd) hϱ hν x

/-- **Theorem L2.10(g), scaling**, unconditional. -/
theorem kato_scale (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {c : ℝ≥0} (hc : 0 < c) (z x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0,
      pcafClock ν ω (c ^ 2 * t) = pcafClock (GMCTilings.scaleMeasure z c ν) (GMCTilings.scalePath z c ω) t :=
  pcafClock_scale hd (pcafBMFacts hd) hν hc z x

/-- **Theorem L2.10(h), time reversal**, unconditional. -/
theorem kato_reversal (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (T : ℝ≥0) :
    ∀ᵐ x ∂(volume : Measure (Euc d)), ∀ᵐ ω ∂(bm x), ∀ s ≤ T,
      pcafClock ν ω T - pcafClock ν ω (T - s) = pcafClock ν (PCAF.revPath T ω) s :=
  pcafClock_reversal hd (pcafBMFacts hd) hν T

end LBMHigherDim
