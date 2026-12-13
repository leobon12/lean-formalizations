import HigherDimLQGMetric.Proper.Proper
import HigherDimLQGMetric.Sec10.Lemma101

/-!
# Packet CR-A1: properness and geodesics of strong metrics for every `0 < Q` (every `d ≥ 2`)

CD Proposition 1.1 / [CD] §2 uses properness and existence of geodesics of `(ℝ^d, D_h)` for the subcritical **and** the
critical metric. The subcritical Lean statements (`ConformalDimension.strong_proper`, `strong_geodesic`,
`ConformalDimension/Inputs/Proper.lean`; their `d = 2` copies `ConformalDimension.Dim2.lemma27_proper`,
`Dim2.lemma27_geodesic`, `Inputs/Dim2/Proper.lean`; HDM's `HigherDimLQGMetric.lemma27_proper`, `lemma27_geodesic`,
`HigherDimLQGMetric/Proper/Proper.lean:27, 90`) assume `√(2d) < Q`, but their proofs use only `0 < Q`
(`have hQ0 : 0 < Q := …` is the only use), which they pass to `HigherDimLQGMetric.proper_exists_high_sphere`
(`HigherDimLQGMetric/Proper/HighSphere.lean:84`, hypotheses `2 ≤ d`, `0 < ξ`, `0 < Q`).

This file re-runs that short proof under `0 < Q` (ruling CR4, packet CR-A; the originals are never edited):
* `sharpWeak_proper_of_pos`, `sharpWeak_geodesic_of_pos`: sharp weak metrics, `d ≥ 2`, `0 < ξ`, `0 < Q`;
* `strong_proper_of_pos`, `strong_geodesic_of_pos`, `strong_proper_geodesic_of_pos`: strong metrics (via
  `HigherDimLQGMetric.lemma101`, strong ⇒ sharp weak for `d ≥ 2`);
* the critical instances `strong_proper_crit`, `strong_geodesic_crit` (`Q = √(2d)`), and
  `ae_isLength_properSpace_of_pos`, the relaxation (`0 < γ`, in particular `γ = √(2d)`) of
  `ConformalDimension.ae_isLength_properSpace` (`Main/Theorem12Assembly.lean`): a strong metric at `(ξ, d/γ + γ/2)` is
  a.s. a proper length metric.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CriticalCase.CD

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-- **Properness for `0 < Q`** ([S] Lemma 2.7 with the hypothesis relaxed): for `d ≥ 2`, `ξ > 0`, `Q > 0` and a sharp
weak metric, `(ℝ^d, D_h)` is almost surely proper for every whole-space LGF `h`. The proof of
`ConformalDimension.Dim2.lemma27_proper`, which used `√(2d) < Q` only to get `0 < Q`. -/
theorem sharpWeak_proper_of_pos (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ0 : 0 < Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space := by
  let δ : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k
  have hδ : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
  have hchoice : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ ∀ v : Rd d, ‖v‖ = t * R →
        ((k : ℝ) + 1) * sNorm ξ Q (h ω) R 0 < (D (h ω)).1 (0, v)} <
          ENNReal.ofReal (δ k) := by
    intro k
    obtain ⟨t, _, ht, hbound⟩ := proper_exists_high_sphere hd hξ hQ0 hD P h hh ((k : ℝ) + 1) (δ k) (hδ k) 0
    exact ⟨t, ht, hbound⟩
  let t : ℕ → ℝ := fun k => (hchoice k).choose
  let Bad : ℕ → Set Ω := fun k =>
    {ω | ¬ ∀ v : Rd d, ‖v‖ = t k →
      ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0 < (D (h ω)).1 (0, v)}
  have hbad : ∀ k, P (Bad k) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hbound := (hchoice k).choose_spec.2 1 one_pos
    have heq : P (Bad k) =
        P {ω | ¬ ∀ v : Rd d, ‖v‖ = t k * 1 →
          ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0 < (D (h ω)).1 (0, v)} := by
      simp only [Bad, mul_one]
    rw [heq]
    have hreal : ENNReal.ofReal (δ k) = (1 / 2 : ℝ≥0∞) ^ k := by
      change ENNReal.ofReal (((1 : ℝ) / 2) ^ k) = (1 / 2 : ℝ≥0∞) ^ k
      rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 : ℝ) / 2)]
      congr 1
      norm_num [ENNReal.ofReal_div_of_pos]
    exact (hbound.le).trans_eq hreal
  have hsum : (∑' k, P (Bad k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hae := ae_eventually_notMem hsum
  have hlen := hD.length P h hh.isLGFPlusCont
  filter_upwards [hae, hlen] with ω hω hL
  apply properSpace_of_sphere_growth (D (h ω)) hL
  intro M
  have hc : 0 < sNorm ξ Q (h ω) 1 0 := proper_sNorm_pos ξ Q (h ω) one_pos
  have hshift : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiverge : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hc hshift
  have hlarge : ∀ᶠ k : ℕ in atTop, M < ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0 :=
    hdiverge.eventually_gt_atTop M
  obtain ⟨k, hkbad, hklarge⟩ := (hω.and hlarge).exists
  have htk : 0 < t k := (hchoice k).choose_spec.1
  refine ⟨t k, htk, fun v hv => ?_⟩
  have hgood : ((k : ℝ) + 1) * sNorm ξ Q (h ω) 1 0 < (D (h ω)).1 (0, v) := by
    have := hkbad
    simp only [Bad, Set.mem_ofPred_eq, not_not] at this
    exact this v hv
  exact hklarge.trans hgood

/-- **Geodesics for `0 < Q`**: for `d ≥ 2`, `ξ > 0`, `Q > 0` and a sharp weak metric, almost surely any two points are
joined by a geodesic (proper length space, `ContMetric.exists_geodesic`). -/
theorem sharpWeak_geodesic_of_pos (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ0 : 0 < Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ),
      γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T := by
  filter_upwards [sharpWeak_proper_of_pos hd hξ hQ0 hD P h hh, hD.length P h hh.isLGFPlusCont]
    with ω hproper hL x y
  obtain ⟨γ, hγ⟩ := @ContMetric.exists_geodesic d (D (h ω)) hL hproper x y
  exact ⟨γ, _, hγ.1, hγ.2.1, hγ.2.2.1⟩

/-- **Properness of strong metrics for `0 < Q`** (CD Proposition 1.1 at `a ≥ 0`): for `d ≥ 2`, `ξ > 0`, `Q > 0` and a
strong metric, `(ℝ^d, D_h)` is almost surely proper for every whole-space LGF `h`. -/
theorem strong_proper_of_pos (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ0 : 0 < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space :=
  sharpWeak_proper_of_pos hd hξ hQ0 (lemma101 hd hξ hD) P h hh

/-- **Geodesics of strong metrics for `0 < Q`**: for `d ≥ 2`, `ξ > 0`, `Q > 0` and a strong metric, almost surely any
two points are joined by a geodesic, for every whole-space LGF `h`. -/
theorem strong_geodesic_of_pos (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ0 : 0 < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ),
      γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T :=
  sharpWeak_geodesic_of_pos hd hξ hQ0 (lemma101 hd hξ hD) P h hh

/-- Properness and geodesics together, for `0 < Q` (the relaxed `ConformalDimension.strong_proper_geodesic`). -/
theorem strong_proper_geodesic_of_pos (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ0 : 0 < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space ∧ ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ),
      γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T := by
  filter_upwards [strong_proper_of_pos hd hξ hQ0 hD P h hh, strong_geodesic_of_pos hd hξ hQ0 hD P h hh]
    with ω h₁ h₂
  exact ⟨h₁, h₂⟩

/-- `0 < √(2d)` for `d ≥ 2`. -/
theorem sqrt_two_mul_pos (hd : 2 ≤ d) : 0 < Real.sqrt (2 * (d : ℝ)) := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.2 (by linarith)

/-- **Properness at the critical point** `Q = √(2d)`: a strong metric at `(ξ, √(2d))`, `ξ > 0`, `d ≥ 2`, is a.s. proper
for every whole-space LGF. -/
theorem strong_proper_crit (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space :=
  strong_proper_of_pos hd hξ (sqrt_two_mul_pos hd) hD P h hh

/-- **Geodesics at the critical point** `Q = √(2d)`. -/
theorem strong_geodesic_crit (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ),
      γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T :=
  strong_geodesic_of_pos hd hξ (sqrt_two_mul_pos hd) hD P h hh

/-- **(SH) for every `γ > 0`**, in particular at the critical point `γ = √(2d)`: the relaxation of
`ConformalDimension.ae_isLength_properSpace` (`Main/Theorem12Assembly.lean`, which assumes `γ < √(2d)`). For `d ≥ 2`,
`γ > 0`, `ξ > 0` and a strong metric at `(ξ, d/γ + γ/2)` (`= √(2d)` when `γ = √(2d)`), almost surely `D_h` is a length
metric (property (I)) and `(ℝ^d, D_h)` is proper. Only `0 < d/γ + γ/2` is used. -/
theorem ae_isLength_properSpace_of_pos (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, (D (h ω)).IsLength ∧ ProperSpace (D (h ω)).Space := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hQ0 : 0 < (d : ℝ) / γ + γ / 2 := by positivity
  filter_upwards [hD.length P h hh.isLGFPlusCont, strong_proper_of_pos hd hξ hQ0 hD P h hh] with ω h₁ h₂
  exact ⟨h₁, h₂⟩

end CriticalCase.CD
