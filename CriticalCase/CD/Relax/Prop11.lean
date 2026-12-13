import CriticalCase.CD.Relax.Proper
import ConformalDimension.Inputs.MetricTails
import ConformalDimension.Covariant.Consequences
import HigherDimLQGMetric.Proper.Scale
import HigherDimLQGMetric.Metric.WeylAxioms
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Packet CR-A: Proposition 1.1 at `Q = √(2d)` (tails, moments, properness, geodesics, covariant version)

Plan `planning/PACKETS-CD.md` card CR-A; graph `planning/graph/CD/DEPGRAPH.md` (GRAPH_VERSION 4), slice S1 (CD
l. 58–119, §10 l. 1554–1716) and S2 (l. 166–170). Every node of the card has one theorem here, named after the node
(`cd.prop.1.1#moments-d2` ↦ `cd_prop_1_1_moments_d2`), stating its contract `<node>@crit-1` at `γ = Q = √(2d)`, `a = 0`.

Route (blueprint `CD-A.md` §1, SIMPLER S-A2; ruling CR13(b)):
* the moment inputs ([3, L2.1], [10, L13.2], [11, P3.2] and the buffer property of [11]) are discharged by
  `ConformalDimension.strong_metricTails_of_nonneg` (every `ξ > 0`, `Q ≥ 0`) and its moment corollaries;
* Proposition 10.2 is applied only with `C = 1` (CD l. 1713–1715) and is realized by CDL's a.e.-constant covariant
  version (`ConformalDimension.Covariant.covVersion`, PD3); the essential supremum `q_h` of (10.6) is defined here
  (`qEss`) and shown to coincide with `D_h` a.s. and to satisfy (10.7) pathwise;
* properness and geodesics from `CriticalCase.CD.strong_proper_crit`, `strong_geodesic_crit` (`Relax/Proper.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.CD

open ConformalDimension HigherDimLQGMetric
open ConformalDimension.Covariant (IsCovariantVersion rescMetric covVersion goodSet)
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ## The headline -/

/-- **CR-A headline** (Proposition 1.1 package at criticality): tails (hence moments), (SH) for every whole-space LGF,
and a covariant version (Proposition 10.2 with `C = 1`). -/
theorem prop11_crit (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    MetricTails d ξ (Real.sqrt (2 * d)) D ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsWholeSpaceLGF h P → ∀ᵐ ω ∂P, (D (h ω)).IsLength ∧ ProperSpace (D (h ω)).Space) ∧
      ∃ L : DistRd d → ContMetric d, Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L := by
  refine ⟨strong_metricTails_of_nonneg hd hξ (Real.sqrt_nonneg _) hD, ?_,
    Covariant.exists_covariantVersion hD⟩
  intro Ω _ P _ h hh
  filter_upwards [hD.length P h hh.isLGFPlusCont, strong_proper_crit hd hξ hD P h hh] with ω h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ## Parameters: (1.2) and (1.5) at `a = 0` -/

/-- `d/√(2d) + √(2d)/2 = √(2d)` for `d ≥ 1`. -/
theorem div_sqrt_add_half (hd : 1 ≤ d) :
    (d : ℝ) / Real.sqrt (2 * d) + Real.sqrt (2 * d) / 2 = Real.sqrt (2 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (2 * (d : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
  rw [div_add_div _ _ hs.ne' two_ne_zero, div_eq_iff (by positivity)]
  nlinarith [hsq]

/-- **`cd.eq.1.2`** (CD l. 61–65, (1.2) at `γ = γ_c`): with `γ = √(2d)`, `Q = d/γ + γ/2 = √(2d)`, `a = Q − γ = 0`,
and `s = γ/ξ = √(2d)/ξ` (`γ > 0`). -/
theorem cd_eq_1_2 (hd : 2 ≤ d) (ξ : ℝ) :
    let γ := Real.sqrt (2 * d)
    0 < γ ∧ (d : ℝ) / γ + γ / 2 = Real.sqrt (2 * d) ∧ ((d : ℝ) / γ + γ / 2) - γ = 0 ∧
      γ / ξ = Real.sqrt (2 * d) / ξ := by
  intro γ
  have h1 := div_sqrt_add_half (d := d) (by omega)
  exact ⟨sqrt_two_mul_pos hd, h1, by simp only [γ, h1, sub_self], rfl⟩

/-- `λ_a(p) = √(a² + 2p) − a` (CD (1.5)). -/
def lambdaA (a p : ℝ) : ℝ := Real.sqrt (a ^ 2 + 2 * p) - a

/-- **`cd.eq.1.5`** (CD l. 153–155, at `a = 0`): `λ₀(p) = √(2p)`, `λ₀(d) = √(2d) = γ`, and `λ₀(p)/ξ > s = √(2d)/ξ`
for every `p > d`. -/
theorem cd_eq_1_5 (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ p : ℝ, lambdaA 0 p = Real.sqrt (2 * p)) ∧ lambdaA 0 d = Real.sqrt (2 * d) ∧
      ∀ p : ℝ, (d : ℝ) < p → Real.sqrt (2 * d) / ξ < lambdaA 0 p / ξ := by
  have hlam : ∀ p : ℝ, lambdaA 0 p = Real.sqrt (2 * p) := fun p => by
    simp [lambdaA]
  refine ⟨hlam, hlam d, fun p hp => ?_⟩
  rw [hlam p]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith) (by linarith)) hξ

/-! ## The moment package (Proposition 1.1 (iii)) -/

/-- Every negative moment of the normalized across distance, uniformly in the field, the center and the scale. -/
def NegMomentsAcross (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d,
      ∫⁻ ω, (ENNReal.ofReal (sNorm ξ Q (h ω) r z) /
        acrossDist (D (h ω)) z (a * r) (b * r)) ^ p ∂P ≤ ENNReal.ofReal C

/-- Every positive moment of the normalized local crossing cost (internal to `z + rU`), uniformly. -/
def PosMomentsCross (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ U K₁ K₂ : Set (Rd d), IsOpen U → IsConnected U → IsCompact K₁ → IsConnected K₁ → K₁.Nontrivial →
    IsCompact K₂ → IsConnected K₂ → K₂.Nontrivial → K₁ ⊆ U → K₂ ⊆ U → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d,
      ∫⁻ ω, (setDistIn (D (h ω)) (affineSet r z U) (affineSet r z K₁) (affineSet r z K₂) /
        ENNReal.ofReal (sNorm ξ Q (h ω) r z)) ^ p ∂P ≤ ENNReal.ofReal C

/-- Every positive moment of the normalized connection cost `aroundDist`, uniformly. -/
def PosMomentsAround (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d,
      ∫⁻ ω, (aroundDist (D (h ω)) z (a * r) (b * r) /
        ENNReal.ofReal (sNorm ξ Q (h ω) r z)) ^ p ∂P ≤ ENNReal.ofReal C

/-- The three moment families of Proposition 1.1 (iii), uniform in the field, the center and the scale: every negative
moment of the normalized across distance, every positive moment of the normalized (internal) crossing cost and of the
normalized connection cost (`aroundDist`), normalization `𝔰_r(z) = r^{ξQ} e^{ξ h_r(z)}`. -/
def Prop11Moments (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  NegMomentsAcross d ξ Q D ∧ PosMomentsCross d ξ Q D ∧ PosMomentsAround d ξ Q D

/-- The tails give the moment package (CDL Lemma 2.2: `MetricTails.across_negMoment`, `cross_moment`,
`around_moment`). -/
theorem prop11Moments_of_tails {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hT : MetricTails d ξ Q D) :
    Prop11Moments d ξ Q D :=
  ⟨fun _ _ ha hab _ hp => hT.across_negMoment ha hab hp,
    fun _ _ _ hU hUc hK₁ hK₁c hK₁n hK₂ hK₂c hK₂n h₁ h₂ _ hp =>
      hT.cross_moment hU hUc hK₁ hK₁c hK₁n hK₂ hK₂c hK₂n h₁ h₂ hp,
    fun _ _ ha hab _ hp => hT.around_moment ha hab hp⟩

/-- The critical tails (`strong_metricTails_of_nonneg` at `Q = √(2d) ≥ 0`). -/
theorem metricTails_crit (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) : MetricTails d ξ (Real.sqrt (2 * d)) D :=
  strong_metricTails_of_nonneg hd hξ (Real.sqrt_nonneg _) hD

/-- **`ext.DG21top.lem2.1`** (CD l. 108–109, "both tails" in `d = 2`; ruling CR13(b)): for every strong metric at
`(ξ, Q = √(2·2) = 2)`, `ξ > 0`, the lower tail of the normalized across distance and the upper tails of the normalized
crossing and connection costs are superpolynomial (uniform in the field, `z`, `r`), so every negative resp. positive
moment is finite. The connection cost `aroundDist` joins any two annular crossings (`cd_prop_1_1_separator_connection`).
-/
theorem ext_DG21top_lem2_1 (hd2 : d = 2) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    MetricTails d ξ (Real.sqrt (2 * d)) D ∧ Prop11Moments d ξ (Real.sqrt (2 * d)) D := by
  have hT := metricTails_crit (by omega) hξ hD
  exact ⟨hT, prop11Moments_of_tails hT⟩

/-- **`ext.PQM.lem13.2`** (CD l. 109–110; ruling CR13(b)): in `d ≥ 3`, for every strong metric at `(ξ, √(2d))`, every
negative moment of the normalized `D_h`-distance across a fixed annulus is finite, uniformly in the field, `z`, `r`. -/
theorem ext_PQM_lem13_2 (hd3 : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d,
      ∫⁻ ω, (ENNReal.ofReal (sNorm ξ (Real.sqrt (2 * d)) (h ω) r z) /
        acrossDist (D (h ω)) z (a * r) (b * r)) ^ p ∂P ≤ ENNReal.ofReal C :=
  (metricTails_crit (by omega) hξ hD).across_negMoment ha hab hp

/-- **`ext.CRITHD.prop3.2`** (CD l. 110–112; ruling CR13(b)), in the form the libraries prove: in `d ≥ 3`, for every
strong metric at `(ξ, √(2d))`, the normalized local crossing cost (crossing of `z + rU` between `z + rK₁` and `z + rK₂`)
and the normalized connection cost of the annulus (`aroundDist`, the replacement of the separator's intrinsic diameter)
exceed `A` with probability at most `C A^{-p}`, for every `p`, uniformly in the field, `z`, `r`. (With `A = e^u` this is
`C e^{-pu}` for every `p`: weaker than the cited `C exp(-c u²/log u)`, and all that `#positive-moments-from-tail`
consumes; see GCR-A2 in the report.) -/
theorem ext_CRITHD_prop3_2 (hd3 : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    (∀ U K₁ K₂ : Set (Rd d), IsOpen U → IsConnected U → IsCompact K₁ → IsConnected K₁ → K₁.Nontrivial →
      IsCompact K₂ → IsConnected K₂ → K₂.Nontrivial → K₁ ⊆ U → K₂ ⊆ U → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ A : ℝ, 1 ≤ A →
        P {ω | ENNReal.ofReal (A * sNorm ξ (Real.sqrt (2 * d)) (h ω) r z) <
          setDistIn (D (h ω)) (affineSet r z U) (affineSet r z K₁) (affineSet r z K₂)} ≤
          ENNReal.ofReal (C * A ^ (-p))) ∧
    (∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ A : ℝ, 1 ≤ A →
        P {ω | ENNReal.ofReal (A * sNorm ξ (Real.sqrt (2 * d)) (h ω) r z) <
          aroundDist (D (h ω)) z (a * r) (b * r)} ≤ ENNReal.ofReal (C * A ^ (-p))) := by
  have hT := metricTails_crit (by omega) hξ hD
  exact ⟨hT.cross_upper, hT.around_upper⟩

/-- **`ext.CRITHD.separator-tile-buffers`** (CD l. 112–113), in the form of the library route: the connection cost of an
annulus is realized by paths inside the annulus, i.e. it depends only on the internal metric of the (open) annulus
`A_{a,b}(z)`; two metrics with the same internal metric there have the same connection cost. (The separator of [11]
and its tile buffers are replaced by `aroundDist`, whose connecting paths lie in the annulus by definition.) -/
theorem ext_CRITHD_separator_tile_buffers (D D' : ContMetric d) (z : Rd d) (a b : ℝ)
    (hDD' : ∀ u v : Rd d, D.internal (ann z a b) u v = D'.internal (ann z a b) u v) :
    aroundDist D z a b = aroundDist D' z a b := by
  simp only [aroundDist, hDD']

/-- **`cd.prop.1.1#positive-moments-from-tail`** (CD l. 110–112): in `d ≥ 3`, the superpolynomial tails of
`ext_CRITHD_prop3_2` give every positive moment of the normalized crossing cost and connection cost. -/
theorem cd_prop_1_1_positive_moments_from_tail (hd3 : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    PosMomentsCross d ξ (Real.sqrt (2 * d)) D ∧ PosMomentsAround d ξ (Real.sqrt (2 * d)) D := by
  have hT := metricTails_crit (by omega) hξ hD
  exact (prop11Moments_of_tails hT).2

/-- **`cd.prop.1.1#separator-connection`** (CD l. 112–114), deterministic: any two crossings `P₁`, `P₂` of the annulus
`A_{a,b}(z)` are joined inside the annulus at cost at most the connection cost: for every `M > aroundDist D z a b` there
are interior points `P₁ s`, `P₂ t` with `D(P₁ s, P₂ t; A_{a,b}(z)) < M`. -/
theorem cd_prop_1_1_separator_connection (D : ContMetric d) {z : Rd d} {a b : ℝ} {P₁ P₂ : ℝ → Rd d}
    (h₁ : IsShellCrossing z a b P₁) (h₂ : IsShellCrossing z a b P₂) {M : ℝ≥0∞}
    (hM : aroundDist D z a b < M) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, D.internal (ann z a b) (P₁ s) (P₂ t) < M := by
  have hle : (⨅ (s ∈ Ioo (0 : ℝ) 1) (t ∈ Ioo (0 : ℝ) 1), D.internal (ann z a b) (P₁ s) (P₂ t)) ≤
      aroundDist D z a b := by
    unfold aroundDist
    exact le_iSup_of_le P₁ (le_iSup_of_le P₂ (le_iSup_of_le h₁ (le_iSup_of_le h₂ le_rfl)))
  have hlt := hle.trans_lt hM
  simp only [iInf_lt_iff] at hlt
  obtain ⟨s, hs, t, ht, hst⟩ := hlt
  exact ⟨s, hs, t, ht, hst⟩

/-- **`cd.prop.1.1#moments-d2`** (CD l. 108–109): in `d = 2`, the moment package at `(ξ, √(2d) = 2)`. -/
theorem cd_prop_1_1_moments_d2 (hd2 : d = 2) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) : Prop11Moments d ξ (Real.sqrt (2 * d)) D :=
  (ext_DG21top_lem2_1 hd2 hξ hD).2

/-- **`cd.prop.1.1#moments-dge3`** (CD l. 109–115): in `d ≥ 3`, the moment package at `(ξ, √(2d))`. -/
theorem cd_prop_1_1_moments_dge3 (hd3 : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) : Prop11Moments d ξ (Real.sqrt (2 * d)) D :=
  ⟨fun _ _ ha hab _ hp => ext_PQM_lem13_2 hd3 hξ hD ha hab hp,
    cd_prop_1_1_positive_moments_from_tail hd3 hξ hD⟩

/-! ## Definition (10.2) and the fixed-rescaling identity -/

/-- **(10.2)**: `D^ℓ_h(x, y) := ℓ^{-ξQ} D_{h(·/ℓ)}(ℓx, ℓy)`. -/
def rescD (ξ Q : ℝ) (D : DistRd d → ContMetric d) (l : ℝ) (h : DistRd d) (x y : Rd d) : ℝ :=
  l ^ (-(ξ * Q)) * (D (affineComp l⁻¹ 0 h)).1 (l • x, l • y)

/-- **`cd.def.10.2`** (CD l. 1554–1556): the defining formula of `D^ℓ_h` at `Q = √(2d)`. -/
theorem cd_def_10_2 (ξ : ℝ) (D : DistRd d → ContMetric d) (l : ℝ) (h : DistRd d) (x y : Rd d) :
    rescD ξ (Real.sqrt (2 * d)) D l h x y =
      l ^ (-(ξ * Real.sqrt (2 * d))) * (D (affineComp l⁻¹ 0 h)).1 (l • x, l • y) := rfl

/-- `D^ℓ_h` is CDL's rescaled metric `R_h(log ℓ, 0)`. -/
theorem rescD_eq_rescMetric (ξ Q : ℝ) (D : DistRd d → ContMetric d) {l : ℝ} (hl : 0 < l) (h : DistRd d)
    (x y : Rd d) : rescD ξ Q D l h x y = (rescMetric ξ Q D h (Real.log l, 0)).1 (x, y) := by
  rw [rescD, Covariant.rescMetric_apply]
  simp only [Covariant.dilField, add_zero, addConst_zero, Real.exp_neg, Real.exp_log hl]
  rw [Real.rpow_def_of_pos hl, show Real.log l * -(ξ * Q) = -(ξ * (Q * Real.log l)) by ring, Real.exp_neg]

/-- **`cd.prop.1.1#fixed-rescaling-identity`** (CD l. 1713–1715, l. 119): for a strong metric at `(ξ, √(2d))` and each
fixed `ℓ > 0`, almost surely `D^ℓ_h = D_h` on all pairs, for every LGF-plus-continuous input `h`; i.e. (10.3) holds with
`C = 1` (exact covariance at each fixed dilation plus constant Weyl scaling). -/
theorem cd_prop_1_1_fixed_rescaling_identity {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) {l : ℝ} (hl : 0 < l)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, rescD ξ (Real.sqrt (2 * d)) D l (h ω) x y = (D (h ω)).1 (x, y) := by
  filter_upwards [Covariant.ae_rescMetric_eq hD P hh (Real.log l, 0)] with ω hω x y
  rw [rescD_eq_rescMetric _ _ _ hl, hω]

/-! ## Proposition 10.2 with `C = 1` -/

/-- The essential supremum (10.6): `q_g(x, y) := ess sup_{(s, c)} e^{-ξ(Qs + c)} D_{g(e^{-s}·) + c}(e^s x, e^s y)`,
over Lebesgue measure on `ℝ²` (equivalent to Haar measure `dℓ/ℓ dc` with `ℓ = e^s`). -/
def qEss (ξ Q : ℝ) (D : DistRd d → ContMetric d) (g : DistRd d) (x y : Rd d) : ℝ≥0∞ :=
  essSup (fun p : ℝ × ℝ => ENNReal.ofReal ((rescMetric ξ Q D g p).1 (x, y))) volume

/-- The essential-supremum bound behind (10.6) (deterministic): if a.e. rescaled metric lies between `C⁻¹ D_g` and
`C D_g` on all pairs, then so does `q_g`. -/
theorem qEss_mem_Icc_of_ae {ξ Q C : ℝ} {D : DistRd d → ContMetric d} {g : DistRd d}
    (hC : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ x y : Rd d,
      C⁻¹ * (D g).1 (x, y) ≤ (rescMetric ξ Q D g p).1 (x, y) ∧
        (rescMetric ξ Q D g p).1 (x, y) ≤ C * (D g).1 (x, y)) (x y : Rd d) :
    ENNReal.ofReal (C⁻¹ * (D g).1 (x, y)) ≤ qEss ξ Q D g x y ∧
      qEss ξ Q D g x y ≤ ENNReal.ofReal (C * (D g).1 (x, y)) := by
  constructor
  · have h0 : (volume : Measure (ℝ × ℝ)) ≠ 0 := NeZero.ne _
    calc ENNReal.ofReal (C⁻¹ * (D g).1 (x, y))
        = essSup (fun _ : ℝ × ℝ => ENNReal.ofReal (C⁻¹ * (D g).1 (x, y))) volume :=
          (essSup_const _ h0).symm
      _ ≤ qEss ξ Q D g x y :=
          essSup_mono_ae (hC.mono fun p hp => ENNReal.ofReal_le_ofReal (hp x y).1)
  · refine essSup_le_of_ae_le _ ?_
    exact hC.mono fun p hp => ENNReal.ofReal_le_ofReal (hp x y).2

/-- **`cd.prop.10.2#eq10.6`** (CD l. 1651–1660, at `C = 1`): for a strong metric at `(ξ, √(2d))` and every
LGF-plus-continuous input, almost surely `C⁻¹ D_h ≤ q_h ≤ C D_h` on all pairs with `C = 1`, i.e. `q_h = D_h`
(a continuous metric). -/
theorem cd_prop_10_2_eq10_6 {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, qEss ξ (Real.sqrt (2 * d)) D (h ω) x y = ENNReal.ofReal ((D (h ω)).1 (x, y)) := by
  filter_upwards [Covariant.ae_ae_rescMetric_eq hD P hh] with ω hω x y
  have hC : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ x y : Rd d,
      (1 : ℝ)⁻¹ * (D (h ω)).1 (x, y) ≤ (rescMetric ξ (Real.sqrt (2 * d)) D (h ω) p).1 (x, y) ∧
        (rescMetric ξ (Real.sqrt (2 * d)) D (h ω) p).1 (x, y) ≤ 1 * (D (h ω)).1 (x, y) :=
    hω.mono fun p hp x y => by rw [hp]; simp
  have := qEss_mem_Icc_of_ae hC x y
  simp only [inv_one, one_mul] at this
  exact le_antisymm this.2 this.1

/-- **`cd.prop.10.2#eq10.7`** (CD l. 1661–1663): pathwise, for every distribution `g`, simultaneously for all `t > 0`,
`b ∈ ℝ` and all `x, y`: `q_{g(t·)+b}(x, y) = t^{-ξQ} e^{ξb} q_g(tx, ty)` (Haar invariance of the essential supremum). -/
theorem cd_prop_10_2_eq10_7 (ξ : ℝ) (D : DistRd d → ContMetric d) (g : DistRd d) {t : ℝ} (ht : 0 < t) (b : ℝ)
    (x y : Rd d) :
    qEss ξ (Real.sqrt (2 * d)) D (addConst (affineComp t 0 g) b) x y =
      ENNReal.ofReal (t ^ (-(ξ * Real.sqrt (2 * d))) * Real.exp (ξ * b)) *
        qEss ξ (Real.sqrt (2 * d)) D g (t • x) (t • y) := by
  set Q := Real.sqrt (2 * d)
  set c := t ^ (-(ξ * Q)) * Real.exp (ξ * b)
  have hc : 0 ≤ c := (Covariant.covFactor_pos ξ Q ht b).le
  set v : ℝ × ℝ := (-Real.log t, b)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((rescMetric ξ Q D g p).1 (t • x, t • y))
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal ((rescMetric ξ Q D (addConst (affineComp t 0 g) b) p).1 (x, y)) =
      ENNReal.ofReal c * F (p + v) := by
    intro p
    rw [Covariant.rescMetric_dilate ξ Q D g ht b p, ContMetric.smul_apply, ContMetric.affine_apply,
      ENNReal.ofReal_mul hc]
    simp only [add_zero, F]
    rfl
  unfold qEss
  simp_rw [hpt]
  rw [ENNReal.essSup_const_mul]
  congr 1
  have hemb : MeasurableEmbedding fun p : ℝ × ℝ => p + v := (Homeomorph.addRight v).measurableEmbedding
  have hmap : Measure.map (fun p : ℝ × ℝ => p + v) (volume : Measure (ℝ × ℝ)) = volume :=
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) v).map_eq
  have := hemb.essSup_map_measure (g := F) (μ := (volume : Measure (ℝ × ℝ)))
  rw [hmap] at this
  exact this.symm


/-- Pathwise covariance of the constructed version on its good set (CDL `covVersion_dilate`), pointwise form. -/
theorem covVersion_apply_dilate {ξ Q : ℝ} {D : DistRd d → ContMetric d} {g : DistRd d}
    (hg : g ∈ goodSet ξ Q D) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    addConst (affineComp t 0 g) b ∈ goodSet ξ Q D ∧ ∀ x y : Rd d,
      (covVersion ξ Q D (addConst (affineComp t 0 g) b)).1 (x, y) =
        t ^ (-(ξ * Q)) * Real.exp (ξ * b) * (covVersion ξ Q D g).1 (t • x, t • y) := by
  obtain ⟨hmem, heq⟩ := Covariant.covVersion_dilate hg ht b
  refine ⟨hmem, fun x y => ?_⟩
  rw [heq, ContMetric.smul_apply, ContMetric.affine_apply]
  simp only [add_zero]

/-- **`cd.prop.10.2#c-equals-one`** (CD l. 1706–1707): for a strong metric at `(ξ, √(2d))`, (10.3) holds with `C = 1`
(`D^ℓ_h = D_h` a.s. for each fixed `ℓ`), and then, for every LGF-plus-continuous input, almost surely `q_h = L_h = D_h`
(`L = covVersion`, the a.e.-constant version), while (10.7) holds for `q` pathwise and for `L` simultaneously on the
whole orbit of every good `g` (and a.s. `h` is good). -/
theorem cd_prop_10_2_c_equals_one {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    (∀ l : ℝ, 0 < l → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ x y : Rd d, rescD ξ (Real.sqrt (2 * d)) D l (h ω) x y = (D (h ω)).1 (x, y)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsLGFPlusCont h P → ∀ᵐ ω ∂P, h ω ∈ goodSet ξ (Real.sqrt (2 * d)) D ∧
        covVersion ξ (Real.sqrt (2 * d)) D (h ω) = D (h ω) ∧
        ∀ x y : Rd d, qEss ξ (Real.sqrt (2 * d)) D (h ω) x y =
          ENNReal.ofReal ((covVersion ξ (Real.sqrt (2 * d)) D (h ω)).1 (x, y))) ∧
    (∀ (g : DistRd d) (t : ℝ), 0 < t → ∀ (b : ℝ) (x y : Rd d),
      qEss ξ (Real.sqrt (2 * d)) D (addConst (affineComp t 0 g) b) x y =
        ENNReal.ofReal (t ^ (-(ξ * Real.sqrt (2 * d))) * Real.exp (ξ * b)) *
          qEss ξ (Real.sqrt (2 * d)) D g (t • x) (t • y)) ∧
    (∀ g ∈ goodSet ξ (Real.sqrt (2 * d)) D, ∀ t : ℝ, 0 < t → ∀ b : ℝ,
      addConst (affineComp t 0 g) b ∈ goodSet ξ (Real.sqrt (2 * d)) D ∧ ∀ x y : Rd d,
        (covVersion ξ (Real.sqrt (2 * d)) D (addConst (affineComp t 0 g) b)).1 (x, y) =
          t ^ (-(ξ * Real.sqrt (2 * d))) * Real.exp (ξ * b) *
            (covVersion ξ (Real.sqrt (2 * d)) D g).1 (t • x, t • y)) := by
  refine ⟨fun l hl Ω _ P _ h hh => cd_prop_1_1_fixed_rescaling_identity hD hl P hh, ?_,
    fun g t ht b x y => cd_prop_10_2_eq10_7 ξ D g ht b x y,
    fun g hg t ht b => covVersion_apply_dilate hg ht b⟩
  intro Ω _ P _ h hh
  filter_upwards [Covariant.ae_mem_goodSet_and_covVersion_eq hD P hh, cd_prop_10_2_eq10_6 hD P hh]
    with ω hω hq
  refine ⟨hω.1, hω.2, fun x y => ?_⟩
  rw [hq, hω.2]

/-- **`cd.prop.10.2#induced-length-metric`** (CD l. 1665–1669, at `C = 1`): with `L = covVersion`, for every
LGF-plus-continuous input, almost surely `L_h` is a length metric whose induced length metric (internal metric of
`ℝ^d`) is `q_h`, and `C⁻¹ D_h ≤ q_h ≤ L_h ≤ C D_h` on all pairs with `C = 1`; `L` satisfies (10.7) simultaneously on
the orbit of every good `g` (`cd_prop_10_2_c_equals_one`). -/
theorem cd_prop_10_2_induced_length_metric {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, (covVersion ξ (Real.sqrt (2 * d)) D (h ω)).IsLength ∧
      (∀ x y : Rd d, (covVersion ξ (Real.sqrt (2 * d)) D (h ω)).internal univ x y =
        qEss ξ (Real.sqrt (2 * d)) D (h ω) x y) ∧
      ∀ x y : Rd d, ENNReal.ofReal ((D (h ω)).1 (x, y)) ≤ qEss ξ (Real.sqrt (2 * d)) D (h ω) x y ∧
        qEss ξ (Real.sqrt (2 * d)) D (h ω) x y ≤
          ENNReal.ofReal ((covVersion ξ (Real.sqrt (2 * d)) D (h ω)).1 (x, y)) ∧
        (covVersion ξ (Real.sqrt (2 * d)) D (h ω)).1 (x, y) ≤ (D (h ω)).1 (x, y) := by
  filter_upwards [(cd_prop_10_2_c_equals_one hD).2.1 P h hh, hD.length P h hh] with ω hω hlen
  obtain ⟨-, hL, hq⟩ := hω
  have hlenL : (covVersion ξ (Real.sqrt (2 * d)) D (h ω)).IsLength := by rw [hL]; exact hlen
  refine ⟨hlenL, fun x y => ?_, fun x y => ?_⟩
  · rw [ContMetric.internal_univ_of_isLength _ hlenL, hq]
  · rw [hq, hL]
    exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- **`cd.prop.1.1#simultaneous-covariance`** (CD l. 118–119): Proposition 10.2 with `C = 1` (premise discharged by
`cd_prop_1_1_fixed_rescaling_identity`) gives a covariant version `L` of the critical metric: measurable, `L_h = D_h`
a.s. for every LGF-plus-continuous input, and exactly covariant on an orbit-invariant full-measure set; in particular,
a.s. simultaneously for all `t > 0`, `b`: `L_{h(t·)+b}(x, y) = t^{-ξQ} e^{ξb} D_h(tx, ty)`. -/
theorem cd_prop_1_1_simultaneous_covariance {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    (∀ l : ℝ, 0 < l → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ x y : Rd d, rescD ξ (Real.sqrt (2 * d)) D l (h ω) x y = (D (h ω)).1 (x, y)) ∧
    ∃ L : DistRd d → ContMetric d, IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P → ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ (b : ℝ) (x y : Rd d),
          (L (addConst (affineComp t 0 (h ω)) b)).1 (x, y) =
            t ^ (-(ξ * Real.sqrt (2 * d))) * Real.exp (ξ * b) * (D (h ω)).1 (t • x, t • y) := by
  refine ⟨(cd_prop_10_2_c_equals_one hD).1, ?_⟩
  obtain ⟨L, hL⟩ := Covariant.exists_covariantVersion hD
  exact ⟨L, hL, fun P _ h hh => hL.ae_apply_dilate P hh⟩

/-- **`cd.prop.10.2`** (CD l. 1643–1649), applied with `C = 1` (the only application, CD l. 1713–1715; ruling S-A2 of
`CD-A.md`): for a strong metric at `(ξ, √(2d))` there is a measurable assignment `L` such that, for every
LGF-plus-continuous input `h`: a.s. `L_h = D_h` (bi-Lipschitz with constant `C = 1`, hence every local annular bound
transfers), `L_h` is a length metric, `L` is local, fixed-translation covariant, satisfies the Weyl rule for every
measurable random continuous `f`, and `L` is exactly dilation-and-constant covariant simultaneously for all `t > 0`, `b`
on an orbit-invariant set of full measure (`IsCovariantVersion`). The conditional last sentence (`D^ℓ = D` a.s. for every
`ℓ` ⇒ `L = D` a.s.) holds since the premise is a theorem here. -/
theorem cd_prop_10_2 {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    ∃ L : DistRd d → ContMetric d, IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P →
          (∀ᵐ ω ∂P, ∀ x y : Rd d, (L (h ω)).1 (x, y) = (D (h ω)).1 (x, y)) ∧
          (∀ᵐ ω ∂P, (L (h ω)).IsLength) ∧
          (∀ U : TopologicalSpace.Opens (Rd d), ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
            ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, (L (h ω)).internal U z w = F (restrictTo U (h ω)) z w) ∧
          (∀ z : Rd d, ∀ᵐ ω ∂P, ∀ u v : Rd d,
            (L (affineComp 1 z (h ω))).1 (u, v) = (L (h ω)).1 (u + z, v + z)) ∧
          (∀ f : Ω → C(Rd d, ℝ), Measurable f → ∀ᵐ ω ∂P, ∀ z w : Rd d,
            weylScale ξ (f ω) (L (h ω)) z w = ENNReal.ofReal ((L (addFun (h ω) (f ω))).1 (z, w))) := by
  obtain ⟨L, hL⟩ := Covariant.exists_covariantVersion hD
  refine ⟨L, hL, fun P _ h hh => ⟨?_, hL.ae_isLength hD P hh, fun U => hL.locality hD P hh U,
    fun z => hL.ae_translation hD P hh z, fun f hf => hL.ae_weylScale hD P hh hf⟩⟩
  filter_upwards [hL.ae_eq P hh] with ω hω x y
  rw [hω]

/-- **`cd.prop.10.2#locality`** (CD l. 1680–1681): every covariant version `L` of the critical metric is local: for each
open `U` and LGF-plus-continuous input, `L_h(·, ·; U)` is a.s. a measurable function of `h|_U`. -/
theorem cd_prop_10_2_locality {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) {L : DistRd d → ContMetric d}
    (hL : IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) (U : TopologicalSpace.Opens (Rd d)) :
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
      ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, (L (h ω)).internal U z w = F (restrictTo U (h ω)) z w :=
  hL.locality hD P hh U

/-- **`cd.prop.10.2#translation-covariance`** (CD l. 1704–1705): every covariant version `L` of the critical metric is
fixed-translation covariant: for each fixed `v`, a.s. `L_{h(·+v)}(x, y) = L_h(x + v, y + v)` for all `x, y`. -/
theorem cd_prop_10_2_translation_covariance {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) {L : DistRd d → ContMetric d}
    (hL : IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) (v : Rd d) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, (L (affineComp 1 v (h ω))).1 (x, y) = (L (h ω)).1 (x + v, y + v) :=
  hL.ae_translation hD P hh v

/-- Library form of `cd.prop.10.2#weyl-scaling` (closes nothing; GCR-A3): the Weyl rule `L_{h+f} = e^{ξf}·L_h` for every
measurable random continuous `f` (CDL `IsCovariantVersion.ae_weylScale`); the simultaneous-in-`f` form holds for `D`
(property (III) of strong metrics) and a.s. `L_h = D_h`. -/
theorem cd_prop_10_2_weyl_scaling_lib {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) {L : DistRd d → ContMetric d}
    (hL : IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {f : Ω → C(Rd d, ℝ)} (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ z w : Rd d,
      weylScale ξ (f ω) (L (h ω)) z w = ENNReal.ofReal ((L (addFun (h ω) (f ω))).1 (z, w)) :=
  hL.ae_weylScale hD P hh hf

/-- **`cd.prop.10.2#measurability`** (CD l. 1698–1704), in the form of the `C = 1` route (GCR-A1): the constructed
version `L = covVersion` is a measurable assignment `𝒟'(ℝ^d) → ContMetric d`, and for every LGF-plus-continuous input
(in particular for every continuous perturbation `h + f`, which may destroy global properness) and every open `U`, the
internal metric `L_h(·, ·; U)` is a.s. a Borel function of `h|_U`. -/
theorem cd_prop_10_2_measurability {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    Measurable (covVersion ξ (Real.sqrt (2 * d)) D) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P → ∀ U : TopologicalSpace.Opens (Rd d),
          ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧ ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U,
            (covVersion ξ (Real.sqrt (2 * d)) D (h ω)).internal U z w = F (restrictTo U (h ω)) z w :=
  ⟨Covariant.measurable_covVersion hD.measurable, fun P _ _ hh U =>
    (Covariant.isCovariantVersion_covVersion hD).locality hD P hh U⟩

/-- The internal essential supremum `q^U_g(x, y) := ess sup_{(s, c)} R_g(s, c)(x, y; U)`: every distance in (10.6)
replaced by the internal distance of the rescaled metric in `U` (= `e^{-ξ(Qs+c)} D_{g^{s,c}}(e^s x, e^s y; e^s U)`). -/
def qEssU (ξ Q : ℝ) (D : DistRd d → ContMetric d) (g : DistRd d) (U : Set (Rd d)) (x y : Rd d) : ℝ≥0∞ :=
  essSup (fun p : ℝ × ℝ => (rescMetric ξ Q D g p).internal U x y) volume

/-- **`cd.prop.10.2#qU-measurability`** (CD l. 1670–1676, at `C = 1`): for every LGF-plus-continuous input and every
open `U`, almost surely `q^U_h = D_h(·, ·; U)` on all pairs, and `q^U_h` is (a.s. equal to) a measurable function of
`h|_U` on `U × U` (no uncountable choice of local versions). -/
theorem cd_prop_10_2_qU_measurability {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) (U : TopologicalSpace.Opens (Rd d)) :
    (∀ᵐ ω ∂P, ∀ x y : Rd d, qEssU ξ (Real.sqrt (2 * d)) D (h ω) U x y = (D (h ω)).internal U x y) ∧
      ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧ ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U,
        qEssU ξ (Real.sqrt (2 * d)) D (h ω) U z w = F (restrictTo U (h ω)) z w := by
  have hq : ∀ᵐ ω ∂P, ∀ x y : Rd d, qEssU ξ (Real.sqrt (2 * d)) D (h ω) U x y = (D (h ω)).internal U x y := by
    filter_upwards [Covariant.ae_ae_rescMetric_eq hD P hh] with ω hω x y
    unfold qEssU
    rw [essSup_congr_ae (hω.mono fun p hp => by rw [hp]), essSup_const _ (NeZero.ne _)]
  refine ⟨hq, ?_⟩
  obtain ⟨F, hFm, hF⟩ := hD.locality P h hh U
  refine ⟨F, hFm, ?_⟩
  filter_upwards [hq, hF] with ω h1 h2 z hz w hw
  rw [h1, h2 z hz w hw]

/-- **`cd.prop.10.2#escape-cost`** (CD l. 1677–1679, at `C = 1`): for `K` compact inside an open `U` and every
LGF-plus-continuous input, almost surely there is `δ > 0` with `D_h(K, Uᶜ) ≥ δ`, and, for almost every index `p`
(uniformly in `p`), every path starting in `K` of rescaled length `< δ` stays in `U`. -/
theorem cd_prop_10_2_escape_cost {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∀ᵐ ω ∂P, ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ K, ∀ y, y ∉ U → δ ≤ (D (h ω)).1 (x, y)) ∧
      ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ γ : ℝ → Rd d, γ 0 ∈ K →
        (rescMetric ξ (Real.sqrt (2 * d)) D (h ω) p).len γ 0 1 < ENNReal.ofReal δ →
          ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ U := by
  filter_upwards [Covariant.ae_ae_rescMetric_eq hD P hh] with ω hω
  set M := D (h ω)
  obtain ⟨δ, hδ, hthick⟩ := (M.isCompact_image_pt hK).exists_thickening_subset_open (M.isOpen_image_pt hU)
    (Set.image_mono hKU)
  have hsep : ∀ x ∈ K, ∀ y, y ∉ U → δ ≤ M.1 (x, y) := by
    intro x hx y hy
    by_contra hlt
    rw [not_le] at hlt
    have hmem : M.pt y ∈ Metric.thickening δ (M.pt '' K) :=
      Metric.mem_thickening_iff.2 ⟨M.pt x, ⟨x, hx, rfl⟩, by rw [ContMetric.dist_pt, M.apply_comm]; exact hlt⟩
    exact hy (M.mem_image_pt.1 (hthick hmem))
  refine ⟨δ, hδ, hsep, ?_⟩
  filter_upwards [hω] with p hp γ hγ0 hlen u hu
  rw [hp] at hlen
  by_contra hnot
  have h1 := M.ofReal_le_len γ hu.1
  have h2 := M.len_mono γ (le_refl (0 : ℝ)) hu.2
  have hlt : ENNReal.ofReal (M.1 (γ 0, γ u)) < ENNReal.ofReal δ := (h1.trans h2).trans_lt hlen
  rw [ENNReal.ofReal_lt_ofReal_iff hδ] at hlt
  exact absurd (hsep _ hγ0 _ hnot) (not_le.2 hlt)

/-! ## Properness and geodesics (CD §2, l. 166–170) -/

/-- **`ext.std.proper-length-geodesic`** (CD l. 169–170): in a proper length space any two points are joined by a
geodesic, i.e. a curve of length equal to their distance (parametrized by arc length on `[0, d(x, y)]`). -/
theorem ext_std_proper_length_geodesic {X : Type*} [MetricSpace X] [ProperSpace X] (hX : IsLengthSpace X)
    (x y : X) :
    ∃ P : ℝ → X, P 0 = x ∧ P (dist x y) = y ∧ IsGeodesicCurve P 0 (dist x y) :=
  let ⟨P, h0, h1, hg, _⟩ := exists_isGeodesicCurve_unitSpeed hX x y
  ⟨P, h0, h1, hg⟩

/-- Properness of a continuous metric forces growth: for every `M` there is `R > 0` with `M < D(0, v)` whenever
`‖v‖ ≥ R` (closed `D`-balls are compact, hence Euclidean bounded). -/
theorem growth_of_properSpace (D : ContMetric d) [ProperSpace D.Space] (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Rd d, R ≤ ‖v‖ → M < D.1 (0, v) := by
  have hK : IsCompact (D.unpt '' Metric.closedBall (D.pt 0) M) :=
    (isCompact_closedBall _ _).image D.continuous_unpt
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  refine ⟨max R 0 + 1, by positivity, fun v hv => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hmem : v ∈ D.unpt '' Metric.closedBall (D.pt 0) M := by
    refine ⟨D.pt v, ?_, rfl⟩
    rw [Metric.mem_closedBall, ContMetric.dist_pt, D.apply_comm]
    exact hle
  have := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith [le_max_left R 0]

/-- **`cd.s2.properness`** (CD l. 166–169): for a strong metric at `(ξ, √(2d))`, `ξ > 0`, `d ≥ 2`, and every
whole-space LGF, almost surely `(ℝ^d, D_h)` is proper (closed bounded `D_h`-balls are compact) and `D_h(0, v) → ∞` as
`‖v‖ → ∞`. -/
theorem cd_s2_properness (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space ∧
      ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : Rd d, R ≤ ‖v‖ → M < (D (h ω)).1 (0, v) := by
  filter_upwards [strong_proper_crit hd hξ hD P h hh] with ω hω
  exact ⟨hω, fun M => growth_of_properSpace _ M⟩

/-- **`cd.s2.geodesic`** (CD l. 169–170): for a strong metric at `(ξ, √(2d))` and every whole-space LGF, almost surely
`D_h` is a proper length metric in which any two points are joined by a geodesic. -/
theorem cd_s2_geodesic (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, (D (h ω)).IsLength ∧ ProperSpace (D (h ω)).Space ∧
      ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ), γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T := by
  filter_upwards [hD.length P h hh.isLGFPlusCont, strong_proper_crit hd hξ hD P h hh,
    strong_geodesic_crit hd hξ hD P h hh] with ω h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Gaussian upper tail by Chernoff: for a centred Gaussian `X` with `Var X ≤ V` and `t ≥ 0`,
`P[X ≥ a] ≤ exp(-ta + V t²/2)`. -/
theorem gaussian_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hm : P[X] = 0) {V : ℝ} (hV : Var[X; P] ≤ V) {t : ℝ}
    (ht : 0 ≤ t) (a : ℝ) :
    P {ω | a ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-t * a + V * t ^ 2 / 2)) := by
  have hL : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P :=
    ⟨hX.aemeasurable, by rw [hX.map_eq_gaussianReal, hm]⟩
  have hint : Integrable (fun ω => Real.exp (t * X ω)) P :=
    hL.integrable_comp (f := fun x => Real.exp (t * x)) (integrable_exp_mul_gaussianReal t)
  have h1 := measure_ge_le_exp_mul_mgf a ht hint
  rw [mgf_gaussianReal hL t, Real.coe_toNNReal _ (variance_nonneg _ _), ← Real.exp_add] at h1
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h1.trans (Real.exp_le_exp.2 ?_))
  nlinarith [sq_nonneg t]

/-- A sequence of events with geometrically decaying probabilities has finite probability sum. -/
theorem tsum_ne_top_of_le_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℕ → Set Ω} {C r : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ n, P (s n) ≤ ENNReal.ofReal (C * r ^ n)) :
    ∑' n, P (s n) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)]
  exact ENNReal.ofReal_ne_top

/-- **`cd.s2.properness#crossing-growth`** (CD l. 166–168): for a strong metric at `(ξ, Q = √(2d))`, `ξ > 0`, and every
whole-space LGF, almost surely, for every `ε > 0` and all large `n`, the `D_h`-distance across the Euclidean annulus
`A_{e^n, e^{n+1}}(0)` is at least `exp((ξQ − ε) n)`; since `ξQ > 0`, the sum over `n` diverges. -/
theorem cd_s2_properness_crossing_growth (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((ξ * Real.sqrt (2 * d) - ε) * n)) ≤
        acrossDist (D (h ω)) 0 (1 * Real.exp n) (Real.exp 1 * Real.exp n)) ∧
      ∑' n : ℕ, acrossDist (D (h ω)) 0 (1 * Real.exp n) (Real.exp 1 * Real.exp n) = ∞ := by
  set Q := Real.sqrt (2 * d) with hQdef
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((ξ * Q - ε) * n)) ≤
        acrossDist (D (h ω)) 0 (1 * Real.exp n) (Real.exp 1 * Real.exp n) := by
    intro ε hε
    obtain ⟨C, hC⟩ := (metricTails_crit hd hξ hD).across_lower 1 (Real.exp 1) one_pos
      (Real.one_lt_exp_iff.2 one_pos) (6 / ε) (by positivity)
    obtain ⟨K, hK⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le hd 0
    set β := ε / (3 * ξ) with hβ
    have hβ0 : 0 < β := by positivity
    have hξβ : ξ * β = ε / 3 := by rw [hβ]; field_simp
    let E1 : ℕ → Set Ω := fun n => {ω | acrossDist (D (h ω)) 0 (1 * Real.exp n) (Real.exp 1 * Real.exp n) <
      ENNReal.ofReal ((Real.exp (ε * n / 3))⁻¹ * sNorm ξ Q (h ω) (Real.exp n) 0)}
    let E2 : ℕ → Set Ω := fun n => {ω | β * n ≤ sphereAvg (h ω) 1 0 - sphereAvg (h ω) (Real.exp n) 0}
    have hE1 : ∀ n, P (E1 n) ≤ ENNReal.ofReal (max C 0 * Real.exp (-2) ^ n) := by
      intro n
      refine (hC P h hh (Real.exp n) (Real.exp_pos _) 0 (Real.exp (ε * n / 3))
        (Real.one_le_exp (by positivity))).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_mul, ← Real.exp_nat_mul,
        show ε * (n : ℝ) / 3 * -(6 / ε) = n * (-2) by field_simp; ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hE2 : ∀ n, P (E2 n) ≤ ENNReal.ofReal (Real.exp (β ^ 2 * |K| / 2) * Real.exp (-(β ^ 2 / 2)) ^ n) := by
      intro n
      have hG := hh.hasGaussianLaw_sphereAvg_sub hd one_pos (Real.exp_pos (n : ℝ)) (0 : Rd d) 0
      have hvar := hK hh one_pos (Real.one_le_exp (Nat.cast_nonneg n)) (0 : Rd d) 0 (by simp)
      rw [div_one, Real.log_exp] at hvar
      have hV : Var[fun ω => sphereAvg (h ω) 1 0 - sphereAvg (h ω) (Real.exp n) 0; P] ≤ n + |K| := by
        have := (abs_le.1 hvar).2
        linarith [le_abs_self K]
      refine (gaussian_upper_tail hG.1 hG.2 hV hβ0.le (β * n)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (le_of_eq (by ring))
    have hs1 := ae_eventually_notMem (tsum_ne_top_of_le_geom (le_max_right C 0) (Real.exp_pos _).le
      ((Real.exp_lt_exp.2 (by norm_num : (-2 : ℝ) < 0)).trans_eq Real.exp_zero) hE1)
    have hs2 := ae_eventually_notMem (tsum_ne_top_of_le_geom (Real.exp_pos _).le (Real.exp_pos _).le
      ((Real.exp_lt_exp.2 (by nlinarith : -(β ^ 2 / 2) < 0)).trans_eq Real.exp_zero) hE2)
    filter_upwards [hs1, hs2] with ω h1 h2
    have hlin : Tendsto (fun n : ℕ => -(ε * (n : ℝ) / 3)) atTop atBot := by
      have : Tendsto (fun n : ℕ => ε / 3 * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      exact (tendsto_neg_atTop_atBot.comp this).congr fun n => by simp only [Function.comp]; ring
    have h3 := hlin.eventually_le_atBot (ξ * sphereAvg (h ω) 1 0)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    simp only [E1, E2, mem_ofPred_eq, not_lt, not_le] at hn1 hn2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hn1
    unfold sNorm
    rw [← Real.exp_neg, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm := mul_lt_mul_of_pos_left hn2 hξ
    rw [mul_sub, ← mul_assoc, hξβ] at hm
    nlinarith
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((ξ * Q - 1 / ((k : ℝ) + 1)) * n)) ≤
        acrossDist (D (h ω)) 0 (1 * Real.exp n) (Real.exp 1 * Real.exp n) :=
    ae_all_iff.2 fun k => key _ (by positivity)
  filter_upwards [hall] with ω hω
  have hgrow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((ξ * Q - ε) * n)) ≤
        acrossDist (D (h ω)) 0 (1 * Real.exp n) (Real.exp 1 * Real.exp n) := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω k] with n hn
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hn
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  refine ⟨hgrow, ?_⟩
  by_contra hne
  have hξQ : 0 < ξ * Q := mul_pos hξ (sqrt_two_mul_pos hd)
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have hsmall := (tendsto_order.1 h0).2 1 one_pos
  obtain ⟨n, hn1, hn2⟩ := (hsmall.and (hgrow (ξ * Q) hξQ)).exists
  rw [sub_self, zero_mul, Real.exp_zero, ENNReal.ofReal_one] at hn2
  exact absurd (hn2.trans_lt hn1) (lt_irrefl _)


/-! ## Crossing trimming, uniformity of the averaging convention, internal and local versions -/

/-- **`cd.prop.1.1#crossing-trimming`** (CD l. 114–115), deterministic and dimension-free: if a continuous path on
`[0, 1]` starts in the closed ball `B̄_a(z)` and ends outside the open ball `B_b(z)` (`a < b`), then its piece from the
last visit to `∂B_a(z)` before the first hit of `∂B_b(z)` is a crossing of the annulus `A_{a,b}(z)` (inner boundary to
outer boundary, through the open annulus), and it is no longer than the original path, for any continuous metric. -/
theorem cd_prop_1_1_crossing_trimming (D : ContMetric d) {z : Rd d} {a b : ℝ} (hab : a < b) {P : ℝ → Rd d}
    (hP : ContinuousOn P (Icc 0 1)) (h0 : ‖P 0 - z‖ ≤ a) (h1 : b ≤ ‖P 1 - z‖) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ ‖P s - z‖ = a ∧ ‖P t - z‖ = b ∧
      (∀ u ∈ Ioo s t, P u ∈ ann z a b) ∧ D.len P s t ≤ D.len P 0 1 := by
  set f : ℝ → ℝ := fun u => ‖P u - z‖ with hfdef
  have hf : ContinuousOn f (Icc 0 1) := (hP.sub continuousOn_const).norm
  -- first hit of the outer sphere
  set S : Set ℝ := Icc 0 1 ∩ f ⁻¹' Ici b
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, h1⟩
  have hSb : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  set t := sInf S
  have htS : t ∈ S := hSc.csInf_mem ⟨1, h1S⟩ hSb
  have hbt : ∀ u, 0 ≤ u → u < t → f u < b := fun u hu0 hut => by
    by_contra hge
    rw [not_lt] at hge
    have hu1 : u ≤ 1 := hut.le.trans htS.1.2
    exact absurd (csInf_le hSb ⟨⟨hu0, hu1⟩, hge⟩) (not_le.2 hut)
  -- last visit to the inner ball before `t`
  have hft : ContinuousOn f (Icc 0 t) := hf.mono (Icc_subset_Icc le_rfl htS.1.2)
  set T : Set ℝ := Icc 0 t ∩ f ⁻¹' Iic a
  have hTc : IsClosed T := hft.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, htS.1.1⟩, h0⟩
  have hTb : BddAbove T := ⟨t, fun u hu => hu.1.2⟩
  set s := sSup T
  have hsT : s ∈ T := hTc.csSup_mem ⟨0, h0T⟩ hTb
  have hs0 : 0 ≤ s := le_csSup hTb h0T
  have hst : s < t := by
    refine lt_of_le_of_ne hsT.1.2 fun heq => ?_
    have h1' : f t ≤ a := heq ▸ hsT.2
    have h2' : b ≤ f t := htS.2
    linarith
  have hat : ∀ u, s < u → u ≤ t → a < f u := fun u hsu hut => by
    by_contra hle
    rw [not_lt] at hle
    exact absurd (le_csSup hTb ⟨⟨hs0.trans hsu.le, hut⟩, hle⟩) (not_le.2 hsu)
  have hfst : ContinuousOn f (Icc s t) := hf.mono (Icc_subset_Icc hs0 htS.1.2)
  have hcl : closure (Ioo s t) = Icc s t := closure_Ioo hst.ne
  have hfs : f s = a := by
    refine le_antisymm hsT.2 ?_
    have hA : IsClosed (Icc s t ∩ f ⁻¹' Ici a) := hfst.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ioo s t ⊆ Icc s t ∩ f ⁻¹' Ici a := fun u hu =>
      ⟨Ioo_subset_Icc_self hu, (hat u hu.1 hu.2.le).le⟩
    have := hA.closure_subset_iff.2 hsub (hcl ▸ left_mem_Icc.2 hst.le)
    exact this.2
  have hftb : f t = b := by
    refine le_antisymm ?_ htS.2
    have hA : IsClosed (Icc s t ∩ f ⁻¹' Iic b) := hfst.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ioo s t ⊆ Icc s t ∩ f ⁻¹' Iic b := fun u hu =>
      ⟨Ioo_subset_Icc_self hu, (hbt u (hs0.trans hu.1.le) hu.2).le⟩
    have := hA.closure_subset_iff.2 hsub (hcl ▸ right_mem_Icc.2 hst.le)
    exact this.2
  refine ⟨s, t, hs0, hst, htS.1.2, hfs, hftb, fun u hu => ⟨hat u hu.1 hu.2.le, hbt u (hs0.trans hu.1.le) hu.2⟩,
    D.len_mono P hs0 htS.1.2⟩

/-- `x y ≤ x² + y²` in `ℝ≥0∞`. -/
theorem ennreal_mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with hxy | hxy
  · calc x * y ≤ y * y := mul_le_mul_left hxy y
      _ = y ^ 2 := (sq y).symm
      _ ≤ x ^ 2 + y ^ 2 := le_add_self
  · calc x * y ≤ x * x := mul_le_mul_right hxy x
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 2 + y ^ 2 := le_self_add

/-- Change of the averaging convention (Hölder/AM–GM with a Gaussian factor): if `E[X^{2p}] ≤ C` and `Δ` is Gaussian
with `|E Δ| ≤ M`, `Var Δ ≤ V`, then `E[(X e^{sΔ})^p] ≤ C + exp(2p|s|M + V(2ps)²/2)`. -/
theorem lintegral_mul_exp_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0∞} {Δ : Ω → ℝ} (hΔ : HasGaussianLaw Δ P) {M V : ℝ} (hm : |P[Δ]| ≤ M) (hv : Var[Δ; P] ≤ V)
    {p C : ℝ} (hp : 0 < p) (s : ℝ) (hX : ∫⁻ ω, X ω ^ (2 * p) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, (X ω * ENNReal.ofReal (Real.exp (s * Δ ω))) ^ p ∂P ≤
      ENNReal.ofReal C + ENNReal.ofReal (Real.exp (2 * p * |s| * M + V * (2 * p * s) ^ 2 / 2)) := by
  set τ := 2 * p * s
  have hpt : ∀ ω, (X ω * ENNReal.ofReal (Real.exp (s * Δ ω))) ^ p ≤
      X ω ^ (2 * p) + ENNReal.ofReal (Real.exp (τ * Δ ω)) := by
    intro ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine (ennreal_mul_le_sq_add_sq _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      push_cast
      ring
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
        (by positivity), ← Real.exp_mul]
      congr 2
      push_cast
      ring
  have hL : HasLaw Δ (gaussianReal (P[Δ]) (Var[Δ; P]).toNNReal) P :=
    ⟨hΔ.aemeasurable, hΔ.map_eq_gaussianReal⟩
  have hint : Integrable (fun ω => Real.exp (τ * Δ ω)) P :=
    hL.integrable_comp (f := fun x => Real.exp (τ * x)) (integrable_exp_mul_gaussianReal τ)
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (τ * Δ ω))) P :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const_mul τ))).comp_aemeasurable
      hΔ.aemeasurable
  have hmgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (τ * Δ ω)) ∂P =
      ENNReal.ofReal (Real.exp (P[Δ] * τ + Var[Δ; P] * τ ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    have := mgf_gaussianReal hL τ
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)] at this
    rw [← this]
    rfl
  calc ∫⁻ ω, (X ω * ENNReal.ofReal (Real.exp (s * Δ ω))) ^ p ∂P
      ≤ ∫⁻ ω, (X ω ^ (2 * p) + ENNReal.ofReal (Real.exp (τ * Δ ω))) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, X ω ^ (2 * p) ∂P + ∫⁻ ω, ENNReal.ofReal (Real.exp (τ * Δ ω)) ∂P := lintegral_add_right' _ hmeas
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal (Real.exp (2 * p * |s| * M + V * τ ^ 2 / 2)) := by
      refine add_le_add hX ?_
      rw [hmgf]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : P[Δ] * τ ≤ 2 * p * |s| * M := by
        calc P[Δ] * τ ≤ |P[Δ] * τ| := le_abs_self _
          _ = |P[Δ]| * (2 * p * |s|) := by
              rw [abs_mul]; simp only [τ, abs_mul, abs_of_pos hp, abs_two]
          _ ≤ M * (2 * p * |s|) := mul_le_mul_of_nonneg_right hm (by positivity)
          _ = 2 * p * |s| * M := by ring
      have h2 : Var[Δ; P] * τ ^ 2 / 2 ≤ V * τ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hv (sq_nonneg τ)
        linarith
      linarith

/-- The averaging-convention change of normalization: `r^{ξQ} e^{ξY} = 𝔰_r(z) e^{-ξΔ}` with `Δ = h_r(z) − Y`. -/
theorem ofReal_norm_eq (ξ Q : ℝ) (h : DistRd d) {r : ℝ} (hr : 0 < r) (z : Rd d) (Y : ℝ) :
    ENNReal.ofReal (r ^ (ξ * Q) * Real.exp (ξ * Y)) =
      ENNReal.ofReal (sNorm ξ Q h r z) * ENNReal.ofReal (Real.exp (-ξ * (sphereAvg h r z - Y))) := by
  rw [← ENNReal.ofReal_mul (sNorm_pos ξ Q h hr z).le, sNorm, mul_assoc, ← Real.exp_add]
  congr 3
  ring

/-- `x / (a · e^{-ξΔ}) = (x / a) · e^{ξΔ}` in `ℝ≥0∞`. -/
theorem div_mul_exp_neg (x a : ℝ≥0∞) (ξ Δ : ℝ) :
    x / (a * ENNReal.ofReal (Real.exp (-ξ * Δ))) = x / a * ENNReal.ofReal (Real.exp (ξ * Δ)) := by
  have hpos : 0 < Real.exp (-ξ * Δ) := Real.exp_pos _
  have hinv : (ENNReal.ofReal (Real.exp (-ξ * Δ)))⁻¹ = ENNReal.ofReal (Real.exp (ξ * Δ)) := by
    rw [← ENNReal.ofReal_inv_of_pos hpos, ← Real.exp_neg]
    congr 2
    ring
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.2 hpos).ne'),
    hinv, div_eq_mul_inv, mul_assoc]

/-- `ofReal C + ofReal E ≤ ofReal (max C 0 + E)` for `E ≥ 0`. -/
theorem ofReal_add_ofReal_le (C E : ℝ) (hE : 0 ≤ E) :
    ENNReal.ofReal C + ENNReal.ofReal E ≤ ENNReal.ofReal (max C 0 + E) := by
  rw [ENNReal.ofReal_add (le_max_right _ _) hE]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _

/-- **`cd.prop.1.1#uniformity-averaging`** (CD l. 115–117): for a strong metric at `(ξ, √(2d))`, the moment bounds of
Proposition 1.1 (iii) hold uniformly in the field, the center `z` and the scale `r`, for the spherical average and for
every other averaging convention `Y` (random variable on the same space) whose difference `Δ = h_r(z) − Y` from the
spherical average is Gaussian with `|E Δ| ≤ M` and `Var Δ ≤ V`: the constants depend only on the annulus shape, the
exponent, `M` and `V`. -/
theorem cd_prop_1_1_uniformity_averaging (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (M V : ℝ) :
    (∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ Y : Ω → ℝ,
        HasGaussianLaw (fun ω => sphereAvg (h ω) r z - Y ω) P →
        |P[fun ω => sphereAvg (h ω) r z - Y ω]| ≤ M → Var[fun ω => sphereAvg (h ω) r z - Y ω; P] ≤ V →
        ∫⁻ ω, (ENNReal.ofReal (r ^ (ξ * Real.sqrt (2 * d)) * Real.exp (ξ * Y ω)) /
          acrossDist (D (h ω)) z (a * r) (b * r)) ^ p ∂P ≤ ENNReal.ofReal C) ∧
    (∀ U K₁ K₂ : Set (Rd d), IsOpen U → IsConnected U → IsCompact K₁ → IsConnected K₁ → K₁.Nontrivial →
      IsCompact K₂ → IsConnected K₂ → K₂.Nontrivial → K₁ ⊆ U → K₂ ⊆ U → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ Y : Ω → ℝ,
        HasGaussianLaw (fun ω => sphereAvg (h ω) r z - Y ω) P →
        |P[fun ω => sphereAvg (h ω) r z - Y ω]| ≤ M → Var[fun ω => sphereAvg (h ω) r z - Y ω; P] ≤ V →
        ∫⁻ ω, (setDistIn (D (h ω)) (affineSet r z U) (affineSet r z K₁) (affineSet r z K₂) /
          ENNReal.ofReal (r ^ (ξ * Real.sqrt (2 * d)) * Real.exp (ξ * Y ω))) ^ p ∂P ≤ ENNReal.ofReal C) ∧
    (∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ Y : Ω → ℝ,
        HasGaussianLaw (fun ω => sphereAvg (h ω) r z - Y ω) P →
        |P[fun ω => sphereAvg (h ω) r z - Y ω]| ≤ M → Var[fun ω => sphereAvg (h ω) r z - Y ω; P] ≤ V →
        ∫⁻ ω, (aroundDist (D (h ω)) z (a * r) (b * r) /
          ENNReal.ofReal (r ^ (ξ * Real.sqrt (2 * d)) * Real.exp (ξ * Y ω))) ^ p ∂P ≤ ENNReal.ofReal C) := by
  obtain ⟨hA, hX, hR⟩ := prop11Moments_of_tails (metricTails_crit hd hξ hD)
  set Q := Real.sqrt (2 * d)
  refine ⟨fun a b ha hab p hp => ?_, fun U K₁ K₂ hU hUc hK₁ hK₁c hK₁n hK₂ hK₂c hK₂n h₁ h₂ p hp => ?_,
    fun a b ha hab p hp => ?_⟩
  · obtain ⟨C, hC⟩ := hA a b ha hab (2 * p) (by positivity)
    refine ⟨max C 0 + Real.exp (2 * p * |-ξ| * M + V * (2 * p * -ξ) ^ 2 / 2), fun P _ h hh r hr z Y hG hm hv => ?_⟩
    have hle := lintegral_mul_exp_rpow_le hG hm hv hp (-ξ) (hC P h hh r hr z)
    refine le_trans (le_of_eq ?_) (hle.trans (ofReal_add_ofReal_le _ _ (Real.exp_pos _).le))
    refine lintegral_congr fun ω => ?_
    rw [ofReal_norm_eq ξ Q (h ω) hr z (Y ω), div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  · obtain ⟨C, hC⟩ := hX U K₁ K₂ hU hUc hK₁ hK₁c hK₁n hK₂ hK₂c hK₂n h₁ h₂ (2 * p) (by positivity)
    refine ⟨max C 0 + Real.exp (2 * p * |ξ| * M + V * (2 * p * ξ) ^ 2 / 2), fun P _ h hh r hr z Y hG hm hv => ?_⟩
    have hle := lintegral_mul_exp_rpow_le hG hm hv hp ξ (hC P h hh r hr z)
    refine le_trans (le_of_eq ?_) (hle.trans (ofReal_add_ofReal_le _ _ (Real.exp_pos _).le))
    refine lintegral_congr fun ω => ?_
    rw [ofReal_norm_eq ξ Q (h ω) hr z (Y ω), div_mul_exp_neg]
  · obtain ⟨C, hC⟩ := hR a b ha hab (2 * p) (by positivity)
    refine ⟨max C 0 + Real.exp (2 * p * |ξ| * M + V * (2 * p * ξ) ^ 2 / 2), fun P _ h hh r hr z Y hG hm hv => ?_⟩
    have hle := lintegral_mul_exp_rpow_le hG hm hv hp ξ (hC P h hh r hr z)
    refine le_trans (le_of_eq ?_) (hle.trans (ofReal_add_ofReal_le _ _ (Real.exp_pos _).le))
    refine lintegral_congr fun ω => ?_
    rw [ofReal_norm_eq ξ Q (h ω) hr z (Y ω), div_mul_exp_neg]

/-- The internal distance between the two boundary spheres of an annulus dominates the global across distance. -/
theorem acrossDist_le_setDistIn (D : ContMetric d) (V : Set (Rd d)) (z : Rd d) (a b : ℝ) :
    acrossDist D z a b ≤ setDistIn D V (Metric.sphere z a) (Metric.sphere z b) :=
  iInf₂_mono fun u _ => iInf₂_mono fun v _ => D.ofReal_le_internal V u v

/-- **`cd.prop.1.1#internal-versions`** (CD l. 96): Proposition 1.1 for internal metrics. There is a covariant version
`L` of the critical metric such that, for every LGF-plus-continuous input: a.s. the internal metrics of `L_h` and `D_h`
agree on every set; a.s., simultaneously for all `t > 0`, `b` and sets `U`,
`L_{h(t·)+b}(x, y; U) = t^{-ξQ} e^{ξb} D_h(tx, ty; tU)` (the orbit rule for internal metrics); `L_h(·, ·; U)` is local.
Moreover the normalized internal distance across a fixed annulus (inside any set `V`) has every negative moment, and the
crossing and connection costs (internal by definition) have every positive moment, uniformly in the field, `z`, `r`. -/
theorem cd_prop_1_1_internal_versions (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    ∃ L : DistRd d → ContMetric d, IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P →
          (∀ᵐ ω ∂P, ∀ (U : Set (Rd d)) (z w : Rd d), (L (h ω)).internal U z w = (D (h ω)).internal U z w) ∧
          (∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ (b : ℝ) (U : Set (Rd d)) (x y : Rd d),
            (L (addConst (affineComp t 0 (h ω)) b)).internal U x y =
              ENNReal.ofReal (t ^ (-(ξ * Real.sqrt (2 * d))) * Real.exp (ξ * b)) *
                (D (h ω)).internal ((fun u => t • u) '' U) (t • x) (t • y)) ∧
          (∀ U : TopologicalSpace.Opens (Rd d), ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
            ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, (L (h ω)).internal U z w = F (restrictTo U (h ω)) z w)) ∧
      (∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ (z : Rd d) (V : Set (Rd d)),
          ∫⁻ ω, (ENNReal.ofReal (sNorm ξ (Real.sqrt (2 * d)) (h ω) r z) /
            setDistIn (D (h ω)) V (Metric.sphere z (a * r)) (Metric.sphere z (b * r))) ^ p ∂P ≤
              ENNReal.ofReal C) ∧
      PosMomentsCross d ξ (Real.sqrt (2 * d)) D ∧ PosMomentsAround d ξ (Real.sqrt (2 * d)) D := by
  obtain ⟨L, hL⟩ := Covariant.exists_covariantVersion hD
  obtain ⟨hA, hX, hR⟩ := prop11Moments_of_tails (metricTails_crit hd hξ hD)
  refine ⟨L, hL, fun P _ h hh => ⟨hL.ae_internal_eq P hh, hL.ae_internal_dilate P hh,
    fun U => hL.locality hD P hh U⟩, fun a b ha hab p hp => ?_, hX, hR⟩
  obtain ⟨C, hC⟩ := hA a b ha hab p hp
  refine ⟨C, fun P _ h hh r hr z V => le_trans (lintegral_mono fun ω => ?_) (hC P h hh r hr z)⟩
  exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_left (acrossDist_le_setDistIn _ V _ _ _) _) hp.le

/-- **`cd.prop.1.1#local-field-versions`** (CD l. 96; SOURCE_GAP, repaired): the properties hold for the metrics of the
local versions `h + f` of the field (`h` LGF plus continuous, `f` a measurable random continuous function: the local
field `h = X + g` with `g` continuous, the ordinary local field, and their Weyl perturbations). There is a covariant
version `L` such that for every such `h`, `f`: a.s. `D_{h+f}` is a length metric; a.s., for every open `U` and every
`a ≤ ξ f ≤ b` on `U`, `e^a D_h(·,·;U) ≤ D_{h+f}(·,·;U) ≤ e^b D_h(·,·;U)` (Weyl comparison, which transfers (iii)); and
a.s. `L_{h+f} = D_{h+f}`, `L_{h+f} = e^{ξf}·L_h`, with the orbit rule at `h + f` simultaneously for all `t > 0`, `b`. -/
theorem cd_prop_1_1_local_field_versions {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    ∃ L : DistRd d → ContMetric d, IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P → ∀ f : Ω → C(Rd d, ℝ), Measurable f →
          (∀ᵐ ω ∂P, (D (addFun (h ω) (f ω))).IsLength) ∧
          (∀ᵐ ω ∂P, ∀ (U : Set (Rd d)) (a b : ℝ), IsOpen U →
            (∀ x ∈ U, a ≤ ξ * f ω x) → (∀ x ∈ U, ξ * f ω x ≤ b) → ∀ z w : Rd d,
              ENNReal.ofReal (Real.exp a) * (D (h ω)).internal U z w ≤
                  (D (addFun (h ω) (f ω))).internal U z w ∧
                (D (addFun (h ω) (f ω))).internal U z w ≤
                  ENNReal.ofReal (Real.exp b) * (D (h ω)).internal U z w) ∧
          (∀ᵐ ω ∂P, L (addFun (h ω) (f ω)) = D (addFun (h ω) (f ω))) ∧
          (∀ᵐ ω ∂P, ∀ z w : Rd d,
            weylScale ξ (f ω) (L (h ω)) z w = ENNReal.ofReal ((L (addFun (h ω) (f ω))).1 (z, w))) ∧
          (∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ (b : ℝ) (x y : Rd d),
            (L (addConst (affineComp t 0 (addFun (h ω) (f ω))) b)).1 (x, y) =
              t ^ (-(ξ * Real.sqrt (2 * d))) * Real.exp (ξ * b) *
                (D (addFun (h ω) (f ω))).1 (t • x, t • y)) := by
  obtain ⟨L, hL⟩ := Covariant.exists_covariantVersion hD
  refine ⟨L, hL, fun P _ h hh f hf => ⟨hD.length P _ (hh.addFun hf), ?_, hL.ae_eq P (hh.addFun hf),
    hL.ae_weylScale hD P hh hf, hL.ae_apply_dilate P (hh.addFun hf)⟩⟩
  filter_upwards [hD.ae_internal_mem_Icc hh] with ω hω U a b hU ha hb z w
  exact hω (f ω) U a b hU ha hb z w

/-- **`cd.prop.1.1`** (CD l. 80–96, Proposition 1.1 at `γ = Q = √(2d)`): for a strong metric at `(ξ, √(2d))`, `ξ > 0`,
`d ≥ 2`: the assignment is measurable (and local, property (II)); (i) a.s. `D_h` is a length metric (finite, inducing the
Euclidean topology: built into `ContMetric`); (ii) Weyl scaling simultaneously for all continuous `f`, the coordinate
change at each fixed similarity, and (simultaneous orbit form) a covariant version `L` with `L_h = D_h` a.s.;
(iii) the tails and the moment package, uniform in the field, `z` and `r`. The internal and local-field versions are
`cd_prop_1_1_internal_versions`, `cd_prop_1_1_local_field_versions`. -/
theorem cd_prop_1_1 (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    Measurable D ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P → ∀ᵐ ω ∂P, (D (h ω)).IsLength) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P → ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ z w : Rd d,
          weylScale ξ f (D (h ω)) z w = ENNReal.ofReal ((D (addFun (h ω) f)).1 (z, w))) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsLGFPlusCont h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ᵐ ω ∂P, ∀ u v : Rd d,
          (D (h ω)).1 (r • u + z, r • v + z) =
            (D (addConst (affineComp r z (h ω)) (Real.sqrt (2 * d) * Real.log r))).1 (u, v)) ∧
      MetricTails d ξ (Real.sqrt (2 * d)) D ∧ Prop11Moments d ξ (Real.sqrt (2 * d)) D ∧
      ∃ L : DistRd d → ContMetric d, IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L := by
  have hT := metricTails_crit hd hξ hD
  exact ⟨hD.measurable, fun P _ h hh => hD.length P h hh, fun P _ h hh => hD.weyl P h hh,
    fun P _ h hh r hr z => hD.coord P h hh r hr z, hT, prop11Moments_of_tails hT,
    Covariant.exists_covariantVersion hD⟩

end CriticalCase.CD
