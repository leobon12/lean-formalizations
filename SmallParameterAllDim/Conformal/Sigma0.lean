import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Core.Defs
import HigherDimLQGMetric.CM.Holder
import HigherDimLQGMetric.LGF.Law
import HigherDimLQGMetric.LGF.Exists
import HigherDimLQGMetric.Modulus.Tilt
import HigherDimLQGMetric.Field.StandardBorel
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Select.Internal
import HigherDimLQGMetric.Metric.Internal
import HigherDimLQGMetric.Metric.WeylMetric
import SmallGammaGeodesics.CC.UniversalLocality

/-!
# The `σ₀`-measurable metric and universal locality in `ℝ^d` (packet C7 of `blueprint/C.md`; [C] Hypothesis 1.2 (ii))

[C] (`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, p. 3) assumes in Hypothesis 1.2 (ii) one
fixed Borel restriction rule `M_W` per domain, valid for every input. The per-law locality axiom (II) of
`HigherDimLQGMetric.IsStrongExpMetric` (one measurable `F` per input law) suffices for what [C]'s proof and G §9 use
(`blueprint/C.md`, Hypothesis 1.2, flaw C-F2):

* `universalLocalityRd` — for every assignment satisfying `IsStrongExpMetric d ξ Q D`, countably many inputs
  (whole-space LGF plus continuous function, possibly on different probability spaces) share one locality functional on
  each open `U` (coin mixture; port of `SmallGammaGeodesics.CC.universalLocality`, `SGG/CC/UniversalLocality.lean:160`);
  with the pathwise corollaries `ae_internal_eq_of_ae_restrictTo_eqRd`, `ae_internal_eq_of_ae_apply_eqRd`.
* `exists_isSigma0MetricRd` — for every open `U` a measurable `dm : (TestRd0On U → ℝ) → Rd d → Rd d → [0,∞]` such that
  for every whole-space LGF `h` (any probability space) and every test function `g`, a.s.
  `D_{h+g}(·,·;U) = c · dm(pair0OnRd U (h + g))` on `U × U` for some `c ∈ (0, ∞)` (`IsSigma0MetricRd`); port of
  `SmallGammaGeodesics.CC.exists_isSigma0Metric` (`SGG/CC/Sigma0.lean:191`). The internal metric is therefore,
  modulo a positive constant, a measurable function of the mean-zero pairings supported in `U` (the σ-algebra
  `HigherDimLQGMetric.fieldSigma0 h U`, see `IsSigma0MetricRd.measurable_fieldSigma0`).

Proof of the second (as in the planar model): recentre by a test function `ρ` of integral one supported in `U`; per-law
locality for the recentred reference LGF gives `F`; the recentred restriction factors through the mean-zero pairings
supported in `U` (Doob–Dynkin, `𝒟'(U)` standard Borel: `HigherDimLQGMetric.standardBorelSpace_distOn`); the identity
`chainInf = F(·|_U)` at the countably many pairs of a dense sequence transfers from the reference field to `h + g`
because the events are `sigma0`-measurable (`HigherDimLQGMetric.measurable_recenter_sigma0`), the mean-zero laws of two
LGFs agree (`IsWholeSpaceLGF.map_pairProc_eq`) and the mean-zero law of `h + g` is absolutely continuous with respect
to that of `h` (Cameron–Martin: `lemma71_pair0_reverse` with `exists_isCMBounded`); finally Weyl scaling by the
recentring constant (`internal_eq_of_eq_const`) and recovery of a continuous function from a dense sequence (`regLimRd`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function TopologicalSpace Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 0. Vocabulary -/

/-- mean-zero test functions supported in `U` (the index set of `HigherDimLQGMetric.fieldSigma0`) -/
abbrev TestRd0On (U : Set (Rd d)) : Type := {φ : TestRd0 d // tsupport (φ.1 : Rd d → ℝ) ⊆ U}

/-- the mean-zero pairings of a distribution against tests supported in `U` (`σ₀(U)` coordinates) -/
def pair0OnRd (U : Set (Rd d)) (x : DistRd d) : TestRd0On U → ℝ := fun g => x g.1.1

/-- a test function as a continuous function -/
def testContRd (g : TestRd d) : C(Rd d, ℝ) := ⟨g, g.continuous⟩

/-- **A `σ₀(U)` internal-metric functional** (port of `SmallGammaGeodesics.CC.IsSigma0Metric`): measurable in the
mean-zero pairing vector and valid, up to a positive finite factor, for every whole-space LGF plus a test function. -/
def IsSigma0MetricRd (D : DistRd d → ContMetric d) (U : Set (Rd d))
    (dm : (TestRd0On U → ℝ) → Rd d → Rd d → ℝ≥0∞) : Prop :=
  Measurable dm ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (g : TestRd d), IsWholeSpaceLGF h P →
    ∀ᵐ ω ∂P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ z ∈ U, ∀ w ∈ U,
      (D (addFun (h ω) (testContRd g))).internal U z w =
        c * dm (pair0OnRd U (addFun (h ω) (testContRd g))) z w

/-- **Universal locality** (port of `SmallGammaGeodesics.CC.UniversalLocality`; the countable form of [C] Hypothesis
1.2 (ii)): one locality functional on `U` for countably many LGF-plus-continuous inputs, possibly on different
probability spaces. -/
def UniversalLocalityRd (D : DistRd d → ContMetric d) : Prop :=
  ∀ (U : TopologicalSpace.Opens (Rd d)) (ι : Type) [Countable ι] (Ω : ι → Type)
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (g : ∀ i, Ω i → DistRd d), (∀ i, IsLGFPlusCont (g i) (P i)) →
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
      ∀ i, ∀ᵐ ω ∂(P i), ∀ z ∈ U, ∀ w ∈ U,
        (D (g i ω)).internal U z w = F (restrictTo U (g i ω)) z w

/-! ## 1. Universal locality (coin mixture) -/

open SmallGammaGeodesics.CC (mixMeasure exists_pos_weights isProbabilityMeasure_mixMeasure ae_of_ae_mixMeasure
  map_mixMeasure sum_smul_eq_of_tsum_eq_one measurable_of_sigma)

/-- **Universal locality in `ℝ^d`**: every assignment with the axioms of a strong exponential metric (any `ξ`, `Q`; only
measurability and per-law locality are used) has one locality functional per open set for countably many inputs. -/
theorem universalLocalityRd {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) :
    UniversalLocalityRd D := by
  intro U ι _ Ω _ P _ g hg
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ _ _ => 0, measurable_const, fun i => (IsEmpty.false i).elim⟩
  obtain ⟨w, hw0, hw1⟩ := exists_pos_weights ι
  choose f hfm hfg using fun i => (hg i).2
  have : IsProbabilityMeasure (mixMeasure w P) := isProbabilityMeasure_mixMeasure hw1
  set Y : Sigma Ω → DistRd d := fun p => g p.1 p.2 with hYdef
  set fY : Sigma Ω → C(Rd d, ℝ) := fun p => f p.1 p.2 with hfYdef
  have hYm : Measurable Y := measurable_of_sigma fun i => (hg i).1
  have hfYm : Measurable fY := measurable_of_sigma fun i => hfm i
  have hXm : Measurable fun p => Y p - ofCont (fY p) :=
    measurable_of_sigma fun i => (hfg i).measurable
  obtain ⟨i₀⟩ := hι
  have hX : IsWholeSpaceLGF (fun p => Y p - ofCont (fY p)) (mixMeasure w P) := by
    refine w3b_isWholeSpaceLGF_of_map_pairProc_eq (hfg i₀) hXm ?_
    rw [map_mixMeasure (measurable_pairProc hXm)]
    have e : ∀ i, (P i).map (fun ω => pairProc (fun p => Y p - ofCont (fY p)) ⟨i, ω⟩) =
        (P i₀).map (pairProc fun ω => g i₀ ω - ofCont (f i₀ ω)) :=
      fun i => (hfg i).map_pairProc_eq (hfg i₀)
    simp only [e]
    exact sum_smul_eq_of_tsum_eq_one hw1 _
  have hYc : IsLGFPlusCont Y (mixMeasure w P) := ⟨hYm, fY, hfYm, hX⟩
  obtain ⟨F, hF, hFae⟩ := hD.locality (mixMeasure w P) Y hYc U
  exact ⟨F, hF, fun i => ae_of_ae_mixMeasure hw0 hFae i⟩

section Pathwise

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Pathwise locality**: if two LGF-plus-continuous inputs on one probability space agree on `U` a.s., then so do
their internal metrics on `U`. -/
theorem ae_internal_eq_of_ae_restrictTo_eqRd (hD : IsStrongExpMetric d ξ Q D) {g₁ g₂ : Ω → DistRd d}
    (h₁ : IsLGFPlusCont g₁ P) (h₂ : IsLGFPlusCont g₂ P) (U : TopologicalSpace.Opens (Rd d))
    (hU : ∀ᵐ ω ∂P, restrictTo U (g₁ ω) = restrictTo U (g₂ ω)) :
    ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, (D (g₁ ω)).internal U z w = (D (g₂ ω)).internal U z w := by
  obtain ⟨F, -, hF⟩ := universalLocalityRd hD U Bool (fun _ => Ω) (fun _ => P)
    (fun b => cond b g₁ g₂) (fun b => by cases b <;> assumption)
  filter_upwards [hF true, hF false, hU] with ω h1 h2 h3 z hz w hw
  have e1 : (D (g₁ ω)).internal U z w = F (restrictTo U (g₁ ω)) z w := h1 z hz w hw
  have e2 : (D (g₂ ω)).internal U z w = F (restrictTo U (g₂ ω)) z w := h2 z hz w hw
  rw [e1, e2, h3]

/-- the inclusion `𝓓(U) → 𝓓(ℝ^d)` does not change values -/
theorem coe_monoCLM_topRd (U : TopologicalSpace.Opens (Rd d)) (φ : TestOn U) :
    ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ : TestRd d) : Rd d → ℝ) = φ := by
  ext x
  simp [TestFunction.monoCLM_apply]

/-- two distributions with the same pairings against tests supported in `U` have the same restriction to `U` -/
theorem restrictTo_eq_of_apply_eqRd {U : TopologicalSpace.Opens (Rd d)} {x y : DistRd d}
    (h : ∀ φ : TestRd d, tsupport (φ : Rd d → ℝ) ⊆ U → x φ = y φ) : restrictTo U x = restrictTo U y := by
  ext φ
  show x (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ) =
    y (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ)
  refine h _ ?_
  rw [coe_monoCLM_topRd]
  exact φ.tsupport_subset

/-- **Pathwise locality**, pairing form. -/
theorem ae_internal_eq_of_ae_apply_eqRd (hD : IsStrongExpMetric d ξ Q D) {g₁ g₂ : Ω → DistRd d}
    (h₁ : IsLGFPlusCont g₁ P) (h₂ : IsLGFPlusCont g₂ P) (U : TopologicalSpace.Opens (Rd d))
    (hU : ∀ᵐ ω ∂P, ∀ φ : TestRd d, tsupport (φ : Rd d → ℝ) ⊆ U → g₁ ω φ = g₂ ω φ) :
    ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, (D (g₁ ω)).internal U z w = (D (g₂ ω)).internal U z w :=
  ae_internal_eq_of_ae_restrictTo_eqRd hD h₁ h₂ U (hU.mono fun _ hω => restrictTo_eq_of_apply_eqRd hω)

end Pathwise

/-! ## 2. Recovering a function from its values on a dense sequence -/

section Reg

/-- `⨆ₙ ⨅ {m (q k) (q k') : |q k − z| < 1/(n+1), |q k' − w| < 1/(n+1)}` -/
def regLimRd (q : ℕ → Rd d) (m : Rd d → Rd d → ℝ≥0∞) (z w : Rd d) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨅ k : ℕ × ℕ,
    if dist (q k.1) z < 1 / ((n : ℝ) + 1) ∧ dist (q k.2) w < 1 / ((n : ℝ) + 1) then
      m (q k.1) (q k.2) else ⊤

theorem measurable_regLimRd (q : ℕ → Rd d) : Measurable (regLimRd q) := by
  refine measurable_pi_iff.2 fun z => measurable_pi_iff.2 fun w => ?_
  refine Measurable.iSup fun n => Measurable.iInf fun k => ?_
  by_cases hk : dist (q k.1) z < 1 / ((n : ℝ) + 1) ∧ dist (q k.2) w < 1 / ((n : ℝ) + 1)
  · simp only [hk, and_self, ite_true]
    exact (measurable_pi_apply (q k.2)).comp (measurable_pi_apply (q k.1))
  · simp only [hk, ite_false]
    exact measurable_const

theorem regLimRd_congr (q : ℕ → Rd d) {m m' : Rd d → Rd d → ℝ≥0∞}
    (h : ∀ k k' : ℕ, m (q k) (q k') = m' (q k) (q k')) : regLimRd q m = regLimRd q m' := by
  funext z w
  unfold regLimRd
  congr 1
  funext n
  congr 1
  funext k
  rw [h k.1 k.2]

/-- **Recovery at points of continuity** -/
theorem regLimRd_eq {U : Set (Rd d)} {q : ℕ → Rd d} (hqU : ∀ k, q k ∈ U)
    (hqd : ∀ z ∈ U, ∀ ε : ℝ, 0 < ε → ∃ k, dist (q k) z < ε) {m : Rd d → Rd d → ℝ≥0∞} {z w : Rd d}
    (hz : z ∈ U) (hw : w ∈ U)
    (hm : ContinuousWithinAt (fun p : Rd d × Rd d => m p.1 p.2) (U ×ˢ U) (z, w)) :
    regLimRd q m z w = m z w := by
  have hnear : ∀ s : Set ℝ≥0∞, IsOpen s → m z w ∈ s → ∃ δ > 0, ∀ a b : Rd d, a ∈ U → b ∈ U →
      dist a z < δ → dist b w < δ → m a b ∈ s := by
    intro s hs hms
    have hev : ∀ᶠ p in 𝓝[U ×ˢ U] (z, w), m p.1 p.2 ∈ s := hm.preimage_mem_nhdsWithin
      (hs.mem_nhds hms)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨δ, hδ, fun a b ha hb haz hbw => ?_⟩
    have hmem : (a, b) ∈ ball (z, w) δ ∩ U ×ˢ U := by
      refine ⟨?_, ha, hb⟩
      rw [mem_ball, Prod.dist_eq]
      exact max_lt haz hbw
    exact hball hmem
  apply le_antisymm
  · refine iSup_le fun n => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hδm⟩ := hnear (Iio (⨅ k : ℕ × ℕ,
      if dist (q k.1) z < 1 / ((n : ℝ) + 1) ∧ dist (q k.2) w < 1 / ((n : ℝ) + 1) then
        m (q k.1) (q k.2) else ⊤)) isOpen_Iio hlt
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k₁, hk₁⟩ := hqd z hz (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ hn)
    obtain ⟨k₂, hk₂⟩ := hqd w hw (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ hn)
    have h1 := hδm (q k₁) (q k₂) (hqU k₁) (hqU k₂) (hk₁.trans_le (min_le_left _ _))
      (hk₂.trans_le (min_le_left _ _))
    have h2 := iInf_le (fun k : ℕ × ℕ =>
      if dist (q k.1) z < 1 / ((n : ℝ) + 1) ∧ dist (q k.2) w < 1 / ((n : ℝ) + 1) then
        m (q k.1) (q k.2) else ⊤) (k₁, k₂)
    simp only [hk₁.trans_le (min_le_right _ _), hk₂.trans_le (min_le_right _ _), and_self,
      ite_true] at h2
    exact (lt_irrefl _ (h2.trans_lt h1))
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨b, hcb, hb⟩ := exists_between hc
    obtain ⟨δ, hδ, hδm⟩ := hnear (Ioi b) isOpen_Ioi hb
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine hcb.trans_le (le_iSup_of_le n (le_iInf fun k => ?_))
    split_ifs with hk
    · exact (hδm _ _ (hqU k.1) (hqU k.2) (hk.1.trans hn) (hk.2.trans hn)).le
    · exact le_top

end Reg

/-! ## 3. Test functions and the recentred restriction -/

section Factor

/-- a test function of integral one supported in a nonempty open set -/
theorem exists_testRd_integral_eq_one {U : Set (Rd d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ρ : TestRd d, tsupport (ρ : Rd d → ℝ) ⊆ U ∧ ∫ x, ρ x = 1 := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU u hu
  let b : ContDiffBump u := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, subset_univ _⟩, ?_,
    b.integral_normed⟩
  show tsupport (b.normed volume) ⊆ U
  rw [b.tsupport_normed_eq]
  have hrb : b.rOut < r := by
    show r / 2 < r
    linarith
  exact (Metric.closedBall_subset_ball hrb).trans hball

theorem tsupport_sub_smul_subsetRd (f g : Rd d → ℝ) (c : ℝ) :
    tsupport (f - c • g) ⊆ tsupport f ∪ tsupport g := by
  have hs : support (f - c • g) ⊆ support f ∪ support g := by
    intro x hx
    by_contra hn
    simp only [mem_union, mem_support, not_or, not_not] at hn
    exact hx (by simp only [Pi.sub_apply, Pi.smul_apply, hn.1, hn.2, smul_zero, sub_zero])
  exact (closure_mono hs).trans closure_union.subset

/-- **The recentred restriction factors through the mean-zero pairings supported in `O`** (Doob–Dynkin). -/
theorem exists_measurable_restrict_recenterRd (O : Opens (Rd d)) {ρ : TestRd d}
    (hρO : tsupport (ρ : Rd d → ℝ) ⊆ O) (hρ : ∫ x, ρ x = 1) :
    ∃ R : (TestRd0On (O : Set (Rd d)) → ℝ) → DistOn O, Measurable R ∧
      ∀ x : DistRd d, R (pair0OnRd O x) = restrictTo O (recenter ρ x) := by
  have hG : Measurable[MeasurableSpace.comap (pair0OnRd (O : Set (Rd d))) MeasurableSpace.pi]
      fun x : DistRd d => restrictTo O (recenter ρ x) := by
    refine (@measurable_distOn_iff d O (DistRd d)
      (MeasurableSpace.comap (pair0OnRd (O : Set (Rd d))) MeasurableSpace.pi)
      (fun x : DistRd d => restrictTo O (recenter ρ x))).2 fun φ => ?_
    set ι : TestRd d := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := O) (Ω₂ := ⊤) φ with hιdef
    have hιc : (ι : Rd d → ℝ) = φ := coe_monoCLM_topRd O φ
    have hsupp : tsupport ((ι - (∫ x, ι x) • ρ : TestRd d) : Rd d → ℝ) ⊆ O := by
      have e : ((ι - (∫ x, ι x) • ρ : TestRd d) : Rd d → ℝ) = (ι : Rd d → ℝ) - (∫ x, ι x) • (ρ : Rd d → ℝ) :=
        rfl
      rw [e]
      refine (tsupport_sub_smul_subsetRd _ _ _).trans (union_subset ?_ hρO)
      rw [hιc]
      exact φ.tsupport_subset
    set e : TestRd0On (O : Set (Rd d)) := ⟨subMean hρ ι, hsupp⟩
    have he : (fun x : DistRd d => restrictTo O (recenter ρ x) φ) =
        (fun X : TestRd0On (O : Set (Rd d)) → ℝ => X e) ∘ pair0OnRd (O : Set (Rd d)) := by
      funext x
      show recenter ρ x ι = x (ι - (∫ x, ι x) • ρ)
      rw [recenter_apply]
    rw [he]
    exact (measurable_pi_apply e).comp (comap_measurable _)
  obtain ⟨R, hR, hRe⟩ := hG.exists_eq_measurable_comp
  exact ⟨R, hR, fun x => (congrFun hRe x).symm⟩

theorem recenter_addFun_testContRd (ρ : TestRd d) (x : DistRd d) (g : TestRd d) :
    recenter ρ (addFun x (testContRd g)) =
      addFun (addConst x (-(addFun x (testContRd g) ρ))) (testContRd g) := by
  simp only [recenter, addConst, addFun]
  abel

theorem addConst_recenterRd (ρ : TestRd d) (y : DistRd d) : addConst (recenter ρ y) (y ρ) = y := by
  rw [recenter, addConst_addConst, neg_add_cancel, addConst_zero]

end Factor

/-! ## 4. The `σ₀` functional -/

/-- **The `σ₀(U)` internal-metric functional in `ℝ^d`** ([C] Hypothesis 1.2 (ii) in the form used by [C] Prop 3.4 and
G §9; port of `SmallGammaGeodesics.CC.exists_isSigma0Metric`). For an assignment with the axioms of a strong exponential
metric (any `ξ`, `Q`) and an open `U` there is a measurable `dm` with `IsSigma0MetricRd D U dm`. -/
theorem exists_isSigma0MetricRd (hd : 1 ≤ d) {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) {U : Set (Rd d)} (hU : IsOpen U) : ∃ dm, IsSigma0MetricRd D U dm := by
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · refine ⟨fun _ _ _ => 0, measurable_const, fun P _ h g _ => ae_of_all _ fun ω =>
      ⟨1, one_pos, ENNReal.one_lt_top, fun z hz => ?_⟩⟩
    rw [hUe] at hz
    exact hz.elim
  obtain ⟨ρ, hρU, hρ⟩ := exists_testRd_integral_eq_one hU hUne
  set O : Opens (Rd d) := ⟨U, hU⟩ with hOdef
  obtain ⟨Ω₀, mΩ₀, P₀, h₀, hP₀, hh₀⟩ := exists_isWholeSpaceLGF hd
  set h₁ : Ω₀ → DistRd d := fun ω => recenter ρ (h₀ ω) with hh₁def
  have hh₁ : IsWholeSpaceLGF h₁ P₀ :=
    hh₀.addConst ((measurable_distOn_apply ρ).comp hh₀.measurable).neg
  obtain ⟨F, hFm, hF⟩ := hD.locality P₀ h₁ hh₁.isLGFPlusCont O
  have hlen₁ := hD.length P₀ h₁ hh₁.isLGFPlusCont
  obtain ⟨R, hRm, hR⟩ := exists_measurable_restrict_recenterRd O hρU hρ
  have : Nonempty U := hUne.to_subtype
  set q : ℕ → Rd d := fun k => (TopologicalSpace.denseSeq U k : Rd d) with hqdef
  have hqU : ∀ k, q k ∈ U := fun k => (TopologicalSpace.denseSeq U k).2
  have hqd : ∀ z ∈ U, ∀ ε : ℝ, 0 < ε → ∃ k, dist (q k) z < ε := by
    intro z hz ε hε
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq U).exists_dist_lt ⟨z, hz⟩ hε
    exact ⟨k, by rw [dist_comm]; exact hk⟩
  refine ⟨fun X => regLimRd q (F (R X)), (measurable_regLimRd q).comp (hFm.comp hRm), ?_⟩
  intro Ω _ P _ h g hh
  set y : Ω → DistRd d := fun ω => addFun (h ω) (testContRd g) with hydef
  set a : Ω → ℝ := fun ω => y ω ρ with hadef
  set X₂ : Ω → DistRd d := fun ω => recenter ρ (y ω) with hX₂def
  have hym : Measurable y := (measurable_addFun_left _).comp hh.measurable
  have ham : Measurable a := (measurable_distOn_apply ρ).comp hym
  have hX₂ : IsLGFPlusCont X₂ P := by
    have h1 := (hh.addConst ham.neg).isLGFPlusCont.addFun
      (measurable_const : Measurable fun _ : Ω => testContRd g)
    have e : (fun ω => addFun (addConst (h ω) ((-a) ω)) (testContRd g)) = X₂ := by
      funext ω
      exact (recenter_addFun_testContRd ρ (h ω) g).symm
    rwa [e] at h1
  have hlen₂ := hD.length P X₂ hX₂
  have hweyl := hD.weyl P X₂ hX₂
  -- the Cameron–Martin bound for the shift by `g`
  obtain ⟨Cg, -, hCg⟩ := exists_isCMBounded hd g.contDiff g.hasCompactSupport
  have hCg' : IsCMBounded (testContRd g) Cg := hCg
  have htr : ∀ k k' : ℕ, ∀ᵐ ω ∂P,
      (D (X₂ ω)).chainInf U (q k) (q k') = F (restrictTo O (X₂ ω)) (q k) (q k') := by
    intro k k'
    set u := q k
    set v := q k'
    have hf1 : Measurable fun x' : DistRd d => (D x').chainInf U u v :=
      (ContMetric.measurable_chainInf U).comp
        (hD.measurable.prodMk (measurable_const (a := (u, v))))
    have hf2 : Measurable fun x' : DistRd d => F (restrictTo O x') u v :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
        (hFm.comp (measurable_restrictTo O)))
    have hB' : MeasurableSet {x' : DistRd d | (D x').chainInf U u v ≠ F (restrictTo O x') u v} :=
      (measurableSet_eq_fun hf1 hf2).compl
    have hB : MeasurableSet[sigma0 d]
        (recenter ρ ⁻¹' {x' : DistRd d | (D x').chainInf U u v ≠ F (restrictTo O x') u v}) :=
      measurable_recenter_sigma0 hρ hB'
    obtain ⟨T, hT, hTB⟩ := MeasurableSpace.measurableSet_comap.1 hB
    -- null for the reference field
    have h0 : P₀ {ω | pair0Rd (h₀ ω) ∈ T} = 0 := by
      have e : {ω | pair0Rd (h₀ ω) ∈ T} = h₀ ⁻¹' (ev0 ⁻¹' T) := rfl
      rw [e, hTB, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hlen₁, hF] with ω hl hFω
      show ¬ ((D (h₁ ω)).chainInf U u v ≠ F (restrictTo O (h₁ ω)) u v)
      rw [not_not, ← ContMetric.internal_eq_chainInf _ hl hU]
      exact hFω u (hqU k) v (hqU k')
    -- the same for `h` (law transfer)
    have hTm : MeasurableSet T := hT
    have hlaw : P.map (pairProc h) = P₀.map (pairProc h₀) := hh.map_pairProc_eq hh₀
    have h0h : P {ω | pair0Rd (h ω) ∈ T} = 0 := by
      have e1 : {ω | pair0Rd (h ω) ∈ T} = pairProc h ⁻¹' T := rfl
      have e2 : {ω | pair0Rd (h₀ ω) ∈ T} = pairProc h₀ ⁻¹' T := rfl
      rw [e1, ← Measure.map_apply (measurable_pairProc hh.measurable) hTm, hlaw,
        Measure.map_apply (measurable_pairProc hh₀.measurable) hTm, ← e2, h0]
    -- and for `h + g` (Cameron–Martin)
    have h0y : P {ω | pair0Rd (addFun (h ω) (testContRd g)) ∈ T} = 0 := by
      have hb := lemma71_pair0_reverse hh (testContRd g) hCg' (by norm_num : (1 : ℝ) < 2) T hTm
      rw [h0h, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at hb
      exact nonpos_iff_eq_zero.1 hb
    have e : {ω | pair0Rd (addFun (h ω) (testContRd g)) ∈ T} = y ⁻¹' (ev0 ⁻¹' T) := rfl
    rw [e, hTB] at h0y
    refine (measure_eq_zero_iff_ae_notMem.1 h0y).mono fun ω hω => ?_
    have hω' : ¬ ((D (X₂ ω)).chainInf U u v ≠ F (restrictTo O (X₂ ω)) u v) := hω
    exact not_not.1 hω'
  have htr' : ∀ᵐ ω ∂P, ∀ k k' : ℕ,
      (D (X₂ ω)).chainInf U (q k) (q k') = F (restrictTo O (X₂ ω)) (q k) (q k') := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    exact htr k
  filter_upwards [hlen₂, hweyl, htr'] with ω hl hw ht
  refine ⟨ENNReal.ofReal (Real.exp (ξ * a ω)), ENNReal.ofReal_pos.2 (Real.exp_pos _),
    ENNReal.ofReal_lt_top, fun z hz w hw' => ?_⟩
  -- Weyl scaling by the constant `a ω`
  have hy : addFun (X₂ ω) (ContinuousMap.const (Rd d) (a ω)) = y ω := addConst_recenterRd ρ (y ω)
  have hD' : ∀ x x' : Rd d, ENNReal.ofReal ((D (y ω)).1 (x, x')) =
      weylScale ξ (ContinuousMap.const (Rd d) (a ω)) (D (X₂ ω)) x x' := by
    intro x x'
    rw [hw (ContinuousMap.const (Rd d) (a ω)) x x', hy]
  have h1 := internal_eq_of_eq_const (D := D (X₂ ω)) (D' := D (y ω)) hD' hU
    (c := ξ * a ω) (fun _ _ => rfl) z w
  show (D (y ω)).internal U z w = _
  rw [h1]
  congr 1
  have hRX : R (pair0OnRd U (y ω)) = restrictTo O (X₂ ω) := hR (y ω)
  show (D (X₂ ω)).internal U z w = regLimRd q (F (R (pair0OnRd U (y ω)))) z w
  rw [hRX, ← regLimRd_congr q (m := fun z w => (D (X₂ ω)).internal U z w) fun k k' => by
    rw [ContMetric.internal_eq_chainInf _ hl hU]
    exact ht k k']
  exact (regLimRd_eq hqU hqd hz hw'
    ((ContMetric.continuousOn_internal _ hl hU) (z, w) ⟨hz, hw'⟩)).symm

/-- **The functional read on a random field is `σ(h|_U)`-measurable modulo constants**: for any random distribution
`y`, `ω ↦ dm(pair0OnRd U (y ω))` is measurable for `HigherDimLQGMetric.fieldSigma0 y U` (the σ-algebra of the
mean-zero pairings supported in `U`). With `IsSigma0MetricRd`, events about `D_{h+g}(·,·;U)` that are invariant under
multiplying the metric by a positive constant are therefore `fieldSigma0`-events up to null sets. -/
theorem IsSigma0MetricRd.measurable_fieldSigma0 {D : DistRd d → ContMetric d} {U : Set (Rd d)}
    {dm : (TestRd0On U → ℝ) → Rd d → Rd d → ℝ≥0∞} (hdm : IsSigma0MetricRd D U dm) {Ω : Type*}
    (y : Ω → DistRd d) : Measurable[fieldSigma0 y U] fun ω => dm (pair0OnRd U (y ω)) :=
  hdm.1.comp (comap_measurable (fun ω (ψ : TestRd0On U) => y ω ψ.1.1))

/-- the instance at the exponent of the every-dimension surface -/
theorem exists_isSigma0MetricRd_distExp (hd : 1 ≤ d) {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {U : Set (Rd d)} (hU : IsOpen U) :
    ∃ dm, IsSigma0MetricRd D U dm :=
  exists_isSigma0MetricRd hd hD hU

end SmallParameterAllDim.Mob
