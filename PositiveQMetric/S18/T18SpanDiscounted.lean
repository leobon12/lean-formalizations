import PositiveQMetric.S18.T18SpanDiscountedCore
import PositiveQMetric.S18.AssemblyLedgerBuild
import PositiveQMetric.S18.AssemblyGoodFacts
import PositiveQMetric.S18.AssemblyLabelSurvivor
import PositiveQMetric.S18.AssemblySurvivorsAllowed

/-!
# L3-Span: the span of the discounted geodesic (QAUDIT-9 §H2.5, lemma L3; field 4)

Prop. 13.31, text lines 4412–4414 and 4426–4428 (PDF p. 83), with Lemma 13.14's last paragraph
(text 3462–3466): "Choose the span recurrence coefficient so small that its terminal term, iterated
from radius `r ∈ [ε²R, εR]` to `ε^ν R`, is `o(ε^{B₀+1} S)`. Then choose its high-density cap, and
only afterward the finite profiles." … "Outward annuli at each selected label are untouched by all
selected bumps up to the mesoscopic scale, so Lemma 13.14 bounds every discounted output's local
span independently of discount depth." — "For separated perturbation sites, iterate outward from a
working ball to the mesoscopic separation scale. All these annular arms and cores are untouched.
… This choice is independent of the eventual discount depth."

**Deterministic.** At a field `h` (the survivor = output field of `hlabCR`) and a continuous
profile sum `F` (`F_Z`), the discounted path is `s18BasePath Sel F h = Sel (pin (h − F))`, a
constant-speed `K_{0,R}`-geodesic of `D_{h−F} = D_h^{e^{−ξF}}`. If `n` of the first `N` nested
shells `cbox z (r₀ b^{-k}) ⊂ obox z (b r₀ b^{-k})` about the label site `z` are **locally** good for
`D_h` (`t18sdShellGood`: connectors inside the shell's buffer, Lemma 12.9's working buffer) and
`F = 0` on the band `r₀ b^{-N}/λ ≤ |· − z|_∞ ≤ λ b r₀` swept by those shells and buffers (the
annuli are untouched by `F_Z`), then those shells are good for `D_{h−F}` with the **same**
coefficient `C` (`S18/T18SpanDiscountedArm.lean`), and Lemma 13.13's contraction
(`S15.constrained_nested_span_bound`, via `t18pdc3a_visitSpan_le`) bounds the visit span of the
innermost cube `cbox z (r₀ b^{-N})` — hence of `closure W` for `W ⊆ cbox z (r₀ b^{-N})` — by
`(C/(1+C))^n` times the discounted geodesic's length. The recurrence coefficient `C/(1+C)` is the
shell constant of `D_h`, independent of `F` (of the profiles).

* `t18sd_visitSpan_weighted`: the metric-level statement (any metric `A`, weight `w = 1` on the band).
* `t18sd_basePath_speed`: the discounted path is a constant-speed `D_{h−F}`-geodesic at a good field.
* `t18sd_commonUnitPath_span`: the **unit-time form** (the ledger's `hspanB` shape): visits of
  `closure W` by the unit-speed common path of the base field `h − F` span at most
  `(C/(1+C))^n · D_{h−F}[K](x, y)`.
* **`t18_discountedGeodesic_span`**: the **`[0,1]`, `D_h`-length form** (the survivor core's
  `hspanS` shape): `D_h`-length of the discounted path between two visits of `closure W`
  `≤ e^{ξ f⁺} (C/(1+C))^n D_{h−F}[K](x, y)` when `F ≤ f⁺`.
* `t18sd_len_le_of_unitSpan`: any unit-time span bound `B` gives the `[0,1]`, `D_h`-length bound
  `e^{ξ f⁺} B`.
* `t18sd_commonUnitPath_coreSpan`, `t18_discountedGeodesic_coreSpan`: the **core form** (the
  paper's Lemma 13.14 recurrence with a free relative coefficient `ε`):
  `span ≤ q^n D_{h−F}[K](x, y) + Σ_{j<n} q^{n-1-j} s_j Y_j`, `q = ε/(1+ε)`, with the intrinsic
  cores `Y_j` of `D_h` on working sets where `F = 0`. Caveat: the project's core
  (`S15.constrained_core_shell`) lives on the **full** cube `cbox z ρ_k`, so `F = 0` there excludes
  a bump at the centre; see the report `planning/reports/L3-Span.md`.
* `t18sd_untouched_of_labels`, `t18sd_profileSum_abs_le`, `t18sd_commonLength_le`: the label-level
  facts (supports `hsuppf`, allowed subsets of `s18Forbidden S0 z Hsep`, `hfb`, `hFof`).
* `t18sd_hspanS`: the survivor core field `hspanS` of `S18SurvivorLabelCoreRWSPd` verbatim, for
  every allowed `Z` and `i ∈ Z`, with `Λw i := e^{2ξ fb} (C/(1+C))^n D_h[K](x, y)` (`t18sdSpanBound`).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The metric-level span bound -/

open Classical in
/-- **Lemma 13.13 for a geodesic of a weighted metric on untouched local shells.** Let `Q` be a
unit-speed `K`-geodesic of `A^w` on `[0, L]` with both endpoints outside `obox z (b r₀)`. If `n` of
the first `N` nested shells about `z` are locally good for `A` and `w = 1` on the band
`r₀ b^{-N}/λ ≤ |· − z|_∞ ≤ λ b r₀`, the visits of `cbox z (r₀ b^{-N})` span `≤ (C/(1+C))^n L`. -/
theorem t18sd_visitSpan_weighted {d : ℕ} (A : ExtMetric (Space d)) (wt : Space d → ℝ)
    (hw : Continuous (wt ∘ A.val)) (hpos : ∀ v, 0 < wt v) {K : Set (Space d)}
    {C b r₀ lam L : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀) (hlam : 1 ≤ lam)
    (Q : ℝ → K) (hgeo : ConstrainedGeodesic (A.weighted wt hw hpos) K Q 0 L)
    (hunit : HasUnitSpeedOn ((A.weighted wt hw hpos).pt ∘ fun t => (Q t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L))
    (z : Space d) (N n : ℕ)
    (hn : n ≤ ((Finset.range N).filter fun k => t18sdShellGood A K C b r₀ lam z k).card)
    (hw1 : ∀ v, r₀ / b ^ N / lam ≤ cubicalRadius (v - z) →
      cubicalRadius (v - z) ≤ lam * (b * r₀) → wt v = 1)
    (h0 : b * r₀ ≤ cubicalRadius ((Q 0 : Space d) - z))
    (hL : b * r₀ ≤ cubicalRadius ((Q L : Space d) - z)) :
    S15.visitSpan (fun t => (Q t : Space d)) L (HigherDimLFPP.DGZ.cbox z (r₀ / b ^ N)) ≤
      (C / (1 + C)) ^ n * L := by
  have hbpos : 0 < b := by linarith
  have hsub : ((Finset.range N).filter fun k => t18sdShellGood A K C b r₀ lam z k) ⊆
      ((Finset.range N).filter fun k =>
        t18pdc3aShellGood (A.weighted wt hw hpos) K C b r₀ z k) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    have hkN : k ≤ N := (Finset.mem_range.mp hk.1).le
    refine ⟨hk.1, t18sd_shellGood_weighted A wt hw hpos hb hr₀ hlam z k
      (fun v h1 h2 => hw1 v ?_ ?_) hk.2⟩
    · have h3 : r₀ / b ^ N ≤ r₀ / b ^ k :=
        div_le_div_of_nonneg_left hr₀.le (pow_pos hbpos k) (pow_le_pow_right₀ hb.le hkN)
      exact (div_le_div_of_nonneg_right h3 (by linarith)).trans h1
    · have h3 : r₀ / b ^ k ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ hb.le)
      refine h2.trans ?_
      have h4 : b * (r₀ / b ^ k) ≤ b * r₀ := mul_le_mul_of_nonneg_left h3 hbpos.le
      exact mul_le_mul_of_nonneg_left h4 (by linarith)
  exact t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont z N n
    (hn.trans (Finset.card_le_card hsub)) h0 hL

/-! ## The discounted path at a good field -/

/-- **The discounted path is a constant-speed geodesic of `D_{h−F}`** at a good field: with
`γ = IccExtend (s18BasePath Sel F h)` and `L' = D_{h−F}[K](x, y)`, `γ` is a `D_{h−F}`-curve in `K`
from `x` to `y` with speed bound `L'` (`i11_commonPath_speed` at the field `h − F`, whose pinned
metric is a constant multiple by `s18_pinBase_eq`). -/
theorem t18sd_basePath_speed (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤) :
    ∃ L' : ℝ≥0, 0 < (L' : ℝ) ∧
      s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) = L' ∧
      (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
        (L' : ℝ≥0∞) ∧
      (D (addFun h (-F))).toExtMetric.IsCurve
        (Set.IccExtend zero_le_one (s18BasePath Sel F h)) 0 1 ∧
      MapsTo (Set.IccExtend zero_le_one (s18BasePath Sel F h)) (Icc 0 1)
        (cappedConstraint (0 : Space p.d) R) ∧
      Set.IccExtend zero_le_one (s18BasePath Sel F h) 0 = x ∧
      Set.IccExtend zero_le_one (s18BasePath Sel F h) 1 = y ∧
      Appendix.MetricSpeedBound (fun a b => (D (addFun h (-F))).toExtMetric (a, b))
        (Set.IccExtend zero_le_one (s18BasePath Sel F h)) L' 0 1 := by
  have hw : Continuous ((fun v => Real.exp (-p.ξ.1 * F v)) ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hM : (D (s18Pin (addFun h (-F)))).toExtMetric =
      (D (addFun h (-F))).toExtMetric.scale
        (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-F)) 1 0))) (Real.exp_pos _) := by
    rw [s18_pinBase_eq p D hg F, s18_baseField_eq_weighted p D hg F]
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel (isCompact_cappedConstraint _ _) x y hxy hSelRel
      (addFun h (-F)) (Real.exp_pos _) hM hfin
  refine ⟨L', hL'pos, ?_, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩
  simp only [s18CommonLength, hIL, ENNReal.coe_toReal]

/-! ## The span of the discounted geodesic: unit-time form -/

open Classical in
/-- **The span of the discounted geodesic, unit-time form** (the shape of the ledger core's
`hspanB`). At a good field `h`, let `P` be the unit-speed common path of the base field `h − F`
(`s18CommonUnitPath`, length `L' = D_{h−F}[K](x, y)`). If `n` of the first `N` nested shells about
`z` are locally good for `D_h`, `F = 0` on the band `r₀ b^{-N}/λ ≤ |· − z|_∞ ≤ λ b r₀`,
`W ⊆ cbox z (r₀ b^{-N})` and both endpoints are outside `obox z (b r₀)`, then any two visits of
`closure W` are at most `(C/(1+C))^n L'` apart. -/
theorem t18sd_commonUnitPath_span (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) {C b r₀ lam : ℝ} (hC : 0 ≤ C) (hb : 1 < b)
    (hr₀ : 0 < r₀) (hlam : 1 ≤ lam) (N n : ℕ)
    (hn : n ≤ ((Finset.range N).filter fun k =>
      t18sdShellGood (D h).toExtMetric (cappedConstraint (0 : Space p.d) R) C b r₀ lam z k).card)
    (hF0 : ∀ v, r₀ / b ^ N / lam ≤ cubicalRadius (v - z) →
      cubicalRadius (v - z) ≤ lam * (b * r₀) → F v = 0)
    (hW : W ⊆ s18CBall z (r₀ / b ^ N))
    (hx : b * r₀ ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : b * r₀ ≤ cubicalRadius ((y : Space p.d) - z)) :
    ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
    ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₁ ∈
        closure W →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₂ ∈
        closure W →
      τ₂ - τ₁ ≤ (C / (1 + C)) ^ n *
        s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) := by
  set g := addFun h (-F) with hgdef
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hw : Continuous (wt ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D g).toExtMetric = (D h).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel h hg F hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F h) with hγ
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y g with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / (L' : ℝ)) := fun τ => by
    simp only [hPdef, s18CommonUnitPath, hLL', hγ, s18BasePath, hgdef]
  obtain ⟨hP, -, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D g).toExtMetric x y γ hγc hγK hγ0 hγ1 rfl hL'pos hspeed hIL P hPγ
  -- every value of `γ`, hence of `P`, lies in `K`
  have hγall : ∀ t, γ t ∈ cappedConstraint (0 : Space p.d) R := by
    intro t
    have h1 := hγK (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [hγ, Set.IccExtend_val] at h1
    rw [hγ, Set.IccExtend_apply]
    exact h1
  let Q : ℝ → cappedConstraint (0 : Space p.d) R := fun τ => ⟨P τ, by rw [hPγ]; exact hγall _⟩
  have hQ0 : Q 0 = x := Subtype.ext hP0
  have hQL : Q L' = y := Subtype.ext hPL
  have hgeo : ConstrainedGeodesic (D g).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L' := by
    refine ⟨hP, ?_⟩
    rw [S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL'pos.le le_rfl, hQ0, hQL, hIL, sub_zero,
      ENNReal.ofReal_coe_nnreal]
  have hPc : ContinuousOn P (Icc 0 (L' : ℝ)) := by
    rw [show P = fun τ => γ (τ / (L' : ℝ)) from funext hPγ]
    exact ((ContinuousMap.IccExtendCM (s18BasePath Sel F h)).continuous.comp
      (continuous_id.div_const _)).continuousOn
  rw [hDg] at hgeo hunit
  have hw1 : ∀ v, r₀ / b ^ N / lam ≤ cubicalRadius (v - z) →
      cubicalRadius (v - z) ≤ lam * (b * r₀) → wt v = 1 := by
    intro v h1 h2
    simp only [hwt, hF0 v h1 h2, mul_zero, Real.exp_zero]
  have h0 : b * r₀ ≤ cubicalRadius ((Q 0 : Space p.d) - z) := by rw [hQ0]; exact hx
  have hL : b * r₀ ≤ cubicalRadius ((Q L' : Space p.d) - z) := by rw [hQL]; exact hy
  have hspan := t18sd_visitSpan_weighted (D h).toExtMetric wt hw hpos hC hb hr₀ hlam Q hgeo
    hunit hPc z N n hn hw1 h0 hL
  -- visits of `closure W` are visits of the innermost cube
  have hbpos : 0 < b := by linarith
  have hrN : 0 ≤ r₀ / b ^ N := div_nonneg hr₀.le (pow_pos hbpos N).le
  have hclosed : IsClosed (s18CBall z (r₀ / b ^ N)) :=
    isClosed_le (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
      continuous_const
  have hcl : closure W ⊆ HigherDimLFPP.DGZ.cbox z (r₀ / b ^ N) := fun v hv =>
    (t18pdc3a_mem_cbox_iff hrN).mpr (closure_minimal hW hclosed hv)
  intro τ₁ hτ₁ τ₂ hτ₂ h1 h2
  rw [hLL'] at hτ₁ hτ₂ ⊢
  have hv1 : τ₁ ∈ S15.visitTimes (fun t => (Q t : Space p.d)) L'
      (HigherDimLFPP.DGZ.cbox z (r₀ / b ^ N)) := ⟨hτ₁, hcl h1⟩
  have hv2 : τ₂ ∈ S15.visitTimes (fun t => (Q t : Space p.d)) L'
      (HigherDimLFPP.DGZ.cbox z (r₀ / b ^ N)) := ⟨hτ₂, hcl h2⟩
  exact (S15.sub_le_visitSpan hv1 hv2).trans hspan

open Classical in
/-- **Unit-time form at the base field** (the ledger core's `hspanB` shape at a base field `ω`):
if the output `ω + F` is a good field carrying the local shells about `z`, and `F = 0` on the band,
the unit-speed common path of `ω` (`s18CommonUnitPath … ω`, i.e. `Sel (pin ω)`) has any two visits
of `closure W` at most `(C/(1+C))^n D_ω[K](x, y)` apart. -/
theorem t18sd_commonUnitPath_span_base (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (F : C(Space p.d, ℝ)) (hg : addFun ω F ∈ s18GoodField p D)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) {C b r₀ lam : ℝ} (hC : 0 ≤ C) (hb : 1 < b)
    (hr₀ : 0 < r₀) (hlam : 1 ≤ lam) (N n : ℕ)
    (hn : n ≤ ((Finset.range N).filter fun k =>
      t18sdShellGood (D (addFun ω F)).toExtMetric (cappedConstraint (0 : Space p.d) R) C b r₀
        lam z k).card)
    (hF0 : ∀ v, r₀ / b ^ N / lam ≤ cubicalRadius (v - z) →
      cubicalRadius (v - z) ≤ lam * (b * r₀) → F v = 0)
    (hW : W ⊆ s18CBall z (r₀ / b ^ N))
    (hx : b * r₀ ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : b * r₀ ≤ cubicalRadius ((y : Space p.d) - z)) :
    ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
    ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ₁ ∈ closure W →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ₂ ∈ closure W →
      τ₂ - τ₁ ≤ (C / (1 + C)) ^ n *
        s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω := by
  have hfin' : (D (addFun (addFun ω F) (-F))).toExtMetric.internal
      (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
    rw [addFun_neg]; exact hfin
  have key := t18sd_commonUnitPath_span p D Sel x y hxy hSelRel (addFun ω F) hg F hfin' z W hC hb
    hr₀ hlam N n hn hF0 hW hx hy
  rw [addFun_neg] at key
  exact key

/-! ## The span of the discounted geodesic: `[0, 1]` parametrization, `D_h`-length -/

open Classical in
/-- **L3 (QAUDIT-9 §H2.5): the span of the discounted geodesic.** At a good field `h` with profile
sum `F ≤ f⁺`, let `γ = IccExtend (s18BasePath Sel F h)` be the discounted path `Sel (pin (h − F))`
on `[0, 1]`. If `n` of the first `N` nested shells about the label site `z` are locally good for
`D_h` (`t18sdShellGood`), `F = 0` on the band `r₀ b^{-N}/λ ≤ |· − z|_∞ ≤ λ b r₀` (the shells and
their buffers are untouched by `F`), `W ⊆ cbox z (r₀ b^{-N})`, and both endpoints are outside
`obox z (b r₀)`, then between any two visits of `closure W` the `D_h`-length of `γ` is at most
`e^{ξ f⁺} (C/(1+C))^n D_{h−F}[K](x, y)`. The coefficient `C/(1+C)` is the shell constant of `D_h`:
it does not depend on `F`. -/
theorem t18_discountedGeodesic_span (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) {C b r₀ lam fp : ℝ} (hC : 0 ≤ C) (hb : 1 < b)
    (hr₀ : 0 < r₀) (hlam : 1 ≤ lam) (N n : ℕ)
    (hn : n ≤ ((Finset.range N).filter fun k =>
      t18sdShellGood (D h).toExtMetric (cappedConstraint (0 : Space p.d) R) C b r₀ lam z k).card)
    (hF0 : ∀ v, r₀ / b ^ N / lam ≤ cubicalRadius (v - z) →
      cubicalRadius (v - z) ≤ lam * (b * r₀) → F v = 0)
    (hW : W ⊆ s18CBall z (r₀ / b ^ N))
    (hx : b * r₀ ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : b * r₀ ≤ cubicalRadius ((y : Space p.d) - z))
    (hfp : ∀ v, F v ≤ fp) :
    ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₁ ∈ closure W →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₂ ∈ closure W →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel F h)) τ₁ τ₂ ≤
        ENNReal.ofReal (Real.exp (p.ξ.1 * fp) * ((C / (1 + C)) ^ n *
          s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)))) := by
  intro τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  set g := addFun h (-F) with hgdef
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hw : Continuous (wt ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D g).toExtMetric = (D h).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel h hg F hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F h) with hγ
  -- the unit-time bound at the times `τᵢ L'`
  have hunitT := t18sd_commonUnitPath_span p D Sel x y hxy hSelRel h hg F hfin z W hC hb hr₀
    hlam N n hn hF0 hW hx hy
  have hPτ : ∀ τ, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y g (τ * L') = γ τ := fun τ => by
    simp only [s18CommonUnitPath, hLL', mul_div_cancel_right₀ τ hL'pos.ne', hγ, s18BasePath,
      hgdef]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, τ * L' ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y g) := by
    intro τ hτ
    rw [hLL']
    exact ⟨mul_nonneg hτ.1 hL'pos.le, by nlinarith [hτ.2]⟩
  have hT := hunitT (τ₁ * L') (hmem τ₁ hτ₁) (τ₂ * L') (hmem τ₂ hτ₂) (by rw [hPτ]; exact hv1)
    (by rw [hPτ]; exact hv2)
  rw [hLL'] at hT
  -- the discounted length of the piece is `L' (τ₂ − τ₁)`
  have hlenG : (D g).toExtMetric.len γ τ₁ τ₂ = ENNReal.ofReal (L' * (τ₂ - τ₁)) :=
    s18_len_eq_of_geodesic (D g).toExtMetric x y γ hγc hγK hγ0 hγ1 hspeed hIL hτ₁.1 h12 hτ₂.2
  -- `D_h`-length `≤ e^{ξ f⁺}` × `D_{h−F}`-length
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hm : 0 < Real.exp (-p.ξ.1 * fp) := Real.exp_pos _
  have hlo : ∀ v ∈ (univ : Set (Space p.d)), Real.exp (-p.ξ.1 * fp) ≤ wt v := by
    intro v _
    simp only [hwt]
    exact Real.exp_le_exp.mpr (by nlinarith [hfp v])
  have hcurveG : ((D h).toExtMetric.weighted wt hw hpos).IsCurve γ τ₁ τ₂ := by
    rw [← hDg]; exact ⟨h12, hγc.2.mono (Icc_subset_Icc hτ₁.1 hτ₂.2)⟩
  have hfinG : ((D h).toExtMetric.weighted wt hw hpos).len γ τ₁ τ₂ ≠ ⊤ := by
    rw [← hDg, hlenG]; exact ENNReal.ofReal_ne_top
  obtain ⟨hcurveH, -⟩ := ((D h).toExtMetric.rectifiable_weighted_iff wt hw hpos h12).mp
    ⟨hcurveG.2, hfinG⟩
  have hcomp := S14.original_length_le_weighted (D h).toExtMetric wt hw hpos hm hlo
    ⟨h12, hcurveH⟩ (mapsTo_univ _ _)
  rw [← hDg, hlenG] at hcomp
  have hinv : 1 / Real.exp (-p.ξ.1 * fp) = Real.exp (p.ξ.1 * fp) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  rw [hinv] at hcomp
  refine hcomp.trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hLg : s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y g = L' := hLL'
  rw [hLg]
  nlinarith [hT]

/-! ## The core form (the paper's route: Lemma 13.14's recurrence with a tunable coefficient) -/

/-- **From a unit-time span bound to the `[0, 1]`, `D_h`-length form.** If any two visits of
`closure W` by the unit-speed common path of `h − F` are at most `B` apart, then between any two
visits of `closure W` by the discounted path `γ = IccExtend (s18BasePath Sel F h)` the
`D_h`-length of `γ` is at most `e^{ξ f⁺} B` (when `F ≤ f⁺`). -/
theorem t18sd_len_le_of_unitSpan (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (W : Set (Space p.d)) {fp B : ℝ} (hfp : ∀ v, F v ≤ fp)
    (hunitT : ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y
        (addFun h (-F))),
      ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₁ ∈
        closure W →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₂ ∈
        closure W → τ₂ - τ₁ ≤ B) :
    ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₁ ∈ closure W →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₂ ∈ closure W →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel F h)) τ₁ τ₂ ≤
        ENNReal.ofReal (Real.exp (p.ξ.1 * fp) * B) := by
  intro τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  set g := addFun h (-F) with hgdef
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hw : Continuous (wt ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D g).toExtMetric = (D h).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel h hg F hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F h) with hγ
  have hPτ : ∀ τ, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y g (τ * L') =
      γ τ := fun τ => by
    simp only [s18CommonUnitPath, hLL', mul_div_cancel_right₀ τ hL'pos.ne', hγ, s18BasePath,
      hgdef]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1,
      τ * L' ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y g) := by
    intro τ hτ
    rw [hLL']
    exact ⟨mul_nonneg hτ.1 hL'pos.le, by nlinarith [hτ.2]⟩
  have hT := hunitT (τ₁ * L') (hmem τ₁ hτ₁) (τ₂ * L') (hmem τ₂ hτ₂) (by rw [hPτ]; exact hv1)
    (by rw [hPτ]; exact hv2)
  have hlenG : (D g).toExtMetric.len γ τ₁ τ₂ = ENNReal.ofReal (L' * (τ₂ - τ₁)) :=
    s18_len_eq_of_geodesic (D g).toExtMetric x y γ hγc hγK hγ0 hγ1 hspeed hIL hτ₁.1 h12 hτ₂.2
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hm : 0 < Real.exp (-p.ξ.1 * fp) := Real.exp_pos _
  have hlo : ∀ v ∈ (univ : Set (Space p.d)), Real.exp (-p.ξ.1 * fp) ≤ wt v := by
    intro v _
    simp only [hwt]
    exact Real.exp_le_exp.mpr (by nlinarith [hfp v])
  have hcurveG : ((D h).toExtMetric.weighted wt hw hpos).IsCurve γ τ₁ τ₂ := by
    rw [← hDg]; exact ⟨h12, hγc.2.mono (Icc_subset_Icc hτ₁.1 hτ₂.2)⟩
  have hfinG : ((D h).toExtMetric.weighted wt hw hpos).len γ τ₁ τ₂ ≠ ⊤ := by
    rw [← hDg, hlenG]; exact ENNReal.ofReal_ne_top
  obtain ⟨hcurveH, -⟩ := ((D h).toExtMetric.rectifiable_weighted_iff wt hw hpos h12).mp
    ⟨hcurveG.2, hfinG⟩
  have hcomp := S14.original_length_le_weighted (D h).toExtMetric wt hw hpos hm hlo
    ⟨h12, hcurveH⟩ (mapsTo_univ _ _)
  rw [← hDg, hlenG] at hcomp
  have hinv : 1 / Real.exp (-p.ξ.1 * fp) = Real.exp (p.ξ.1 * fp) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  rw [hinv] at hcomp
  refine hcomp.trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  nlinarith [hT]

/-- **The core form of L3, unit time** (Lemma 13.14's recurrence, paper 3424–3466, as used in
Prop. 13.31, 4412–4414). At a good field `h`, let `P` be the unit-speed common path of `h − F`
(length `L' = D_{h−F}[K](x, y)`). Let `cbox z (ρ k) ⊆ U k ⊆ K` be nested working sets untouched by
`F` (`F = 0` on `U k`) on which the intrinsic cores of `D_h` with relative coefficient `ε` and
units `s k` are at most `Y k`. If `W ⊆ cbox z (ρ n)` and both endpoints are outside
`obox z (ρ 0)`, then any two visits of `closure W` are at most
`q^n L' + Σ_{j<n} q^{n-1-j} s_j Y_j` apart, `q = ε/(1+ε)`. The coefficient `ε` is free (chosen
before the profiles); the cores are those of `D_h`, independent of `F`. -/
theorem t18sd_commonUnitPath_coreSpan (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) (U : ℕ → Set (Space p.d))
    (hUK : ∀ k, U k ⊆ cappedConstraint (0 : Space p.d) R) (hF0 : ∀ k, ∀ v ∈ U k, F v = 0)
    (ρ : ℕ → ℝ) (hρpos : ∀ k, 0 < ρ k) (hρ : ∀ k, ρ (k + 1) ≤ ρ k)
    {ε : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k)
    (hKU : ∀ k, HigherDimLFPP.DGZ.cbox z (ρ k) ⊆ U k)
    (hcore : ∀ k, S15.localCoreExcess (S15.localRho (D h).toExtMetric (U k))
      (HigherDimLFPP.DGZ.cbox z (ρ k)) (HigherDimLFPP.DGZ.cbox z (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox z (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    (n : ℕ) (hW : W ⊆ s18CBall z (ρ n))
    (hx : ρ 0 ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : ρ 0 ≤ cubicalRadius ((y : Space p.d) - z)) :
    ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
    ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₁ ∈
        closure W →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₂ ∈
        closure W →
      τ₂ - τ₁ ≤ (ε / (1 + ε)) ^ n *
          s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set g := addFun h (-F) with hgdef
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hw : Continuous (wt ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D g).toExtMetric = (D h).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel h hg F hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F h) with hγ
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y g
    with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / (L' : ℝ)) := fun τ => by
    simp only [hPdef, s18CommonUnitPath, hLL', hγ, s18BasePath, hgdef]
  obtain ⟨hP, -, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D g).toExtMetric x y γ hγc hγK hγ0 hγ1 rfl hL'pos hspeed hIL P hPγ
  have hγall : ∀ t, γ t ∈ cappedConstraint (0 : Space p.d) R := by
    intro t
    have h1 := hγK (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [hγ, Set.IccExtend_val] at h1
    rw [hγ, Set.IccExtend_apply]
    exact h1
  let Q : ℝ → cappedConstraint (0 : Space p.d) R := fun τ => ⟨P τ, by rw [hPγ]; exact hγall _⟩
  have hQ0 : Q 0 = x := Subtype.ext hP0
  have hQL : Q L' = y := Subtype.ext hPL
  have hgeo : ConstrainedGeodesic (D g).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L' := by
    refine ⟨hP, ?_⟩
    rw [S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL'pos.le le_rfl, hQ0, hQL, hIL, sub_zero,
      ENNReal.ofReal_coe_nnreal]
  have hPc : ContinuousOn P (Icc 0 (L' : ℝ)) := by
    rw [show P = fun τ => γ (τ / (L' : ℝ)) from funext hPγ]
    exact ((ContinuousMap.IccExtendCM (s18BasePath Sel F h)).continuous.comp
      (continuous_id.div_const _)).continuousOn
  rw [hDg] at hgeo hunit
  have hU1 : ∀ k, ∀ v ∈ U k, wt v = 1 := by
    intro k v hv
    simp only [hwt, hF0 k v hv, mul_zero, Real.exp_zero]
  have hanti : Antitone ρ := antitone_nat_of_succ_le hρ
  have hend : ∀ k, (Q 0 : Space p.d) ∉ HigherDimLFPP.DGZ.obox z (ρ k) ∧
      (Q L' : Space p.d) ∉ HigherDimLFPP.DGZ.obox z (ρ k) := by
    intro k
    have hk : ρ k ≤ ρ 0 := hanti (Nat.zero_le k)
    rw [hQ0, hQL]
    exact ⟨fun hm => absurd ((t18sd_mem_obox_iff (hρpos k)).mp hm) (not_lt.mpr (hk.trans hx)),
      fun hm => absurd ((t18sd_mem_obox_iff (hρpos k)).mp hm) (not_lt.mpr (hk.trans hy))⟩
  have hspan := t18sd_coreSpan_weighted (D h).toExtMetric hg.2.2 wt hw hpos U hUK hU1 z ρ hρ hε
    sU Y hsU hY hKU hcore Q hgeo hunit hPc hend n
  have hclosed : IsClosed (s18CBall z (ρ n)) :=
    isClosed_le (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
      continuous_const
  have hcl : closure W ⊆ HigherDimLFPP.DGZ.cbox z (ρ n) := fun v hv =>
    (t18pdc3a_mem_cbox_iff (hρpos n).le).mpr (closure_minimal hW hclosed hv)
  intro τ₁ hτ₁ τ₂ hτ₂ h1 h2
  rw [hLL'] at hτ₁ hτ₂ ⊢
  have hv1 : τ₁ ∈ S15.visitTimes (fun t => (Q t : Space p.d)) L'
      (HigherDimLFPP.DGZ.cbox z (ρ n)) := ⟨hτ₁, hcl h1⟩
  have hv2 : τ₂ ∈ S15.visitTimes (fun t => (Q t : Space p.d)) L'
      (HigherDimLFPP.DGZ.cbox z (ρ n)) := ⟨hτ₂, hcl h2⟩
  exact (S15.sub_le_visitSpan hv1 hv2).trans hspan

/-- **The core form of L3, `[0, 1]` parametrization, `D_h`-length** (the survivor core's `hspanS`
shape with `Λw = e^{ξ f⁺} (q^n D_{h−F}[K](x, y) + Σ_{j<n} q^{n-1-j} s_j Y_j)`). Hypotheses as in
`t18sd_commonUnitPath_coreSpan`, plus `F ≤ f⁺`. -/
theorem t18_discountedGeodesic_coreSpan (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) (U : ℕ → Set (Space p.d))
    (hUK : ∀ k, U k ⊆ cappedConstraint (0 : Space p.d) R) (hF0 : ∀ k, ∀ v ∈ U k, F v = 0)
    (ρ : ℕ → ℝ) (hρpos : ∀ k, 0 < ρ k) (hρ : ∀ k, ρ (k + 1) ≤ ρ k)
    {ε fp : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k)
    (hKU : ∀ k, HigherDimLFPP.DGZ.cbox z (ρ k) ⊆ U k)
    (hcore : ∀ k, S15.localCoreExcess (S15.localRho (D h).toExtMetric (U k))
      (HigherDimLFPP.DGZ.cbox z (ρ k)) (HigherDimLFPP.DGZ.cbox z (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox z (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    (n : ℕ) (hW : W ⊆ s18CBall z (ρ n))
    (hx : ρ 0 ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : ρ 0 ≤ cubicalRadius ((y : Space p.d) - z)) (hfp : ∀ v, F v ≤ fp) :
    ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₁ ∈ closure W →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₂ ∈ closure W →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel F h)) τ₁ τ₂ ≤
        ENNReal.ofReal (Real.exp (p.ξ.1 * fp) * ((ε / (1 + ε)) ^ n *
          s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) +
          ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j))) :=
  t18sd_len_le_of_unitSpan p D Sel x y hxy hSelRel h hg F hfin W hfp
    (t18sd_commonUnitPath_coreSpan p D Sel x y hxy hSelRel h hg F hfin z W U hUK hF0 ρ hρpos hρ
      hε sU Y hsU hY hKU hcore n hW hx hy)

/-! ## Label-level facts -/

/-- In an allowed subset (no two members within `Hsep`), distinct members are `Hsep`-apart. -/
theorem t18sd_allowed_sep {d : ℕ} {α : Type*} [DecidableEq α] {S0 Z : Finset α}
    {z : α → Space d} {Hsep : ℝ} (hZ : S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z)
    {i j : α} (hi : i ∈ Z) (hj : j ∈ Z) (hij : i ≠ j) : Hsep ≤ cubicalRadius (z j - z i) := by
  have h1 := hZ.2 i hi j hj hij
  unfold s18Forbidden at h1
  rw [Finset.mem_filter, not_and, not_lt] at h1
  exact h1 (hZ.1 hj)

/-- **The selected bumps leave the label's shells untouched.** For an allowed subset `Z`, a label
`i ∈ Z` whose own support lies inside `r_in` of its site and whose companions are `Hsep`-apart with
`r_out + gm·radM ≤ Hsep`, the profile sum `F_Z = ∑_{j ∈ Z} f_j` vanishes on the band
`r_in ≤ |· − z_i|_∞ ≤ r_out`. -/
theorem t18sd_untouched_of_labels {d : ℕ} {α : Type*} [DecidableEq α] (S0 : Finset α)
    (z : α → Space d) (rad : α → ℝ) (f : α → Space d → ℝ) (F : C(Space d, ℝ)) {gm Hsep radM r_in r_out : ℝ}
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {v | cubicalRadius (v - z i) < gm * rad i})
    (hradM : ∀ i ∈ S0, rad i ≤ radM) (hgm : 0 ≤ gm) (hin : gm * radM ≤ r_in)
    (hsep : r_out + gm * radM ≤ Hsep) (Z : Finset α)
    (hZ : S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z) (hF : ∀ v, F v = ∑ j ∈ Z, f j v)
    {i : α} (hi : i ∈ Z) :
    ∀ v, r_in ≤ cubicalRadius (v - z i) → cubicalRadius (v - z i) ≤ r_out → F v = 0 := by
  intro v h1 h2
  rw [hF v]
  refine Finset.sum_eq_zero fun j hj => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hv
  have hlt : cubicalRadius (v - z j) < gm * rad j := hsuppf j (hZ.1 hj) hv
  have hrj : gm * rad j ≤ gm * radM := mul_le_mul_of_nonneg_left (hradM j (hZ.1 hj)) hgm
  by_cases hji : j = i
  · subst hji; linarith
  · have hs := t18sd_allowed_sep hZ hi hj (Ne.symm hji)
    have htri := cubicalRadius_sub_le (z j) v (z i)
    rw [s18_cubicalRadius_comm (z j) v] at htri
    linarith

/-- **The profile sum of an allowed subset is bounded by `fb`**: its bumps have disjoint supports
(they are `2 gm radM ≤ Hsep` apart), so at most one term is nonzero. -/
theorem t18sd_profileSum_abs_le {d : ℕ} {α : Type*} [DecidableEq α] (S0 : Finset α)
    (z : α → Space d) (rad : α → ℝ) (f : α → Space d → ℝ) {gm Hsep radM fb : ℝ}
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {v | cubicalRadius (v - z i) < gm * rad i})
    (hradM : ∀ i ∈ S0, rad i ≤ radM) (hgm : 0 ≤ gm) (hsep2 : 2 * (gm * radM) ≤ Hsep)
    (hfb : ∀ i v, |f i v| ≤ fb) (hfb0 : 0 ≤ fb) (Z : Finset α)
    (hZ : S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z) (v : Space d) :
    |∑ j ∈ Z, f j v| ≤ fb := by
  have hnear : ∀ j ∈ Z, f j v ≠ 0 → cubicalRadius (v - z j) < gm * radM := by
    intro j hj hne
    have h1 := hsuppf j (hZ.1 hj) (subset_tsupport _ hne)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (hradM j (hZ.1 hj)) hgm)
  by_cases hex : ∃ i ∈ Z, f i v ≠ 0
  · obtain ⟨i, hi, hne⟩ := hex
    rw [Finset.sum_eq_single i]
    · exact hfb i v
    · intro j hj hji
      by_contra hne'
      have hs := t18sd_allowed_sep hZ hi hj (Ne.symm hji)
      have htri := cubicalRadius_sub_le (z j) v (z i)
      rw [s18_cubicalRadius_comm (z j) v] at htri
      have := hnear j hj hne'
      have := hnear i hi hne
      linarith
    · intro hi'; exact absurd hi hi'
  · push Not at hex
    rw [Finset.sum_eq_zero hex, abs_zero]
    exact hfb0

/-- **The discounted length is at most `e^{ξ f⁻}` times the original one** when `F ≥ −f⁻`. -/
theorem t18sd_commonLength_le (p : Parameters) (D : Rule p) {K : Set (Space p.d)} (x y : K)
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) {fn : ℝ}
    (hfn : ∀ v, -fn ≤ F v) :
    (D (addFun h (-F))).toExtMetric.internal K (x, y) ≤
      ENNReal.ofReal (Real.exp (p.ξ.1 * fn)) * (D h).toExtMetric.internal K (x, y) := by
  have hw : Continuous ((fun v => Real.exp (-p.ξ.1 * F v)) ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  rw [s18_baseField_eq_weighted p D hg F]
  refine t18sd_internal_weighted_le (D h).toExtMetric _ hw (fun _ => Real.exp_pos _)
    (Real.exp_pos _) (fun v => Real.exp_le_exp.mpr ?_) K (x, y)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  nlinarith [hfn v]

/-- The span bound of the survivor core: `e^{ξ fb} (C/(1+C))^n (e^{ξ fb} L)`. -/
def t18sdSpanBound (ξ fb C : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  Real.exp (ξ * fb) * ((C / (1 + C)) ^ n * (Real.exp (ξ * fb) * L))

open Classical in
/-- **The survivor core's `hspanS`, verbatim, from local shells at the labels.** Data as in
`S18SurvivorLabelCoreRWSPd` (`hsuppf`, `hFof`, `hfb`, `rad ≤ radM`, the forbidden pairs at
distance `< Hsep`); at every label site `z i`, `n` of the first `N` nested shells
`r₀ b^{-k}` are locally good for `D_h`; the label's own support is inside the innermost buffer
(`gm·radM ≤ r₀ b^{-N}/λ`), the companions are beyond the outermost one
(`λ b r₀ + gm·radM ≤ Hsep`); `W i ⊆ cbox (z i) (r₀ b^{-N})`; both endpoints are outside
`obox (z i) (b r₀)`. Then for every allowed `Z` and `i ∈ Z` the `D_h`-length of the discounted
path between two visits of `closure (W i)` is at most `t18sdSpanBound ξ fb C n (D_h[K](x, y))`. -/
theorem t18sd_hspanS (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D)
    (hfinh : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    {α : Type*} [DecidableEq α] (S0 : Finset α) (z : α → Space p.d) (rad : α → ℝ)
    (f : α → Space p.d → ℝ) (Fof : Finset α → C(Space p.d, ℝ)) (W : α → Set (Space p.d))
    {gm Hsep radM fb C b r₀ lam : ℝ} (N n : ℕ)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {v | cubicalRadius (v - z i) < gm * rad i})
    (hradM : ∀ i ∈ S0, rad i ≤ radM) (hgm : 0 ≤ gm) (hfb : ∀ i v, |f i v| ≤ fb)
    (hFof : ∀ Z v, Fof Z v = ∑ i ∈ Z, f i v)
    (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀) (hlam : 1 ≤ lam)
    (hin : gm * radM ≤ r₀ / b ^ N / lam) (hsep : lam * (b * r₀) + gm * radM ≤ Hsep)
    (hn : ∀ i ∈ S0, n ≤ ((Finset.range N).filter fun k =>
      t18sdShellGood (D h).toExtMetric (cappedConstraint (0 : Space p.d) R) C b r₀ lam (z i)
        k).card)
    (hW : ∀ i ∈ S0, W i ⊆ s18CBall (z i) (r₀ / b ^ N))
    (hx : ∀ i ∈ S0, b * r₀ ≤ cubicalRadius ((x : Space p.d) - z i))
    (hy : ∀ i ∈ S0, b * r₀ ≤ cubicalRadius ((y : Space p.d) - z i)) :
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i) →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) τ₁ τ₂ ≤
        ENNReal.ofReal (t18sdSpanBound p.ξ.1 fb C n
          (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h)) := by
  intro Z hZ _ i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  have hiS : i ∈ S0 := hZ.1 hi
  have hfb0 : 0 ≤ fb := (abs_nonneg _).trans (hfb i (z i))
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hbpos : 0 < b := by linarith
  -- `2 gm radM ≤ Hsep`
  have hrin : r₀ / b ^ N / lam ≤ lam * (b * r₀) := by
    have h1 : r₀ / b ^ N ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ hb.le)
    have h2 : r₀ / b ^ N / lam ≤ r₀ / b ^ N := div_le_self (div_nonneg hr₀.le
      (pow_pos hbpos N).le) hlam
    have h3 : r₀ ≤ b * r₀ := by nlinarith
    have h4 : b * r₀ ≤ lam * (b * r₀) := by nlinarith
    linarith
  have hsep2 : 2 * (gm * radM) ≤ Hsep := by linarith
  have habs := t18sd_profileSum_abs_le S0 z rad f hsuppf hradM hgm hsep2 hfb hfb0 Z hZ
  have hFup : ∀ v, Fof Z v ≤ fb := fun v => by
    rw [hFof Z v]; exact (le_abs_self _).trans (habs v)
  have hFlo : ∀ v, -fb ≤ Fof Z v := fun v => by
    rw [hFof Z v]; exact neg_le_of_abs_le (habs v)
  have hF0 := t18sd_untouched_of_labels S0 z rad f (Fof Z) hsuppf hradM hgm hin hsep Z hZ
    (hFof Z) hi
  -- the discounted length is at most `e^{ξ fb}` times the original one; both finite
  have hcmp := t18sd_commonLength_le p D x y h hg (Fof Z) hFlo
  have hfin : (D (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤ :=
    lt_of_le_of_lt hcmp (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinh)
  have hLcmp : s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-Fof Z)) ≤
      Real.exp (p.ξ.1 * fb) * s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h := by
    unfold s18CommonLength
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinh.ne) hcmp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hmain := t18_discountedGeodesic_span p D Sel x y hxy hSelRel h hg (Fof Z) hfin (z i)
    (W i) hC hb hr₀ hlam N n (hn i hiS) hF0 (hW i hiS) (hx i hiS) (hy i hiS) hFup τ₁ τ₂ hτ₁ hτ₂
    h12 hv1 hv2
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold t18sdSpanBound
  have hq : 0 ≤ (C / (1 + C)) ^ n := pow_nonneg (div_nonneg hC (by linarith)) n
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left hLcmp hq

end PositiveQMetric

#print axioms PositiveQMetric.t18sd_allArm_weighted
#print axioms PositiveQMetric.t18sd_visitSpan_weighted
#print axioms PositiveQMetric.t18sd_commonUnitPath_span
#print axioms PositiveQMetric.t18sd_commonUnitPath_span_base
#print axioms PositiveQMetric.t18_discountedGeodesic_span
#print axioms PositiveQMetric.t18sd_hspanS
#print axioms PositiveQMetric.t18sd_internal_weighted_eq_of_one
#print axioms PositiveQMetric.t18sd_localCoreExcess_weighted_eq
#print axioms PositiveQMetric.t18sd_coreSpan_weighted
#print axioms PositiveQMetric.t18sd_len_le_of_unitSpan
#print axioms PositiveQMetric.t18sd_commonUnitPath_coreSpan
#print axioms PositiveQMetric.t18_discountedGeodesic_coreSpan
