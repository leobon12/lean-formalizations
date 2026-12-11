import PositiveQMetric.S18.O12SpanCore

/-!
# O12-Span (weighted): the span event gives the discounted span without any `e^{ξ fb}` loss

The core's span clauses (`S18SurvivorLabelCoreRWSPd.hspanS/hwSb/hAΛ`, `S18/PathInsertCoresD.lean`)
measure the span in `D_ω`-length and pay the weight bound `W₀ = e^{ξ fb}` on top; from the span event
this costs `e^{2ξ fb}` (`O12Span.lean`, budget `hbud`). The paper bounds the discounted output's span
in the discounted geodesic's own time (Prop. 13.31, 4412–4416; Lemma 13.14 "independently of discount
depth"), with the span bound fixed **before** the discount depth (Lemma 13.28's proof, 4151–4152).
This file gives that form, with no loss:

* `t18o12_discountedSpan_base`: between two visits `τ₁ ≤ τ₂` of `closure (W i)` the
  `D_{ω−F}`-length of `IccExtend (s18BasePath Sel F ω)` is at most `Λ' u_{r_i}(z_i)(ω)`;
* `t18o12_weightedSpan_base`: the same for the `e^{−ξF}`-weighted `D_ω`-length
  (`weightedLen`, `len_weighted`; at a good field `D_{ω−F} = D_ω^{e^{−ξF}}`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-- **The discounted span from the span event, no loss.** At a good field with `x ≠ y`,
`D_{ω−F}[K](x, y) < ∞` and a constrained-geodesic selector, the span clause of event 4 at `ω` gives:
between two visits `τ₁ ≤ τ₂` of `closure (W i)`, the `D_{ω−F}`-length of the discounted output path on
`[τ₁, τ₂]` is at most `Λ' u_{r_i}(z_i)(ω)`. -/
theorem t18o12_discountedSpan_base (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfinF : (D (addFun ω (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    {Lab : Type} (Z : Finset Lab) (c : ℝ → ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Λ' q : ℝ) (W : Lab → Set (Space p.d))
    (hspan : ω ∈ i11SpanEvent p D Sel Z F (cappedConstraint (0 : Space p.d) R) x y c R zR radR
      Λ' q W) :
    ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₂ ∈ closure (W i) →
      (D (addFun ω (-F))).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel F ω)) τ₁ τ₂ ≤
        ENNReal.ofReal (Λ' * i11RawUnit p c (radR i) (zR i) ω) := by
  intro i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel ω hg F hfinF
  have hPτ : ∀ τ, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y
      (addFun ω (-F)) (τ * L') = IccExtend zero_le_one (s18BasePath Sel F ω) τ := fun τ => by
    simp only [s18CommonUnitPath, hLL', mul_div_cancel_right₀ τ hL'pos.ne', s18BasePath]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, τ * L' ∈ Icc 0
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F))) := by
    intro τ hτ
    rw [hLL']
    exact ⟨mul_nonneg hτ.1 hL'pos.le, by nlinarith [hτ.2]⟩
  have hT := (hspan i hi).1 (τ₁ * L') (hmem τ₁ hτ₁) (τ₂ * L') (hmem τ₂ hτ₂)
    (mul_le_mul_of_nonneg_right h12 hL'pos.le) (by rw [hPτ]; exact hv1) (by rw [hPτ]; exact hv2)
  rw [s18_len_eq_of_geodesic (D (addFun ω (-F))).toExtMetric x y _ hγc hγK hγ0 hγ1 hspeed hIL
    hτ₁.1 h12 hτ₂.2]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [hT])

/-- **The weighted span from the span event, no loss**: the `e^{−ξF}`-weighted `D_ω`-length of the
discounted output path between two visits of `closure (W i)` is at most `Λ' u_{r_i}(z_i)(ω)`. -/
theorem t18o12_weightedSpan_base (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfinF : (D (addFun ω (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    {Lab : Type} (Z : Finset Lab) (c : ℝ → ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Λ' q : ℝ) (W : Lab → Set (Space p.d))
    (hspan : ω ∈ i11SpanEvent p D Sel Z F (cappedConstraint (0 : Space p.d) R) x y c R zR radR
      Λ' q W) :
    ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₂ ∈ closure (W i) →
      (D ω).toExtMetric.weightedLen (fun v => Real.exp (-p.ξ.1 * F v))
          (IccExtend zero_le_one (s18BasePath Sel F ω)) τ₁ τ₂ ≤
        ENNReal.ofReal (Λ' * i11RawUnit p c (radR i) (zR i) ω) := by
  intro i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  have hD := t18o12_discountedSpan_base p D Sel x y hxy hSelRel ω hg F hfinF Z c zR radR Λ' q W
    hspan i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hw : Continuous (wt ∘ (D ω).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D (addFun ω (-F))).toExtMetric = (D ω).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel ω hg F hfinF
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F ω) with hγ
  have hcurveG : ((D ω).toExtMetric.weighted wt hw hpos).IsCurve γ τ₁ τ₂ := by
    rw [← hDg]; exact ⟨h12, hγc.2.mono (Icc_subset_Icc hτ₁.1 hτ₂.2)⟩
  have hfinG : ((D ω).toExtMetric.weighted wt hw hpos).len γ τ₁ τ₂ ≠ ⊤ := by
    rw [← hDg]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  obtain ⟨hcurveH, -⟩ := ((D ω).toExtMetric.rectifiable_weighted_iff wt hw hpos h12).mp
    ⟨hcurveG.2, hfinG⟩
  rw [← (D ω).toExtMetric.len_weighted wt hw hpos hcurveH, ← hDg]
  exact hD

end PositiveQMetric

#print axioms PositiveQMetric.t18o12_discountedSpan_base
#print axioms PositiveQMetric.t18o12_weightedSpan_base
