import PositiveQMetric.S18.O12SpanWeighted
import PositiveQMetric.S18.O12Span
import PositiveQMetric.S18.O1BoxDefs
import PositiveQMetric.S18.T18F4Gate

/-!
# O12C7: field 4's obligation O12 at the C7 core (the span fields `hinter`, `hspanS`, `hAΛ`)

QAUDIT-9 §K′3 item 8 = §K5 item 6 = §J8 item 6 (O12C6) at the C7 core: `T18F4O12G`'s conclusion
retyped to the C6/C7 core's span fields, with
* `hspanS` in the **discounted metric**: the `e^{−ξ F_Z}`-weighted `D_ω`-length of the discounted
  output path between two visits of `closure (W i)` (§J2's text; `W₀` removed);
* `hAΛ : Λw i ≤ θ_i.A · e^{ξ h_{r_i}(z_i)}` (no `W₀ = e^{ξ fb}` factor), needing only the contract's
  `θ_i.A = A' c(r_i)` and `K.h_span : 0 < Λ' ∧ Λ' ≤ A'`;
* `hinter` verbatim;
* the span unit kept at `t18c4radR i` (the sphere average in `hAΛ` is at the label radius
  `r = 64^{j+1}`, not at the C7 core's `rad = r/2`).

Results (all proved, standard axioms):
* `t18o12c7_internal_weighted_le_on`: a weight `≤ M` **on `U`** multiplies internal distances on `U` by
  at most `M` (local form of `t18sd_internal_weighted_le`);
* `t18o12c7_fin_discounted`: at a good field, `D_ω[K_{0,R}](x, y) < ∞` gives
  `D_{ω−F}[K_{0,R}](x, y) < ∞` for **every** continuous `F` (compactness of `K_{0,R}`; no bound
  `|F| ≤ fb`, unlike `t18o12_fin_discounted`);
* `t18o12c7_ofReal_span_le_budget`: `0 ≤ Λ' ≤ A'` gives `ofReal(Λ' c e^{ξ s}) ≤ ofReal(A' c / e^{−ξ s})`
  for every sign of `c`;
* `T18CoreSpanAtC7` (the C7 span fields at one realization) and **`t18o12c7_coreSpanAt`**: they hold,
  for every `Hsep`, from the span event at the allowed outputs, the contract's `hA` and `0 ≤ Λ' ≤ A'`;
  `Λw i := θ_i.A e^{ξ h_{r_i}(z_i)}` — no `fb` anywhere;
* the gate form `T18SurvivorSpanEventC7` (O11C7's conclusion), `T18DiscountedSpanInputC7`,
  **`T18F4O12C7`** and **`t18F4_o12C7 : T18F4O12C7 p`**. The C7 builder's premise is a parameter
  `Prem` (the C7 builder premise — O13C7's, with QAUDIT-9 §L2's (S), (C), (D) and `c7Nν` — is not yet
  in Lean; O12C7 does not read it), and the conclusion holds for every `Hsep` (in particular §L2's
  `2·t18MesoRadius R (c7Nν ε ν) + εR` and the gate's `(2 + ρc)·εR`).

Report: `planning/reports/O12C7.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section
-- the gate statements name every hypothesis for documentation; most names are not referenced
set_option linter.unusedVariables false

/-! ## §1. Finiteness of the discounted distance for every continuous discount -/

/-- **A weight `≤ M` on `U` multiplies internal distances on `U` by at most `M`** (the curves of the
internal metric on `U` stay in `U`, so only the weight on `U` matters; local form of
`t18sd_internal_weighted_le`). -/
theorem t18o12c7_internal_weighted_le_on {α : Type*} (A : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ A.val)) (hpos : ∀ v, 0 < w v) {M : ℝ} (hM : 0 < M) (U : Set α)
    (hwM : ∀ v ∈ U, w v ≤ M) (p : U × U) :
    (A.weighted w hw hpos).internal U p ≤ ENNReal.ofReal M * A.internal U p := by
  set m : ℝ≥0∞ := ENNReal.ofReal M with hm
  have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  have hmt : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : m⁻¹ * (A.weighted w hw hpos).internal U p ≤ A.internal U p := by
    rw [A.internal_eq_iInf_len U p]
    refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
      le_iInf fun hU => le_iInf fun ha => le_iInf fun hb => ?_
    by_cases hfin : A.len P a b = ⊤
    · rw [hfin]; exact le_top
    obtain ⟨hcW, -⟩ := (A.rectifiable_weighted_iff w hw hpos hP.1).mpr ⟨hP.2, hfin⟩
    have h1 := (A.weighted w hw hpos).internal_le_len U ⟨hP.1, hcW⟩ hU
    have hpe : ((⟨P a, hU (left_mem_Icc.mpr hP.1)⟩, ⟨P b, hU (right_mem_Icc.mpr hP.1)⟩) :
        U × U) = p := Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [hpe] at h1
    have h2 : (A.weighted w hw hpos).len P a b ≤ m * A.len P a b := by
      rw [A.len_weighted w hw hpos hP.2]
      exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        (fun t ht => hwM (P t) (hU ht))
    calc m⁻¹ * (A.weighted w hw hpos).internal U p ≤ m⁻¹ * (m * A.len P a b) :=
          mul_le_mul_right (h1.trans h2) _
      _ = A.len P a b := by rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hmt, one_mul]
  calc (A.weighted w hw hpos).internal U p =
        m * (m⁻¹ * (A.weighted w hw hpos).internal U p) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
    _ ≤ m * A.internal U p := mul_le_mul_right key _

/-- **The discounted distance on the capped constraint is finite for every continuous discount.** At a
good field, `D_ω[K_{0,R}](x, y) < ∞` gives `D_{ω−F}[K_{0,R}](x, y) < ∞`: `D_{ω−F} = D_ω^{e^{−ξF}}`
(`s18_baseField_eq_weighted`) and `e^{−ξF}` is bounded on the compact `K_{0,R}`. No bound `|F| ≤ fb`
is needed (compare `t18o12_fin_discounted`). -/
theorem t18o12c7_fin_discounted (p : Parameters) (D : Rule p) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (ω : Distribution p.d)
    (hg : ω ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤) :
    (D (addFun ω (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hwc : Continuous wt := Real.continuous_exp.comp (continuous_const.mul F.continuous)
  have hw : Continuous (wt ∘ (D ω).toExtMetric.val) := hwc.comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  obtain ⟨Cb, hCb⟩ := (isCompact_cappedConstraint (0 : Space p.d) R).exists_bound_of_continuousOn
    hwc.continuousOn
  have hM : (0 : ℝ) < max Cb 1 := lt_max_of_lt_right one_pos
  have hwM : ∀ v ∈ cappedConstraint (0 : Space p.d) R, wt v ≤ max Cb 1 := by
    intro v hv
    have h1 := hCb v hv
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  rw [s18_baseField_eq_weighted p D hg F]
  exact lt_of_le_of_lt
    (t18o12c7_internal_weighted_le_on (D ω).toExtMetric wt hw hpos hM _ hwM (x, y))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-! ## §2. The budget: `Λ' ≤ A'` alone -/

/-- **`hAΛ`'s arithmetic.** With `0 ≤ Λ' ≤ A'`, the span event's bound `Λ' · u`, `u = c(r) e^{ξ s}`,
is at most the label's admissible budget `A' c(r) e^{ξ s} = A' c(r) / e^{ξ (−s)}` after
`ENNReal.ofReal`, for **every** sign of `c(r)` (for `c(r) < 0` both sides are `0`). -/
theorem t18o12c7_ofReal_span_le_budget {ξ Λ' A' cr s : ℝ} (hΛ0 : 0 ≤ Λ') (hΛA : Λ' ≤ A') :
    ENNReal.ofReal (Λ' * (cr * Real.exp (ξ * s))) ≤
      ENNReal.ofReal (A' * cr / Real.exp (ξ * -s)) := by
  have he : 0 < Real.exp (ξ * s) := Real.exp_pos _
  have hrw : A' * cr / Real.exp (ξ * -s) = A' * (cr * Real.exp (ξ * s)) := by
    rw [mul_neg, Real.exp_neg, div_inv_eq_mul]; ring
  rw [hrw]
  rcases le_total 0 cr with hc | hc
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΛA (mul_nonneg hc he.le))
  · have hneg : Λ' * (cr * Real.exp (ξ * s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hΛ0 (mul_nonpos_of_nonpos_of_nonneg hc he.le)
    rw [ENNReal.ofReal_of_nonpos hneg]
    exact bot_le

/-- **Probe: `Λ' ≤ A'` cannot be dropped.** If `0 ≤ A' < Λ'` and `c(r) > 0`, the span event's bound
`Λ' u` strictly exceeds the admissible budget `A' u` (`u = c(r) e^{ξ s}`); so at a realization whose
window visit span attains `Λ' u`, no `Λw i` satisfies both `hspanS` and `hAΛ`. -/
theorem t18o12c7_budget_needs_span {ξ Λ' A' cr s : ℝ} (hA0 : 0 ≤ A') (hAΛ : A' < Λ')
    (hc : 0 < cr) :
    ENNReal.ofReal (A' * cr / Real.exp (ξ * -s)) <
      ENNReal.ofReal (Λ' * (cr * Real.exp (ξ * s))) := by
  have he : 0 < Real.exp (ξ * s) := Real.exp_pos _
  have hrw : A' * cr / Real.exp (ξ * -s) = A' * (cr * Real.exp (ξ * s)) := by
    rw [mul_neg, Real.exp_neg, div_inv_eq_mul]; ring
  rw [hrw]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hA0.trans_lt hAΛ) (mul_pos hc he))).mpr
    (mul_lt_mul_of_pos_right hAΛ (mul_pos hc he))

/-! ## §3. The C7 span fields at one realization -/

/-- **The C7 core's span fields at one realization** (QAUDIT-9 §J2 / §K5 item 0, at the record's
labels `T18C4Lab`; `T18CoreSpanAtC4` with `W₀` removed): there are span bounds `Λw` with
* `hinter` (verbatim `T18CoreSpanAtC4`): no visit of another label's window lies between two visits of
  `closure (W i)` along an allowed discounted output that enters every positive part;
* `hspanS` (§J2): between two visits of `closure (W i)` the **`e^{−ξ F_Z}`-weighted `D_ω`-length** of
  the discounted output path is at most `Λw i`;
* `hAΛ` (§J2, no `W₀`): `Λw i ≤ θ_i.A / e^{ξ(−h_{r_i}(z_i))}`, the label's admissible budget in macro
  coordinates at the label radius `t18c4radR i` (the C4 builder's `A i`). -/
def T18CoreSpanAtC7 (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (Fof : Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (S0 : Finset (T18C4Lab p.d))
    (Hsep : ℝ) : Prop :=
  ∃ Λw : T18C4Lab p.d → ℝ,
    (∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1,
        0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) t)) →
      ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₃ ∈ Icc (0 : ℝ) 1 →
      τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₁ ∈ closure (t18c4Θ Θ i).base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₂ ∈ closure (t18c4Θ Θ i').base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₃ ∈ closure (t18c4Θ Θ i).base.W →
      False) ∧
    (∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₁ ∈ closure (t18c4Θ Θ i).base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₂ ∈ closure (t18c4Θ Θ i).base.W →
      (D ω).toExtMetric.weightedLen (fun v => Real.exp (-p.ξ.1 * Fof Z v))
          (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω)) τ₁ τ₂ ≤
        ENNReal.ofReal (Λw i)) ∧
    (∀ i ∈ S0, Λw i ≤
      (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))

/-- **O12C7 at one realization.** Let `ω` be a good field with `D_ω[K_{0,R}](x, y) < ∞`, `x ≠ y`, and
`Sel` a constrained-geodesic selector. If every output `F_Z`, `Z ⊆ S0`, puts `ω` in event 4's span
event (span constant `Λ'`, unit at `t18c4radR`, windows `(t18c4Θ Θ i).base.W`), the labels of `S0`
carry the contract's budget `θ_i.A = A' c(r_i)`, and `0 ≤ Λ' ≤ A'`, then the C7 span fields hold for
**every** `Hsep`, with `Λw i := θ_i.A e^{ξ h_{r_i}(z_i)}`. No `fb`, no bound on `F_Z`, no sign of `c`,
no separation and no builder premise is used. -/
theorem t18o12c7_coreSpanAt (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (f : T18C4Lab p.d → Space p.d → ℝ) (Fof : Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (S0 : Finset (T18C4Lab p.d)) (c : ℝ → ℝ)
    {Λ' A' q : ℝ}
    (hspan : ∀ Z ⊆ S0, ω ∈ i11SpanEvent p D Sel Z (Fof Z) (cappedConstraint (0 : Space p.d) R)
      x y c R t18c4zR t18c4radR Λ' q (fun i => (t18c4Θ Θ i).base.W))
    (hΛ0 : 0 ≤ Λ') (hΛA : Λ' ≤ A')
    (hA : ∀ i ∈ S0, (t18c4Θ Θ i).base.A = A' * c (t18c4radR i)) (Hsep : ℝ) :
    T18CoreSpanAtC7 p D ω f Sel Fof Θ S0 Hsep := by
  refine ⟨fun i => (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1),
    ?_, ?_, fun i _ => le_rfl⟩
  · intro Z hZ _
    exact t18o12_hinter_base p D Sel x y hxy hSelRel ω hg (Fof Z)
      (t18o12c7_fin_discounted p D x y ω hg (Fof Z) hfin) Z c t18c4zR t18c4radR Λ' q
      (fun i => (t18c4Θ Θ i).base.W) (hspan Z hZ.1)
  · intro Z hZ i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
    refine (t18o12_weightedSpan_base p D Sel x y hxy hSelRel ω hg (Fof Z)
      (t18o12c7_fin_discounted p D x y ω hg (Fof Z) hfin) Z c t18c4zR t18c4radR Λ' q
      (fun i => (t18c4Θ Θ i).base.W) (hspan Z hZ.1) i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2).trans ?_
    show ENNReal.ofReal (Λ' * (c (t18c4radR i) *
        Real.exp (p.ξ.1 * sphereAvg ω (t18c4radR i) i.1))) ≤
      ENNReal.ofReal ((t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))
    rw [hA i (hZ.1 hi)]
    exact t18o12c7_ofReal_span_le_budget hΛ0 hΛA

/-! ## §4. The gate form -/

/-- The type of the C7 builder's premise on a label set, as read at one antecedent of `hlabCR`
(selector, `ε`, `R > 0`, menu pair `e`, field `ω`, central interval `[u, v]`, bin `b`, label set `S0`).
O13C7's premise (`T18CoreBuilderPremG` at C7: `t18WorkC7`, the chain at the label's own centre to the
mesoscopic top `t18MesoLevel R (c7Nν ε ν)`, QAUDIT-9 §L2's (S), (C), (D), `c7OccEvent`) is one such
predicate; O12C7 never reads it. -/
abbrev T18C7PremT (p : Parameters) (M : ℕ) [NeZero M] (J : ℕ) : Type :=
  (ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d)) →
    (ε R : ℝ) → 0 < R → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → ℝ → ℝ →
    ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d) → Prop

/-- **The survivor's span event at C7** (O11C7's conclusion; `T18SurvivorSpanEventG` with the C7
constants and the C7 builder premise `Prem`): at every antecedent of `hlabCR` and every label set of a
bin satisfying the premise, every output `F_Z`, `Z ⊆ S0`, lies in event 4's span event with span
constant `K.Λ'`, unit at `t18c4radR` and windows `(t18c4Θ Θ i).base.W`. -/
def T18SurvivorSpanEventC7 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (Prem : T18C7PremT p M J) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    Prem Sel ε R hR e ω u v b S0 →
    ∀ Z ⊆ S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
      (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R
      t18c4zR t18c4radR K.Λ' (assemblyQ b) (fun i => (t18c4Θ Θ i).base.W)

/-- **The discounted span input at C7** (`T18DiscountedSpanInputG` with the C7 premise `Prem` and the
C7 span fields `T18CoreSpanAtC7`; `ρc fb` gone): at every antecedent of `hlabCR` and every label set of
a bin satisfying the premise, the C7 core's `hinter`, `hspanS`, `hAΛ` hold for every forbidden radius
`Hsep` (the builder's choice: §L2's `2·t18MesoRadius R (c7Nν ε ν) + εR`, or the gate's `(2+ρc)·εR`). -/
def T18DiscountedSpanInputC7 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (Prem : T18C7PremT p M J) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    Prem Sel ε R hR e ω u v b S0 →
    ∀ Hsep : ℝ, T18CoreSpanAtC7 p D ω f (Sel R e) (fun Z => F ε R e b Z.card Z) Θ S0 Hsep

/-- **O12C7** (QAUDIT-9 §K′3 item 8: §J8's O12C6 at the C7 core, span unit at `t18c4radR i`):
`T18F4O12G` with the C7 constants `K : T18C7Consts`, the adopted contract `T18C7CtrR`, the C7 builder
premise (any `Prem`), and the conclusion retyped to the C7 core's span fields (`hspanS` in the
discounted metric, `W₀` removed, `hAΛ` from `K.h_span` alone). No hypothesis is added to `T18F4O12G`;
its binders `ρc fb` are gone (the conclusion holds for every `Hsep` and mentions no `fb`). -/
def T18F4O12C7 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (Prem : T18C7PremT p M J)
    (hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1),
    T18SurvivorSpanEventC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ εMax₀
      Θ Work G Lcap ρ Ex K Prem →
    T18DiscountedSpanInputC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f F σ θ
      εMax₀ Θ Work G Lcap ρ Ex Prem

/-- **O12C7 is proved.** At each antecedent: `x ≠ y` from `0 ≤ u < v ≤ L`
(`t18o12_ne_of_length_pos`); the selector from `S18RecordSelector`; the good field from `s18GoodSet`;
`D_ω[K](x, y) < ∞` from the menu cap; the span event at the outputs from the hypothesis (O11C7); the
budget from the contract's `hA : θ.A = K.A' c(r)` and `K.h_span`. Then `t18o12c7_coreSpanAt`. -/
theorem t18F4_o12C7 (p : Parameters) : T18F4O12C7 p := by
  intro D E _ c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ f F σ θ εMax₀ Θ Work G Lcap ρ
    Ex K Prem hctr hS Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL
    hshell b hb S0 hprem Hsep
  have hS' := hS Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell
    b hb S0 hprem
  exact t18o12c7_coreSpanAt p D (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
    (t18o12_ne_of_length_pos p D _ _ ω hu huv hvL) (hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2)) ω
    hgood.1.1 (lt_of_le_of_lt hint ENNReal.ofReal_lt_top) f (fun Z => F ε R e b Z.card Z) Θ S0 c
    hS' K.h_span.1.le K.h_span.2
    (fun i _ => (hctr i.1 (i.2.1 + 1) i.2.2).hA) Hsep

end

end PositiveQMetric

#print axioms PositiveQMetric.t18o12c7_internal_weighted_le_on
#print axioms PositiveQMetric.t18o12c7_fin_discounted
#print axioms PositiveQMetric.t18o12c7_ofReal_span_le_budget
#print axioms PositiveQMetric.t18o12c7_budget_needs_span
#print axioms PositiveQMetric.t18o12c7_coreSpanAt
#print axioms PositiveQMetric.t18F4_o12C7
