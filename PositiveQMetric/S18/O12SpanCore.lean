import PositiveQMetric.S18.T18F4Obligations

/-!
# O12-Span (core): the discounted span input at one realization

Field 4's obligation O12 (`T18F4O12`, `S18/T18F4Obligations.lean`) asks, at every antecedent of the
core builder, for the core's discounted span input `T18CoreSpanAtC4` (its three clauses `hinter`,
`hspanS`, `hAΛ`) from event 4's span event at the survivor's outputs (O11's conclusion,
`T18SurvivorSpanEventC5`). This file proves the deterministic content **at one realization**,
independently of the builder premises (so it serves R8's C5 objects and G4-Gate's objects alike):

* `t18o12_unitSpan_symm`: the span clause (stated for `τ₁ ≤ τ₂`) holds in either order.
* `t18o12_fin_discounted`: `|F| ≤ fb` and `D_ω[K](x, y) < ∞` give `D_{ω−F}[K](x, y) < ∞`.
* `t18o12_hinter_base`: the span event's non-interleaving clause (unit-speed time `[0, L]`) is the
  core's `hinter` (time `[0, 1]`): `s18CommonUnitPath … (ω − F) (τ L) = IccExtend (s18BasePath Sel F ω) τ`.
* `t18o12_hspanS_base`: the span clause, `τ₂ − τ₁ ≤ Λ' u_{r_i}(z_i)(ω)` in unit-speed time, gives the
  `D_ω`-length bound `e^{ξ fb} Λ' u_{r_i}(z_i)(ω)` on `[0, 1]` (L3-Span's `t18sd_len_le_of_unitSpan`).
* **`t18o12_coreSpanAt`**: `T18CoreSpanAtC4 … S0 Hsep (e^{ξ fb})` from the span event at the allowed
  outputs, `|F_Z| ≤ fb` on allowed `Z`, and the **per-label budget**
  `e^{ξ fb} · e^{ξ fb} · Λ' · c(r_i) ≤ (t18c4Θ Θ i).base.A`, with `Λw i := e^{ξ fb} Λ' u_{r_i}(z_i)(ω)`.
* **`t18o12_len_eq_zero_of_forall_fb`** (the defect of O12 as typed): if `T18CoreSpanAtC4` holds with
  `W₀ = e^{ξ fb}` for **every** `fb` (which O12 as typed asserts, since its `fb` is a free binder bound
  by no hypothesis), then every double visit of a window by an allowed discounted output has
  `D_ω`-length `0`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-- **The span clause in either order.** A bound `τ₂ − τ₁ ≤ B` for visits `τ₁ ≤ τ₂` holds for all
pairs of visits (if `τ₂ < τ₁`, the swapped pair gives `B ≥ τ₁ − τ₂ > 0 > τ₂ − τ₁`). -/
theorem t18o12_unitSpan_symm {d : ℕ} {P : ℝ → Space d} {L B : ℝ} {W : Set (Space d)}
    (h : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, τ₁ ≤ τ₂ → P τ₁ ∈ closure W → P τ₂ ∈ closure W →
      τ₂ - τ₁ ≤ B) :
    ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, P τ₁ ∈ closure W → P τ₂ ∈ closure W → τ₂ - τ₁ ≤ B := by
  intro τ₁ h1 τ₂ h2 hv1 hv2
  rcases le_total τ₁ τ₂ with h12 | h21
  · exact h τ₁ h1 τ₂ h2 h12 hv1 hv2
  · have := h τ₂ h2 τ₁ h1 h21 hv2 hv1
    linarith

/-- **Finiteness of the discounted distance.** At a good field, `|F| ≤ fb` and
`D_ω[K](x, y) < ∞` give `D_{ω−F}[K](x, y) ≤ e^{ξ fb} D_ω[K](x, y) < ∞`
(`t18sd_commonLength_le`). -/
theorem t18o12_fin_discounted (p : Parameters) (D : Rule p) {K : Set (Space p.d)} (x y : K)
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) {fb : ℝ}
    (hF : ∀ v, |F v| ≤ fb) (hfin : (D ω).toExtMetric.internal K (x, y) < ⊤) :
    (D (addFun ω (-F))).toExtMetric.internal K (x, y) < ⊤ := by
  have h1 := t18sd_commonLength_le p D x y ω hg F (fn := fb)
    (fun v => by have := hF v; rw [abs_le] at this; linarith [this.1])
  exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- **`hinter` from the span event's non-interleaving clause.** The span event's path at the base
field `ω` is the unit-speed reparametrization `τ ↦ IccExtend (s18BasePath Sel F ω) (τ / L')` of the
core's path, `L' = D_{ω−F}[K](x, y) > 0` (`t18sd_basePath_speed`); so its non-interleaving clause on
`[0, L']` is the core's non-interleaving clause on `[0, 1]`. -/
theorem t18o12_hinter_base (p : Parameters) (D : Rule p)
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
    ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₃ ∈ Icc (0 : ℝ) 1 →
      τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₂ ∈ closure (W i') →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₃ ∈ closure (W i) → False := by
  intro i hi i' hi' hne τ₁ τ₂ τ₃ hτ₁ hτ₃ h12 h23 hv1 hv2 hv3
  obtain ⟨L', hL'pos, hLL', -⟩ := t18sd_basePath_speed p D Sel x y hxy hSelRel ω hg F hfinF
  have hPτ : ∀ τ, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y
      (addFun ω (-F)) (τ * L') = IccExtend zero_le_one (s18BasePath Sel F ω) τ := fun τ => by
    simp only [s18CommonUnitPath, hLL', mul_div_cancel_right₀ τ hL'pos.ne', s18BasePath]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, τ * L' ∈ Icc 0
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F))) := by
    intro τ hτ
    rw [hLL']
    exact ⟨mul_nonneg hτ.1 hL'pos.le, by nlinarith [hτ.2]⟩
  exact (hspan i hi).2.1 i' hi' hne (τ₁ * L') (τ₂ * L') (τ₃ * L') (hmem τ₁ hτ₁) (hmem τ₃ hτ₃)
    (mul_le_mul_of_nonneg_right h12 hL'pos.le) (mul_le_mul_of_nonneg_right h23 hL'pos.le)
    (by rw [hPτ]; exact hv1) (by rw [hPτ]; exact hv2) (by rw [hPτ]; exact hv3)

/-- **`hspanS` from the span event's span clause.** At a good field, with `F ≤ fb` and
`D_{ω−F}[K](x, y) < ∞`, the span clause `τ₂ − τ₁ ≤ Λ' u_{r_i}(z_i)(ω)` (unit-speed time of the
discounted geodesic) gives the `D_ω`-length bound `e^{ξ fb} Λ' u_{r_i}(z_i)(ω)` between two visits of
`closure (W i)` on `[0, 1]` (`t18sd_len_le_of_unitSpan`). -/
theorem t18o12_hspanS_base (p : Parameters) (D : Rule p)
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
      (x, y) < ⊤) {fb : ℝ} (hFup : ∀ v, F v ≤ fb)
    {Lab : Type} (Z : Finset Lab) (c : ℝ → ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Λ' q : ℝ) (W : Lab → Set (Space p.d))
    (hspan : ω ∈ i11SpanEvent p D Sel Z F (cappedConstraint (0 : Space p.d) R) x y c R zR radR
      Λ' q W) :
    ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel F ω) τ₂ ∈ closure (W i) →
      (D ω).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel F ω)) τ₁ τ₂ ≤
        ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (Λ' * i11RawUnit p c (radR i) (zR i) ω)) := by
  intro i hi
  exact t18sd_len_le_of_unitSpan p D Sel x y hxy hSelRel ω hg F hfinF (W i) hFup
    (t18o12_unitSpan_symm (hspan i hi).1)

/-- **The discounted span input at one realization** (O12's deterministic content). Let `ω` be a
good field with `D_ω[K](x, y) < ∞`, `x ≠ y`, `Sel` a constrained-geodesic selector, and suppose
every allowed output `F_Z` (no two labels of `Z` within `Hsep`) satisfies `|F_Z| ≤ fb` and puts `ω` in
event 4's span event with span constant `Λ'` and windows `(t18c4Θ Θ i).base.W`. If every label of `S0`
has the budget `e^{ξ fb} · e^{ξ fb} · Λ' · c(r_i) ≤ (t18c4Θ Θ i).base.A`, then the core's discounted
span input holds with weight bound `W₀ = e^{ξ fb}` and `Λw i = e^{ξ fb} Λ' u_{r_i}(z_i)(ω)`.
The positivity premise of the first two clauses and the profiles `f` are not used. -/
theorem t18o12_coreSpanAt (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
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
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (S0 : Finset (T18C4Lab p.d))
    (c : ℝ → ℝ) {Hsep fb Λ' q : ℝ}
    (hFb : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z → ∀ v, |Fof Z v| ≤ fb)
    (hspan : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      ω ∈ i11SpanEvent p D Sel Z (Fof Z) (cappedConstraint (0 : Space p.d) R) x y c R
        t18c4zR t18c4radR Λ' q (fun i => (t18c4Θ Θ i).base.W))
    (hbud : ∀ i ∈ S0, Real.exp (p.ξ.1 * fb) * (Real.exp (p.ξ.1 * fb) * (Λ' * c (t18c4radR i))) ≤
      (t18c4Θ Θ i).base.A) :
    T18CoreSpanAtC4 p D ω f Sel Fof Θ S0 Hsep (Real.exp (p.ξ.1 * fb)) := by
  refine ⟨fun i => Real.exp (p.ξ.1 * fb) *
    (Λ' * i11RawUnit p c (t18c4radR i) (t18c4zR i) ω), ?_, ?_, ?_⟩
  · -- `hinter`
    intro Z hZ _ i hi i' hi' hne τ₁ τ₂ τ₃ hτ₁ hτ₃ h12 h23 hv1 hv2 hv3
    exact t18o12_hinter_base p D Sel x y hxy hSelRel ω hg (Fof Z)
      (t18o12_fin_discounted p D x y ω hg (Fof Z) (hFb Z hZ) hfin) Z c t18c4zR t18c4radR Λ' q
      (fun i => (t18c4Θ Θ i).base.W) (hspan Z hZ) i hi i' hi' hne τ₁ τ₂ τ₃ hτ₁ hτ₃ h12 h23
      hv1 hv2 hv3
  · -- `hspanS`
    intro Z hZ _ i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
    exact t18o12_hspanS_base p D Sel x y hxy hSelRel ω hg (Fof Z)
      (t18o12_fin_discounted p D x y ω hg (Fof Z) (hFb Z hZ) hfin)
      (fun v => (abs_le.mp (hFb Z hZ v)).2) Z c t18c4zR t18c4radR Λ' q
      (fun i => (t18c4Θ Θ i).base.W) (hspan Z hZ) i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  · -- `hAΛ`
    intro i hi
    have hb := hbud i hi
    have hz : t18c4zR i = i.1 := rfl
    rw [mul_neg, Real.exp_neg, div_inv_eq_mul]
    simp only [i11RawUnit, hz]
    calc Real.exp (p.ξ.1 * fb) * (Real.exp (p.ξ.1 * fb) * (Λ' * (c (t18c4radR i) *
          Real.exp (p.ξ.1 * sphereAvg ω (t18c4radR i) i.1))))
        = Real.exp (p.ξ.1 * fb) * (Real.exp (p.ξ.1 * fb) * (Λ' * c (t18c4radR i))) *
            Real.exp (p.ξ.1 * sphereAvg ω (t18c4radR i) i.1) := by ring
      _ ≤ (t18c4Θ Θ i).base.A * Real.exp (p.ξ.1 * sphereAvg ω (t18c4radR i) i.1) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

/-- **The defect of O12 as typed** (the conclusion's weight bound `W₀ = e^{ξ fb}` is bound by no
hypothesis). If the core's discounted span input holds with `W₀ = e^{ξ fb}` for **every** real `fb`,
then for every allowed `Z` (with the positivity premise), every label `i ∈ Z` and every two visits
`τ₁ ≤ τ₂` of `closure (W i)` by the discounted output path, the `D_ω`-length between them is `0`:
`hAΛ` gives `Λw i ≤ A_i e^{ξ h_r(z)} e^{−ξ fb} → 0`, and `hspanS` bounds the length by `Λw i`. -/
theorem t18o12_len_eq_zero_of_forall_fb (p : Parameters) (D : Rule p)
    [DecidableEq (T18C4Lab p.d)] (ω : Distribution p.d) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (Fof : Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (S0 : Finset (T18C4Lab p.d)) (Hsep : ℝ)
    (H : ∀ fb : ℝ, T18CoreSpanAtC4 p D ω f Sel Fof Θ S0 Hsep (Real.exp (p.ξ.1 * fb))) :
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1,
        0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) t)) →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₁ ∈ closure (t18c4Θ Θ i).base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₂ ∈ closure (t18c4Θ Θ i).base.W →
      (D ω).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω)) τ₁ τ₂ = 0 := by
  intro Z hZ hpos i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  set A₀ : ℝ := (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    with hA₀
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have key : ∀ δ : ℝ, 0 < δ →
      (D ω).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω)) τ₁ τ₂ ≤
        ENNReal.ofReal δ := by
    intro δ hδ
    set m : ℝ := max A₀ 1 with hm
    obtain ⟨Λw, -, hsp, hAΛ⟩ := H (m / δ / p.ξ.1)
    have h2 := hsp Z hZ hpos i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
    have h3 : Real.exp (p.ξ.1 * (m / δ / p.ξ.1)) * Λw i ≤ A₀ := hAΛ i (hZ.1 hi)
    have hE : p.ξ.1 * (m / δ / p.ξ.1) = m / δ := by field_simp
    rw [hE] at h3
    have hx := Real.add_one_le_exp (m / δ)
    have hM : A₀ ≤ m := le_max_left _ _
    have hM1 : 1 ≤ m := le_max_right _ _
    have hEpos := Real.exp_pos (m / δ)
    have hlt : Λw i ≤ δ := by
      by_contra hcon
      push Not at hcon
      have h4 : Real.exp (m / δ) * δ < Real.exp (m / δ) * Λw i :=
        mul_lt_mul_of_pos_left hcon hEpos
      have h5 : (m / δ + 1) * δ ≤ Real.exp (m / δ) * δ := mul_le_mul_of_nonneg_right hx hδ.le
      have h6 : (m / δ + 1) * δ = m + δ := by field_simp
      linarith
    exact h2.trans (ENNReal.ofReal_le_ofReal hlt)
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have := key ε (NNReal.coe_pos.mpr hε)
  rwa [ENNReal.ofReal_coe_nnreal] at this

end PositiveQMetric

#print axioms PositiveQMetric.t18o12_unitSpan_symm
#print axioms PositiveQMetric.t18o12_fin_discounted
#print axioms PositiveQMetric.t18o12_hinter_base
#print axioms PositiveQMetric.t18o12_hspanS_base
#print axioms PositiveQMetric.t18o12_coreSpanAt
#print axioms PositiveQMetric.t18o12_len_eq_zero_of_forall_fb
