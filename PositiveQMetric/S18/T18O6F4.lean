import PositiveQMetric.S18.T18WorkR5
import PositiveQMetric.S18.T18Transport
import PositiveQMetric.S18.B2_20

/-!
# O6-F4: field 4's obligation O6 — the certificate carried to the ledger obligation (C5 data)

QAUDIT-9 §I10, obligation O6 (`t18c5_hobl_of_cert`; "O6 = O7"). At an output field `g = ω + F` the
label's certificate `g ∈ t18pdc3bEvent D E r z θ` is S17's local working event for the metrics of
`g` **recentred** on `∂B(z, r)`, with the label's weight `θ.base.w = e^{−ξ f}` and thresholds in the
label unit `c r` (the C5 contract `T18C5Ctr`, `S18/T18WorkR5.lean`). The ledger and the survivor
core ask for S17's path obligations at the **base** field `ω`, with weight `1`, in the unit
`u_r(z)(ω) = c r · e^{ξ h_r(z)(ω)}` (`i11RawUnit`).

`t18c5_hobl_of_cert` converts one into the other at every good base field, deterministically:

* `F = 0` on `∂B(z, r)` leaves the recentring constant unchanged, at **every** field
  (`t18o6_sphereAvg_addFun_eq`), so `c := h_r(z)(ω + F) = h_r(z)(ω)` and `u_r(z)(ω) = c r · e^{ξc}`;
* `t18wlRec r z (ω + F) = ω + (F − c)`, so by the Weyl clause of `s18GoodField` at `ω` the recentred
  metrics are `D_ω`, `E_ω` reweighted by `ψ = e^{ξ(F − c)}`; on the data buffer `B` (where `F = f`)
  the label weight times `ψ` is the constant `e^{−ξc}`;
* **admissibility** (base → certificate): local rectifiability passes to the reweighting, and the
  certificate's local budget is `e^{−ξc}` times the weight-1 budget (L2's `t18tr_localBudget_le`),
  so the budget `A'·u` at `ω` is the contract's `A = A'·c r` (`t18o6_admissible_transfer`);
* **activity** (certificate → base): on the activity region `U ⊆ B` both the weighted length and the
  weighted internal `E`-distance of the certificate are `e^{−ξc}` times the weight-1 ones at `ω`
  (`t18o6_weightedDistOn_weighted`, `weightedLen_weighted`), so the activity threshold `b = b'·c r`
  becomes `b'·u` and the shortcut ratio `c1` is unchanged (`t18o6_activeInterval`);
* **restoration** (certificate → base): restoration costs are unweighted `E`-costs in the buffers;
  with `f ≥ −fb` there, they grow by at most `e^{ξ(c + fb)}` (L2's `t18tr_strictRestoration`), so the
  contract's budgets `rI·c r`, `rG·c r` become `e^{ξ fb}·rI·u`, `e^{ξ fb}·rG·u`.

The same transport for hybrid codes (`t18c5_hobl_of_cert_hybrid`) is the ledger's `hobl` at one
label, and `t18c5_hobl_of_cert_hybrid_unit` gives it with the ledger's literal general budget
`ofReal (2 · Arest · q · S)`.

**Repairs against the text of §I10** (report `planning/reports/O6-F4.md`, "Findings"):
(a) typing — S17's code sets take metric-valued maps on a sample space and are `Set`s, so the
statement is the membership implication with `S := Distribution p.d`, the rules `D E` themselves,
the weight `fun _ => 1` and budgets in `ℝ≥0∞` (`ENNReal.ofReal`);
(b) the base field is good for `D` and `E` (`s18GoodField`; a.s. by `s18GoodField_ae`): the Weyl
identity holds only a.s., and the statement has no a.s. quantifier;
(c) `F = f` on the data buffer `θ.base.B`, not on the insertion region `θ.base.Ui`: the path clause
weighs `B ∩ W` (budget), `U ⊆ B` (activity) and the buffers `⊆ B` (restoration), and never `Ui`;
(d) the restoration budgets carry the factor `e^{ξ fb}` with `f ≥ −fb` on the buffers (the
contract now states `f ≤ 0` there, `T18C5Ctr.hbuff`); with `f = 0` on the buffers (`fb = 0`) the
budgets are §I10's literal `rI·u`, `rG·u` (`t18c5_hobl_of_cert_nonneg`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## Part 1: generic facts -/

/-- **Sphere averages are unchanged by a continuous addend vanishing on the sphere, at every
field** (no convergence hypothesis: if the defining sequence diverges at one field it diverges at
the other, and both `limUnder`s are the same default value). -/
theorem t18o6_sphereAvg_addFun_eq {d : ℕ} (h : Distribution d) {r : ℝ} (hr : 0 < r) (z : Space d)
    (F : C(Space d, ℝ)) (hF : ∀ w ∈ Metric.sphere z r, F w = 0) :
    sphereAvg (addFun h F) r z = sphereAvg h r z := by
  have hvan : ∀ u ∈ Metric.sphere (0 : Space d) 1, F (z + r • u) = 0 := by
    intro u hu
    apply hF
    rw [mem_sphere_zero_iff_norm] at hu
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  by_cases hconv : ∃ a, Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)
  · exact s18b2_sphereAvg_addFun_of_vanish hconv F hvan
  · have hint : ∫ u, F (z + r • u) ∂(unitSphereProb d) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_unitSphereProb_mem_sphere d] with u hu
      exact hvan u hu
    have hconv' : ¬ ∃ a, Tendsto (sphereAvgSeq (addFun h F) r z) atTop (𝓝 a) := by
      rintro ⟨a, ha⟩
      apply hconv
      refine ⟨a, ?_⟩
      have h1 := (tendsto_sphereAvgSeq_addFun_iff h F r z a).1
      rw [hint, add_zero] at h1
      exact h1 ha
    have hdef : ∀ u : ℕ → ℝ, ¬ (∃ a, Tendsto u atTop (𝓝 a)) →
        limUnder atTop u = Classical.choice (inferInstance : Nonempty ℝ) := by
      intro u hu
      unfold limUnder lim Classical.epsilon Classical.strongIndefiniteDescription
      split_ifs with hp
      · exact absurd hp hu
      · rfl
    show limUnder atTop (sphereAvgSeq (addFun h F) r z) = limUnder atTop (sphereAvgSeq h r z)
    rw [hdef _ hconv, hdef _ hconv']

/-- **Weighted internal distances of a reweighted metric**: between two points of `U`, the
`v`-weighted distance in `U` of the `ψ`-reweighted metric is the `v·ψ`-weighted distance in `U` of
the original metric (`internal_weighted` twice and `weighted_comp`). -/
theorem t18o6_weightedDistOn_weighted {α : Type*} (M : ExtMetric α) (ψ v : α → ℝ)
    (hψ : Continuous (ψ ∘ M.val)) (hpos : ∀ x, 0 < ψ x) (hv : Continuous (v ∘ M.val))
    (hvpos : ∀ x, 0 < v x) (U : Set α) {x y : α} (hx : x ∈ U) (hy : y ∈ U) :
    (M.weighted ψ hψ hpos).weightedDistOn v U (x, y) =
      M.weightedDistOn (fun z => v z * ψ z) U (x, y) := by
  have h1 := (M.weighted ψ hψ hpos).internal_weighted v
    (hv.comp (M.continuous_from_weighted ψ hψ hpos)) hvpos U ⟨x, hx⟩ ⟨y, hy⟩
  have h2 := M.internal_weighted (fun z => v z * ψ z) (hv.mul hψ)
    (fun z => mul_pos (hvpos z) (hpos z)) U ⟨x, hx⟩ ⟨y, hy⟩
  rw [M.weighted_comp ψ v hψ hv hpos hvpos] at h1
  rw [← h1, h2]

section GenericTransfer

variable {X : Type*} [TopologicalSpace X]

/-- **Admissibility transfers to a reweighting.** If `w · ψ = κ > 0` on the data buffer `B`, a
weight-1 locally admissible code of `(M, ME)` with budget `A'` is a `w`-locally admissible code of
the `ψ`-reweightings `(N, NE)` with every budget `A ≥ κ A'`. -/
theorem t18o6_admissible_transfer (M ME N NE : LSCMetric X) (ψ : X → ℝ)
    (hψ : Continuous (ψ ∘ M.toExtMetric.val)) (hψE : Continuous (ψ ∘ ME.toExtMetric.val))
    (hpos : ∀ x, 0 < ψ x) (hN : N.toExtMetric = M.toExtMetric.weighted ψ hψ hpos)
    (hNE : NE.toExtMetric = ME.toExtMetric.weighted ψ hψE hpos) (w : X → ℝ)
    (hw : Continuous (w ∘ M.toExtMetric.val)) (hwpos : ∀ x, 0 < w x) {κ : ℝ} (hκ : 0 < κ)
    {B W : Set X} (hwψ : ∀ x ∈ B, w x * ψ x = κ) {A A' : ℝ} (hA : κ * A' ≤ A) {P : ℝ → X}
    (hP : Continuous P) (hadm : S17.LocalPathAdmissible M.toExtMetric (fun _ => 1) B W A' P)
    (hrectE : S17.LocalRectifiableIn ME.toExtMetric B P) :
    S17.LocalPathAdmissible N.toExtMetric w B W A P ∧
      S17.LocalRectifiableIn NE.toExtMetric B P := by
  obtain ⟨hrect, hbud, h0, h1⟩ := hadm
  refine ⟨⟨t18tr_localRectifiableIn M N ψ hψ hpos hN hP hrect, ?_, h0, h1⟩,
    t18tr_localRectifiableIn ME NE ψ hψE hpos hNE hP hrectE⟩
  calc S17.LocalBudget N.toExtMetric w B W P
      ≤ ENNReal.ofReal κ * S17.LocalBudget M.toExtMetric (fun _ => 1) B W P :=
        t18tr_localBudget_le M N ψ hψ hpos hN w hw hwpos hκ hwψ hP hrect
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal A' := by gcongr
    _ = ENNReal.ofReal (κ * A') := (ENNReal.ofReal_mul hκ.le).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hA

/-- **Activity transfers back from a reweighting.** If `w · ψ = κ > 0` on the activity region
`U ⊆ B` and the code is locally `M`-rectifiable in `B`, an active interval of the `ψ`-reweightings
`(N, NE)` with weight `w` and threshold `b = κ b'` is an active interval of `(M, ME)` with weight `1`
and threshold `b'`, with the same shortcut ratio `c1`. -/
theorem t18o6_activeInterval (M ME N NE : LSCMetric X) (ψ : X → ℝ)
    (hψ : Continuous (ψ ∘ M.toExtMetric.val)) (hψE : Continuous (ψ ∘ ME.toExtMetric.val))
    (hpos : ∀ x, 0 < ψ x) (hN : N.toExtMetric = M.toExtMetric.weighted ψ hψ hpos)
    (hNE : NE.toExtMetric = ME.toExtMetric.weighted ψ hψE hpos) (w : X → ℝ)
    (hw : Continuous (w ∘ M.toExtMetric.val)) (hwE : Continuous (w ∘ ME.toExtMetric.val))
    (hwpos : ∀ x, 0 < w x) {κ : ℝ} (hκ : 0 < κ) {U B : Set X} (hUB : U ⊆ B)
    (hwψ : ∀ x ∈ U, w x * ψ x = κ) {P : ℝ → X} (hP : Continuous P)
    (hloc : S17.LocalRectifiableIn M.toExtMetric B P) {b b' c1 : ℝ} (hb : b = κ * b')
    (hact : S17.ActiveInterval N.toExtMetric NE.toExtMetric w U b c1 P) :
    S17.ActiveInterval M.toExtMetric ME.toExtMetric (fun _ => 1) U b' c1 P := by
  obtain ⟨s, t, hs, hst, ht, hmaps, hlen, hshort⟩ := hact
  have hfin := hloc s t hs hst.le ht fun τ hτ => hUB (hmaps hτ)
  have hc := M.continuousOn_of_finite_len hP.continuousOn hfin
  have hκi0 : ENNReal.ofReal κ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hκ)).ne'
  have hκκ : ENNReal.ofReal κ⁻¹ * ENNReal.ofReal κ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hκ).le, inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
  have hlenEq : N.toExtMetric.weightedLen w P s t =
      ENNReal.ofReal κ * M.toExtMetric.weightedLen (fun _ => 1) P s t := by
    rw [hN, M.toExtMetric.weightedLen_weighted ψ w hψ hw hpos hwpos hst.le hc,
      M.toExtMetric.weightedLen_congr_weight (v := fun _ => κ * 1)
        (fun τ hτ => by rw [hwψ _ (hmaps hτ), mul_one])]
    exact M.toExtMetric.weightedLen_const_mul (fun _ => 1) P s t hκ
  have hdistEq : NE.toExtMetric.weightedDistOn w U (P s, P t) =
      ENNReal.ofReal κ * ME.toExtMetric.weightedDistOn (fun _ => 1) U (P s, P t) := by
    rw [hNE, t18o6_weightedDistOn_weighted ME.toExtMetric ψ w hψE hpos hwE hwpos U
        (hmaps ⟨le_rfl, hst.le⟩) (hmaps ⟨hst.le, le_rfl⟩),
      ME.toExtMetric.weightedDistOn_congr_weight (v := fun _ => κ * 1) U
        (fun x hx => by rw [hwψ x hx, mul_one])]
    exact ME.toExtMetric.weightedDistOn_const_mul (fun _ => 1) U _ hκ
  rw [hlenEq] at hlen hshort
  rw [hdistEq] at hshort
  refine ⟨s, t, hs, hst, ht, hmaps, ?_, ?_⟩
  · -- the length threshold
    have h := ENNReal.mul_lt_mul_right hκi0 ENNReal.ofReal_ne_top hlen
    rwa [← ENNReal.ofReal_mul (inv_pos.mpr hκ).le, hb, ← mul_assoc, inv_mul_cancel₀ hκ.ne',
      one_mul, ← mul_assoc, hκκ, one_mul] at h
  · -- the shortcut
    have h := ENNReal.mul_lt_mul_right hκi0 ENNReal.ofReal_ne_top hshort
    rwa [show ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ *
          ME.toExtMetric.weightedDistOn (fun _ => 1) U (P s, P t)) =
        (ENNReal.ofReal κ⁻¹ * ENNReal.ofReal κ) *
          ME.toExtMetric.weightedDistOn (fun _ => 1) U (P s, P t) by ring,
      show ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal c1 * (ENNReal.ofReal κ *
          M.toExtMetric.weightedLen (fun _ => 1) P s t)) =
        ENNReal.ofReal c1 * ((ENNReal.ofReal κ⁻¹ * ENNReal.ofReal κ) *
          M.toExtMetric.weightedLen (fun _ => 1) P s t) by ring, hκκ, one_mul, one_mul] at h

end GenericTransfer

/-- Strict restoration is monotone in the budget. -/
theorem t18o6_strictRestoration_mono {X : Type*} [MetricSpace X] {M : ExtMetric X} {f : X → ℝ}
    {buffers : ℕ → Set X} {r r' : ℝ≥0∞} (hr : r ≤ r') {P : C(unitInterval, X)}
    (h : S17.StrictRestoration M f buffers r P) : S17.StrictRestoration M f buffers r' P := by
  obtain ⟨n, s, t, labels, htimes, hcov, hsafe, hsum⟩ := h
  exact ⟨n, s, t, labels, htimes, hcov, hsafe, hsum.trans_le hr⟩

/-- **The label unit is unchanged by an addend vanishing on its sphere**, at every field: the unit
at the output field `ω + F` is the unit at `ω` (so D3c's unit range may be read at either). -/
theorem t18o6_unit_addFun_eq (p : Parameters) (c : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (z : Space p.d)
    (ω : Distribution p.d) (F : C(Space p.d, ℝ)) (hFS : ∀ w ∈ Metric.sphere z r, F w = 0) :
    i11RawUnit p c r z (addFun ω F) = i11RawUnit p c r z ω := by
  simp only [i11RawUnit, t18o6_sphereAvg_addFun_eq ω hr z F hFS]

/-- **The contract in O6's normal form**: the record's `hΘ : T18C5Ctr … fL UL c₁` (with the
record's own profile, region and constant) is the contract at `θ.base.f θ.base.U θ.base.c1`, the
form in which §I10 states O5–O7. -/
theorem t18o6_ctr_self {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts} {θ : T18PDc3bArmData d}
    {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ : ℝ}
    (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) :
    T18C5Ctr ξ c K θ z r θ.base.f θ.base.U θ.base.c1 := by
  have h1 := hctr.hf
  have h2 := hctr.hU
  have h3 := hctr.hc1
  subst h1 h2 h3
  exact hctr

/-! ## Part 2: the C5 setting — recentring, reweighting and the three transfers -/

/-- **The C5 transport package** at one label datum: at a good base field `ω`, with `F = f` on the
data buffer and `F = 0` on `∂B(z, r)`, the recentred metrics of the output field `ω + F` are the
base metrics reweighted by `ψ = e^{ξ(F − c)}`, `c = h_r(z)(ω)`, and the label weight times `ψ` is
`e^{−ξc}` on `B`. Returned as an existential over the recentring constant so that the consumers
never unfold the field. -/
theorem t18o6_setup (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (K : T18C5Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hctr : T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1) (ω : Distribution p.d)
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w) (hFS : ∀ w ∈ Metric.sphere z r, F w = 0) :
    ∃ (cg : ℝ) (G : C(Space p.d, ℝ)),
      i11RawUnit p c r z ω = c r * Real.exp (p.ξ.1 * cg) ∧
      (∀ x, G x = F x + -cg) ∧
      ∃ (hψD : Continuous ((fun x => Real.exp (p.ξ.1 * G x)) ∘ (D ω).toExtMetric.val))
        (hψE : Continuous ((fun x => Real.exp (p.ξ.1 * G x)) ∘ (E ω).toExtMetric.val))
        (hpos : ∀ x, 0 < Real.exp (p.ξ.1 * G x)),
        (D (t18wlRec r z (addFun ω F))).toExtMetric =
          (D ω).toExtMetric.weighted (fun x => Real.exp (p.ξ.1 * G x)) hψD hpos ∧
        (E (t18wlRec r z (addFun ω F))).toExtMetric =
          (E ω).toExtMetric.weighted (fun x => Real.exp (p.ξ.1 * G x)) hψE hpos ∧
        ∀ x ∈ θ.base.B,
          θ.base.w.toContinuousMap x * Real.exp (p.ξ.1 * G x) = Real.exp (-(p.ξ.1 * cg)) := by
  set cg := sphereAvg (addFun ω F) r z with hcg
  have hcgω : cg = sphereAvg ω r z := t18o6_sphereAvg_addFun_eq ω hr z F hFS
  set G : C(Space p.d, ℝ) := F + ContinuousMap.const (Space p.d) (-cg) with hG
  have hrec : t18wlRec r z (addFun ω F) = addFun ω G := addConst_addFun ω F (-cg)
  have hDeq := s18_shiftField_eq_weighted p D hωD G
  have hEeq := s18_shiftField_eq_weighted p E hωE G
  rw [← hrec] at hDeq hEeq
  have hGx : ∀ x, G x = F x + -cg := fun x => rfl
  refine ⟨cg, G, by rw [hcgω]; rfl, hGx, _, _, _, hDeq, hEeq, fun x hx => ?_⟩
  rw [hctr.hw, hGx, hFB x hx, ← Real.exp_add]
  congr 1
  ring

/-! ## Part 3: obligation O6 -/

/-- **Obligation O6 (QAUDIT-9 §I10), repaired: the label certificate at the output field `ω + F`
gives S17's weight-1 path obligation at the base field `ω`, in the label unit `u = u_r(z)(ω)`.**
Hypotheses beyond §I10's text (repairs (b)–(d) of the module docstring): `ω` good for `D` and `E`;
`F = f` on the data buffer `θ.B` (in place of the insertion region `θ.Ui`); `f ≥ −fb` on the
restoration buffers, which costs the factor `e^{ξ fb}` on the two restoration budgets. -/
theorem t18c5_hobl_of_cert (p : Parameters) {D E : Rule p} (_hD : Canonical p D)
    (_hE : Canonical p E) (c : ℝ → ℝ) (K : T18C5Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d)
    (r : ℝ) (hr : 0 < r) (hctr : T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1)
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (F : C(Space p.d, ℝ)) (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w)
    (hFS : ∀ w ∈ Metric.sphere z r, F w = 0) {fb : ℝ}
    (hfb : ∀ k, ∀ w ∈ θ.base.buffers k, -fb ≤ θ.base.f w)
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ) :
    ∀ P : C(unitInterval, Space p.d),
      (ω, P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
        (K.A' * i11RawUnit p c r z ω) →
      (ω, P) ∈ S17.localPathObligation D E (fun _ => 1) θ.base.U (K.b' * i11RawUnit p c r z ω)
        θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rI * i11RawUnit p c r z ω)))
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rG * i11RawUnit p c r z ω))) := by
  intro P hadm
  obtain ⟨cg, G, hu, hGx, hψD, hψE, hpos, hDeq, hEeq, hwψ⟩ :=
    t18o6_setup p c K θ z r hr hctr ω hωD hωE F hFB hFS
  obtain ⟨hadmD, hrectE⟩ := hadm
  have hPc : Continuous (IccExtend zero_le_one P) := P.continuous.Icc_extend'
  have hκ : 0 < Real.exp (-(p.ξ.1 * cg)) := Real.exp_pos _
  have hexp : Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- admissibility at the certificate
  have hadm' := t18o6_admissible_transfer (D ω) (E ω) (D (t18wlRec r z (addFun ω F)))
    (E (t18wlRec r z (addFun ω F))) _ hψD hψE hpos hDeq hEeq _
    (θ.base.w.toContinuousMap.continuous.comp hωD.2.2) θ.base.w.pos hκ hwψ
    (A := θ.base.A) (A' := K.A' * i11RawUnit p c r z ω)
    (le_of_eq (by
      rw [hctr.hA, hu, show Real.exp (-(p.ξ.1 * cg)) * (K.A' * (c r * Real.exp (p.ξ.1 * cg))) =
        K.A' * c r * (Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg)) by ring, hexp, mul_one]))
    hPc hadmD hrectE
  obtain ⟨hpath, -, -⟩ := hcert
  obtain ⟨hinact, hgen⟩ := hpath P hadm'
  dsimp only at hinact hgen
  -- the restoration constant
  have hK : 0 < Real.exp (p.ξ.1 * (cg + fb)) := Real.exp_pos _
  have hKψ : ∀ k, ∀ x ∈ θ.base.buffers k,
      1 ≤ Real.exp (p.ξ.1 * (cg + fb)) * Real.exp (p.ξ.1 * G x) := by
    intro k x hx
    rw [← Real.exp_add, hGx, hFB x (hctr.adm.hbufB k hx)]
    apply Real.one_le_exp
    have := hfb k x hx
    nlinarith [p.ξ.2]
  have hbudget : ∀ ρ : ℝ, ∀ a : ℝ≥0∞, a < ENNReal.ofReal (ρ * c r) →
      ENNReal.ofReal (Real.exp (p.ξ.1 * (cg + fb))) * a <
        ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (ρ * i11RawUnit p c r z ω)) := by
    intro ρ a ha
    calc ENNReal.ofReal (Real.exp (p.ξ.1 * (cg + fb))) * a
        < ENNReal.ofReal (Real.exp (p.ξ.1 * (cg + fb))) * ENNReal.ofReal (ρ * c r) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top ha
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (ρ * i11RawUnit p c r z ω)) := by
          rw [← ENNReal.ofReal_mul hK.le, hu, mul_add, Real.exp_add]
          congr 1
          ring
  rw [hEeq] at hgen
  refine ⟨?_, ?_⟩
  · rcases hinact with hact | hrest
    · left
      refine t18o6_activeInterval (D ω) (E ω) (D (t18wlRec r z (addFun ω F)))
        (E (t18wlRec r z (addFun ω F))) _ hψD hψE hpos hDeq hEeq _
        (θ.base.w.toContinuousMap.continuous.comp hωD.2.2)
        (θ.base.w.toContinuousMap.continuous.comp hωE.2.2) θ.base.w.pos hκ hctr.adm.hUB
        (fun x hx => hwψ x (hctr.adm.hUB hx)) hPc hadmD.1 ?_ hact
      rw [hctr.hb, hu, show Real.exp (-(p.ξ.1 * cg)) * (K.b' * (c r * Real.exp (p.ξ.1 * cg))) =
        K.b' * c r * (Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg)) by ring, hexp, mul_one]
    · right
      rw [hEeq] at hrest
      refine t18tr_strictRestoration _ _ _ _ (fun x hx => hx) hK hKψ (fun a ha => ?_) hrest
      rw [hctr.hrI] at ha
      exact hbudget K.rI a ha
  · refine t18tr_strictRestoration _ _ _ _ (fun x hx => hx) hK hKψ (fun a ha => ?_) hgen
    rw [hctr.hrG] at ha
    exact hbudget K.rG a ha

/-- **O6 with §I10's literal budgets**: when the profile vanishes on the restoration buffers
(`f ≥ 0` there; with the contract's `hbuff : f ≤ 0` this is `f = 0`), the restoration budgets are
exactly `rI·u` and `rG·u`. -/
theorem t18c5_hobl_of_cert_nonneg (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) (K : T18C5Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d)
    (r : ℝ) (hr : 0 < r) (hctr : T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1)
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (F : C(Space p.d, ℝ)) (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w)
    (hFS : ∀ w ∈ Metric.sphere z r, F w = 0)
    (hf0 : ∀ k, ∀ w ∈ θ.base.buffers k, 0 ≤ θ.base.f w)
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ) :
    ∀ P : C(unitInterval, Space p.d),
      (ω, P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
        (K.A' * i11RawUnit p c r z ω) →
      (ω, P) ∈ S17.localPathObligation D E (fun _ => 1) θ.base.U (K.b' * i11RawUnit p c r z ω)
        θ.base.c1 θ.base.f θ.base.buffers (ENNReal.ofReal (K.rI * i11RawUnit p c r z ω))
        (ENNReal.ofReal (K.rG * i11RawUnit p c r z ω)) := by
  intro P hP
  have h := t18c5_hobl_of_cert p hD hE c K θ z r hr hctr ω hωD hωE F hFB hFS (fb := 0)
    (fun k w hw => by rw [neg_zero]; exact hf0 k w hw) hcert P hP
  simpa only [mul_zero, Real.exp_zero, one_mul] using h

/-! ## Part 4: the hybrid form — the ledger's `hobl` at one label -/

/-- **O6 for hybrid codes — the body of the ledger's `hobl` (`S18LedgerLabelCoreWV`) at one
label**, with `wS := 1`, `B W Bt buffers := θ.B θ.W θ.Bt θ.buffers`, `U' b' c1' := θ.U, b'·u, θ.c1`,
inserted pieces confined to any `Oth` inside every `θ.other n j` (for C5 data: the exterior of the
label's `wm`-ball, `T18C5Ctr.hother`), inactive budget `e^{ξ fb}·rI·u` and general budget
`e^{ξ fb}·rG·u`. This is L2's `t18_certificate_transport` for C5-placed data, with the inactive
alternative transported through the activity predicate instead of being given budget `⊤`. -/
theorem t18c5_hobl_of_cert_hybrid (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (K : T18C5Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hctr : T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1) (ω : Distribution p.d)
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w) (hFS : ∀ w ∈ Metric.sphere z r, F w = 0) {fb : ℝ}
    (hfb : ∀ k, ∀ w ∈ θ.base.buffers k, -fb ≤ θ.base.f w)
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ) {Oth : Set (Space p.d)}
    (hOth : ∀ n (j : Fin n), Oth ⊆ θ.base.other n j) :
    ∀ (n : ℕ) (cd : S17.FiniteHybridCode (Space p.d) n),
      (ω, cd) ∈ S17.localHybridDomain D E (fun _ => 1) θ.base.B θ.base.W θ.base.Bt
        (K.A' * i11RawUnit p c r z ω) (fun _ => Oth) →
      (ω, cd) ∈ S17.localHybridObligation D E (fun _ => 1) θ.base.U
        (K.b' * i11RawUnit p c r z ω) θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rI * i11RawUnit p c r z ω)))
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rG * i11RawUnit p c r z ω))) := by
  intro n cd hdom
  obtain ⟨cg, G, hu, hGx, hψD, hψE, hpos, hDeq, hEeq, hwψ⟩ :=
    t18o6_setup p c K θ z r hr hctr ω hωD hωE F hFB hFS
  obtain ⟨hinc, hconf, ⟨hadmD, hrectE⟩, hrectBt⟩ := hdom
  have hPc : Continuous (IccExtend zero_le_one (S17.hybridOriginal cd)) :=
    (S17.hybridOriginal cd).continuous.Icc_extend'
  have hAc : Continuous (IccExtend zero_le_one (S17.hybridAssembled cd)) :=
    (S17.hybridAssembled cd).continuous.Icc_extend'
  have hκ : 0 < Real.exp (-(p.ξ.1 * cg)) := Real.exp_pos _
  have hexp : Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hadm' := t18o6_admissible_transfer (D ω) (E ω) (D (t18wlRec r z (addFun ω F)))
    (E (t18wlRec r z (addFun ω F))) _ hψD hψE hpos hDeq hEeq _
    (θ.base.w.toContinuousMap.continuous.comp hωD.2.2) θ.base.w.pos hκ hwψ
    (A := θ.base.A) (A' := K.A' * i11RawUnit p c r z ω)
    (le_of_eq (by
      rw [hctr.hA, hu, show Real.exp (-(p.ξ.1 * cg)) * (K.A' * (c r * Real.exp (p.ξ.1 * cg))) =
        K.A' * c r * (Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg)) by ring, hexp, mul_one]))
    hPc hadmD hrectE
  obtain ⟨-, hhyb, -⟩ := hcert
  obtain ⟨hinact, hgen⟩ := hhyb n cd ⟨hinc, fun j => (hconf j).mono_right (hOth n j), hadm',
    t18tr_localRectifiableIn (E ω) _ _ _ _ hEeq hAc hrectBt⟩
  dsimp only at hinact hgen
  have hK : 0 < Real.exp (p.ξ.1 * (cg + fb)) := Real.exp_pos _
  have hKψ : ∀ k, ∀ x ∈ θ.base.buffers k,
      1 ≤ Real.exp (p.ξ.1 * (cg + fb)) * Real.exp (p.ξ.1 * G x) := by
    intro k x hx
    rw [← Real.exp_add, hGx, hFB x (hctr.adm.hbufB k hx)]
    apply Real.one_le_exp
    have := hfb k x hx
    nlinarith [p.ξ.2]
  have hbudget : ∀ ρ : ℝ, ∀ a : ℝ≥0∞, a < ENNReal.ofReal (ρ * c r) →
      ENNReal.ofReal (Real.exp (p.ξ.1 * (cg + fb))) * a <
        ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (ρ * i11RawUnit p c r z ω)) := by
    intro ρ a ha
    calc ENNReal.ofReal (Real.exp (p.ξ.1 * (cg + fb))) * a
        < ENNReal.ofReal (Real.exp (p.ξ.1 * (cg + fb))) * ENNReal.ofReal (ρ * c r) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top ha
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (ρ * i11RawUnit p c r z ω)) := by
          rw [← ENNReal.ofReal_mul hK.le, hu, mul_add, Real.exp_add]
          congr 1
          ring
  rw [hEeq] at hgen
  refine ⟨?_, ?_⟩
  · rcases hinact with hact | hrest
    · left
      refine t18o6_activeInterval (D ω) (E ω) (D (t18wlRec r z (addFun ω F)))
        (E (t18wlRec r z (addFun ω F))) _ hψD hψE hpos hDeq hEeq _
        (θ.base.w.toContinuousMap.continuous.comp hωD.2.2)
        (θ.base.w.toContinuousMap.continuous.comp hωE.2.2) θ.base.w.pos hκ hctr.adm.hUB
        (fun x hx => hwψ x (hctr.adm.hUB hx)) hPc hadmD.1 ?_ hact
      rw [hctr.hb, hu, show Real.exp (-(p.ξ.1 * cg)) * (K.b' * (c r * Real.exp (p.ξ.1 * cg))) =
        K.b' * c r * (Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg)) by ring, hexp, mul_one]
    · right
      rw [hEeq] at hrest
      refine t18tr_strictRestoration _ _ _ _ (fun x hx => hx) hK hKψ (fun a ha => ?_) hrest
      rw [hctr.hrI] at ha
      exact hbudget K.rI a ha
  · refine t18tr_strictRestoration _ _ _ _ (fun x hx => hx) hK hKψ (fun a ha => ?_) hgen
    rw [hctr.hrG] at ha
    exact hbudget K.rG a ha

/-- **The ledger's literal `hobl` budget**: with the label unit at most `2 q S` (D3c's unit range)
and `e^{ξ fb}·rG ≤ Arest`, the hybrid transport holds with general budget
`ofReal (2 · Arest · q · S)`, exactly the ledger's (`S18LedgerLabelCoreWV.hobl`, with
`rI i := ofReal (e^{ξ fb}·rI·u)`). -/
theorem t18c5_hobl_of_cert_hybrid_unit (p : Parameters) {D E : Rule p} (c : ℝ → ℝ)
    (K : T18C5Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hctr : T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1) (ω : Distribution p.d)
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w) (hFS : ∀ w ∈ Metric.sphere z r, F w = 0) {fb : ℝ}
    (hfb : ∀ k, ∀ w ∈ θ.base.buffers k, -fb ≤ θ.base.f w)
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ) {Oth : Set (Space p.d)}
    (hOth : ∀ n (j : Fin n), Oth ⊆ θ.base.other n j) {Arest q S : ℝ}
    (hArest : Real.exp (p.ξ.1 * fb) * K.rG ≤ Arest) (hu0 : 0 ≤ i11RawUnit p c r z ω)
    (hunit : i11RawUnit p c r z ω ≤ 2 * q * S) :
    ∀ (n : ℕ) (cd : S17.FiniteHybridCode (Space p.d) n),
      (ω, cd) ∈ S17.localHybridDomain D E (fun _ => 1) θ.base.B θ.base.W θ.base.Bt
        (K.A' * i11RawUnit p c r z ω) (fun _ => Oth) →
      (ω, cd) ∈ S17.localHybridObligation D E (fun _ => 1) θ.base.U
        (K.b' * i11RawUnit p c r z ω) θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rI * i11RawUnit p c r z ω)))
        (ENNReal.ofReal (2 * Arest * q * S)) := by
  intro n cd hdom
  obtain ⟨h1, h2⟩ := t18c5_hobl_of_cert_hybrid p c K θ z r hr hctr ω hωD hωE F hFB hFS hfb hcert
    hOth n cd hdom
  refine ⟨h1, t18o6_strictRestoration_mono (ENNReal.ofReal_le_ofReal ?_) h2⟩
  have hrG := K.h_thr.2.2.2.2
  calc Real.exp (p.ξ.1 * fb) * (K.rG * i11RawUnit p c r z ω)
      = Real.exp (p.ξ.1 * fb) * K.rG * i11RawUnit p c r z ω := by ring
    _ ≤ Arest * i11RawUnit p c r z ω := mul_le_mul_of_nonneg_right hArest hu0
    _ ≤ Arest * (2 * q * S) :=
        mul_le_mul_of_nonneg_left hunit ((mul_nonneg (Real.exp_pos _).le hrG.le).trans hArest)
    _ = 2 * Arest * q * S := by ring

end PositiveQMetric

#print axioms PositiveQMetric.t18o6_sphereAvg_addFun_eq
#print axioms PositiveQMetric.t18o6_weightedDistOn_weighted
#print axioms PositiveQMetric.t18o6_admissible_transfer
#print axioms PositiveQMetric.t18o6_activeInterval
#print axioms PositiveQMetric.t18o6_strictRestoration_mono
#print axioms PositiveQMetric.t18o6_unit_addFun_eq
#print axioms PositiveQMetric.t18o6_ctr_self
#print axioms PositiveQMetric.t18o6_setup
#print axioms PositiveQMetric.t18c5_hobl_of_cert
#print axioms PositiveQMetric.t18c5_hobl_of_cert_nonneg
#print axioms PositiveQMetric.t18c5_hobl_of_cert_hybrid
#print axioms PositiveQMetric.t18c5_hobl_of_cert_hybrid_unit
