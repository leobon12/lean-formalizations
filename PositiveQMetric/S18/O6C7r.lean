import PositiveQMetric.S18.T18O6F4
import PositiveQMetric.S18.O1BoxDefs

/-!
# O6C7r: field 4's obligation O6 at the adopted contract, restoration in the original metric
(QAUDIT-9 §L1, ruling Q65; watch item W-fb resolved)

The label's certificate `addFun ω F ∈ t18pdc3bEvent D E r z θ` is S17's local working event for the
metrics of the output field `g = ω + F` **recentred** on `∂B(z, r)`: `D (t18wlRec r z g)`,
`E (t18wlRec r z g)`. The proved O6 (`t18c5_hobl_of_cert`, C5 contract) carries all three clauses to
the base field `ω`; on the restoration clauses this costs `e^{ξ fb}` (`f ≥ −fb` on the buffers).
§L1: the paper costs restoration in the original `E` of the field at which the event is evaluated
(3688–3692, 3960–3972, 4443–4445, 4457–4458), i.e. in `E (addFun ω F)`, where no `fb` arises.

* **`o6c7r_holds : T18F4O6C7rL p` — PROVED.** `T18F4O6C7rL` is §L1's corrected `T18F4O6C7r`
  verbatim (also `T18F4O6C7rB`, `S18/C7Rev2.lean`): at the adopted contract `T18C7CtrR`,
  admissibility and the active interval read at `ω` with weight `1` (as in O6), and **both**
  `StrictRestoration` clauses at `E (addFun ω F)` with budgets `rI·u`, `rG·u`, no `e^{ξ fb}`.
  Route: `t18c5_hobl_of_cert`'s proof, with the restoration branches not transported to `ω`. The
  recentring is a constant shift, so `E (t18wlRec r z (ω + F)) = (E (ω + F))^{e^{−ξ cg}}`
  (`o6c7r_setup`, from the Weyl clause of `s18GoodField` at `ω` twice and `weighted_comp`); a
  constant reweighting rescales every restoration cost by `e^{−ξ cg}` (`t18tr_strictRestoration`
  with `K = e^{ξ cg}`, `Kψ = 1`), and `c r · e^{ξ cg} = u` (`o6c7r_setup`). No hypothesis on the
  sign of `f` on the buffers is used.
* **The hybrid form** (`o6c7r_hobl_of_cert_hybrid`, `_unit`): the same for hybrid codes, into
  `o6c7rHybridObligationB` (S17's `localHybridObligation` with a separate restoration metric), with
  any domain budget `A' ≤ A'_K·u` and the ledger's literal general budget `ofReal (2·Arest·q·S)`
  from `u ≤ 2qS` and `rG ≤ Arest`.
* **The consumer retype** (`S18HoblC7r`, `s18HoblC7r_of_certs`): `S18LedgerLabelCoreWV.hobl` with its
  restoration metric `E (addFun h (Fof Z))` (the base field of the counted output), `rI i :=
  ofReal (K.rI · u_i)`, `Arest := K.rG`, produced from the labels' certificates at the outputs. The
  structure `S18LedgerLabelCoreWV` and its builder chain are not retyped here (existing files).

Report: `planning/reports/O6C7r.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## Part 1: the target statement (QAUDIT-9 §L1, verbatim) -/

/-- **O6C7r, corrected per QAUDIT-9 §L1** (ruling Q65): `T18F4O6C7r` with both restoration clauses
at the base field of the evaluated output, `E (addFun ω F)`, with budgets `rI·u`, `rG·u` and no
`e^{ξ fb}`; admissibility and the active interval at `ω` with weight `1`. Verbatim §L1's Lean (and
`T18F4O6C7rB`, `S18/C7Rev2.lean`). -/
def T18F4O6C7rL (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → Canonical p E → ∀ (c : ℝ → ℝ) (K : T18C7Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ), 0 < r →
    T18C7CtrR p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1 →
    ∀ (ω : Distribution p.d), ω ∈ s18GoodField p D → ω ∈ s18GoodField p E →
    ∀ (F : C(Space p.d, ℝ)), (∀ w ∈ θ.base.B, F w = θ.base.f w) →
      (∀ w ∈ Metric.sphere z r, F w = 0) →
      addFun ω F ∈ t18pdc3bEvent D E r z θ →
      ∀ P : C(unitInterval, Space p.d),
        (ω, P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
          (K.A' * i11RawUnit p c r z ω) →
        (S17.ActiveInterval (D ω).toExtMetric (E ω).toExtMetric (fun _ => 1) θ.base.U
            (K.b' * i11RawUnit p c r z ω) θ.base.c1 (IccExtend zero_le_one P) ∨
          S17.StrictRestoration (E (addFun ω F)).toExtMetric θ.base.f θ.base.buffers
            (ENNReal.ofReal (K.rI * i11RawUnit p c r z ω)) P) ∧
        S17.StrictRestoration (E (addFun ω F)).toExtMetric θ.base.f θ.base.buffers
          (ENNReal.ofReal (K.rG * i11RawUnit p c r z ω)) P

/-! ## Part 2: generic facts -/

/-- **A constant reweighting after a reweighting.** If `N = M^w` and `v = k·w` with `k > 0` a
constant, then `M^v = N^k` (`weighted_comp`). -/
theorem o6c7r_weighted_const {α : Type*} (M N : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ M.val)) (hpos : ∀ x, 0 < w x) (hN : N = M.weighted w hw hpos)
    {k : ℝ} (hk : 0 < k) (hkc : Continuous ((fun _ : α => k) ∘ N.val))
    (v : α → ℝ) (hv : Continuous (v ∘ M.val)) (hvpos : ∀ x, 0 < v x)
    (hvw : ∀ x, v x = k * w x) :
    M.weighted v hv hvpos = N.weighted (fun _ => k) hkc (fun _ => hk) := by
  subst hN
  have hvk : v = fun z => (fun _ : α => k) z * w z := funext hvw
  subst hvk
  exact (M.weighted_comp w (fun _ => k) hw continuous_const hpos (fun _ => hk)).symm

/-- **Strict restoration under a constant reweighting.** A strict restoration of `M^k` (`k > 0`
constant) with budget `r` is one of `M` with any budget `r'` exceeding `k⁻¹·a` for all `a < r`; the
times, labels and coverage are unchanged. -/
theorem o6c7r_strictRestoration_const {X : Type*} [MetricSpace X] (M : ExtMetric X) {k : ℝ}
    (hk : 0 < k) (hkc : Continuous ((fun _ : X => k) ∘ M.val)) {f : X → ℝ}
    {buffers : ℕ → Set X} {K : ℝ} (hK : 0 < K) (hKk : K * k = 1) {r r' : ℝ≥0∞}
    (hr' : ∀ a : ℝ≥0∞, a < r → ENNReal.ofReal K * a < r') {P : C(unitInterval, X)}
    (h : S17.StrictRestoration (M.weighted (fun _ => k) hkc (fun _ => hk)) f buffers r P) :
    S17.StrictRestoration M f buffers r' P :=
  t18tr_strictRestoration M (fun _ => k) hkc (fun _ => hk) (fun _ hx => hx) hK
    (fun _ _ _ => hKk.ge) hr' h

/-! ## Part 3: the C7 setting — recentring, reweighting, and the evaluated field -/

/-- **The transport package at one label datum, with the evaluated field.** As `t18o6_setup`
(whose only use of the contract is the weight clause `hw`, taken here as the hypothesis), plus:
the recentred `E`-metric of the output `ω + F` is the output's own `E`-metric reweighted by the
constant `e^{−ξ cg}`, `cg = h_r(z)(ω)`. -/
theorem o6c7r_setup (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (θ : T18PDc3bArmData p.d)
    (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hw : ∀ w, θ.base.w.toContinuousMap w = Real.exp (-p.ξ.1 * θ.base.f w))
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (F : C(Space p.d, ℝ)) (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w)
    (hFS : ∀ w ∈ Metric.sphere z r, F w = 0) :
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
        (∀ x ∈ θ.base.B,
          θ.base.w.toContinuousMap x * Real.exp (p.ξ.1 * G x) = Real.exp (-(p.ξ.1 * cg))) ∧
        ∃ hkc : Continuous ((fun _ : Space p.d => Real.exp (-(p.ξ.1 * cg))) ∘
            (E (addFun ω F)).toExtMetric.val),
          (E (t18wlRec r z (addFun ω F))).toExtMetric =
            (E (addFun ω F)).toExtMetric.weighted (fun _ => Real.exp (-(p.ξ.1 * cg))) hkc
              (fun _ => Real.exp_pos _) := by
  set cg := sphereAvg (addFun ω F) r z with hcg
  have hcgω : cg = sphereAvg ω r z := t18o6_sphereAvg_addFun_eq ω hr z F hFS
  set G : C(Space p.d, ℝ) := F + ContinuousMap.const (Space p.d) (-cg) with hG
  have hrec : t18wlRec r z (addFun ω F) = addFun ω G := addConst_addFun ω F (-cg)
  have hDeq := s18_shiftField_eq_weighted p D hωD G
  have hEeq := s18_shiftField_eq_weighted p E hωE G
  rw [← hrec] at hDeq hEeq
  have hGx : ∀ x, G x = F x + -cg := fun x => rfl
  have hEF := s18_shiftField_eq_weighted p E hωE F
  have hkc : Continuous ((fun _ : Space p.d => Real.exp (-(p.ξ.1 * cg))) ∘
      (E (addFun ω F)).toExtMetric.val) := continuous_const
  refine ⟨cg, G, by rw [hcgω]; rfl, hGx, _, _, _, hDeq, hEeq, fun x hx => ?_, hkc, ?_⟩
  · rw [hw, hGx, hFB x hx, ← Real.exp_add]
    congr 1
    ring
  · rw [hEeq]
    refine o6c7r_weighted_const (E ω).toExtMetric (E (addFun ω F)).toExtMetric _ _ _ hEF
      (Real.exp_pos _) hkc _ _ _ fun x => ?_
    rw [hGx, ← Real.exp_add]
    congr 1
    ring

/-! ## Part 4: obligation O6C7r -/

/-- The budget conversion: `a < ρ·c r` gives `e^{ξ cg}·a < ρ·u` when `u = c r·e^{ξ cg}`. -/
theorem o6c7r_budget {cg ξ cr u ρ : ℝ} (hu : u = cr * Real.exp (ξ * cg)) {a : ℝ≥0∞}
    (ha : a < ENNReal.ofReal (ρ * cr)) :
    ENNReal.ofReal (Real.exp (ξ * cg)) * a < ENNReal.ofReal (ρ * u) := by
  have hK : 0 < Real.exp (ξ * cg) := Real.exp_pos _
  calc ENNReal.ofReal (Real.exp (ξ * cg)) * a
      < ENNReal.ofReal (Real.exp (ξ * cg)) * ENNReal.ofReal (ρ * cr) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top ha
    _ = ENNReal.ofReal (ρ * u) := by
        rw [← ENNReal.ofReal_mul hK.le, hu]
        congr 1
        ring

/-- **O6C7r (QAUDIT-9 §L1) — PROVED.** At the adopted contract `T18C7CtrR`, the label certificate
at the output field `ω + F` gives: admissibility read at `ω` with weight `1` (budget `A'·u`), the
active interval at `ω` with weight `1` and threshold `b'·u`, or the inactive strict restoration in
`E (ω + F)` with budget `rI·u`; and always the general strict restoration in `E (ω + F)` with
budget `rG·u`. No `e^{ξ fb}`; the buffer clause of the contract is not used. -/
theorem o6c7r_holds (p : Parameters) : T18F4O6C7rL p := by
  intro D E _hD _hE c K θ z r hr hctr ω hωD hωE F hFB hFS hcert P hadm
  obtain ⟨cg, G, hu, hGx, hψD, hψE, hpos, hDeq, hEeq, hwψ, hkc, hEc⟩ :=
    o6c7r_setup p c θ z r hr hctr.hw ω hωD hωE F hFB hFS
  obtain ⟨hadmD, hrectE⟩ := hadm
  have hPc : Continuous (IccExtend zero_le_one P) := P.continuous.Icc_extend'
  have hκ : 0 < Real.exp (-(p.ξ.1 * cg)) := Real.exp_pos _
  have hexp : Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp' : Real.exp (p.ξ.1 * cg) * Real.exp (-(p.ξ.1 * cg)) = 1 := by
    rw [mul_comm, hexp]
  -- admissibility at the certificate (as in O6)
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
  refine ⟨?_, ?_⟩
  · rcases hinact with hact | hrest
    · -- the active interval at `ω` (as in O6)
      left
      refine t18o6_activeInterval (D ω) (E ω) (D (t18wlRec r z (addFun ω F)))
        (E (t18wlRec r z (addFun ω F))) _ hψD hψE hpos hDeq hEeq _
        (θ.base.w.toContinuousMap.continuous.comp hωD.2.2)
        (θ.base.w.toContinuousMap.continuous.comp hωE.2.2) θ.base.w.pos hκ hctr.adm.hUB
        (fun x hx => hwψ x (hctr.adm.hUB hx)) hPc hadmD.1 ?_ hact
      rw [hctr.hb, hu, show Real.exp (-(p.ξ.1 * cg)) * (K.b' * (c r * Real.exp (p.ξ.1 * cg))) =
        K.b' * c r * (Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg)) by ring, hexp, mul_one]
    · -- the inactive restoration, in the original metric of the evaluated field
      right
      rw [hEc] at hrest
      refine o6c7r_strictRestoration_const _ hκ hkc (Real.exp_pos _) hexp' (fun a ha => ?_) hrest
      rw [hctr.hrI] at ha
      exact o6c7r_budget hu ha
  · -- the general restoration, in the original metric of the evaluated field
    rw [hEc] at hgen
    refine o6c7r_strictRestoration_const _ hκ hkc (Real.exp_pos _) hexp' (fun a ha => ?_) hgen
    rw [hctr.hrG] at ha
    exact o6c7r_budget hu ha

/-! ## Part 5: the hybrid form and the consumer retype (the ledger's `hobl`) -/

section HybridB

variable {S X : Type*} [MetricSpace X]

/-- **S17's hybrid obligation with a separate restoration metric** (§L1's
`localHybridObligationB`): the activity alternative is read in `(D s, E s)`, both restorations in
`Er s`. With `Er := fun s => (E s).toExtMetric` it is `S17.localHybridObligation`
(`o6c7rHybridObligationB_self`). -/
def o6c7rHybridObligationB (D E : S → LSCMetric X) (Er : S → ExtMetric X) (w : X → ℝ)
    (U : Set X) (b c1 : ℝ) (f : X → ℝ) (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞)
    {n : ℕ} : Set (S × S17.FiniteHybridCode X n) :=
  {z | (S17.ActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
      (IccExtend zero_le_one (S17.hybridOriginal z.2)) ∨
      S17.StrictRestoration (Er z.1) f buffers rInactive (S17.hybridAssembled z.2)) ∧
    S17.StrictRestoration (Er z.1) f buffers rGeneral (S17.hybridAssembled z.2)}

theorem o6c7rHybridObligationB_self (D E : S → LSCMetric X) (w : X → ℝ) (U : Set X)
    (b c1 : ℝ) (f : X → ℝ) (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞) {n : ℕ} :
    o6c7rHybridObligationB (n := n) D E (fun s => (E s).toExtMetric) w U b c1 f buffers
      rInactive rGeneral = S17.localHybridObligation D E w U b c1 f buffers rInactive rGeneral :=
  rfl

end HybridB

/-- **O6C7r for hybrid codes** (the ledger's `hobl` at one label, retyped per §L1): every hybrid
code of the weight-1 domain at `ω` (any domain budget `A' ≤ A'_K·u`, inserted pieces confined to
any `Oth` inside every `θ.other n j`) meets the hybrid obligation with the activity alternative at
`ω` (threshold `b'·u`) and both restorations in `E (ω + F)`, budgets `rI·u`, `rG·u`. -/
theorem o6c7r_hobl_of_cert_hybrid (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (K : T18C7Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hctr : T18C7CtrR p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1) (ω : Distribution p.d)
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w) (hFS : ∀ w ∈ Metric.sphere z r, F w = 0)
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ) {Oth : Set (Space p.d)}
    (hOth : ∀ n (j : Fin n), Oth ⊆ θ.base.other n j) {A' : ℝ}
    (hA' : A' ≤ K.A' * i11RawUnit p c r z ω) :
    ∀ (n : ℕ) (cd : S17.FiniteHybridCode (Space p.d) n),
      (ω, cd) ∈ S17.localHybridDomain D E (fun _ => 1) θ.base.B θ.base.W θ.base.Bt A'
        (fun _ => Oth) →
      (ω, cd) ∈ o6c7rHybridObligationB D E (fun g => (E (addFun g F)).toExtMetric) (fun _ => 1)
        θ.base.U (K.b' * i11RawUnit p c r z ω) θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (K.rI * i11RawUnit p c r z ω))
        (ENNReal.ofReal (K.rG * i11RawUnit p c r z ω)) := by
  intro n cd hdom
  obtain ⟨cg, G, hu, hGx, hψD, hψE, hpos, hDeq, hEeq, hwψ, hkc, hEc⟩ :=
    o6c7r_setup p c θ z r hr hctr.hw ω hωD hωE F hFB hFS
  obtain ⟨hinc, hconf, ⟨hadmD, hrectE⟩, hrectBt⟩ := hdom
  have hPc : Continuous (IccExtend zero_le_one (S17.hybridOriginal cd)) :=
    (S17.hybridOriginal cd).continuous.Icc_extend'
  have hAc : Continuous (IccExtend zero_le_one (S17.hybridAssembled cd)) :=
    (S17.hybridAssembled cd).continuous.Icc_extend'
  have hκ : 0 < Real.exp (-(p.ξ.1 * cg)) := Real.exp_pos _
  have hexp : Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp' : Real.exp (p.ξ.1 * cg) * Real.exp (-(p.ξ.1 * cg)) = 1 := by
    rw [mul_comm, hexp]
  have hadm' := t18o6_admissible_transfer (D ω) (E ω) (D (t18wlRec r z (addFun ω F)))
    (E (t18wlRec r z (addFun ω F))) _ hψD hψE hpos hDeq hEeq _
    (θ.base.w.toContinuousMap.continuous.comp hωD.2.2) θ.base.w.pos hκ hwψ
    (A := θ.base.A) (A' := A')
    (by
      rw [hctr.hA]
      calc Real.exp (-(p.ξ.1 * cg)) * A'
          ≤ Real.exp (-(p.ξ.1 * cg)) * (K.A' * i11RawUnit p c r z ω) :=
            mul_le_mul_of_nonneg_left hA' hκ.le
        _ = K.A' * c r := by
            rw [hu, show Real.exp (-(p.ξ.1 * cg)) * (K.A' * (c r * Real.exp (p.ξ.1 * cg))) =
              K.A' * c r * (Real.exp (-(p.ξ.1 * cg)) * Real.exp (p.ξ.1 * cg)) by ring, hexp,
              mul_one])
    hPc hadmD hrectE
  obtain ⟨-, hhyb, -⟩ := hcert
  obtain ⟨hinact, hgen⟩ := hhyb n cd ⟨hinc, fun j => (hconf j).mono_right (hOth n j), hadm',
    t18tr_localRectifiableIn (E ω) _ _ _ _ hEeq hAc hrectBt⟩
  dsimp only at hinact hgen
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
      show S17.StrictRestoration (E (addFun ω F)).toExtMetric _ _ _ _
      rw [hEc] at hrest
      refine o6c7r_strictRestoration_const _ hκ hkc (Real.exp_pos _) hexp' (fun a ha => ?_) hrest
      rw [hctr.hrI] at ha
      exact o6c7r_budget hu ha
  · show S17.StrictRestoration (E (addFun ω F)).toExtMetric _ _ _ _
    rw [hEc] at hgen
    refine o6c7r_strictRestoration_const _ hκ hkc (Real.exp_pos _) hexp' (fun a ha => ?_) hgen
    rw [hctr.hrG] at ha
    exact o6c7r_budget hu ha

/-- **The ledger's literal general budget** (`Arest := rG`, no `e^{ξ fb}`): with the label unit at
most `2qS` and `K.rG ≤ Arest`, the hybrid O6C7r holds with general budget `ofReal (2·Arest·q·S)`
and inactive budget `ofReal (K.rI·u)`. -/
theorem o6c7r_hobl_of_cert_hybrid_unit (p : Parameters) {D E : Rule p} (c : ℝ → ℝ)
    (K : T18C7Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hctr : T18C7CtrR p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1) (ω : Distribution p.d)
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    (hFB : ∀ w ∈ θ.base.B, F w = θ.base.f w) (hFS : ∀ w ∈ Metric.sphere z r, F w = 0)
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ) {Oth : Set (Space p.d)}
    (hOth : ∀ n (j : Fin n), Oth ⊆ θ.base.other n j) {A' : ℝ}
    (hA' : A' ≤ K.A' * i11RawUnit p c r z ω) {Arest q S : ℝ} (hArest : K.rG ≤ Arest)
    (hu0 : 0 ≤ i11RawUnit p c r z ω) (hunit : i11RawUnit p c r z ω ≤ 2 * q * S) :
    ∀ (n : ℕ) (cd : S17.FiniteHybridCode (Space p.d) n),
      (ω, cd) ∈ S17.localHybridDomain D E (fun _ => 1) θ.base.B θ.base.W θ.base.Bt A'
        (fun _ => Oth) →
      (ω, cd) ∈ o6c7rHybridObligationB D E (fun g => (E (addFun g F)).toExtMetric) (fun _ => 1)
        θ.base.U (K.b' * i11RawUnit p c r z ω) θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (K.rI * i11RawUnit p c r z ω)) (ENNReal.ofReal (2 * Arest * q * S)) := by
  intro n cd hdom
  obtain ⟨h1, h2⟩ := o6c7r_hobl_of_cert_hybrid p c K θ z r hr hctr ω hωD hωE F hFB hFS hcert
    hOth hA' n cd hdom
  refine ⟨h1, t18o6_strictRestoration_mono (ENNReal.ofReal_le_ofReal ?_) h2⟩
  have hrG := K.h_thr.2.2.2.2
  calc K.rG * i11RawUnit p c r z ω
      ≤ Arest * i11RawUnit p c r z ω := mul_le_mul_of_nonneg_right hArest hu0
    _ ≤ Arest * (2 * q * S) := mul_le_mul_of_nonneg_left hunit (hrG.le.trans hArest)
    _ = 2 * Arest * q * S := by ring

/-- **The ledger's `hobl` retyped per §L1** (`S18LedgerLabelCoreWV.hobl`,
`AssemblyLedgerLabelCore.lean:117`, with the restoration metric `E (addFun h (Fof Z))`, the base
field of the counted output `Z`): every hybrid code of label `i ∈ Z`'s weight-`wS i` domain at the
common field `h` meets the hybrid obligation with the activity alternative at `h` and both
restorations in `E (addFun h (Fof Z))`, inactive budget `rI i`, general budget `2·Arest·q·S`. -/
def S18HoblC7r (p : Parameters) (D E : Rule p) (h : Distribution p.d) {α : Type*}
    (fam : Finset (Finset α)) (Fof : Finset α → C(Space p.d, ℝ)) (wS : α → Space p.d → ℝ)
    (B W Bt U' : α → Set (Space p.d)) (A b' c1' : α → ℝ) (f : α → Space p.d → ℝ)
    (buffers : α → ℕ → Set (Space p.d)) (Oth : Finset α → α → Set (Space p.d))
    (rI : α → ℝ≥0∞) (Arest q S : ℝ) : Prop :=
  ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (k : ℕ) (cd : S17.FiniteHybridCode (Space p.d) k),
    (h, cd) ∈ S17.localHybridDomain D E (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
    (h, cd) ∈ o6c7rHybridObligationB D E (fun g => (E (addFun g (Fof Z))).toExtMetric) (wS i)
      (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i) (ENNReal.ofReal (2 * Arest * q * S))

/-- **The retyped `hobl` from the labels' certificates** (§L1's consumer half, at one
realization): with C7-contracted label data `Θ i` at `(zR i, radR i)`, every counted output's
profile `Fof Z` equal to the label's on its data buffer and vanishing on its sphere, the
certificate at the output, the label unit at most `2qS` and `K.rG ≤ Arest`, the retyped `hobl`
holds with `wS := 1`, the label's own data, activity threshold `b'·u_i(h)`, inactive budget
`rI i := ofReal (K.rI · u_i(h))` and domain budgets `A i ≤ A'·u_i(h)`. No `e^{ξ fb}`. -/
theorem s18HoblC7r_of_certs (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (K : T18C7Consts)
    (h : Distribution p.d) (hgD : h ∈ s18GoodField p D) (hgE : h ∈ s18GoodField p E)
    {α : Type*} (fam : Finset (Finset α)) (Fof : Finset α → C(Space p.d, ℝ))
    (zR : α → Space p.d) (radR : α → ℝ) (Θ : α → T18PDc3bArmData p.d)
    (Oth : Finset α → α → Set (Space p.d)) (A : α → ℝ) {Arest q S : ℝ}
    (hrad : ∀ Z ∈ fam, ∀ i ∈ Z, 0 < radR i)
    (hctr : ∀ Z ∈ fam, ∀ i ∈ Z,
      T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (radR i) (Θ i).base.f (Θ i).base.U (Θ i).base.c1)
    (hFB : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ w ∈ (Θ i).base.B, Fof Z w = (Θ i).base.f w)
    (hFS : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ w ∈ Metric.sphere (zR i) (radR i), Fof Z w = 0)
    (hcert : ∀ Z ∈ fam, ∀ i ∈ Z, addFun h (Fof Z) ∈ t18pdc3bEvent D E (radR i) (zR i) (Θ i))
    (hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ n (j : Fin n), Oth Z i ⊆ (Θ i).base.other n j)
    (hA : ∀ Z ∈ fam, ∀ i ∈ Z, A i ≤ K.A' * i11RawUnit p c (radR i) (zR i) h)
    (hArest : K.rG ≤ Arest) (hu0 : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ i11RawUnit p c (radR i) (zR i) h)
    (hunit : ∀ Z ∈ fam, ∀ i ∈ Z, i11RawUnit p c (radR i) (zR i) h ≤ 2 * q * S) :
    S18HoblC7r p D E h fam Fof (fun _ _ => 1) (fun i => (Θ i).base.B) (fun i => (Θ i).base.W)
      (fun i => (Θ i).base.Bt) (fun i => (Θ i).base.U) A
      (fun i => K.b' * i11RawUnit p c (radR i) (zR i) h) (fun i => (Θ i).base.c1)
      (fun i => (Θ i).base.f) (fun i => (Θ i).base.buffers) Oth
      (fun i => ENNReal.ofReal (K.rI * i11RawUnit p c (radR i) (zR i) h)) Arest q S := by
  intro Z hZ i hi k cd hdom
  exact o6c7r_hobl_of_cert_hybrid_unit p c K (Θ i) (zR i) (radR i) (hrad Z hZ i hi)
    (hctr Z hZ i hi) h hgD hgE (Fof Z) (hFB Z hZ i hi) (hFS Z hZ i hi) (hcert Z hZ i hi)
    (hOth Z hZ i hi) (hA Z hZ i hi) hArest (hu0 Z hZ i hi) (hunit Z hZ i hi) k cd hdom

end PositiveQMetric

end

#print axioms PositiveQMetric.o6c7r_weighted_const
#print axioms PositiveQMetric.o6c7r_strictRestoration_const
#print axioms PositiveQMetric.o6c7r_setup
#print axioms PositiveQMetric.o6c7r_budget
#print axioms PositiveQMetric.o6c7r_holds
#print axioms PositiveQMetric.o6c7rHybridObligationB_self
#print axioms PositiveQMetric.o6c7r_hobl_of_cert_hybrid
#print axioms PositiveQMetric.o6c7r_hobl_of_cert_hybrid_unit
#print axioms PositiveQMetric.s18HoblC7r_of_certs
