import PositiveQMetric.S18.O1N47bLim
import PositiveQMetric.S18.O1CfgData
import PositiveQMetric.S18.O1Pers2Lim

/-!
# O1-N47b, part 3: Lemma 13.28's uniformity on code-indexed bad sets, with the limit facts restated (ruling Q74)

The paper's contradiction argument for the uniformity of Lemma 13.28 (4159–4170), restated after AUD-N
(`planning/audits/AUD-N.md`, ruling Q74), built on O1-Geo's bit-free vocabulary (`o1n47DataCfgB`: the configuration
map `o1cfgAt`, `o1cfgGoodB`, the persistable set `o1cfgGoodP`, `O1CfgRegB`, `O1CfgAnnRet`) and on O1-Pers's cube
menu (`o1persMenuAnn m`, `o1persRegAS`, `o1persReg`, `o1pers2Lim0`, `o1pers2RegC`):

* **(F2) Lemma 13.27 on code-indexed bad sets** (`o1n47b_uniform`, part 1): bad set = marks ∩ scale minus the events
  of the first `n + 1` codes of a countable family of unit codes; each event is null-measurable, and so is the event
  (O1-EvMeas). No coding input for measurability (`O1N47CodedInputAll` is gone).
* **(F3) the constants are the ORIGINAL pair's**, carried to the limit by reverse Fatou along N4.4's coupling
  (`o1n47b_passage`, part 2): the comparison constants `(c*, C)` are Corollary 13.9's for `(D, E)`
  (`o1persN47_comparable_ae`); the witness count `N`, the menu and the bounds are fixed before the coupling; the
  limit's properties come from the approximants' bounds at their own levels plus deterministic closedness.
* **(F4) the hidden obligations, listed**: global marks at the limit (PROVED here from Lemma 13.30's witnesses in
  unit finite-menu form, `O1N47bWitAt`), the port data and the retained bits at the limit (`O1N47bHardClosed`, the
  non-marks clauses of O1-Pers's `O1Pers2HardClosed`), and a construction that outputs a PERSISTING certificate
  (O1-Geo's `O1CfgPersCoreInput`, as delivered), coded by finite rational data (`O1N47bCodingAt`, Lemma 13.26 at
  the limit) and persisting by O1-Pers's `o1pers_valid` (`o1n47b_persist`) with insertion by `O1PersN47InsInput`.

**N4.5(b) is not used.** O1-Geo's construction reads only the regularity set (global marks, port data, comparability,
frame), not the capped event at the limit; so every regular limit is certified, and the event enters only the bad
sets.

## The inputs of `o1n47b_holds`

| input | content |
|---|---|
| `O1CfgPersCoreInput` | N4.2: a persistable unit certificate on `O1CfgRegB ∩ O1CfgAnnRet` (O1-Geo, as delivered) |
| `O1N47bLimitInputAll` | data `O1N47bData` with the facts `O1N47bFacts`, for comparison constants of the original pair: |
| — `O1N47bWitAt` | Lemma 13.30's witnesses, FINITE rational menu at unit scale, missing with probability `≤ ηw` per level |
| — `O1N47bHardAt` | the original pair's approximant-level set `SK` fails with probability `≤ ηc` per level |
| — `O1N47bHardClosed` | `SK` infinitely often ⇒ port data, annular density, connectors of the retained bits at the limit |
| — `O1N47bCodingAt` | Lemma 13.26 at the limit: good codes, and every persistable certificate is approximated by one |
| — `O1PersN47InsInput` | Lemma 13.23: insertion persists for the codes' limit insertion data (O1-Pers's named input) |

PROVED (no input): N4.4's coupling (`o1lim_coupling_at`, `o1annmeas_placementInput`); Lemma 13.27's prefix on the
code-indexed sets with their measurability (`o1evmeas_nullMeasurable`, `o1n47b_codeEv_nullMeasurable`); the passage
of the marks; comparability at the limit (`o1pers2_comparable_closed`); the limit's a.s. part (`o1pers2_lim0_ae`);
the approximants' a.s. regularity with the original constants (`o1persN47_regAS`, connectors `o1persN47_conn`); the
menu geometry (`o1persN47_menu_IO`, `o1persN47_menu_band`); persistence of a code (`o1n47b_persist`); N4.1 for codes
(`o1n47b_codeEv_placed`); the probability bookkeeping.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The data and the named inputs -/

/-- **The data of the uniformity argument at one input and one target**, chosen before the coupling (§N's order):
O1-Pers's cube menu `m` with N4.1's success parameters `(E0, a, C₀, H)` (annuli `o1persMenuAnn m`, retained family
`(m, o1persMenuOuter m, o1persMenuWork m)`, connector constant `C₀ + H/a`), the witness count `N`, the geometry
`G`, Lemma 13.30's unit witness data `W` (finite rational menu), the failure budgets `ηw` (marks) and `ηc` (the
other closed clauses), the approximant-level set `SK` carrying the original pair's bounds, the countable family of
unit codes of Lemma 13.26, and the limit's insertion data `InsLim` (O1-Pers's hook for Lemma 13.23; O1-Pers uses
`o1persInsCW`). -/
structure O1N47bData (p : Parameters) (K₀ : T18C7Consts) where
  m : ℕ → RationalCube p.d
  E0 : Finset (Space p.d)
  a : ℝ
  C₀ : ℝ
  H : ℝ
  N : ℕ
  G : O1SlackGeom p.d K₀
  W : O1N47bWitData p.d N
  ηw : ℝ
  ηc : ℝ
  SK : Set (O1Cfg p.d)
  codes : ℕ → O1N47bCode p.d
  InsLim : O1Cfg p.d → S17.WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop

variable {p : Parameters} {K₀ : T18C7Consts}

/-- The connector constant of the cube menu (`o1persN47_conn`). -/
def O1N47bData.C0 (T : O1N47bData p K₀) : ℝ≥0 := Real.toNNReal (T.C₀ + T.H / T.a)

/-- **The unit configuration of the realization `h`** at capped level `j`, shift `σ` and centre `z` (N4.1's
`o1cfgAt` at `(z + v(j+σ), 64^{j+σ})`; `o1n47DataCfgB`'s configuration map, `o1n47b_cfg_eq`). -/
def o1n47bCfg (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (T : O1N47bData p K₀) (σ j : ℤ) (z : Space p.d)
    (h : Distribution p.d) : O1Cfg p.d :=
  o1cfgAt p D E c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H ((64 : ℝ) ^ (j + σ)) (z + T.G.v (j + σ)) h

/-- The configuration map is the one of O1-Geo's bit-free data `o1n47DataCfgB`. -/
theorem o1n47b_cfg_eq (D E : Rule p) (c : ℝ → ℝ) (T : O1N47bData p K₀) (ARev b₂ c₁ : ℝ)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ) (σ j : ℤ)
    (z : Space p.d) (h : Distribution p.d) :
    (o1n47DataCfgB p D E c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H ARev b₂ c₁ T.G EvLim Reg RegAS GoodS η').cfg
      σ j z h = o1n47bCfg p D E c T σ j z h :=
  rfl

/-- The approximants' almost-sure regularity (O1-Pers's `o1persRegAS` for the cube menu, constants `(c*, C)`). -/
abbrev o1n47bRegAS (T : O1N47bData p K₀) (cstar C : ℝ) : Set (O1Cfg p.d) :=
  o1persRegAS T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) T.C0 cstar C

/-- The limit's regularity (O1-Pers's `o1persReg ∩ o1pers2RegC`: persistence's regularity, O1-Geo's `O1CfgRegB` at
the original constants and the retained-annulus inputs of the cube menu). -/
abbrev o1n47bRegLim (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (T : O1N47bData p K₀) : Set (O1Cfg p.d) :=
  o1persReg ∩ o1pers2RegC p K₀ c₁ cstar C T.N T.m T.C0

/-- **Lemma 13.30's witnesses in unit finite-menu form, for the original pair** (the unconditional supply, without
`o1slackEvent ∩`): at every `σ ≥ σR`, capped level and centre, the unit configuration lacks menu marks
(`O1N47bMarks`: some pattern with a menu witness in each of its `N` compact regions) with probability `≤ ηw`.
(`o1wit_global_holds` proves the field form `o1fWitSet`, whose regions and rational endpoints live in absolute
coordinates and move with the level; that form does not pass to a limit — report, Finding A.) -/
def O1N47bWitAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (T : O1N47bData p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p {h | ¬ O1N47bMarks T.W (o1n47bCfg p D E c T σ j z h).A (o1n47bCfg p D E c T σ j z h).B} ≤
      ENNReal.ofReal T.ηw

/-- **N4.5(a) for the closed clauses, the original pair's bound** (F3): at every `σ ≥ σR`, capped level and centre,
the unit configuration of `(D, E)` misses the approximant-level set `SK` with probability `≤ ηc`. -/
def O1N47bHardAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (T : O1N47bData p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p {h | o1n47bCfg p D E c T σ j z h ∉ T.SK} ≤ ENNReal.ofReal T.ηc

/-- **N4.5(a) for the closed clauses, the passage** (deterministic; O1-Pers's `O1Pers2HardClosed` without its marks
clause, which is proved here): along a convergent sequence of regular approximants (`o1persRegAS`, original
constants) with a limit in `o1pers2Lim0` (bounded balls, rational density, frame), infinitely many approximants in
`SK` give the limit Lemma 13.23's port data `O1CfgPorts` (tolerance `c*·a'/16`), the annular density and the
connectors of the retained bits. -/
def O1N47bHardClosed (p : Parameters) (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (T : O1N47bData p K₀) : Prop :=
  ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d), O1CfgConv y yinf → (∀ k, y k ∈ o1n47bRegAS T cstar C) →
    yinf ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) → (∃ᶠ k in atTop, y k ∈ T.SK) →
    O1CfgPorts p K₀ c₁ cstar T.N yinf ∧
      S11.B_AnnularDensityInput T.m (o1persMenuWork T.m) (fun i => yinf.bit i = true) ∧
      S11.B_ActualConnectorInput yinf.B.toExtMetric T.m (o1persMenuOuter T.m) (o1persMenuWork T.m)
        (fun i => yinf.bit i = true) T.C0

/-- O1-Pers's `O1Pers2HardClosed` (as it will be delivered) implies `O1N47bHardClosed`. -/
theorem o1n47b_hardClosed_of_pers2 {c₁ cstar C : ℝ} (T : O1N47bData p K₀)
    (h : O1Pers2HardClosed p K₀ c₁ cstar C T.N T.m T.C0 T.SK) : O1N47bHardClosed p K₀ c₁ cstar C T :=
  fun y yinf hconv hAS hL0 hf => (h y yinf hconv hAS hL0 hf).2

/-- **Lemma 13.26 at the limit** (deterministic coding of persistable certificates, 4157): the family `T.codes` is
good (`O1N47bCodeOK`: positive `κ`, metric-free admissibility at unit scale, pinned to its unit label, measurable
regularity), and every persistable unit certificate of a regular limit (`o1cfgGoodP`, the output of
`O1CfgPersCoreInput`) is approximated by a code: the code's certificate is a persistable certificate of the limit
(`O1PersCert`, finite rational anchors, room `κ' > 0`), its comparison constants contain `(c*, C)`, and it carries
the limit insertion data `InsLim` for its unit label. -/
structure O1N47bCodingAt (p : Parameters) (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (T : O1N47bData p K₀) : Prop where
  ok : ∀ n, O1N47bCodeOK p K₀ c₁ (T.codes n)
  complete : ∀ (y : O1Cfg p.d) (Λ κ : ℝ), y ∈ o1n47bRegLim K₀ c₁ cstar C T → 0 < Λ → 0 < κ →
    y ∈ o1cfgGoodP K₀ p.ξ.1 c₁ T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (fun i => i) T.C0 Λ κ →
    ∃ (n : ℕ) (κ' : ℝ), 0 < κ' ∧ 0 < (T.codes n).cert.cstar ∧ (T.codes n).cert.cstar ≤ cstar ∧
      C ≤ (T.codes n).cert.C ∧
      Nonempty (O1PersCert y.A y.B (T.codes n).cert T.m (o1persMenuOuter T.m) (o1persMenuWork T.m)
        (fun i => y.bit i = true) T.C0 κ') ∧
      T.InsLim y (T.codes n).cert (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1)

/-- **The limit facts on the data** (all for the original pair's comparison constants `(c*, C)`). -/
structure O1N47bFacts (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ cstar C : ℝ)
    (T : O1N47bData p K₀) : Prop where
  E0_ne : T.E0.Nonempty
  a_pos : 0 < T.a
  C₀_nn : 0 ≤ T.C₀
  H_nn : 0 ≤ T.H
  ηw_nn : 0 ≤ T.ηw
  ηc_nn : 0 ≤ T.ηc
  witOK : O1N47bWitOK c₁ T.W
  wit : O1N47bWitAt p D E c ARev pRev b₂ T
  hard : O1N47bHardAt p D E c ARev pRev b₂ T
  hard_closed : O1N47bHardClosed p K₀ c₁ cstar C T
  coding : O1N47bCodingAt p K₀ c₁ cstar C T
  ins : O1PersN47InsInput (o1n47bRegAS T cstar C) (fun _ _ => o1n47bRegLim K₀ c₁ cstar C T) T.InsLim

/-- **The limit input for every input of field 4's O1 gate**: for every pair of comparison constants `(c*, C)` of
the original pair (Corollary 13.9 supplies one, `o1persN47_comparable_ae`) and every target `η ∈ (0, 1)`, data with
`ηw + ηc < η` satisfying the limit facts. -/
def O1N47bLimitInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ cstar C : ℝ, 0 < cstar →
      (∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C) →
    ∀ η : ℝ, 0 < η → η < 1 →
      ∃ T : O1N47bData p K₀, T.ηw + T.ηc < η ∧ O1N47bFacts p D E c c₁ ARev pRev b₂ cstar C T

/-! ## §2. Deterministic lemmas -/

/-- **The relaxed menu marks give `O1CfgMarks`** (the unit global marks of `O1CfgRegB`): with
`c₀' = (c₀ + c₁)/2`, every region gets `L' = a(c₀ + c₀')/2 > L` and `a' = L'/c₀' < a`. -/
theorem o1n47b_marks_relax {N : ℕ} {W : O1N47bWitData p.d N} {c₁ : ℝ} (hW : O1N47bWitOK c₁ W)
    {y : O1Cfg p.d} (h : O1N47bMarksLim W y.A y.B) : O1CfgMarks p c₁ N y := by
  obtain ⟨s, hs⟩ := h
  have hc0 := hW.c₀_pos
  have hc01 := hW.c₀_lt
  set c₀' : ℝ := (W.c₀ + c₁) / 2 with hc₀'
  have h1 : W.c₀ < c₀' := by rw [hc₀']; linarith
  have h2 : c₀' < c₁ := by rw [hc₀']; linarith
  have h3 : 0 < c₀' := by linarith
  have hm : 0 < (W.c₀ + c₀') / 2 := by linarith
  refine ⟨W.Mreg s, fun i => W.a s i * ((W.c₀ + c₀') / 2) / c₀', fun i => W.a s i * ((W.c₀ + c₀') / 2), c₀',
    h2, fun i => div_pos (mul_pos (hW.a_pos s i) hm) h3, fun i => le_of_eq ?_, hW.shell s, hW.disj s,
    fun i => ?_⟩
  · field_simp
  · have ha' : W.a s i * ((W.c₀ + c₀') / 2) / c₀' < W.a s i := by
      rw [div_lt_iff₀ h3]
      exact mul_lt_mul_of_pos_left (by linarith) (hW.a_pos s i)
    have hL' : W.L s i < W.a s i * ((W.c₀ + c₀') / 2) := by
      have := hW.ratio s i
      have : W.c₀ * W.a s i < W.a s i * ((W.c₀ + c₀') / 2) := by
        rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) (hW.a_pos s i)
      linarith
    obtain ⟨w, -⟩ := hs i _ ha' _ hL'
    exact ⟨w⟩

/-- A good code's set lies in O1-Geo's base unit certified set at the code's `(Λ, κ)` (the code-indexed route
refines `o1n47DataCfgB`'s `Good`). -/
theorem o1n47b_codeSet_sub_goodB {c₁ : ℝ} {k : O1N47bCode p.d} (hok : O1N47bCodeOK p K₀ c₁ k) :
    o1n47bCodeSet p.ξ.1 c₁ k ⊆ o1cfgGoodB K₀ p.ξ.1 c₁ k.Λ k.κ := by
  rintro y ⟨⟨eX, hcw⟩, hcont⟩
  obtain ⟨hb, hs, hm⟩ := hok.adm
  exact ⟨k.τ, k.cert, eX, hb, hcw, hs, by simpa only [one_mul] using hm, hcont⟩

/-! ## §3. The extraction: Lemma 13.27's sequential hypothesis on the code-indexed bad sets -/

/-- **N4.7 on code-indexed bad sets.** Along any capped levels and centres, N4.4's coupling (PROVED) has, with
probability `≥ 1 − (ηw + ηc) > 1 − η`, a limit that is regular (marks by the passage of the menu witnesses; port data
and retained bits by the original pair's bound and its closedness; comparability, frame and the a.s. part PROVED),
hence certified by a persistable certificate (`O1CfgPersCoreInput`), hence by a code (`O1N47bCodingAt`) that
persists to every late approximant (`o1n47b_persist`, with `O1PersN47InsInput`) and places to the code event
(N4.1). -/
theorem o1n47b_extract (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ η cstar C : ℝ} {K₀ : T18C7Consts}
    (HP : O1CfgPersCoreInput p)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C)
    (T : O1N47bData p K₀) (hT : O1N47bFacts p D E c c₁ ARev pRev b₂ cstar C T)
    (hη : T.ηw + T.ηc < η) (hη1 : η < 1) (σ : ℤ) (hσ : T.G.σR ≤ σ) (β : ℝ) (hβ : 0 < β) :
    O1N47bExtractAt p D E c c₁ ARev pRev b₂ η T.G T.codes σ β := by
  intro js zs hjs
  have hann : ∀ i, 0 < (o1persMenuAnn T.m i).2 := fun i => by
    show (0 : ℝ) < ((T.m i).2.1 : ℝ); exact_mod_cast (T.m i).2.2
  obtain ⟨φ, hφ, Dinf, Einf, hDc, hDp, hEc, hEp, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hgm, hgl, hθ, hae⟩ :=
    o1lim_coupling_at p hQ (o1cfgAt p D E c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H) {r | 0 < r}
      (o1annmeas_placementInput p hQ hD hDpre hE hEpre hc (o1persMenuAnn T.m) hann T.E0 T.a T.C₀ T.H
        {r | 0 < r} fun _ hr => hr)
      (fun k => (64 : ℝ) ^ (js k + σ)) (fun k => o1n47b_scale_pos (js k) σ)
      (fun k => zs k + T.G.v (js k + σ))
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, ?_⟩
  -- the coupling in the notation of this file
  have hae' : ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
      O1CfgConv (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) := hae
  -- the approximants' facts at every copy, on one conull set
  have hfacts : ∀ᵐ ω ∂P, ∀ k,
      o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω) ∈ o1n47bRegAS T cstar C ∧
      ∀ n : O1N47bCode p.d, o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω) ∈ o1n47bCodeSet p.ξ.1 c₁ n →
        X k ω ∈ o1n47bCodeEv p D E c c₁ T.G.v σ (js (φ k)) (zs (φ k)) n := by
    refine ae_all_iff.2 fun k => ?_
    have h1 : ∀ᵐ h ∂i11Law p, o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h ∈ o1n47bRegAS T cstar C :=
      o1persN47_regAS p (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H ARev pRev b₂ c₁ T.G T.m (o1persMenuOuter T.m)
        (o1persMenuWork T.m) T.C0 cstar C hQ hD hDpre hE hEpre hc hann hcomp
        (o1persN47_conn T.m T.E0 hT.E0_ne hT.a_pos hT.C₀_nn hT.H_nn) (fun _ _ => univ) (fun _ _ => univ)
        (fun _ _ => univ) 0 σ hσ β hβ (js (φ k)) (hjs (φ k)) (zs (φ k))
    have h2 := o1n47b_codeEv_placed p hDpre hEpre c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H c₁ T.G.v σ
      (js (φ k)) (zs (φ k)) (hc _ (o1n47b_scale_pos _ _)).1
    rw [← hXl k] at h1 h2
    exact ae_of_ae_map (hX k).aemeasurable (h1.and h2)
  -- the limit's almost-sure part (O1-Pers): bounded balls, rational density, frame
  have hlim0 : ∀ᵐ ω ∂P, ∀ y : O1Cfg p.d, y.A = o1limSmul θ (Dinf (g ω)) → y.B = Einf (g ω) →
      y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) :=
    ae_of_ae_map hgm.aemeasurable (by rw [hgl]; exact o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ)
  -- the marks pass to the limit (reverse Fatou, the original pair's witness bound)
  have hmarks : P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ≤ ENNReal.ofReal T.ηw :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl
      (fun k h => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h) Y univ {y | O1N47bMarks T.W y.A y.B}
      {y | O1CfgMarks p c₁ T.N y} (hae'.mono fun ω hω => ⟨hω.2.2, fun _ => mem_univ _⟩)
      (fun _ _ hconv _ hf => o1n47b_marks_relax hT.witOK (o1n47b_marks_closed hT.witOK hconv hf))
      (fun k => hT.wit σ hσ (js (φ k)) (hjs (φ k)) (zs (φ k)))
  -- the closed clauses pass to the limit (the original pair's bound)
  set Hard : Set (O1Cfg p.d) := {y | y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) →
    O1CfgPorts p K₀ c₁ cstar T.N y ∧
      S11.B_AnnularDensityInput T.m (o1persMenuWork T.m) (fun i => y.bit i = true) ∧
      S11.B_ActualConnectorInput y.B.toExtMetric T.m (o1persMenuOuter T.m) (o1persMenuWork T.m)
        (fun i => y.bit i = true) T.C0} with hHard
  have hhard : P {ω | Y ω ∉ Hard} ≤ ENNReal.ofReal T.ηc :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl
      (fun k h => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h) Y (o1n47bRegAS T cstar C) T.SK Hard
      (by filter_upwards [hae', hfacts] with ω hω hF; exact ⟨hω.2.2, fun k => (hF k).1⟩)
      (fun y yinf hconv hRA hf hL0 => hT.hard_closed y yinf hconv hRA hL0 hf)
      (fun k => hT.hard σ hσ (js (φ k)) (hjs (φ k)) (zs (φ k)))
  -- one conull set for all almost-sure facts
  obtain ⟨V, hV, hVp⟩ := (hae'.and (hfacts.and hlim0)).exists_mem
  have hVnull : P Vᶜ = 0 := mem_ae_iff.1 hV
  -- the key inclusion: a regular limit makes the copies leave the bad sets of some finite prefix
  set S : Set Ω := {ω | ∃ n K : ℕ, ∀ k ≥ K,
    X k ω ∉ o1n47bBad p D E c c₁ ARev b₂ T.G T.codes σ β (zs (φ k)) (js (φ k)) n} with hSdef
  have hkey : Sᶜ ⊆ ({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Hard}) ∪ Vᶜ := by
    intro ω hω
    by_contra hno
    simp only [mem_union, Set.mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hno
    obtain ⟨⟨hmk, hhd⟩, hωV⟩ := hno
    obtain ⟨⟨hA, hB, hconv⟩, hF, hL⟩ := hVp ω hωV
    apply hω
    -- the limit's regularity
    have hL0 : Y ω ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) := hL (Y ω) hA hB
    obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := hL0
    obtain ⟨hports, hdens, hconnY⟩ := hhd ⟨⟨hbA, hbB, hdB⟩, hframe⟩
    have hcompY : MetricComparable (Y ω).A.toExtMetric (Y ω).B.toExtMetric cstar C :=
      o1pers2_comparable_closed hconv (Eventually.of_forall fun k => (hF k).1.2.2.2.1)
    have hRegB : O1CfgRegB p K₀ c₁ cstar C T.N (Y ω) :=
      ⟨⟨hcompY, t18wl_continuous_val_of_mbb _ hbA, t18wl_continuous_val_of_mbb _ hbB⟩, hframe, hmk, hports⟩
    have hret : O1CfgAnnRet T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (fun i => i) T.C0 (Y ω) :=
      ⟨o1persN47_menu_IO T.m, o1persN47_menu_band T.m, hdens, hconnY⟩
    have hRegLim : Y ω ∈ o1n47bRegLim K₀ c₁ cstar C T := ⟨⟨hbA, hbB, hdB⟩, hRegB, hret⟩
    -- N4.2: the persistable construction
    obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
      HP K₀ c₁ cstar C T.N T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (fun i => i) T.C0 (Y ω) hRegB hret
    -- Lemma 13.26 at the limit: a code
    obtain ⟨n, κ', -, hcs0, hcs, hCs, ⟨pc⟩, hIns⟩ := hT.coding.complete (Y ω) Λ κ hRegLim hΛ hκ hgood
    -- Lemma 13.23: insertion persists
    have hins := hT.ins σ β (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) hconv
      (Eventually.of_forall fun k => (hF k).1) hRegLim (T.codes n).cert
      (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1) hIns
    -- N4.6 for the code
    have hpers := o1n47b_persist hconv p.ξ.1 c₁ (T.codes n) (hT.coding.ok n).pin T.m (o1persMenuOuter T.m)
      (o1persMenuWork T.m) (fun i => i) T.C0 pc (o1persN47_menu_band T.m) (o1persN47_menu_IO T.m)
      (fun k => o1persN47_comparable_mono (hF k).1.2.2.2.1 hcs0 hcs hCs) (fun k => (hF k).1.2.2.2.2)
      (fun k => (hF k).1.1) (fun k x => o1persN47_balls (hF k).1.2.2.1 x)
      (fun k => t18wl_continuous_val_of_mbb _ (hF k).1.2.1) (o1persN47_balls hbB) (o1persN47_dens hdB) hins
    -- N4.1 for the code: the copies are certified by the code, so they leave the bad sets from `n` on
    obtain ⟨K, hK⟩ := eventually_atTop.1 hpers
    exact ⟨n, K, fun k hk => o1n47bBad_not_of_code ((hF k).2 (T.codes n) (hK k hk))⟩
  -- the probability bound
  have hbound : P Sᶜ ≤ ENNReal.ofReal (T.ηw + T.ηc) := by
    calc P Sᶜ ≤ P (({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Hard}) ∪ Vᶜ) :=
          measure_mono hkey
      _ ≤ P ({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Hard}) + P Vᶜ :=
          measure_union_le _ _
      _ ≤ (P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} + P {ω | Y ω ∉ Hard}) + 0 := by
          rw [hVnull]; exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal T.ηw + ENNReal.ofReal T.ηc) + 0 := add_le_add (add_le_add hmarks hhard) le_rfl
      _ = ENNReal.ofReal (T.ηw + T.ηc) := by rw [add_zero, ENNReal.ofReal_add hT.ηw_nn hT.ηc_nn]
  by_contra hle
  have hle' : P S ≤ ENNReal.ofReal (1 - η) := not_lt.1 hle
  have h1 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le _ _
  have h2 : P S + P Sᶜ ≤ ENNReal.ofReal (1 - η + (T.ηw + T.ηc)) := by
    rw [ENNReal.ofReal_add (by linarith) (by linarith [hT.ηw_nn, hT.ηc_nn])]
    exact add_le_add hle' hbound
  have h3 : ENNReal.ofReal (1 - η + (T.ηw + T.ηc)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  exact absurd (h1.trans h2) (not_le.2 h3)

/-! ## §4. The assembly -/

/-- **O1-N47b: Lemma 13.28's uniformity — `O1BuildSlackInputAll` from the persistable construction and the limit
facts** (Lemma 13.27 on code-indexed bad sets; the original pair's comparison constants from Corollary 13.9; the
marks and annulus measurability PROVED; no coding input for measurability). -/
theorem o1n47b_holds (p : Parameters) (HP : O1CfgPersCoreInput p) (HL : O1N47bLimitInputAll p) :
    O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨cstar, C, hcs, hcomp⟩ := o1persN47_comparable_ae p hQ hD hDpre hE hEpre
  rcases lt_or_ge η 1 with hη1 | hη1
  · obtain ⟨T, hTη, hT⟩ :=
      HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp η hη hη1
    exact o1split3_slack_of_uniform T.G
      (o1n47b_uniform p hDpre hEpre (o17loc_canonical_mbb p hQ hE) T.G (fun _ _ => T.codes)
        (fun _ _ n => hT.coding.ok n)
        fun σ hσ β hβ => o1n47b_extract p hQ hD hDpre hE hEpre hc HP hcomp T hT hTη hη1 σ hσ β hβ)
  · obtain ⟨T, -, -⟩ := HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp
      (1 / 2) (by norm_num) (by norm_num)
    exact o1split3_slack_of_uniform T.G (o1n47_uniform_of_one_le T.G hη1)

/-- The same from O1-Pers's construction input with the certificate constants (`O1PersCoreInputB`, which implies
`O1CfgPersCoreInput` by `o1persCoreInputB_weaken`). -/
theorem o1n47b_holds_B (p : Parameters) (HP : O1PersCoreInputB p) (HL : O1N47bLimitInputAll p) :
    O1BuildSlackInputAll p :=
  o1n47b_holds p (o1persCoreInputB_weaken HP) HL

end PositiveQMetric

#print axioms PositiveQMetric.o1n47b_cfg_eq
#print axioms PositiveQMetric.o1n47b_hardClosed_of_pers2
#print axioms PositiveQMetric.o1n47b_marks_relax
#print axioms PositiveQMetric.o1n47b_codeSet_sub_goodB
#print axioms PositiveQMetric.o1n47b_extract
#print axioms PositiveQMetric.o1n47b_holds
#print axioms PositiveQMetric.o1n47b_holds_B
