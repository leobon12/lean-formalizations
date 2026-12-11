import PositiveQMetric.S18.O1N47Cfg
import PositiveQMetric.S18.O1Asm3T
import PositiveQMetric.S18.O1FrameTLift
import PositiveQMetric.S18.O1Ports
import PositiveQMetric.S18.O1RealData
import PositiveQMetric.S18.O1Pers

/-!
# O1-Geo, round 7: §N's N4.2 — the construction in configuration form (`o1cfg_core`)

QAUDIT-9 §N's N4.2, as corrected by AUD-N (ruling Q74, F3/F4): the construction runs deterministically on an
ARBITRARY unit configuration `y : O1Cfg d` (two lsc metrics and retained success bits), so that the uniformity
assembly can apply it to the LIMIT configuration of N4.4's coupling (`O1N47CoreAt`, `S18/O1N47.lean`).

**What the configuration must carry (AUD-N F3).** The event `o1cfgEvent` carries only local capped witnesses, and the
frame needs Lemma 13.30's GLOBAL witnesses (13.22); the port menu must also be supplied at the limit. So the
regularity set `O1CfgRegB` carries, at the unit placement `(0, 1)` and with constants fixed in advance:
* `asm` — two-sided comparability `(c*, C)` and continuity of both coordinate maps (`O1Asm3Reg`);
* `frame` — S16's rational buffered boxes and rational density, continuity, Lemma 13.12's chart inputs
  (`O1FrameReg`);
* `marks` — `N` global witnesses (`O1Wit`, (13.22)) in pairwise disjoint regions of the trial shell, one ratio
  `c₀ < c₁` (`O1CfgMarks`, the unit form of `o1fWitSet`; closed under `O1CfgConv` by `o1pers_wit_closed`);
* `ports` — Lemma 13.23's clipped chart data for the unit eligible contacts at tolerance `c*·a'/16`, with
  `max m 1 ≤ N` (`O1CfgPorts`, the unit form of `o1portsChartSet`).

**The pipeline (all landed pieces, deterministic).** witnesses → mark supply (`o1fw_supply`); chart data → port
menu with `≤ N` arcs (`o1ports_menu_of_charts`); frame bundle with S16's protected star (`o1cfg_frameT_of_reg`);
piece (iii)'s configuration-form assembly at `κ = min(r_I/2, c* a'/32)` (`o1asm3T_data` for the constant rules
`fun _ => y.A`, `fun _ => y.B`, profile `c ≡ 1`); construction data ⇒ slack form (`o1real_good_of_mem` at
`(v, σ, j, z) = (0, 0, 0, 0)`, i.e. placement `(0, 1)`); the realization-level certificate of constant rules is the
unit certificate (`O1RealCertWith` of constant rules at `(1, 0)` is `O1CfgCertWith`, definitionally).

## Main results

* `o1cfg_base` — every configuration in `O1CfgRegB` has, at some `Λ, κ > 0`, a unit certificate with slack `2κ`,
  carrier margin `κ` and continuous `A` (`o1cfgGoodB`: `o1cfgGood` without the chart-bit and room clauses);
* `o1cfg_core_base` — **`O1N47CoreAt`** for the data `o1n47DataCfg … EvLim Reg RegAS GoodS η'` with
  `GoodS = o1cfgGoodB` and any `Reg ⊆ O1CfgRegB` (any `EvLim`, `RegAS`, `η'`);
* `o1cfgGood_sub_goodB`, `o1cfg_goodB_placed_at` — `o1cfgGood ⊆ o1cfgGoodB`, and N4.1's placement for `o1cfgGoodB`
  (O1-Place's proof never reads the chart bits);
* `o1cfgGoodP` — the PERSISTABLE strict certified set: `o1cfgGoodB` with O1-Pers's `O1PersCert` (finite rational
  anchors, room `κ`, routes in open sets, exposed charts in the retained success set);
* **`o1cfg_core`** — `O1N47CoreAt` with `GoodS = o1cfgGoodP`, from the persistable construction
  `O1CfgPersCoreInput` (the one open input: piece (iii)'s anchor and chart step, AUD-N F1c/F4).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The regularity of a unit configuration -/

section Reg

variable (p : Parameters)

/-- **Global marks at unit scale** (Lemma 13.30's witnesses (13.22), AUD-N F3(i)): `N` witnesses `O1Wit y.A y.B`
in pairwise disjoint regions of the unit trial shell `1 < |u| < 7/4`, with one ratio `c₀ < c₁` (the unit form of
`o1fWitSet`). -/
def O1CfgMarks (c₁ : ℝ) (N : ℕ) (y : O1Cfg p.d) : Prop :=
  ∃ (Mreg : Fin N → Set (Space p.d)) (a L : Fin N → ℝ) (c₀ : ℝ), c₀ < c₁ ∧ (∀ i, 0 < a i) ∧
    (∀ i, L i ≤ c₀ * a i) ∧ (∀ i, Mreg i ⊆ t18o1Pt 0 1 '' o1pShell 1 (7 / 4)) ∧
    (Pairwise fun i j => Disjoint (Mreg i) (Mreg j)) ∧
    ∀ i, Nonempty (O1Wit y.A y.B.toExtMetric (Mreg i) (a i) (L i))

/-- **The port data at unit scale** (Lemma 13.23's clipped chart data, AUD-N F3(ii)): a clipped-annulus menu of
`m ≤ N` annuli (`max m 1 ≤ N`) with a success set, constants `C0, δ ≥ 0` with the reserve, and the chart data for
the unit eligible contacts (`o1pContacts` of the constant rule `y.A`, profile `c ≡ 1`) at the tolerance `c*·a'/16`
of piece (iii)'s core (the unit form of `o1portsChartSet`). -/
def O1CfgPorts (K₀ : T18C7Consts) (c₁ cstar : ℝ) (N : ℕ) (y : O1Cfg p.d) : Prop :=
  ∃ (m : ℕ) (ann : Fin m → S16ClippedAnnulusGeometry p.d) (good : Set (Fin m)) (C0 δ : ℝ),
    max m 1 ≤ N ∧ 0 ≤ C0 ∧ 0 ≤ δ ∧ 2 * δ + C0 * (δ + δ) < cstar * K₀.a' / 16 * 1 / 4 ∧
    O1ChartData y.B.toExtMetric 0 1 (cstar * K₀.a' / 16 * 1)
      (o1portsPts (o1pContacts p (fun _ => y.A) (fun _ => 1) c₁ K₀ 0 1 0)) ann good C0 δ

/-- **The regularity of a unit configuration used by the construction** (N4.2's `Reg`, AUD-N F3): comparability and
continuity, S16's and Lemma 13.12's realization inputs, `N` global marks, and port data with `≤ N` arcs; all
constants (`c*, C, N`) fixed in advance. -/
structure O1CfgRegB (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (N : ℕ) (y : O1Cfg p.d) : Prop where
  asm : O1Asm3Reg y.A.toExtMetric y.B.toExtMetric cstar C
  frame : O1FrameReg y.B.toExtMetric
  marks : O1CfgMarks p c₁ N y
  ports : O1CfgPorts p K₀ c₁ cstar N y

end Reg

/-! ## §2. The base unit certified set, and N4.1 for it -/

/-- **The base unit certified set** (`o1cfgGood` without the chart-bit and room clauses; exactly what N4.1's
placement reads): a `Λ`-bounded template, placed at unit scale with unit thresholds, has a certificate for the
configuration's metrics with unit eligibility, slack at `2κ`, carrier margin `κ`, and `A` has a continuous
coordinate map. -/
def o1cfgGoodB {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ Λ κ : ℝ) : Set (O1Cfg d) :=
  {y | ∃ (τ : T18C7Consts × (T18O1Template d × Set (Space d)))
      (cert : S17.WallCertificate (Space d)) (eX : Set (Space d × Space d)),
    O1TplBnd K₀ Λ τ ∧
    O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX ∧
    O1RobustSlack cert ξ (2 * κ) ∧
    {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    Continuous y.A.toExtMetric.val}

/-- `o1cfgGood` (either strictness) lies in the base set. -/
theorem o1cfgGood_sub_goodB {d : ℕ} (K₀ : T18C7Consts) (ann : ℕ → Space d × ℝ) (ξ c₁ Λ κ : ℝ) (s : Bool) :
    o1cfgGood (d := d) K₀ ann ξ c₁ Λ κ s ⊆ o1cfgGoodB K₀ ξ c₁ Λ κ := by
  rintro y ⟨τ, cert, eX, h1, h2, h3, h4, h5, -, -⟩
  exact ⟨τ, cert, eX, h1, h2, h3, h4, h5⟩

/-- **N4.1 for the base set** (`o1cfg_good_placed_at`'s proof, which never reads the chart bits): at a realization
where both rules satisfy Weyl scaling and the length property, a configuration in the base set certifies the
realization at the level. -/
theorem o1cfg_goodB_placed_at (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) (Λ κ : ℝ) (h : Distribution p.d) (hc : 0 < c ((64 : ℝ) ^ (j + σ)))
    (hWD : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), D (addFun h f) (x, y) =
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hLD : (D h).toExtMetric.IsLength)
    (hWE : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), E (addFun h f) (x, y) =
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hLE : (E h).toExtMetric.IsLength)
    (hy : o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h ∈
      o1cfgGoodB K₀ p.ξ.1 c₁ Λ κ) :
    h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ := by
  obtain ⟨τ, cert, eX, hτ, hcw, hrs, hcar, hcont⟩ := hy
  have hr : 0 < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  have hs : 0 < i11RawUnit p c ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h := mul_pos hc (Real.exp_pos _)
  have hA := o1cfgAt_relA p D E c ann E0 a C₀ H hr.ne' (z + v (j + σ)) h hs
  have hB := o1cfgAt_relB p D E c ann E0 a C₀ H hr.ne' (z + v (j + σ)) h hs
  have hA' := o1cfg_rec_rel p D c _ _ h hWD hLD _ hA
  have hB' := o1cfg_rec_rel p E c _ _ h hWE hLE _ hB
  exact ⟨τ, cert.o1place (t18o1Aff (z + v (j + σ)) hr.ne') _ hc, _, hτ,
    o1cfg_certWith_placed D E hr hc c rfl p.ξ.1 c₁ τ _ h _ _ hA' hB' hcw,
    o1cfg_robustSlack_placed cert _ hc hrs, o1cfg_carrier_placed cert _ hr hc hcar,
    o1cfg_val_placed (t18o1Aff (z + v (j + σ)) hr.ne') hc hA' hcont⟩

/-! ## §3. The construction on a unit configuration -/

section Core

variable (p : Parameters)

/-- The unit certificate of the constant rules: the realization-level slack form at `(v, σ, j, z) = (0, 0, 0, 0)`
(placement `(0, 1)`, profile `c ≡ 1`) is the base unit certified set. -/
theorem o1cfg_goodB_of_slack {K₀ : T18C7Consts} {c₁ Λ κ : ℝ} (y : O1Cfg p.d)
    (h : (0 : Distribution p.d) ∈ o1slackGood p (fun _ => y.A) (fun _ => y.B) (fun _ => 1) c₁ K₀
      (fun _ => 0) 0 0 0 Λ κ) :
    y ∈ o1cfgGoodB K₀ p.ξ.1 c₁ Λ κ := by
  obtain ⟨τ, cert, eX, hτ, hcw, hrs, hcar, hcont⟩ := h
  simp only [add_zero, zpow_zero, one_mul] at hcw hcar hcont
  exact ⟨τ, cert, eX, hτ, hcw, hrs, hcar, hcont⟩

/-- **The construction at a unit configuration, landed pieces** (N4.2 without the persistable anchor step): every
configuration in `O1CfgRegB` has a base unit certificate at some `Λ, κ > 0`. -/
theorem o1cfg_base (K₀ : T18C7Consts) {c₁ cstar C : ℝ} {N : ℕ} {y : O1Cfg p.d}
    (hy : O1CfgRegB p K₀ c₁ cstar C N y) :
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ y ∈ o1cfgGoodB K₀ p.ξ.1 c₁ Λ κ := by
  have hcs : 0 < cstar := hy.asm.comp.lower_pos
  have ha'0 : 0 < K₀.a' := K₀.h_thr.1
  have hrI0 : 0 < K₀.rI := K₀.h_thr.2.2.2.1
  -- the marks
  obtain ⟨Mreg, a, L, c₀, hc₀, ha, hL, hM, hMM, hW⟩ := hy.marks
  obtain ⟨Sup⟩ := o1fw_supply y.A y.B.toExtMetric hy.asm.Bval Mreg a L c₀ hc₀ ha hL hM hMM
    fun i => (hW i).some
  -- the port menu
  obtain ⟨m, ann, good, C0, δ, hmN, hC0, hδ, hres, Hch⟩ := hy.ports
  obtain ⟨M, hMn⟩ := o1ports_menu_of_charts hC0 hδ hres Hch
  -- the stub budget of piece (iii)'s core
  set κ : ℝ := min (K₀.rI * 1 / 2) (cstar * K₀.a' * 1 / 32) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  -- the frame bundle with S16's protected star
  obtain ⟨Bdl⟩ := o1cfg_frameT_of_reg p.dimension y.A hy.frame one_pos M (hMn.trans hmN) Sup hκ
  -- piece (iii)'s assembly for the constant rules at `(0, 1)`
  have hdat : o1asm3DataAt p (fun _ => y.A) (fun _ => y.B) (fun _ => 1) c₁ K₀ 0 1 0 :=
    o1asm3T_data K₀ (fun _ => y.A) (fun _ => y.B) (fun _ => 1) 0 1 0 one_pos one_pos hy.asm M hκ
      (min_le_left _ _) (min_le_right _ _) Bdl
  have hmem : (0 : Distribution p.d) ∈
      o1realDataSet p (fun _ => y.A) (fun _ => y.B) (fun _ => 1) c₁ K₀ (fun _ => 0) 0 0 0 := by
    rw [o1asm3_mem_realDataSet_iff]
    simp only [add_zero, zpow_zero]
    exact hdat
  obtain ⟨Λ, κ', hΛ, hκ', hg⟩ := o1real_good_of_mem hmem
  exact ⟨Λ, κ', hΛ, hκ', o1cfg_goodB_of_slack p y hg⟩

variable {p}

/-- **N4.2 on the landed pieces — `O1N47CoreAt` for the base certified set.** For any data on N4.1's vocabulary
whose limit regularity sets lie in `O1CfgRegB` (constants `c*, C, N` fixed), every configuration of the limit
event and the regularity set has a base unit certificate at some `Λ, κ > 0`. -/
theorem o1cfg_core_base (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d))
    (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (η' cstar C : ℝ) (N : ℕ)
    (hReg : ∀ σ β, Reg σ β ⊆ {y | O1CfgRegB p K₀ c₁ cstar C N y}) :
    O1N47CoreAt (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS
      (fun Λ κ => o1cfgGoodB K₀ p.ξ.1 c₁ Λ κ) η') := by
  intro σ _ β _ y hy
  exact o1cfg_base p K₀ (hReg σ β hy.2)

end Core

/-! ## §4. The persistable form (AUD-N F4) -/

/-- **The persistable strict certified set**: the base unit certificate, together with O1-Pers's persistable form
(`O1PersCert`: room `κ` in the lower tests, finite rational anchors, limit routes in open sets strictly below their
budgets, exposed point charts whose annuli lie in the retained success set `bit (code a) = true`) for a fixed
annulus family `(inner, outer, work)` coded into the bit sequence by `code`. -/
def o1cfgGoodP {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type} (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (Λ κ : ℝ) : Set (O1Cfg d) :=
  {y | ∃ (τ : T18C7Consts × (T18O1Template d × Set (Space d)))
      (cert : S17.WallCertificate (Space d)) (eX : Set (Space d × Space d)),
    O1TplBnd K₀ Λ τ ∧
    O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX ∧
    O1RobustSlack cert ξ (2 * κ) ∧
    {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    Continuous y.A.toExtMetric.val ∧
    Nonempty (O1PersCert y.A y.B cert inner outer work (fun a => y.bit (code a) = true) C0 κ)}

theorem o1cfgGoodP_sub_goodB {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type}
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (Λ κ : ℝ) :
    o1cfgGoodP K₀ ξ c₁ inner outer work code C0 Λ κ ⊆ o1cfgGoodB K₀ ξ c₁ Λ κ := by
  rintro y ⟨τ, cert, eX, h1, h2, h3, h4, h5, -⟩
  exact ⟨τ, cert, eX, h1, h2, h3, h4, h5⟩

/-- **The retained-annulus inputs of a configuration** for the exposed charts: the annulus family's geometry
(`hIO`, `hband`), and, for the success set `bit (code a) = true`, S11's annular density and the actual connector of
`y.B` (Lemma 13.12's hypotheses, with the retained success set in place of the configuration's own). -/
structure O1CfgAnnRet {d : ℕ} {A : Type} (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg d) : Prop where
  io : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet
  band : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a
  dens : S11.B_AnnularDensityInput inner work (fun a => y.bit (code a) = true)
  conn : S11.B_ActualConnectorInput y.B.toExtMetric inner outer work (fun a => y.bit (code a) = true) C0

/-- **The open input: the persistable construction at a unit configuration** (Prop. 13.19 with Lemma 13.12's
finite cover and rational reference anchors, Definition 13.24(4): "References are part of the finite network, with
rational reference anchors", 3914–3916). For every record `K₀`, ratio `c₁`, constants `c*, C, N` and retained
annulus family, every configuration in `O1CfgRegB` with the retained-annulus inputs has a persistable unit
certificate (`o1cfgGoodP`) at some `Λ, κ > 0`. This is `o1cfg_base` with piece (iii)'s anchor step replaced
(AUD-N F1c): the landed anchors `Fr.stub i ∩ {ρ ≤ q}`, `Fr.T ∩ slab` and S11-success charts must become finite
rational anchors and exposed charts in the retained success set (`o1pers_exists_charts`), with routes in open
sets and room `κ`. -/
def O1CfgPersCoreInput (p : Parameters) : Prop :=
  ∀ (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (N : ℕ) {A : Type} (inner outer : A → RationalCube p.d)
    (work : A → Set (Space p.d)) (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg p.d),
    O1CfgRegB p K₀ c₁ cstar C N y → O1CfgAnnRet inner outer work code C0 y →
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ y ∈ o1cfgGoodP K₀ p.ξ.1 c₁ inner outer work code C0 Λ κ

/-- **N4.2 — `o1cfg_core`: `O1N47CoreAt` with the persistable strict certified set.** For any data on N4.1's
vocabulary whose limit regularity sets lie in `O1CfgRegB` and carry the retained-annulus inputs, every
configuration of the limit event and the regularity set has a persistable unit certificate at some `Λ, κ > 0`,
given the persistable construction (`O1CfgPersCoreInput`). -/
theorem o1cfg_core {p : Parameters} (HP : O1CfgPersCoreInput p) (D E : Rule p) (c : ℝ → ℝ)
    (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (η' cstar C : ℝ) (N : ℕ)
    {A : Type} (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d)) (code : A → ℕ)
    (C0 : ℝ≥0)
    (hReg : ∀ σ β, Reg σ β ⊆ {y | O1CfgRegB p K₀ c₁ cstar C N y ∧ O1CfgAnnRet inner outer work code C0 y}) :
    O1N47CoreAt (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS
      (fun Λ κ => o1cfgGoodP K₀ p.ξ.1 c₁ inner outer work code C0 Λ κ) η') := by
  intro σ _ β _ y hy
  obtain ⟨h1, h2⟩ := hReg σ β hy.2
  exact HP K₀ c₁ cstar C N inner outer work code C0 y h1 h2

end PositiveQMetric

#print axioms PositiveQMetric.o1cfgGood_sub_goodB
#print axioms PositiveQMetric.o1cfg_goodB_placed_at
#print axioms PositiveQMetric.o1cfg_goodB_of_slack
#print axioms PositiveQMetric.o1cfg_base
#print axioms PositiveQMetric.o1cfg_core_base
#print axioms PositiveQMetric.o1cfgGoodP_sub_goodB
#print axioms PositiveQMetric.o1cfg_core
