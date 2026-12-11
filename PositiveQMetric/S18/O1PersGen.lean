import PositiveQMetric.S18.O1PersN47

/-!
# O1-Pers, part 5: N4.6 for ANY assembly data (alignment with N4.2's `o1cfgGoodP` and `o1n47DataCfgB`)

`o1persN47_persist` proves `O1N47PersistAt` for the data `o1n47DataCfg` with O1-Pers's own strict set `o1persGoodS`.
The construction (N4.2, `S18/O1CfgCore.lean`, `S18/O1CfgData.lean`) works instead with the data `o1n47DataCfgB`
(`Good = o1cfgGoodB`, no chart-bit clause) and with the strict set `o1cfgGoodP` (with an index type `A` and a bit
code `code : A → ℕ`). This file proves N4.6 for an ARBITRARY data `T : O1N47Data p K₀`, given four inclusions:

* `T.RegAS σ β ⊆ o1persRegASc …` (length, bounded balls, comparability `(cs, Cs)`, retained connectors);
* `T.Reg σ β ⊆ o1persReg` (bounded balls, rational density of `B`);
* `T.GoodS Λ κ ⊆ o1persGoodP …` — `o1cfgGoodP`'s clauses (VERBATIM) plus three: `0 < cert.cstar`,
  `cert.cstar ≤ cs`, `Cs ≤ cert.C` (the certificate's comparison constants enclose the approximants'), and the limit's
  insertion data `InsLim`;
* `o1persGoodBase … ⊆ T.Good Λ κ` — `o1persGoodBase` is `o1cfgGoodB`'s body VERBATIM (so for `o1n47DataCfgB` this
  inclusion is `fun _ _ => subset_rfl`, the two sets being definitionally equal).

The certificate constants cannot be dropped: `Valid` at the approximants asks for comparability with
`(cert.cstar, cert.C)`, and the robust slack depends on them (S17's `Certificates.lean`: the insertion charge is divided
by `cstar`, the arm cutoff subtracts `C·A`), so they cannot be reset after the fact.

## Main results

* `o1persGen_persist` — **`O1N47PersistAt T`** for every data `T` with the four inclusions, the menu geometry, and
  the named insertion input.
* `o1persGen_persist_menu` — the same for the rational cube menu (`o1persMenu*`) with the identity code: the menu
  geometry is discharged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

variable {d : ℕ}

/-- **The approximants' regularity, coded form**: `o1persRegAS` with an index type `A` and a bit code. -/
def o1persRegASc {A : Type} (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ)
    (C0 : ℝ≥0) (cs Cs : ℝ) : Set (O1Cfg d) :=
  {y | y.B.toExtMetric.IsLength ∧ MetricBallsBoundedInput y.A.toExtMetric ∧
    MetricBallsBoundedInput y.B.toExtMetric ∧ MetricComparable y.A.toExtMetric y.B.toExtMetric cs Cs ∧
    S11.B_ActualConnectorInput y.B.toExtMetric inner outer work (fun a => y.bit (code a) = true) C0}

/-- The identity code gives back `o1persRegAS`. -/
theorem o1persRegAS_eq_c (inner outer : ℕ → RationalCube d) (work : ℕ → Set (Space d)) (C0 : ℝ≥0)
    (cs Cs : ℝ) : o1persRegAS inner outer work C0 cs Cs = o1persRegASc inner outer work (fun i => i) C0 cs Cs :=
  rfl

/-- **The base certified set** — `o1cfgGoodB`'s body (`S18/O1CfgCore.lean`), verbatim. -/
def o1persGoodBase (K₀ : T18C7Consts) (ξ c₁ Λ κ : ℝ) : Set (O1Cfg d) :=
  {y | ∃ (τ : T18C7Consts × (T18O1Template d × Set (Space d)))
      (cert : S17.WallCertificate (Space d)) (eX : Set (Space d × Space d)),
    O1TplBnd K₀ Λ τ ∧
    O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX ∧
    O1RobustSlack cert ξ (2 * κ) ∧
    {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    Continuous y.A.toExtMetric.val}

/-- **The persistable certified set** — `o1cfgGoodP`'s body (`S18/O1CfgCore.lean`), verbatim, plus the certificate's
comparison constants enclosing `(cs, Cs)` and the limit's insertion data `InsLim`. -/
def o1persGoodP (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type} (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs : ℝ)
    (InsLim : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop) (Λ κ : ℝ) : Set (O1Cfg d) :=
  {y | ∃ (τ : T18C7Consts × (T18O1Template d × Set (Space d)))
      (cert : S17.WallCertificate (Space d)) (eX : Set (Space d × Space d)),
    O1TplBnd K₀ Λ τ ∧
    O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX ∧
    O1RobustSlack cert ξ (2 * κ) ∧
    {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    Continuous y.A.toExtMetric.val ∧
    Nonempty (O1PersCert y.A y.B cert inner outer work (fun a => y.bit (code a) = true) C0 κ) ∧
    0 < cert.cstar ∧ cert.cstar ≤ cs ∧ Cs ≤ cert.C ∧
    InsLim y cert (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1)}

/-- The persistable set lies in the base set. -/
theorem o1persGoodP_sub_base (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type} (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs : ℝ)
    (InsLim : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop) (Λ κ : ℝ) :
    o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs InsLim Λ κ ⊆ o1persGoodBase K₀ ξ c₁ Λ κ := by
  rintro y ⟨τ, cert, eX, h1, h2, h3, h4, h5, -⟩
  exact ⟨τ, cert, eX, h1, h2, h3, h4, h5⟩

/-- **N4.6 for any assembly data.** If the data's approximant regularity, limit regularity and strict set sit inside
O1-Pers's (`o1persRegASc`, `o1persReg`, `o1persGoodP`) and its certified set contains the base set, then a limit
configuration with a strict certificate makes every late approximant certified — same template, same certificate,
the approximant's own eligible contacts as `eX`, same `Λ, κ`. -/
theorem o1persGen_persist {p : Parameters} {K₀ : T18C7Consts} (T : O1N47Data p K₀) (ξ c₁ : ℝ) {A : Type}
    (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs : ℝ)
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop)
    (hAS : ∀ σ β, T.RegAS σ β ⊆ o1persRegASc inner outer work code C0 cs Cs)
    (hReg : ∀ σ β, T.Reg σ β ⊆ o1persReg)
    (hS : ∀ Λ κ, T.GoodS Λ κ ⊆ o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs InsLim Λ κ)
    (hG : ∀ Λ κ, o1persGoodBase K₀ ξ c₁ Λ κ ⊆ T.Good Λ κ)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hins : O1PersN47InsInput (o1persRegASc inner outer work code C0 cs Cs) T.Reg InsLim) :
    O1N47PersistAt T := by
  intro σ _ β _ y yinf Λ κ hconv hreg hRegT _ hΛ hκ hcert
  obtain ⟨τ, cert, eX, hTpl, hCW, hslack, hmargin, -, ⟨pc⟩, hcs0, hcs, hCs, hIns⟩ := hS Λ κ hcert
  set θ := o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1 with hθdef
  refine ⟨Λ, κ, hΛ, hκ, ?_⟩
  obtain ⟨hRegA, hRegB, hRegD⟩ := hReg σ β hRegT
  have hreg2 : ∀ᶠ k in atTop, y k ∈ o1persRegASc inner outer work code C0 cs Cs :=
    hreg.mono fun k hk => hAS σ β hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreg2
  have hreg' : ∀ k, y (k + N) ∈ o1persRegASc inner outer work code C0 cs Cs := fun k => hN (k + N) (by omega)
  have hconv' := o1persN47_conv_shift hconv N
  have hinsK := hins σ β (fun k => y (k + N)) yinf hconv' (Filter.Eventually.of_forall hreg') hRegT cert θ hIns
  have hvalid := o1pers_valid hconv' cert inner outer work code C0 pc hband hIO
    (fun k => o1persN47_comparable_mono (hreg' k).2.2.2.1 hcs0 hcs hCs) (fun k => (hreg' k).2.2.2.2)
    (fun k => (hreg' k).1) (fun k x => o1persN47_balls (hreg' k).2.2.1 x) (o1persN47_balls hRegB)
    (o1persN47_dens hRegD) (fun k => o1persContacts (y (k + N)).A θ) hinsK
  refine o1persN47_unshift N ?_
  filter_upwards [hvalid] with k hk
  apply hG Λ κ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, -, -, -⟩ :=
    hCW
  have hcontA : Continuous (y (k + N)).A.toExtMetric.val :=
    (y (k + N)).A.continuous_val_of_bounded_balls fun x => o1persN47_balls (hreg' k).2.1 x
  refine ⟨τ, cert, o1persContacts (y (k + N)).A θ, hTpl, ?_, hslack, hmargin, hcontA⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hk,
    ?_, fun PQ hPQ => ⟨PQ, hPQ, rfl⟩⟩
  rw [h1]
  exact (θ.base.w.toContinuousMap.continuous).comp hcontA

/-- **N4.6 for any assembly data, cube menu.** `o1persGen_persist` with the rational cube menu
(`o1persMenuOuter`, `o1persMenuWork`) and the identity code: the menu geometry is proved
(`o1persN47_menu_band`, `o1persN47_menu_IO`). -/
theorem o1persGen_persist_menu {p : Parameters} {K₀ : T18C7Consts} (T : O1N47Data p K₀) (ξ c₁ : ℝ)
    (m : ℕ → RationalCube p.d) (C0 : ℝ≥0) (cs Cs : ℝ)
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop)
    (hAS : ∀ σ β, T.RegAS σ β ⊆ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
    (hReg : ∀ σ β, T.Reg σ β ⊆ o1persReg)
    (hS : ∀ Λ κ, T.GoodS Λ κ ⊆
      o1persGoodP K₀ ξ c₁ m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 cs Cs InsLim Λ κ)
    (hG : ∀ Λ κ, o1persGoodBase K₀ ξ c₁ Λ κ ⊆ T.Good Λ κ)
    (hins : O1PersN47InsInput (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs) T.Reg InsLim) :
    O1N47PersistAt T :=
  o1persGen_persist T ξ c₁ m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 cs Cs InsLim hAS hReg hS hG
    (o1persN47_menu_band m) (o1persN47_menu_IO m) hins

end PositiveQMetric

#print axioms PositiveQMetric.o1persRegAS_eq_c
#print axioms PositiveQMetric.o1persGoodP_sub_base
#print axioms PositiveQMetric.o1persGen_persist
#print axioms PositiveQMetric.o1persGen_persist_menu
