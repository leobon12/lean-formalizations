import PositiveQMetric.S18.O1PersGen
import PositiveQMetric.S18.O1CfgData

/-!
# O1-Pers, part 6: the limit facts on the bit-free data `o1n47DataCfgB`

The construction worker found (`planning/reports/O1-Geo.md` §10) that `o1n47DataCfg`'s non-strict set
`o1cfgGood … false` is unreachable (one nested annulus family per whole hole) and repaired the assembly with
`o1n47DataCfgB` (`Good := o1cfgGoodB`, `S18/O1CfgData.lean`), proving N4.2 for the persistable set `o1cfgGoodP`
from `O1CfgPersCoreInput`. This file states and proves the limit facts on `o1n47DataCfgB`.

**The choices** (cube menu `m : ℕ → RationalCube d`, identity code, connector constant `C0`, comparison constants
`(cs, Cs)` of the ORIGINAL pair, `N` marks):
* `EvLim := univ` (as in `O1PersN47.lean`);
* `RegAS := o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs`;
* `Reg := o1persReg ∩ o1pers2RegC …`, where `o1pers2RegC` is EXACTLY the construction's regularity at constants
  `(cs, Cs, N)` — `O1CfgRegB p K₀ c₁ cs Cs N y ∧ O1CfgAnnRet m (o1persMenuOuter m) (o1persMenuWork m) id C0 y`;
* `GoodS := o1pers2GoodS … = o1persGoodP … o1persInsCW` — `o1cfgGoodP` plus `0 < cert.cstar ≤ cs`, `Cs ≤ cert.C`
  (the insertion datum `o1persInsCW` is `O1CfgCertWith` itself, already part of `o1cfgGoodP`).

**The construction's input, corrected.** `O1PersCoreInputB` is `O1CfgPersCoreInput` whose certificate also has its
comparison constants inside the regularity's `(c*, C)` (piece (iii) builds the certificate with `cert.cstar = c*`,
`cert.C = C`); it implies `O1CfgPersCoreInput` (`o1persCoreInputB_weaken`) and gives `O1N47CoreAt` on the data
(`o1pers2B_core`). Without the constants, a strict limit certificate cannot be pushed to the approximants: `Valid`
asks for comparability with the certificate's constants, and the slack depends on them.

## Main results

* `o1pers2B_closed`, `o1pers2B_regAS`, `o1pers2B_limReg`, `o1pers2B_persist` — the four limit facts on
  `o1n47DataCfgB`;
* `o1pers2B_core` — N4.2 for `o1pers2GoodS` from `O1PersCoreInputB`;
* **`o1pers2B_limitAt`** — `O1N47LimitAt` on `o1n47DataCfgB` from `O1PersCoreInputB`, the limit's regularity
  bound for the construction's set (`hC`) and the insertion persistence (`hins`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The sets -/

/-- **The limit's insertion datum**: the limit's own unit certificate data (`O1CfgCertWith`, which contains `Valid`
for the limit's eligible contacts). -/
def o1persInsCW {d : ℕ} (y : O1Cfg d) (cert : WallCertificate (Space d)) (θ : T18PDc3bArmData d) : Prop :=
  ∃ eX : Set (Space d × Space d), O1CfgCertWith y.A y.B θ cert eX

/-- **The construction's limit regularity for the cube menu** (`O1CfgRegB` at the original pair's constants, with
the retained-annulus inputs). -/
def o1pers2RegC (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) : Set (O1Cfg p.d) :=
  {y | O1CfgRegB p K₀ c₁ cs Cs N y ∧
    O1CfgAnnRet m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 y}

/-- **The persistable strict set for the cube menu**: `o1cfgGoodP` plus the certificate constants. -/
def o1pers2GoodS {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) (m : ℕ → RationalCube d) (C0 : ℝ≥0) (cs Cs : ℝ)
    (Λ κ : ℝ) : Set (O1Cfg d) :=
  o1persGoodP K₀ ξ c₁ m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 cs Cs o1persInsCW Λ κ

/-- `o1persGoodP` with the insertion datum `o1persInsCW` lies in the construction's `o1cfgGoodP`. -/
theorem o1persGoodP_sub_cfgGoodP {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type}
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs Λ κ : ℝ) :
    o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs o1persInsCW Λ κ ⊆
      o1cfgGoodP K₀ ξ c₁ inner outer work code C0 Λ κ := by
  rintro y ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6, -⟩
  exact ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6⟩

/-- **Conversely**, a member of `o1cfgGoodP` whose certificate's constants enclose `(cs, Cs)` is in `o1persGoodP`
with the insertion datum `o1persInsCW` (the datum is `o1cfgGoodP`'s own `O1CfgCertWith`). -/
theorem o1persGoodP_of_cfgGoodP {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type}
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs Λ κ : ℝ)
    (y : O1Cfg d) (τ : T18C7Consts × (T18O1Template d × Set (Space d))) (cert : WallCertificate (Space d))
    (eX : Set (Space d × Space d)) (h1 : O1TplBnd K₀ Λ τ)
    (h2 : O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert eX)
    (h3 : O1RobustSlack cert ξ (2 * κ))
    (h4 : {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i)
    (h5 : Continuous y.A.toExtMetric.val)
    (h6 : Nonempty (O1PersCert y.A y.B cert inner outer work (fun a => y.bit (code a) = true) C0 κ))
    (hc0 : 0 < cert.cstar) (hcs : cert.cstar ≤ cs) (hCs : Cs ≤ cert.C) :
    y ∈ o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs o1persInsCW Λ κ :=
  ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6, hc0, hcs, hCs, eX, h2⟩

/-! ## §2. The construction's input with the certificate constants -/

/-- **Named input (the construction, N4.2): `O1CfgPersCoreInput` with the certificate's comparison constants.**
Every configuration in `O1CfgRegB … c* C N` with the retained-annulus inputs has a persistable unit certificate
whose constants lie inside `(c*, C)`. -/
def O1PersCoreInputB (p : Parameters) : Prop :=
  ∀ (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (N : ℕ) {A : Type} (inner outer : A → RationalCube p.d)
    (work : A → Set (Space p.d)) (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg p.d),
    O1CfgRegB p K₀ c₁ cstar C N y → O1CfgAnnRet inner outer work code C0 y →
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ y ∈ o1persGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C o1persInsCW Λ κ

/-- The corrected input implies the construction worker's `O1CfgPersCoreInput`. -/
theorem o1persCoreInputB_weaken {p : Parameters} (HP : O1PersCoreInputB p) : O1CfgPersCoreInput p := by
  intro K₀ c₁ cstar C N A inner outer work code C0 y h1 h2
  obtain ⟨Λ, κ, hΛ, hκ, hy⟩ := HP K₀ c₁ cstar C N inner outer work code C0 y h1 h2
  exact ⟨Λ, κ, hΛ, hκ, o1persGoodP_sub_cfgGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C Λ κ hy⟩

/-! ## §3. The facts on `o1n47DataCfgB` -/

section Facts

variable (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (E0 : Finset (Space p.d))
  (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
  (m : ℕ → RationalCube p.d) (C0 : ℝ≥0) (cs Cs : ℝ) (N : ℕ) (η' : ℝ)

/-- The data of this file. -/
abbrev o1pers2BData : O1N47Data p K₀ :=
  o1n47DataCfgB p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
    (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m C0)
    (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
    (o1pers2GoodS K₀ p.ξ.1 c₁ m C0 cs Cs) η'

/-- **N4.5(b) on the B data** (no hypothesis). -/
theorem o1pers2B_closed : O1N47ClosedAt (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') :=
  fun _ _ _ _ _ _ _ _ _ _ => mem_univ _

/-- **The approximants' a.s. regularity on the B data** (`o1persN47_regAS`, connectors by `o1persN47_conn`). -/
theorem o1pers2B_regAS (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs) :
    O1N47RegASAt p D E c ARev pRev b₂
      (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') := by
  intro σ hσ β hβ j hj z
  exact o1persN47_regAS p (o1persMenuAnn m) E0 a C₀ H ARev pRev b₂ c₁ G m (o1persMenuOuter m)
    (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs hQ hD hDpre hE hEpre hc
    (fun i => by show (0 : ℝ) < ((m i).2.1 : ℝ); exact_mod_cast (m i).2.2) hcomp
    (o1persN47_conn m E0 hE0 ha hC₀ hH) (fun _ _ => univ)
    (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)))
    (o1pers2GoodS K₀ p.ξ.1 c₁ m (Real.toNNReal (C₀ + H / a)) cs Cs) η' σ hσ β hβ j hj z

/-- **N4.5(a) on the B data**, from the same bound for the construction's regularity set alone (`hC`): the
persistence part `o1persReg` holds almost surely at the limit (`o1persN47_limReg`). -/
theorem o1pers2B_limReg (hQ : 0 < Q p)
    (hC : O1N47LimRegAt p D E c ARev pRev b₂
      (o1n47DataCfgB p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
        (fun _ _ => o1pers2RegC p K₀ c₁ cs Cs N m C0)
        (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
        (o1pers2GoodS K₀ p.ξ.1 c₁ m C0 cs Cs) η')) :
    O1N47LimRegAt p D E c ARev pRev b₂ (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') := by
  intro σ hσ β hβ js zs hjs Dinf Einf hDc hDp hEc hEp Ω mΩ P hP X g Y θ hXm hXlaw hgm hglaw hθ hae
  exact o1persN47_limReg p D E c (o1persMenuAnn m) E0 a C₀ H ARev pRev b₂ c₁ G hQ (fun _ _ => univ)
    (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
    (fun _ _ => o1pers2RegC p K₀ c₁ cs Cs N m C0) (o1pers2GoodS K₀ p.ξ.1 c₁ m C0 cs Cs) η' hC
    σ hσ β hβ js zs hjs Dinf Einf hDc hDp hEc hEp Ω mΩ P hP X g Y θ hXm hXlaw hgm hglaw hθ hae

/-- **N4.6 on the B data** (`o1persGen_persist_menu`: same template, same certificate, same `Λ, κ`), given the
insertion persistence `hins` (Lemma 13.23). -/
theorem o1pers2B_persist
    (hins : O1PersN47InsInput (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
      (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m C0) o1persInsCW) :
    O1N47PersistAt (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') :=
  o1persGen_persist_menu _ p.ξ.1 c₁ m C0 cs Cs o1persInsCW (fun _ _ => subset_rfl) (fun _ _ => inter_subset_left)
    (fun _ _ => subset_rfl) (fun _ _ _ hy => hy) hins

/-- **N4.2 on the B data for the persistable set**, from the corrected construction input. -/
theorem o1pers2B_core (HP : O1PersCoreInputB p) :
    O1N47CoreAt (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') := by
  intro σ _ β _ y hy
  obtain ⟨h1, h2⟩ := hy.2.2
  exact HP K₀ c₁ cs Cs N m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 y h1 h2

/-- **The limit facts on `o1n47DataCfgB`** (`O1N47LimitAt`), for the cube menu with connector constant
`C₀ + H/a` and the original pair's comparison constants `(cs, Cs)`: from the construction's corrected input
(`O1PersCoreInputB`), the limit regularity bound for the construction's set (`hC`), and the insertion persistence
(`hins`). -/
theorem o1pers2B_limitAt (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (HP : O1PersCoreInputB p)
    (hC : O1N47LimRegAt p D E c ARev pRev b₂
      (o1n47DataCfgB p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
        (fun _ _ => o1pers2RegC p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)))
        (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
        (o1pers2GoodS K₀ p.ξ.1 c₁ m (Real.toNNReal (C₀ + H / a)) cs Cs) η'))
    (hins : O1PersN47InsInput
      (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
      (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a))) o1persInsCW) :
    O1N47LimitAt p D E c ARev pRev b₂
      (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') :=
  ⟨o1pers2B_regAS p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp,
    o1pers2B_closed p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η',
    o1pers2B_limReg p D E c E0 a C₀ H ARev pRev b₂ c₁ G m _ cs Cs N η' hQ hC,
    o1pers2B_core p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η' HP,
    o1pers2B_persist p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η' hins⟩

end Facts

end PositiveQMetric

#print axioms PositiveQMetric.o1persGoodP_sub_cfgGoodP
#print axioms PositiveQMetric.o1persGoodP_of_cfgGoodP
#print axioms PositiveQMetric.o1persCoreInputB_weaken
#print axioms PositiveQMetric.o1pers2B_closed
#print axioms PositiveQMetric.o1pers2B_regAS
#print axioms PositiveQMetric.o1pers2B_limReg
#print axioms PositiveQMetric.o1pers2B_persist
#print axioms PositiveQMetric.o1pers2B_core
#print axioms PositiveQMetric.o1pers2B_limitAt
