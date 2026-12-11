import PositiveQMetric.S18.O1InsP
import PositiveQMetric.S18.O1N47b

/-!
# O1-InsP, part 2: the limit facts with Lemma 13.23's insertion datum

`o1insP_holds` proves `O1PersN47InsInput` on the assembly's sets for the insertion datum `o1insPLim` (Lemma 13.23's
persistable port menu), not for the landed `o1persInsCW` (the limit's own `O1CfgCertWith`, whose bounds have no room).
The assembly (`O1N47LimitInputAllB`, `S18/O1CfgData.lean`) leaves the strict set `GoodS` free, so the persistence
worker's B data is restated here with `GoodS := o1insPGoodS` (`o1persGoodP` with the datum `o1insPLim`), and the
five limit facts are re-derived from the same inputs, with the insertion persistence now PROVED:

* `o1insPGoodS`, `o1insPBData` — the strict set and the data;
* `O1PersCoreInputI` — the construction's named input (N4.2) with Lemma 13.23's datum in its output; it implies the
  persistence worker's `O1PersCoreInputB` (`o1persCoreInputI_toB`), since the datum's set still contains
  `O1CfgCertWith`;
* `o1insP_persist` — **N4.6 on the data, with no hypothesis**;
* `o1insP_limitAt_of` — the five facts `O1N47LimitAt` from `O1PersCoreInputI`, `hS` + `O1Pers2HardClosed` and the
  comparability of the original pair (the insertion input of `o1pers2B_limitAt_of` is gone);
* `O1PersN47InsInputS`, **`o1insP_holdsS`** — the corrected statement of AUD-P (3′) (ruling Q76): arm data restricted
  to the placed templates `o1certPlaceC7S ξ 1 c₁ τ 0 1`, the limit's datum carrying the insertion room
  (`o1insPLim`); it follows from the unrestricted `o1insP_holds`, which is what the persistence consumes.

(`o1insP_limitAt_of` still takes the landed `O1Pers2HardClosed`, which AUD-P finds vacuous at `S = ∅`; it only
mirrors `o1pers2B_limitAt_of` to show the insertion input discharged. With the corrected regularity facts the same
substitution applies: only N4.6's `hins` and N4.2's output change.)
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The strict set and the construction's input -/

/-- **The persistable strict set with Lemma 13.23's insertion datum** (cube menu, identity code): `o1persGoodP` with
`InsLim := o1insPLim`. -/
def o1insPGoodS {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) (m : ℕ → RationalCube d) (C0 : ℝ≥0) (cs Cs : ℝ)
    (Λ κ : ℝ) : Set (O1Cfg d) :=
  o1persGoodP K₀ ξ c₁ m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 cs Cs
    (o1insPLim m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 Cs) Λ κ

/-- **Named input (the construction, N4.2), with Lemma 13.23's insertion datum**: `O1PersCoreInputB` whose output
also carries the persistable insertion datum `o1insPLim` (finite rational port menu with strict bounds, exposed
retained charts covering the limit's contacts) for the annulus family and the comparison constant `C`. -/
def O1PersCoreInputI (p : Parameters) : Prop :=
  ∀ (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (N : ℕ) {A : Type} (inner outer : A → RationalCube p.d)
    (work : A → Set (Space p.d)) (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg p.d),
    O1CfgRegB p K₀ c₁ cstar C N y → O1CfgAnnRet inner outer work code C0 y →
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      y ∈ o1persGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C (o1insPLim inner outer work code C0 C) Λ κ

/-- The persistable set with the datum `o1insPLim` lies in the one with `o1persInsCW`. -/
theorem o1insP_goodP_sub {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) {A : Type} (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs Λ κ : ℝ) :
    o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs (o1insPLim inner outer work code C0 Cs) Λ κ ⊆
      o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs o1persInsCW Λ κ := by
  rintro y ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6, hc0, hcs, hCs, -⟩
  exact ⟨τ, cert, eX, h1, h2, h3, h4, h5, h6, hc0, hcs, hCs, eX, h2⟩

/-- **The new construction input implies the persistence worker's** (`O1PersCoreInputB`). -/
theorem o1persCoreInputI_toB {p : Parameters} (HP : O1PersCoreInputI p) : O1PersCoreInputB p := by
  intro K₀ c₁ cstar C N A inner outer work code C0 y h1 h2
  obtain ⟨Λ, κ, hΛ, hκ, hy⟩ := HP K₀ c₁ cstar C N inner outer work code C0 y h1 h2
  exact ⟨Λ, κ, hΛ, hκ, o1insP_goodP_sub K₀ p.ξ.1 c₁ inner outer work code C0 cstar C Λ κ hy⟩

/-! ## §2. The facts on the data -/

section Facts

variable (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (E0 : Finset (Space p.d))
  (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
  (m : ℕ → RationalCube p.d) (C0 : ℝ≥0) (cs Cs : ℝ) (N : ℕ) (η' : ℝ)

/-- **The data with Lemma 13.23's insertion datum**: the persistence worker's B data (`o1pers2BData`) with
`GoodS := o1insPGoodS`. -/
abbrev o1insPBData : O1N47Data p K₀ :=
  o1n47DataCfgB p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
    (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m C0)
    (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
    (o1insPGoodS K₀ p.ξ.1 c₁ m C0 cs Cs) η'

/-- **N4.6 on the data — no hypothesis** (`o1persGen_persist_menu` with `o1insP_holds`). -/
theorem o1insP_persist : O1N47PersistAt (o1insPBData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') :=
  o1persGen_persist_menu _ p.ξ.1 c₁ m C0 cs Cs (o1insPLim m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 Cs)
    (fun _ _ => subset_rfl) (fun _ _ => inter_subset_left) (fun _ _ => subset_rfl) (fun _ _ _ hy => hy)
    (o1insP_holds p K₀ c₁ cs Cs N m C0)

/-- N4.5(b) on the data (no hypothesis). -/
theorem o1insP_closed : O1N47ClosedAt (o1insPBData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') :=
  fun _ _ _ _ _ _ _ _ _ _ => mem_univ _

/-- The approximants' a.s. regularity on the data (`o1persN47_regAS`, connectors by `o1persN47_conn`). -/
theorem o1insP_regAS (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs) :
    O1N47RegASAt p D E c ARev pRev b₂
      (o1insPBData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') := by
  intro σ hσ β hβ j hj z
  exact o1persN47_regAS p (o1persMenuAnn m) E0 a C₀ H ARev pRev b₂ c₁ G m (o1persMenuOuter m)
    (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs hQ hD hDpre hE hEpre hc
    (fun i => by show (0 : ℝ) < ((m i).2.1 : ℝ); exact_mod_cast (m i).2.2) hcomp
    (o1persN47_conn m E0 hE0 ha hC₀ hH) (fun _ _ => univ)
    (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)))
    (o1insPGoodS K₀ p.ξ.1 c₁ m (Real.toNNReal (C₀ + H / a)) cs Cs) η' σ hσ β hβ j hj z

/-- N4.5(a) on the data, from the approximant bound `hS` and the closed clauses `hhard` (as
`o1pers2B_limReg_of`). -/
theorem o1insP_limReg_of (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (S : ℤ → ℝ → Set (O1Cfg p.d))
    (hS : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∃ M : Set (Distribution p.d), MeasurableSet M ∧
        (∀ h ∈ M, o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
          S σ β) ∧ ENNReal.ofReal (1 - η') ≤ i11Law p M)
    (hhard : ∀ σ β, O1Pers2HardClosed p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)) (S σ β)) :
    O1N47LimRegAt p D E c ARev pRev b₂
      (o1insPBData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') := by
  refine o1pers2_limReg_of _ D E c ARev pRev b₂ S o1pers2Lim0
    (o1insP_regAS p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp)
    hS (fun Dinf Einf hDc _ hEc _ θ hθ => o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ) ?_
  intro σ β y yinf hconv hAS hL0 hfr
  obtain ⟨hmarks, hports, hdens, hconn⟩ := hhard σ β y yinf hconv hAS hL0 hfr
  obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := hL0
  refine ⟨⟨hbA, hbB, hdB⟩, ⟨⟨?_, hframe, hmarks, hports⟩, ⟨o1persN47_menu_IO m, o1persN47_menu_band m, hdens,
    hconn⟩⟩⟩
  exact ⟨o1pers2_comparable_closed hconv (Filter.Eventually.of_forall fun k => (hAS k).2.2.2.1),
    t18wl_continuous_val_of_mbb yinf.A hbA, t18wl_continuous_val_of_mbb yinf.B hbB⟩

/-- N4.2 on the data, from the construction's input with the insertion datum. -/
theorem o1insP_core (HP : O1PersCoreInputI p) :
    O1N47CoreAt (o1insPBData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') := by
  intro σ _ β _ y hy
  obtain ⟨h1, h2⟩ := hy.2.2
  exact HP K₀ c₁ cs Cs N m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 y h1 h2

/-- **The five limit facts with the insertion persistence PROVED** (`O1N47LimitAt` on `o1insPBData`): from the
construction's input `O1PersCoreInputI`, the approximant bound `hS` with the closed clauses `hhard`, and the
original pair's comparability. Compared with `o1pers2B_limitAt_of`, the input `O1PersN47InsInput` is discharged
(`o1insP_holds`); the construction must output Lemma 13.23's datum instead. -/
theorem o1insP_limitAt_of (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (HP : O1PersCoreInputI p) (S : ℤ → ℝ → Set (O1Cfg p.d))
    (hS : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∃ M : Set (Distribution p.d), MeasurableSet M ∧
        (∀ h ∈ M, o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
          S σ β) ∧ ENNReal.ofReal (1 - η') ≤ i11Law p M)
    (hhard : ∀ σ β, O1Pers2HardClosed p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)) (S σ β)) :
    O1N47LimitAt p D E c ARev pRev b₂
      (o1insPBData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') :=
  ⟨o1insP_regAS p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp,
    o1insP_closed p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η',
    o1insP_limReg_of p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp
      S hS hhard,
    o1insP_core p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η' HP,
    o1insP_persist p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η'⟩

end Facts


/-! ## §3. The corrected statement (AUD-P (3′), ruling Q76) and the restated assembly's field -/

/-- **Insertion persistence, corrected form** (AUD-P (3′), ruling Q76): `O1PersN47InsInput` with the arm data
restricted to the placed templates `o1certPlaceC7S ξ 1 c₁ τ 0 1` (the only use, `o1persGen_persist`), for a limit
datum `InsRoom` carrying the insertion room (instance: `o1insPLim`, `o1insP_holdsS`). -/
def O1PersN47InsInputS {d : ℕ} (ξ c₁ : ℝ) (RegAS : Set (O1Cfg d)) (Reg : ℤ → ℝ → Set (O1Cfg d))
    (InsRoom : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop) : Prop :=
  ∀ (σ : ℤ) (β : ℝ) (y : ℕ → O1Cfg d) (yinf : O1Cfg d), O1CfgConv y yinf →
    (∀ᶠ k in atTop, y k ∈ RegAS) → yinf ∈ Reg σ β →
    ∀ (τ : T18C7Consts × (T18O1Template d × Set (Space d))) (cert : WallCertificate (Space d)),
      InsRoom yinf cert (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) →
      ∀ᶠ k in atTop, O1PersIns cert (y k).B (o1persContacts (y k).A (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1))

/-- The unrestricted form implies the placed-template form. -/
theorem o1persN47InsInputS_of {d : ℕ} (ξ c₁ : ℝ) {RegAS : Set (O1Cfg d)} {Reg : ℤ → ℝ → Set (O1Cfg d)}
    {InsRoom : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop}
    (h : O1PersN47InsInput RegAS Reg InsRoom) : O1PersN47InsInputS ξ c₁ RegAS Reg InsRoom :=
  fun σ β y yinf hc hr hR _ cert hI => h σ β y yinf hc hr hR cert _ hI

/-- **The corrected insertion persistence, PROVED** (AUD-P (3′)): on the assembly's sets, with Lemma 13.23's datum
`o1insPLim` as the limit's insertion room. -/
theorem o1insP_holdsS (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) :
    O1PersN47InsInputS p.ξ.1 c₁ (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
      (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m C0)
      (o1insPLim m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 Cs) :=
  o1persN47InsInputS_of _ _ (o1insP_holds p K₀ c₁ cs Cs N m C0)

/-- **The insertion field of O1-N47b's limit facts** (`O1N47bFacts.ins`), PROVED for data whose limit insertion
datum is Lemma 13.23's (`T.InsLim = o1insPLim …` at the comparison constant `C`); the coding field must then output
that datum for the codes' certificates. -/
theorem o1insP_n47b_ins {p : Parameters} {K₀ : T18C7Consts} (c₁ cstar C : ℝ) (T : O1N47bData p K₀)
    (hT : T.InsLim = o1insPLim T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (fun i => i) T.C0 C) :
    O1PersN47InsInput (o1n47bRegAS T cstar C) (fun _ _ => o1n47bRegLim K₀ c₁ cstar C T) T.InsLim := by
  rw [hT]
  exact o1insP_holds p K₀ c₁ cstar C T.N T.m T.C0

end PositiveQMetric

#print axioms PositiveQMetric.o1insP_goodP_sub
#print axioms PositiveQMetric.o1persCoreInputI_toB
#print axioms PositiveQMetric.o1insP_persist
#print axioms PositiveQMetric.o1insP_closed
#print axioms PositiveQMetric.o1insP_regAS
#print axioms PositiveQMetric.o1insP_limReg_of
#print axioms PositiveQMetric.o1insP_core
#print axioms PositiveQMetric.o1insP_limitAt_of
#print axioms PositiveQMetric.o1persN47InsInputS_of
#print axioms PositiveQMetric.o1insP_holdsS
#print axioms PositiveQMetric.o1insP_n47b_ins
