import PositiveQMetric.S18.O1Pers3Conn

/-!
# O1-Pers3, part 2: N4.5(a)'s closed clauses (`o1pers2_hardClosed_holds`) and the limit facts on the relaxed menu

`O1Pers2HardClosed` (`S18/O1Pers2Lim.lean`) asks for the connectors of the retained bits at the limit on the SAME
cube menu as the approximants. The all-arm passage (SV-15.8) only reaches a relaxed annulus (smaller hole, larger
outer cube, larger buffer), so this file proves the corrected form **`O1Pers3HardClosed`** — the same four clauses
with the density and the connectors on the relaxed menu `(o1pers3In, o1pers3Out, o1pers3Work)` of
`S18/O1Pers3Conn.lean` (radii `7ρ/8`, `9ρ/4`, working set `ρ/4 < |· − x| < 4ρ`) — and re-runs the limit facts of
`o1n47DataCfgB` with the construction and persistence on the relaxed menu.

**The set `S` (the approximants' event).** `o1pers3S W m φ Sp`: menu marks of the witness data `W`
(`O1Pers3Marks`), bit-only density with radius floor `φ` on the relaxed menu (`O1Pers3Dens`), and a ports event
`Sp`.

**What is proved.** `o1pers2_hardClosed_holds`: marks (`o1pers3_marks_closed`), density (`o1pers3_dens_closed`,
locally finite menu) and connectors (`o1pers3_conn_limit`, from the approximants' original connectors in `RegAS`) pass
to the limit; the ports clause is the named input `O1Pers3PortsClosed` — its success clause is a CONSTRAINED all-arm
event (closed exterior of the access collar), and S15's passage (`S15.allArm_passage`) is proved only for the
unconstrained one.

**The limit facts on the relaxed menu.** `o1pers3B_limitAt_of`: `O1N47LimitAt` on `o1pers3BData` (`o1n47DataCfgB`
with `EvLim = univ`, `Reg = o1persReg ∩ o1pers3RegC` — the construction's `O1CfgRegB ∧ O1CfgAnnRet` on the relaxed
menu —, `RegAS = o1persRegAS` on the original menu, `GoodS = o1persGoodP` on the relaxed menu), from the
construction's input `O1PersCoreInputB`, the approximant bound `hS` for `o1pers3S`, the ports closedness and the
insertion persistence (on the original `RegAS`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The closed clauses, corrected -/

/-- **The approximants' event** for N4.5(a)'s closed clauses: menu marks, bit-only density on the relaxed menu with
radius floor `φ`, and a ports event `Sp`. -/
def o1pers3S {d N : ℕ} (W : O1Pers3WitData d N) (m : ℕ → RationalCube d) (φ : Space d → ℕ → ℝ → ℝ)
    (Sp : Set (O1Cfg d)) : Set (O1Cfg d) :=
  {y | O1Pers3Marks W y.A y.B ∧ O1Pers3Dens m φ y.bit ∧ y ∈ Sp}

/-- **Named input (Lemma 13.23's port data at the limit):** infinitely many regular approximants in `Sp` give the
limit the construction's port data `O1CfgPorts` (at the comparison constant `cs`). -/
def O1Pers3PortsClosed (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) (Sp : Set (O1Cfg p.d)) : Prop :=
  ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d), O1CfgConv y yinf →
    (∀ k, y k ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs) →
    yinf ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) → (∃ᶠ k in atTop, y k ∈ Sp) → O1CfgPorts p K₀ c₁ cs N yinf

/-- **N4.5(a)'s closed clauses, corrected** (`O1Pers2HardClosed` with the density and the connectors on the relaxed
menu). -/
def O1Pers3HardClosed (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) (S : Set (O1Cfg p.d)) : Prop :=
  ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d), O1CfgConv y yinf →
    (∀ k, y k ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs) →
    yinf ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) → (∃ᶠ k in atTop, y k ∈ S) →
    O1CfgMarks p c₁ N yinf ∧ O1CfgPorts p K₀ c₁ cs N yinf ∧
      S11.B_AnnularDensityInput (o1pers3In m) (o1pers3Work m) (fun i => yinf.bit i = true) ∧
      S11.B_ActualConnectorInput yinf.B.toExtMetric (o1pers3In m) (o1pers3Out m) (o1pers3Work m)
        (fun i => yinf.bit i = true) C0

/-- **`o1pers2_hardClosed_holds`: the closed clauses pass to the limit** (corrected form): marks, density and
connectors proved; ports from `O1Pers3PortsClosed`. -/
theorem o1pers2_hardClosed_holds (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ)
    (m : ℕ → RationalCube p.d) (C0 : ℝ≥0) {W : O1Pers3WitData p.d N} (hW : O1Pers3WitOK c₁ W)
    (hm : O1Pers3LocFin m) (φ : Space p.d → ℕ → ℝ → ℝ) (hφ : ∀ x N r, 0 < r → 0 < φ x N r)
    (Sp : Set (O1Cfg p.d)) (hports : O1Pers3PortsClosed p K₀ c₁ cs Cs N m C0 Sp) :
    O1Pers3HardClosed p K₀ c₁ cs Cs N m C0 (o1pers3S W m φ Sp) := by
  intro y yinf hconv hAS hL0 hfr
  obtain ⟨⟨hbA, hbB, hdB⟩, -⟩ := id hL0
  refine ⟨o1pers3_marks_closed p hW hconv (hfr.mono fun k hk => hk.1),
    hports y yinf hconv hAS hL0 (hfr.mono fun k hk => hk.2.2),
    o1pers3_dens_closed hconv m hm φ hφ (hfr.mono fun k hk => hk.2.1),
    o1pers3_conn_limit hconv m C0 (fun k => (hAS k).1) (fun k => (hAS k).2.2.1) (fun k => (hAS k).2.2.2.2) hbB hdB⟩

/-! ## §2. Persistence with the insertion input on an arbitrary approximant set -/

/-- `o1persGen_persist` with the insertion input stated on any approximant set `RA` between `T.RegAS` and
`o1persRegASc` (so the insertion worker may assume the smaller set). -/
theorem o1pers3Gen_persist {p : Parameters} {K₀ : T18C7Consts} (T : O1N47Data p K₀) (ξ c₁ : ℝ) {A : Type}
    (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d)) (code : A → ℕ) (C0 : ℝ≥0) (cs Cs : ℝ)
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop) (RA : Set (O1Cfg p.d))
    (hAS : ∀ σ β, T.RegAS σ β ⊆ RA) (hRA : RA ⊆ o1persRegASc inner outer work code C0 cs Cs)
    (hReg : ∀ σ β, T.Reg σ β ⊆ o1persReg)
    (hS : ∀ Λ κ, T.GoodS Λ κ ⊆ o1persGoodP K₀ ξ c₁ inner outer work code C0 cs Cs InsLim Λ κ)
    (hG : ∀ Λ κ, o1persGoodBase K₀ ξ c₁ Λ κ ⊆ T.Good Λ κ)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hins : O1PersN47InsInput RA T.Reg InsLim) :
    O1N47PersistAt T := by
  intro σ _ β _ y yinf Λ κ hconv hreg hRegT _ hΛ hκ hcert
  obtain ⟨τ, cert, eX, hTpl, hCW, hslack, hmargin, -, ⟨pc⟩, hcs0, hcs, hCs, hIns⟩ := hS Λ κ hcert
  set θ := o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1 with hθdef
  refine ⟨Λ, κ, hΛ, hκ, ?_⟩
  obtain ⟨hRegA, hRegB, hRegD⟩ := hReg σ β hRegT
  have hreg2 : ∀ᶠ k in atTop, y k ∈ RA := hreg.mono fun k hk => hAS σ β hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreg2
  have hregRA : ∀ k, y (k + N) ∈ RA := fun k => hN (k + N) (by omega)
  have hreg' : ∀ k, y (k + N) ∈ o1persRegASc inner outer work code C0 cs Cs := fun k => hRA (hregRA k)
  have hconv' := o1persN47_conv_shift hconv N
  have hinsK := hins σ β (fun k => y (k + N)) yinf hconv' (Filter.Eventually.of_forall hregRA) hRegT cert θ hIns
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

/-- The approximants' regularity on the original menu gives the relaxed menu's (`o1pers3_wide_conn`). -/
theorem o1pers3_regAS_sub {d : ℕ} (m : ℕ → RationalCube d) (C0 : ℝ≥0) (cs Cs : ℝ) :
    o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs ⊆
      o1persRegASc (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) C0 cs Cs := by
  rintro y ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, o1pers3_wide_conn (t18wl_continuous_val_of_mbb y.B h3) m h5⟩

/-! ## §3. The limit facts on the relaxed menu -/

/-- **The construction's limit regularity on the relaxed menu.** -/
def o1pers3RegC (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) : Set (O1Cfg p.d) :=
  {y | O1CfgRegB p K₀ c₁ cs Cs N y ∧
    O1CfgAnnRet (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) C0 y}

/-- **The persistable strict set on the relaxed menu.** -/
def o1pers3GoodS {d : ℕ} (K₀ : T18C7Consts) (ξ c₁ : ℝ) (m : ℕ → RationalCube d) (C0 : ℝ≥0) (cs Cs : ℝ)
    (Λ κ : ℝ) : Set (O1Cfg d) :=
  o1persGoodP K₀ ξ c₁ (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) C0 cs Cs o1persInsCW Λ κ

section Facts

variable (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (E0 : Finset (Space p.d))
  (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
  (m : ℕ → RationalCube p.d) (C0 : ℝ≥0) (cs Cs : ℝ) (N : ℕ) (η' : ℝ)

/-- The data on the relaxed menu. -/
abbrev o1pers3BData : O1N47Data p K₀ :=
  o1n47DataCfgB p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
    (fun _ _ => o1persReg ∩ o1pers3RegC p K₀ c₁ cs Cs N m C0)
    (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
    (o1pers3GoodS K₀ p.ξ.1 c₁ m C0 cs Cs) η'

/-- **The five limit facts on the relaxed menu** (`O1N47LimitAt` on `o1n47DataCfgB`). Inputs: the construction's
`O1PersCoreInputB`; the approximant bound `hS` for `o1pers3S` (marks, density, ports event); the witness data, the
locally finite menu and the radius floor; the ports closedness; the insertion persistence on the ORIGINAL `RegAS`. -/
theorem o1pers3B_limitAt_of (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (HP : O1PersCoreInputB p) {W : O1Pers3WitData p.d N} (hW : O1Pers3WitOK c₁ W) (hm : O1Pers3LocFin m)
    (φ : Space p.d → ℕ → ℝ → ℝ) (hφ : ∀ x N r, 0 < r → 0 < φ x N r) (Sp : Set (O1Cfg p.d))
    (hports : O1Pers3PortsClosed p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)) Sp)
    (hS : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∃ M : Set (Distribution p.d), MeasurableSet M ∧
        (∀ h ∈ M, o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
          o1pers3S W m φ Sp) ∧ ENNReal.ofReal (1 - η') ≤ i11Law p M)
    (hins : O1PersN47InsInput
      (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
      (fun _ _ => o1persReg ∩ o1pers3RegC p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a))) o1persInsCW) :
    O1N47LimitAt p D E c ARev pRev b₂
      (o1pers3BData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') := by
  set C0 : ℝ≥0 := Real.toNNReal (C₀ + H / a) with hC0def
  have hRegAS : O1N47RegASAt p D E c ARev pRev b₂
      (o1pers3BData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') := by
    intro σ hσ β hβ j hj z
    exact o1persN47_regAS p (o1persMenuAnn m) E0 a C₀ H ARev pRev b₂ c₁ G m (o1persMenuOuter m)
      (o1persMenuWork m) C0 cs Cs hQ hD hDpre hE hEpre hc
      (fun i => by show (0 : ℝ) < ((m i).2.1 : ℝ); exact_mod_cast (m i).2.2) hcomp
      (o1persN47_conn m E0 hE0 ha hC₀ hH) (fun _ _ => univ)
      (fun _ _ => o1persReg ∩ o1pers3RegC p K₀ c₁ cs Cs N m C0)
      (o1pers3GoodS K₀ p.ξ.1 c₁ m C0 cs Cs) η' σ hσ β hβ j hj z
  have hhard := o1pers2_hardClosed_holds p K₀ c₁ cs Cs N m C0 hW hm φ hφ Sp hports
  refine ⟨hRegAS, fun _ _ _ _ _ _ _ _ _ _ => mem_univ _, ?_, ?_, ?_⟩
  · -- N4.5(a)
    refine o1pers2_limReg_of _ D E c ARev pRev b₂ (fun _ _ => o1pers3S W m φ Sp) o1pers2Lim0 hRegAS hS
      (fun Dinf Einf hDc _ hEc _ θ hθ => o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ) ?_
    intro σ β y yinf hconv hAS hL0 hfr
    obtain ⟨hmarks, hports', hdens, hconn⟩ := hhard y yinf hconv hAS hL0 hfr
    obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := hL0
    refine ⟨⟨hbA, hbB, hdB⟩, ⟨⟨?_, hframe, hmarks, hports'⟩, ⟨o1pers3_IO m, o1pers3_band m, hdens, hconn⟩⟩⟩
    exact ⟨o1pers2_comparable_closed hconv (Filter.Eventually.of_forall fun k => (hAS k).2.2.2.1),
      t18wl_continuous_val_of_mbb yinf.A hbA, t18wl_continuous_val_of_mbb yinf.B hbB⟩
  · -- N4.2
    intro σ _ β _ y hy
    obtain ⟨h1, h2⟩ := hy.2.2
    exact HP K₀ c₁ cs Cs N (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) C0 y h1 h2
  · -- N4.6
    exact o1pers3Gen_persist _ p.ξ.1 c₁ (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) C0 cs Cs
      o1persInsCW (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs) (fun _ _ => subset_rfl)
      (o1pers3_regAS_sub m C0 cs Cs) (fun _ _ => inter_subset_left) (fun _ _ => subset_rfl)
      (fun _ _ _ hy => hy) (o1pers3_band m) (o1pers3_IO m) hins

end Facts

end PositiveQMetric

#print axioms PositiveQMetric.o1pers2_hardClosed_holds
#print axioms PositiveQMetric.o1pers3Gen_persist
#print axioms PositiveQMetric.o1pers3_regAS_sub
#print axioms PositiveQMetric.o1pers3B_limitAt_of
