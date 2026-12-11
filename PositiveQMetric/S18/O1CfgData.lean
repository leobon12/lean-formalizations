import PositiveQMetric.S18.O1CfgCore

/-!
# O1-Geo, round 7: N4.7's data with a bit-free non-strict certified set

**Finding (IMPRECISE in the Lean vocabulary, not in the paper).** `o1n47DataCfg` fixes the non-strict certified
set to `o1cfgGood K₀ ann ξ c₁ Λ κ false`, whose clause `O1CfgChartBits` asks that EVERY leaf and cut hole lie
WHOLE inside the inner ball of each of `N` nested successful menu annuli whose doubled ball lies in the gate
(`O1CfgAnnIn`: one family per hole). Definition 13.24(4) and Lemma 13.12 ("a finite cover", 3378–3395) give holes
that are finite UNIONS of point charts, each with its own nested family; so do S17's charts
(`S17.exists_strictChart_of_nonsingular`: `hole = ⋃ x ∈ F, hole x`) and O1-Pers's (`O1PersCert.leafHole_eq`). A
hole covering a stub piece of macroscopic length inside a thin gate has no single family. So `O1N47PersistAt`
(strict limit certificate ⇒ eventually `Good`) cannot be reached for the certificates the construction and
persistence produce.

**Repair.** N4.1's placement (`o1cfg_good_placed_at`) never reads the chart bits or the room (its proof discards
them), so the non-strict set may drop them: `o1cfgGoodB` (`S18/O1CfgCore.lean`). This file records the data
`o1n47DataCfgB` (`o1n47DataCfg` with `Good := o1cfgGoodB`), N4.1 for it, and the assembly:

* `o1n47_placeEvent_cfgB`, `o1n47_placeGood_cfgB`, `o1n47_placeLim_cfgB` — N4.1 discharged on the new data;
* `o1n47_at_cfgB`, `O1N47LimitInputAllB`, **`o1n47_holds_cfgB`** — the assembly with the bit-free set;
* `o1n47_limitB_of_limit` — the new limit input is implied by the landed one (`Good` only grows);
* `o1cfg_core_base_B`, `o1cfg_core_B` — N4.2 (`O1N47CoreAt`) on the new data (the same proposition: `CoreAt`
  does not read `Good`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- **N4.7's data with the bit-free non-strict certified set** (`o1n47DataCfg` with `Good := o1cfgGoodB`). -/
def o1n47DataCfgB (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ) :
    O1N47Data p K₀ where
  G := G
  cfgAt := o1cfgAt p D E c ann E0 a C₀ H
  Ev0 := fun σ β => o1cfgEvent G σ ARev b₂ β 0
  EvLim := EvLim
  Reg := Reg
  RegAS := RegAS
  Good := fun Λ κ => o1cfgGoodB K₀ p.ξ.1 c₁ Λ κ
  GoodS := GoodS
  η' := η'

section Place

variable (p : Parameters) {D E : Rule p} {c : ℝ → ℝ} (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d))
  (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
  (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ)

/-- N4.1, the event, on the new data (`o1cfg_event_placed`). -/
theorem o1n47_placeEvent_cfgB (hc : I11RescalingProfile p E c) :
    O1N47PlaceEventAt p D E c ARev pRev b₂
      (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η') :=
  fun σ _ β _ j _ z => o1cfg_event_placed p D E c ann E0 a C₀ H G ARev b₂ β σ j z
    (hc _ (zpow_pos (by norm_num) _)).1

/-- N4.1, the bit-free certified set (`o1cfg_goodB_placed_at` on the conull set of Weyl scaling and the length
property of both rules). -/
theorem o1n47_placeGood_cfgB (hD : PreStrong p D) (hE : PreStrong p E) (hc : I11RescalingProfile p E c) :
    O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂
      (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η') := by
  intro σ _ j _ z
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [hD.weyl (i11Law p) id hh.1.isLGFPlusCont, hD.length (i11Law p) id hh.1.isLGFPlusCont,
    hE.weyl (i11Law p) id hh.1.isLGFPlusCont, hE.length (i11Law p) id hh.1.isLGFPlusCont]
    with h hWD hLD hWE hLE
  intro Λ κ hy
  exact o1cfg_goodB_placed_at p D E c ann E0 a C₀ H c₁ K₀ G.v σ j z Λ κ h
    (hc _ (zpow_pos (by norm_num) _)).1 (fun f x y => hWD f x y) hLD (fun f x y => hWE f x y) hLE hy

/-- N4.1 for N4.4 on the new data (`o1cfg_placementInput`; the configuration map is unchanged). -/
theorem o1n47_placeLim_cfgB (hQ : 0 < Q p) (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) (hc : I11RescalingProfile p E c) (hann : ∀ i, 0 < (ann i).2)
    (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H) :
    O1LimPlacementInput p (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η').cfgAt
      {r | 0 < r} :=
  o1cfg_placementInput p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H {r | 0 < r} (fun _ hr => hr) hmeas

end Place

/-- **N4.7 at one input on the new data** (`o1n47_at` with N4.1 discharged). -/
theorem o1n47_at_cfgB (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ) (hann : ∀ i, 0 < (ann i).2)
    (E0 : Finset (Space p.d)) (a C₀ H ARev pRev b₂ c₁ η : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ)
    (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H)
    (hL : O1N47LimitAt p D E c ARev pRev b₂
      (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η'))
    (hMc : O1N47CodedAt p D E c c₁ ARev pRev b₂
      (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η'))
    (hMe : O1N47EventMeasAt p D E c ARev pRev b₂
      (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η'))
    (hη : η' < η) : O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ :=
  o1n47_at hQ hDpre hE hEpre _
    (o1n47_placeEvent_cfgB p ann E0 a C₀ H ARev pRev b₂ c₁ G EvLim Reg RegAS GoodS η' hc)
    (o1n47_placeGood_cfgB p ann E0 a C₀ H ARev pRev b₂ c₁ G EvLim Reg RegAS GoodS η' hDpre hEpre hc)
    (o1n47_placeLim_cfgB p ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η' hQ hD hDpre hE hEpre hc hann
      hmeas)
    hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2 hMc hMe hη

/-- **The limit facts on the new data** (`O1N47LimitInputAll` with `o1n47DataCfgB`). -/
def O1N47LimitInputAllB (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η →
      ∃ (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (G : O1SlackGeom p.d K₀)
        (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ),
        (∀ i, 0 < (ann i).2) ∧ 0 < a ∧ 0 < C₀ ∧ 0 < H ∧ η' < η ∧
        O1N47LimitAt p D E c ARev pRev b₂
          (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η')

/-- The new limit input is implied by the landed one: every component except `PersistAt` is the same
proposition, and `PersistAt` only weakens as `Good` grows (`o1cfgGood_sub_goodB`). -/
theorem o1n47_limitB_of_limit (p : Parameters) (HL : O1N47LimitInputAll p) : O1N47LimitInputAllB p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨ann, E0, a, C₀, H, G, EvLim, Reg, RegAS, GoodS, η', hann, ha, hC₀, hH, hη', hL⟩ :=
    HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  refine ⟨ann, E0, a, C₀, H, G, EvLim, Reg, RegAS, GoodS, η', hann, ha, hC₀, hH, hη',
    hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, ?_⟩
  intro σ hσ β hβ y yinf Λ κ hconv hreg hreg' hev hΛ hκ hgood
  obtain ⟨Λ', κ', hΛ', hκ', hev'⟩ := hL.2.2.2.2 σ hσ β hβ y yinf Λ κ hconv hreg hreg' hev hΛ hκ hgood
  exact ⟨Λ', κ', hΛ', hκ', hev'.mono fun k hk => o1cfgGood_sub_goodB K₀ ann p.ξ.1 c₁ Λ' κ' false hk⟩

/-- **O1-N47 on the bit-free data**: `O1BuildSlackInputAll` from the three measurability/annulus inputs and the
limit facts on `o1n47DataCfgB`. -/
theorem o1n47_holds_cfgB (p : Parameters) (HA : O1N47AnnMeasInputAll p) (HC : O1N47CodedInputAll p)
    (HE : O1N47EventMeasInputAll p) (HL : O1N47LimitInputAllB p) : O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨ann, E0, a, C₀, H, G, EvLim, Reg, RegAS, GoodS, η', hann, ha, hC₀, hH, hη', hL⟩ :=
    HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1n47_at_cfgB p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H ARev pRev b₂ c₁ η G EvLim Reg RegAS
    GoodS η' (HA hQ hE hEpre c hc a C₀ H ha hC₀ hH) hL
    (fun σ hσ j hj z => HC hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G σ hσ j hj z)
    (fun σ hσ β hβ j hj z => HE hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ K₀ G σ hσ β hβ j hj z)
    hη'

/-- N4.2 (base certified set) on the new data. -/
theorem o1cfg_core_base_B {p : Parameters} (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (η' cstar C : ℝ) (N : ℕ)
    (hReg : ∀ σ β, Reg σ β ⊆ {y | O1CfgRegB p K₀ c₁ cstar C N y}) :
    O1N47CoreAt (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS
      (fun Λ κ => o1cfgGoodB K₀ p.ξ.1 c₁ Λ κ) η') :=
  o1cfg_core_base D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS η' cstar C N hReg

/-- **N4.2 (persistable certified set) on the new data**, from the persistable construction. -/
theorem o1cfg_core_B {p : Parameters} (HP : O1CfgPersCoreInput p) (D E : Rule p) (c : ℝ → ℝ)
    (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (η' cstar C : ℝ) (N : ℕ)
    {A : Type} (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d)) (code : A → ℕ)
    (C0 : ℝ≥0)
    (hReg : ∀ σ β, Reg σ β ⊆ {y | O1CfgRegB p K₀ c₁ cstar C N y ∧ O1CfgAnnRet inner outer work code C0 y}) :
    O1N47CoreAt (o1n47DataCfgB p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS
      (fun Λ κ => o1cfgGoodP K₀ p.ξ.1 c₁ inner outer work code C0 Λ κ) η') :=
  o1cfg_core HP D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS η' cstar C N inner outer work code C0 hReg

end PositiveQMetric

#print axioms PositiveQMetric.o1n47_placeEvent_cfgB
#print axioms PositiveQMetric.o1n47_placeGood_cfgB
#print axioms PositiveQMetric.o1n47_placeLim_cfgB
#print axioms PositiveQMetric.o1n47_at_cfgB
#print axioms PositiveQMetric.o1n47_limitB_of_limit
#print axioms PositiveQMetric.o1n47_holds_cfgB
#print axioms PositiveQMetric.o1cfg_core_base_B
#print axioms PositiveQMetric.o1cfg_core_B
