import PositiveQMetric.S18.O1N47
import PositiveQMetric.S18.O1PlaceLim

/-!
# O1-N47, part 3: the assembly on N4.1's landed vocabulary — `o1n47_holds`

`S18/O1N47.lean` proves N4.7 for abstract configuration data. Here the data are instantiated with N4.1's landed
vocabulary (`S18/O1Place.lean`, `S18/O1PlaceLim.lean`):

* configuration map `o1cfgAt p D E c ann E0 a C₀ H`;
* unit event at relaxation `0`: `o1cfgEvent G σ ARev b₂ β 0`;
* non-strict unit certified set: `o1cfgGood K₀ ann ξ c₁ Λ κ false`.

These three are exactly what N4.1's placement lemmas speak about, so the three N4.1 inputs are discharged:
`o1n47_placeEvent_cfg` (from `o1cfg_event_placed`), `o1n47_placeGood_cfg` (from `o1cfg_good_placed_at`, on the
conull set of Weyl scaling and the length property), and `o1n47_placeLim_cfg` (`o1cfg_placementInput`, from
O1-Place's one named input `O1AnnSuccNullMeasInput`). The limit event, the two regularity sets, the strict certified
set and the budget `η'` stay free: they are the N4.2/N4.5/N4.6 workers' choices (O1-Pers certifies the limit with its
persistable `O1PersCert`, `S18/O1Pers.lean`, not with `o1cfgGood … true`).

## The named inputs of `o1n47_holds`

* `O1N47AnnMeasInputAll` — O1-Place's `O1AnnSuccNullMeasInput` (null-measurability of one annulus success event),
  at positive annular constants;
* `O1N47CodedInputAll` — O1-Meas's `O1MeasCodedInput` at every geometry, capped level and centre;
* `O1N47EventMeasInputAll` — marks ∩ scale (`o1slackEvent`) null-measurable at every geometry, capped level and
  centre (needed by Lemma 13.27's finite prefix; not on §N's list);
* `O1N47LimitInputAll` — for every input and target `η > 0`, a menu of annuli, annular constants, a geometry, a limit
  event, regularity sets, a strict certified set and `η' < η` with N4.5(a) (`O1N47LimRegAt`), N4.5(b)
  (`O1N47ClosedAt`), N4.2 (`O1N47CoreAt`), N4.6 (`O1N47PersistAt`) and the approximants' a.s. regularity
  (`O1N47RegASAt`), bundled as `O1N47LimitAt`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The data on N4.1's vocabulary, and N4.1 discharged -/

/-- **N4.7's data on N4.1's landed vocabulary**: configuration map `o1cfgAt`, unit event `o1cfgEvent … 0`, non-strict
certified set `o1cfgGood … false`; the limit event, the regularity sets, the strict certified set and `η'` free. -/
def o1n47DataCfg (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ) :
    O1N47Data p K₀ where
  G := G
  cfgAt := o1cfgAt p D E c ann E0 a C₀ H
  Ev0 := fun σ β => o1cfgEvent G σ ARev b₂ β 0
  EvLim := EvLim
  Reg := Reg
  RegAS := RegAS
  Good := fun Λ κ => o1cfgGood K₀ ann p.ξ.1 c₁ Λ κ false
  GoodS := GoodS
  η' := η'

section Place

variable (p : Parameters) {D E : Rule p} {c : ℝ → ℝ} (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d))
  (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
  (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ)

/-- **N4.1, the event, discharged** (`o1cfg_event_placed`; the profile is positive). -/
theorem o1n47_placeEvent_cfg (hc : I11RescalingProfile p E c) :
    O1N47PlaceEventAt p D E c ARev pRev b₂
      (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η') :=
  fun σ _ β _ j _ z => o1cfg_event_placed p D E c ann E0 a C₀ H G ARev b₂ β σ j z
    (hc _ (zpow_pos (by norm_num) _)).1

/-- **N4.1, the certified set, discharged** (`o1cfg_good_placed_at` on the conull set where both rules satisfy
Weyl scaling and the length property; that set does not depend on `Λ, κ`). -/
theorem o1n47_placeGood_cfg (hD : PreStrong p D) (hE : PreStrong p E) (hc : I11RescalingProfile p E c) :
    O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂
      (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η') := by
  intro σ _ j _ z
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [hD.weyl (i11Law p) id hh.1.isLGFPlusCont, hD.length (i11Law p) id hh.1.isLGFPlusCont,
    hE.weyl (i11Law p) id hh.1.isLGFPlusCont, hE.length (i11Law p) id hh.1.isLGFPlusCont]
    with h hWD hLD hWE hLE
  intro Λ κ hy
  exact o1cfg_good_placed_at p D E c ann E0 a C₀ H c₁ K₀ G.v σ j z Λ κ h
    (hc _ (zpow_pos (by norm_num) _)).1 (fun f x y => hWD f x y) hLD (fun f x y => hWE f x y) hLE hy

/-- **N4.1 for N4.4, discharged** (`o1cfg_placementInput`, from O1-Place's bit measurability). -/
theorem o1n47_placeLim_cfg (hQ : 0 < Q p) (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) (hc : I11RescalingProfile p E c) (hann : ∀ i, 0 < (ann i).2)
    (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H) :
    O1LimPlacementInput p (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η').cfgAt
      {r | 0 < r} :=
  o1cfg_placementInput p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H {r | 0 < r} (fun _ hr => hr) hmeas

end Place

/-! ## §2. The assembly -/

/-- **The limit facts at one input** (N4.5(a), N4.5(b), N4.2, N4.6 and the approximants' a.s. regularity) on data. -/
def O1N47LimitAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) {K₀ : T18C7Consts}
    (T : O1N47Data p K₀) : Prop :=
  O1N47RegASAt p D E c ARev pRev b₂ T ∧ O1N47ClosedAt T ∧ O1N47LimRegAt p D E c ARev pRev b₂ T ∧
    O1N47CoreAt T ∧ O1N47PersistAt T

/-- **N4.7 at one input and one target on N4.1's vocabulary**: what remains after N4.1 is O1-Place's bit
measurability, the two measurability inputs and the limit facts. -/
theorem o1n47_at_cfg (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ) (hann : ∀ i, 0 < (ann i).2)
    (E0 : Finset (Space p.d)) (a C₀ H ARev pRev b₂ c₁ η : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
    (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ)
    (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H)
    (hL : O1N47LimitAt p D E c ARev pRev b₂
      (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η'))
    (hMc : O1N47CodedAt p D E c c₁ ARev pRev b₂
      (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η'))
    (hMe : O1N47EventMeasAt p D E c ARev pRev b₂
      (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η'))
    (hη : η' < η) : O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ :=
  o1n47_at hQ hDpre hE hEpre _
    (o1n47_placeEvent_cfg p ann E0 a C₀ H ARev pRev b₂ c₁ G EvLim Reg RegAS GoodS η' hc)
    (o1n47_placeGood_cfg p ann E0 a C₀ H ARev pRev b₂ c₁ G EvLim Reg RegAS GoodS η' hDpre hEpre hc)
    (o1n47_placeLim_cfg p ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η' hQ hD hDpre hE hEpre hc hann
      hmeas)
    hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2 hMc hMe hη

/-! ## §3. The named inputs for every input, and `o1n47_holds` -/

/-- **Named input (O1-Place's): the bits are measurable** — `O1AnnSuccNullMeasInput` (null-measurability of one
annulus success event, `S18/O1PlaceLim.lean`) for every canonical PreStrong `E`, profile `c` and positive annular
constants. -/
def O1N47AnnMeasInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {E : Rule p}, Canonical p E → PreStrong p E → ∀ c : ℝ → ℝ, I11RescalingProfile p E c →
    ∀ a C₀ H : ℝ, 0 < a → 0 < C₀ → 0 < H → O1AnnSuccNullMeasInput p E c a C₀ H

/-- **Named input (O1-Meas's): coded certificates** — `O1MeasCodedInput` (`S18/O1Meas.lean`) at every input of
field 4's O1 gate, every geometry, `σ ≥ σR`, capped level and centre. -/
def O1N47CodedInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts, ∀ G : O1SlackGeom p.d K₀,
    ∀ σ : ℤ, G.σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      O1MeasCodedInput p D E c c₁ K₀ G.v σ j z

/-- **Named input (new): marks ∩ scale is null-measurable** at every input of field 4's O1 gate, every geometry,
`σ ≥ σR`, `β > 0`, capped level and centre. -/
def O1N47EventMeasInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ K₀ : T18C7Consts, ∀ G : O1SlackGeom p.d K₀,
    ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      NullMeasurableSet (o1slackEvent p D E c ARev b₂ G σ β z j) (i11Law p)

/-- **Named input (N4.2, N4.5, N4.6): the limit facts.** For every input of field 4's O1 gate and every target
`η > 0`, there are a menu of annuli (positive radii), positive annular constants, a geometry, a limit event,
regularity sets for the limit and for the approximants, a strict certified set and `η' < η` with the limit facts
(`O1N47LimitAt`) on N4.1's vocabulary. -/
def O1N47LimitInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η →
      ∃ (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (G : O1SlackGeom p.d K₀)
        (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ),
        (∀ i, 0 < (ann i).2) ∧ 0 < a ∧ 0 < C₀ ∧ 0 < H ∧ η' < η ∧
        O1N47LimitAt p D E c ARev pRev b₂
          (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS GoodS η')

/-- **O1-N47: Lemma 13.28's uniformity assembled** — `O1BuildSlackInputAll` (the `∃ G` form, one geometry per
target) from the four named inputs, by the paper's contradiction argument (4159–4170): Lemma 13.27 on the relaxed
bad sets, N4.4's coupling with retained bits (proved), N4.1's placement (proved), and the limit facts. -/
theorem o1n47_holds (p : Parameters) (HA : O1N47AnnMeasInputAll p) (HC : O1N47CodedInputAll p)
    (HE : O1N47EventMeasInputAll p) (HL : O1N47LimitInputAll p) : O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨ann, E0, a, C₀, H, G, EvLim, Reg, RegAS, GoodS, η', hann, ha, hC₀, hH, hη', hL⟩ :=
    HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1n47_at_cfg p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H ARev pRev b₂ c₁ η G EvLim Reg RegAS GoodS η'
    (HA hQ hE hEpre c hc a C₀ H ha hC₀ hH) hL
    (fun σ hσ j hj z => HC hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G σ hσ j hj z)
    (fun σ hσ β hβ j hj z => HE hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ K₀ G σ hσ β hβ j hj z)
    hη'

/-- **Field 4's target `O1CertInputC7rS`** from the four named inputs (through `o1robust_target`). -/
theorem o1n47_target (p : Parameters) (HA : O1N47AnnMeasInputAll p) (HC : O1N47CodedInputAll p)
    (HE : O1N47EventMeasInputAll p) (HL : O1N47LimitInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1robust_target p (o1n47_holds p HA HC HE HL)

end PositiveQMetric

#print axioms PositiveQMetric.o1n47_placeEvent_cfg
#print axioms PositiveQMetric.o1n47_placeGood_cfg
#print axioms PositiveQMetric.o1n47_placeLim_cfg
#print axioms PositiveQMetric.o1n47_at_cfg
#print axioms PositiveQMetric.o1n47_holds
#print axioms PositiveQMetric.o1n47_target
