import PositiveQMetric.S18.O1N47Prefix
import PositiveQMetric.S18.O1LimCoupling
import PositiveQMetric.S18.O17Loc

/-!
# O1-N47: Lemma 13.28's uniformity, piece N4.7 — the assembly to `O1BuildSlackInput` (QAUDIT-9 §N, ruling Q72)

The paper's contradiction argument for the uniformity of Lemma 13.28 (4159–4170, by Prop. 13.11's compactness
route, 3335–3341), in the `∃ G` form of §N's correction N3.1 (`o1split3_slack_of_uniform` needs one geometry per
target `η`):

1. Lemma 13.27 (`o1unif_finite_prefix`, here on the relaxed bad sets, `o1n47_at_centres_plus`): if no menu entry
   `(n+1, 1/(n+1))` works at every capped level and centre, pick a bad level and centre for each entry;
2. **N4.4** (`o1lim_coupling_at`, PROVED): along the bad levels and centres, a subsequence, copies `X k` of the
   field and a limit configuration `Y`, with `Y = (θ·D∞(g), E∞(g), bits)` for canonical PreStrong `D∞, E∞` and
   `O1CfgConv` of the approximants' configurations to `Y` almost surely (the bits retained, §N's N3.2);
3. **N4.5(a)**: the limit is regular with probability `≥ 1 − η'`;
4. **N4.5(b)**: if the approximants meet the unit event infinitely often, the limit meets the relaxed event;
5. **N4.2**: the construction on the limit (a canonical pair with the approximants' success set) gives a strict
   unit certificate at some `(Λ, κ)`;
6. **N4.6**: the strict limit certificate persists to all late approximants (non-strict, other `Λ', κ' > 0`);
7. **N4.1**: placement — the level's marks ∩ scale is carried to the unit event, and a unit certificate of the
   configuration certifies the realization (`o1slackGood`);
8. the realizations that eventually avoid the bad sets have probability `≥ 1 − η' > 1 − η`: a contradiction.

## The named inputs (`O1N47Data` and the Props on it)

This file is abstract in the configuration vocabulary: the configuration map, the unit events, the regularity sets
and the unit certified sets are the fields of `O1N47Data`. `O1Cfg`, `O1CfgConv`, `o1limSmul` and
`O1LimPlacementInput` are the landed ones (`S18/O1LimCfg.lean`, `S18/O1LimCoupling.lean`). `S18/O1N47Cfg.lean`
instantiates the data with N4.1's landed vocabulary (`o1cfgAt`, `o1cfgEvent … 0`, `o1cfgGood … false`,
`S18/O1Place.lean`) and discharges the three N4.1 inputs; the limit event, the regularity sets and the strict
certified set stay free there (the persistence worker certifies the limit with `O1PersCert`, not with
`o1cfgGood … true`). The named inputs, each in §N's shape (with the extra premises that are available at the point
of use, which only weakens them; §4 proves that §N's exact shapes imply them):

| name | §N piece | content |
|---|---|---|
| `O1N47PlaceEventAt` | N4.1 (`o1cfg_event_placed`) | a.s., marks ∩ scale at the level ⇒ unit event `Ev0 σ β` |
| `O1N47PlaceGoodAt` | N4.1 (`o1cfg_good_placed_at`) | a.s., for all `Λ κ`, unit certificate ⇒ `o1slackGood` |
| `O1LimPlacementInput p cfgAt {r \| 0 < r}` | N4.1 for N4.4 | landed name (`O1PlaceLim.lean` proves it modulo bit measurability) |
| `O1N47RegASAt` | N4.6's `hreg` | a.s., the configuration at the level lies in `RegAS σ β` |
| `O1N47ClosedAt` | N4.5(b) | closedness of marks ∩ scale under `O1CfgConv` (relaxed) |
| `O1N47LimRegAt` | N4.5(a) | the coupling's limit is in `Reg σ β` with probability `≥ 1 − η'` |
| `O1N47CoreAt` | N4.2 (`o1cfg_core`) | every `y ∈ EvLim σ β ∩ Reg σ β` has a strict unit certificate |
| `O1N47PersistAt` | N4.6 (`o1lim_persist`) | strict limit certificate ⇒ eventually non-strict certificates |
| `O1N47CodedAt` | measurability (`O1MeasCodedInput`) | O1-Meas's coded input at every capped level and centre |
| `O1N47EventMeasAt` | measurability (new) | marks ∩ scale (`o1slackEvent`) is null-measurable |

`O1N47EventMeasAt` is not in §N's list: Lemma 13.27's finite prefix needs the bad sets null-measurable, and the
bad set is marks ∩ scale minus the certified set; O1-Meas covers only the certified set. It cannot be dropped in
the abstract argument: with a non-measurable event of full outer and full inner-complement measure, copies of the
field may avoid it surely while its outer measure is `1` (report `planning/reports/O1-N47.md`, §5).

`o1n47_at_exact` is the chain exactly as §N writes it (`o1unif_at_centres`), usable if the exact bad sets are ever
shown null-measurable (`O1UnifMeasAt`).

## Main results

* `o1n47_extract` — N4.4 + N4.5 + N4.2 + N4.6 + N4.1 give `O1UnifExtractCentresAt … η G σ β` for every `η > η'`;
* `o1n47_at` — with the measurability inputs, `O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀`;
* `o1n47_holds_data : O1N47InputAll p → O1BuildSlackInputAll p`, and `o1n47_target_data` to field 4's
  `O1CertInputC7rS` (through `o1robust_target`). The packet's `o1n47_holds` is the instantiated form
  (`S18/O1N47Cfg.lean`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The data and the named inputs -/

/-- **The data of the uniformity argument at one input and one target**, chosen in §N's order (`η'` first, then the
regularity parameters, then the geometry `G` and the relaxation): the geometry, the configuration map (N4.1's
`o1cfgAt p D E c ann E0 a C₀ H`), the unit event at relaxation `0` (`o1cfgEvent G σ ARev b₂ β 0`) and at the limit's
relaxation (`o1cfgEvent G σ ARev b₂ β ϑ`), the limit's regularity (`o1cfgReg …`) and the approximants' almost-sure
regularity (`o1cfgRegAS …`), the unit certified sets, non-strict (`o1cfgGood K₀ ann ξ c₁ Λ κ false`) and strict
(`… true` in §N; any persistable form, e.g. O1-Pers's `O1PersCert`), and the limit's failure budget `η'`. -/
structure O1N47Data (p : Parameters) (K₀ : T18C7Consts) where
  G : O1SlackGeom p.d K₀
  cfgAt : ℝ → Space p.d → Distribution p.d → O1Cfg p.d
  Ev0 : ℤ → ℝ → Set (O1Cfg p.d)
  EvLim : ℤ → ℝ → Set (O1Cfg p.d)
  Reg : ℤ → ℝ → Set (O1Cfg p.d)
  RegAS : ℤ → ℝ → Set (O1Cfg p.d)
  Good : ℝ → ℝ → Set (O1Cfg p.d)
  GoodS : ℝ → ℝ → Set (O1Cfg p.d)
  η' : ℝ

variable {p : Parameters} {K₀ : T18C7Consts}

/-- The configuration of the realization `h` at capped level `j`, shift `σ` and centre `z`: placed at
`(z + v (j+σ), 64^(j+σ))`, as in `o1slackGood` and §N's N4.4. -/
def O1N47Data.cfg (T : O1N47Data p K₀) (σ j : ℤ) (z : Space p.d) (h : Distribution p.d) : O1Cfg p.d :=
  T.cfgAt ((64 : ℝ) ^ (j + σ)) (z + T.G.v (j + σ)) h

/-- **N4.1, the event** (§N's `o1cfg_event_placed`): almost surely, marks ∩ scale at the level is carried to the
unit event at relaxation `0`. -/
def O1N47PlaceEventAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ)
    (T : O1N47Data p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    ∀ᵐ h ∂i11Law p, h ∈ o1slackEvent p D E c ARev b₂ T.G σ β z j → T.cfg σ j z h ∈ T.Ev0 σ β

/-- **N4.1, the certified set** (§N's `o1cfg_good_placed`, in the form of O1-Place's `o1cfg_good_placed_at`, whose
almost-sure set — Weyl scaling and the length property of both rules — does not depend on `Λ, κ`): almost surely,
for all `Λ, κ`, a unit certificate of the configuration certifies the realization at the level. -/
def O1N47PlaceGoodAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    (T : O1N47Data p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    ∀ᵐ h ∂i11Law p, ∀ Λ κ : ℝ, T.cfg σ j z h ∈ T.Good Λ κ → h ∈ o1slackGood p D E c c₁ K₀ T.G.v σ j z Λ κ

/-- **The approximants' almost-sure regularity** (§N's `hreg : ∀ᶠ k, y k ∈ o1cfgRegAS …` of N4.6): at every capped
level and centre, almost surely the configuration lies in `RegAS σ β`. -/
def O1N47RegASAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (T : O1N47Data p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    ∀ᵐ h ∂i11Law p, T.cfg σ j z h ∈ T.RegAS σ β

/-- **N4.5(b), marks and scale are closed** (4111–4128): if the approximants meet the unit event infinitely often
and converge (`O1CfgConv`), the limit meets the relaxed event. (Weakened by the premises available at the point of
use: the approximants are in `RegAS`, the limit in `Reg`.) -/
def O1N47ClosedAt (T : O1N47Data p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d),
    O1CfgConv y yinf → (∀ k, y k ∈ T.RegAS σ β) → yinf ∈ T.Reg σ β →
    (∃ᶠ k in atTop, y k ∈ T.Ev0 σ β) → yinf ∈ T.EvLim σ β

/-- **N4.5(a), the limit is regular with probability `≥ 1 − η'`**: for every coupling of the shape N4.4 produces
(`o1lim_coupling_at`) along capped levels `js k` and centres `zs k` at shift `σ` — copies `X k` of the field, a field
`g` of law `i11Law`, canonical PreStrong `D∞, E∞`, `θ > 0`, and almost surely `Y = (θ·D∞(g), E∞(g), bits)` with
`O1CfgConv` of the approximants' configurations to `Y` — the limit lies in `Reg σ β` with probability
`≥ 1 − η'` (§N: Fatou on the bits for the annular density, `S15.allArm_passage` for the successes, `O1FamilyInputAll`
at `(D∞, E∞)` for the inverse modulus and the fixed pairs). -/
def O1N47LimRegAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (T : O1N47Data p K₀) :
    Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β →
  ∀ (js : ℕ → ℤ) (zs : ℕ → Space p.d), (∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) →
  ∀ (Dinf Einf : Rule p), Canonical p Dinf → PreStrong p Dinf → Canonical p Einf → PreStrong p Einf →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω),
    letI := mΩ
    ∀ (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (X : ℕ → Ω → Distribution p.d) (g : Ω → Distribution p.d) (Y : Ω → O1Cfg p.d) (θ : ℝ),
      (∀ k, Measurable (X k)) → (∀ k, P.map (X k) = i11Law p) → Measurable g → P.map g = i11Law p →
      0 < θ →
      (∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
        O1CfgConv (fun k => T.cfg σ (js k) (zs k) (X k ω)) (Y ω)) →
      ENNReal.ofReal (1 - T.η') ≤ P {ω | Y ω ∈ T.Reg σ β}

/-- **N4.2, the construction in configuration form** (§N's `o1cfg_core`; deterministic, any configuration, its own
success bits prescribed): every configuration in the relaxed unit event and the regularity set has a strict unit
certificate at some `Λ, κ > 0`. -/
def O1N47CoreAt (T : O1N47Data p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ y ∈ T.EvLim σ β ∩ T.Reg σ β,
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ y ∈ T.GoodS Λ κ

/-- **N4.6, persistence** (§N's `o1lim_persist`, Lemma 13.25): a strict unit certificate of the limit gives
non-strict unit certificates of all late approximants (at some `Λ', κ' > 0`; §N: `Λ' = Λ`, `κ' = κ/2`). (Weakened by
the premises available at the point of use: the limit is in `EvLim` and `Reg`.) -/
def O1N47PersistAt (T : O1N47Data p K₀) : Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d) (Λ κ : ℝ),
    O1CfgConv y yinf → (∀ᶠ k in atTop, y k ∈ T.RegAS σ β) → yinf ∈ T.Reg σ β → yinf ∈ T.EvLim σ β →
    0 < Λ → 0 < κ → yinf ∈ T.GoodS Λ κ →
    ∃ Λ' κ' : ℝ, 0 < Λ' ∧ 0 < κ' ∧ ∀ᶠ k in atTop, y k ∈ T.Good Λ' κ'

/-- **Measurability, the certified set**: O1-Meas's coded input (`O1MeasCodedInput`: countable certificate codes,
complete for strict relaxations, with null-measurable insertion events) at every capped level and centre. -/
def O1N47CodedAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ) (T : O1N47Data p K₀) :
    Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    O1MeasCodedInput p D E c c₁ K₀ T.G.v σ j z

/-- **Measurability, the event**: marks ∩ scale (`o1slackEvent`) is null-measurable at every capped level and
centre. (Lemma 13.27's working events are measurable in the paper; the marks are a union over the trial centres of a
compact box, the scale event an intersection over the points of the boxes.) -/
def O1N47EventMeasAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (T : O1N47Data p K₀) :
    Prop :=
  ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    NullMeasurableSet (o1slackEvent p D E c ARev b₂ T.G σ β z j) (i11Law p)

/-! ## §2. The extraction (steps 2–8) -/

/-- **N4.7, the sequential hypothesis**: N4.4 (proved), N4.5, N4.2, N4.6 and N4.1 give Lemma 13.27's sequential
hypothesis along capped levels and centres, `O1UnifExtractCentresAt … η G σ β`, for every `η > η'`. -/
theorem o1n47_extract (hQ : 0 < Q p) {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    (T : O1N47Data p K₀)
    (hPE : O1N47PlaceEventAt p D E c ARev pRev b₂ T)
    (hPG : O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂ T)
    (hPL : O1LimPlacementInput p T.cfgAt {r | 0 < r})
    (hRA : O1N47RegASAt p D E c ARev pRev b₂ T)
    (hCl : O1N47ClosedAt T) (hLR : O1N47LimRegAt p D E c ARev pRev b₂ T)
    (hCo : O1N47CoreAt T) (hPe : O1N47PersistAt T)
    (hη : T.η' < η) (hη1 : η < 1) :
    ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → O1UnifExtractCentresAt p D E c c₁ ARev pRev b₂ η T.G σ β := by
  intro σ hσ β hβ js zs hjs
  obtain ⟨φ, hφ, Dinf, Einf, hDc, hDp, hEc, hEp, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hgm, hgl, hθ, hae⟩ :=
    o1lim_coupling_at p hQ T.cfgAt {r | 0 < r} hPL (fun k => (64 : ℝ) ^ (js k + σ))
      (fun k => show (0 : ℝ) < (64 : ℝ) ^ (js k + σ) from zpow_pos (by norm_num) _)
      (fun k => zs k + T.G.v (js k + σ))
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, ?_⟩
  -- N4.5(a): the limit is regular with probability `≥ 1 − η'`
  have hreg : ENNReal.ofReal (1 - T.η') ≤ P {ω | Y ω ∈ T.Reg σ β} :=
    hLR σ hσ β hβ (fun k => js (φ k)) (fun k => zs (φ k)) (fun k => hjs (φ k)) Dinf Einf hDc hDp hEc hEp
      Ω mΩ P hP X g Y θ hX hXl hgm hgl hθ hae
  -- the placement facts and the approximants' regularity, at every copy, on one conull set
  have hfacts : ∀ᵐ ω ∂P, ∀ k,
      (X k ω ∈ o1slackEvent p D E c ARev b₂ T.G σ β (zs (φ k)) (js (φ k)) →
        T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Ev0 σ β) ∧
      (∀ Λ κ : ℝ, T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Good Λ κ →
        X k ω ∈ o1slackGood p D E c c₁ K₀ T.G.v σ (js (φ k)) (zs (φ k)) Λ κ) ∧
      T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.RegAS σ β := by
    refine ae_all_iff.2 fun k => ?_
    have h1 := hPE σ hσ β hβ (js (φ k)) (hjs (φ k)) (zs (φ k))
    have h2 := hPG σ hσ (js (φ k)) (hjs (φ k)) (zs (φ k))
    have h3 := hRA σ hσ β hβ (js (φ k)) (hjs (φ k)) (zs (φ k))
    rw [← hXl k] at h1 h2 h3
    have h4 := ae_of_ae_map (hX k).aemeasurable ((h1.and h2).and h3)
    exact h4.mono fun ω hω => ⟨hω.1.1, hω.1.2, hω.2⟩
  -- the key inclusion: a regular limit makes the copies avoid the bad sets eventually
  have hsub : {ω | Y ω ∈ T.Reg σ β} ∩ {ω | ((Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
        O1CfgConv (fun k => T.cfg σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω)) ∧
        ∀ k, (X k ω ∈ o1slackEvent p D E c ARev b₂ T.G σ β (zs (φ k)) (js (φ k)) →
          T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Ev0 σ β) ∧
        (∀ Λ κ : ℝ, T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Good Λ κ →
          X k ω ∈ o1slackGood p D E c c₁ K₀ T.G.v σ (js (φ k)) (zs (φ k)) Λ κ) ∧
        T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.RegAS σ β} ⊆
      {ω | ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ ∃ K : ℕ, ∀ k ≥ K,
        X k ω ∉ o1unifBad p D E c c₁ ARev b₂ T.G σ β (zs (φ k)) (js (φ k)) Λ κ} := by
    rintro ω ⟨hY, ⟨-, -, hconv⟩, hF⟩
    by_cases hfreq : ∃ᶠ k in atTop, X k ω ∈ o1slackEvent p D E c ARev b₂ T.G σ β (zs (φ k)) (js (φ k))
    · -- marks ∩ scale infinitely often: the limit meets the relaxed event, is certified, and persists
      have hfreq0 : ∃ᶠ k in atTop, T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Ev0 σ β :=
        hfreq.mono fun k hk => (hF k).1 hk
      have hlim : Y ω ∈ T.EvLim σ β := hCl σ hσ β hβ _ _ hconv (fun k => (hF k).2.2) hY hfreq0
      obtain ⟨Λ, κ, hΛ, hκ, hS⟩ := hCo σ hσ β hβ (Y ω) ⟨hlim, hY⟩
      obtain ⟨Λ', κ', hΛ', hκ', hev⟩ := hPe σ hσ β hβ _ _ Λ κ hconv
        (Eventually.of_forall fun k => (hF k).2.2) hY hlim hΛ hκ hS
      obtain ⟨K, hK⟩ := eventually_atTop.1 hev
      refine ⟨Λ', κ', hΛ', hκ', K, fun k hk hbad => ?_⟩
      obtain ⟨-, hng⟩ := hbad
      exact hng ((hF k).2.1 Λ' κ' (hK k hk))
    · -- marks ∩ scale only finitely often: the copies eventually leave the event
      rw [not_frequently] at hfreq
      obtain ⟨K, hK⟩ := eventually_atTop.1 hfreq
      refine ⟨1, 1, one_pos, one_pos, K, fun k hk hbad => ?_⟩
      obtain ⟨hev, -⟩ := hbad
      exact hK k hk hev
  -- the probability bound
  have hconull : P {ω | ((Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
        O1CfgConv (fun k => T.cfg σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω)) ∧
        ∀ k, (X k ω ∈ o1slackEvent p D E c ARev b₂ T.G σ β (zs (φ k)) (js (φ k)) →
          T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Ev0 σ β) ∧
        (∀ Λ κ : ℝ, T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.Good Λ κ →
          X k ω ∈ o1slackGood p D E c c₁ K₀ T.G.v σ (js (φ k)) (zs (φ k)) Λ κ) ∧
        T.cfg σ (js (φ k)) (zs (φ k)) (X k ω) ∈ T.RegAS σ β}ᶜ = 0 :=
    ae_iff.1 (hae.and hfacts)
  have hlt : ENNReal.ofReal (1 - η) < ENNReal.ofReal (1 - T.η') :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  calc ENNReal.ofReal (1 - η) < ENNReal.ofReal (1 - T.η') := hlt
    _ ≤ P {ω | Y ω ∈ T.Reg σ β} := hreg
    _ = P ({ω | Y ω ∈ T.Reg σ β} ∩ _) := (measure_inter_conull hconull).symm
    _ ≤ _ := measure_mono hsub

/-! ## §3. The assembly -/

/-- A target `η ≥ 1` is met by any geometry (probabilities are at most `1`). -/
theorem o1n47_uniform_of_one_le {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    (G : O1SlackGeom p.d K₀) (hη : 1 ≤ η) : O1UniformAt p D E c c₁ ARev pRev b₂ η G := by
  have := s19_normLGFLaw_prob p
  intro σ _ β _
  refine ⟨1, 1, one_pos, one_pos, fun j _ z => ?_⟩
  calc i11Law p _ ≤ 1 := prob_le_one
    _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hη

/-- **N4.7 at one input and one target `η`**: the named inputs on the data give `O1BuildSlackInput` at `η`
(`O1UnifExtractCentresAt` by `o1n47_extract`, then Lemma 13.27 on the relaxed bad sets, `o1n47_buildSlack_of_extract`).
-/
theorem o1n47_at (hQ : 0 < Q p) {D E : Rule p} (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ} (T : O1N47Data p K₀)
    (hPE : O1N47PlaceEventAt p D E c ARev pRev b₂ T)
    (hPG : O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂ T)
    (hPL : O1LimPlacementInput p T.cfgAt {r | 0 < r})
    (hRA : O1N47RegASAt p D E c ARev pRev b₂ T)
    (hCl : O1N47ClosedAt T) (hLR : O1N47LimRegAt p D E c ARev pRev b₂ T)
    (hCo : O1N47CoreAt T) (hPe : O1N47PersistAt T)
    (hMc : O1N47CodedAt p D E c c₁ ARev pRev b₂ T) (hMe : O1N47EventMeasAt p D E c ARev pRev b₂ T)
    (hη : T.η' < η) : O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ := by
  rcases lt_or_ge η 1 with hη1 | hη1
  · refine o1n47_buildSlack_of_extract T.G (fun σ hσ β hβ j hj z n => ?_)
      (o1n47_extract hQ T hPE hPG hPL hRA hCl hLR hCo hPe hη hη1)
    exact o1n47Bad_nullMeasurable p hDpre hEpre (o17loc_canonical_mbb p hQ hE) c c₁ ARev b₂ T.G σ β z j _ _
      (hMe σ hσ β hβ j hj z) (hMc σ hσ j hj z)
  · exact o1split3_slack_of_uniform T.G (o1n47_uniform_of_one_le T.G hη1)

/-- **The chain as §N writes it** (`O1UnifExtractCentresAt` → `o1unif_at_centres` → `o1split3_slack_of_uniform`),
for use if the exact bad sets are ever shown null-measurable at every `(Λ, κ)` (`O1UnifMeasAt`; O1-Meas reaches only
the strict relaxation, which is why `o1n47_at` runs the prefix on `G⁺`). -/
theorem o1n47_at_exact (hQ : 0 < Q p) {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    (T : O1N47Data p K₀)
    (hPE : O1N47PlaceEventAt p D E c ARev pRev b₂ T)
    (hPG : O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂ T)
    (hPL : O1LimPlacementInput p T.cfgAt {r | 0 < r})
    (hRA : O1N47RegASAt p D E c ARev pRev b₂ T)
    (hCl : O1N47ClosedAt T) (hLR : O1N47LimRegAt p D E c ARev pRev b₂ T)
    (hCo : O1N47CoreAt T) (hPe : O1N47PersistAt T)
    (hM : O1UnifMeasAt p D E c c₁ ARev pRev b₂ T.G)
    (hη : T.η' < η) : O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ := by
  rcases lt_or_ge η 1 with hη1 | hη1
  · exact o1split3_slack_of_uniform T.G
      (o1unif_at_centres T.G hM (o1n47_extract hQ T hPE hPG hPL hRA hCl hLR hCo hPe hη hη1))
  · exact o1split3_slack_of_uniform T.G (o1n47_uniform_of_one_le T.G hη1)

/-- **The named inputs at one input and one target**: data with `η' < η` satisfying the ten named Props. -/
def O1N47InputAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ) (K₀ : T18C7Consts) :
    Prop :=
  ∃ T : O1N47Data p K₀, T.η' < η ∧
    O1N47PlaceEventAt p D E c ARev pRev b₂ T ∧ O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂ T ∧
    O1LimPlacementInput p T.cfgAt {r | 0 < r} ∧ O1N47RegASAt p D E c ARev pRev b₂ T ∧
    O1N47ClosedAt T ∧ O1N47LimRegAt p D E c ARev pRev b₂ T ∧ O1N47CoreAt T ∧ O1N47PersistAt T ∧
    O1N47CodedAt p D E c c₁ ARev pRev b₂ T ∧ O1N47EventMeasAt p D E c ARev pRev b₂ T

/-- **The named inputs for every input of field 4's O1 gate and every target `η > 0`.** -/
def O1N47InputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η → O1N47InputAt p D E c c₁ ARev pRev b₂ η K₀

/-- **O1-N47: Lemma 13.28's uniformity assembled — `O1BuildSlackInputAll` from the named inputs** (the paper's
contradiction argument, 4159–4170, with N4.4 and Lemma 13.27 proved). -/
theorem o1n47_holds_data (p : Parameters) (H : O1N47InputAll p) : O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨T, hη', hPE, hPG, hPL, hRA, hCl, hLR, hCo, hPe, hMc, hMe⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1n47_at hQ hDpre hE hEpre T hPE hPG hPL hRA hCl hLR hCo hPe hMc hMe hη'

/-- **Field 4's target `O1CertInputC7rS`** from the named inputs (through `o1robust_target`). -/
theorem o1n47_target_data (p : Parameters) (H : O1N47InputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1robust_target p (o1n47_holds_data p H)

/-! ## §4. §N's exact shapes imply the named inputs

The named inputs carry extra premises (those available where they are used) and, for N4.6, an existential output.
§N's own statements, with its quantifiers, imply them. -/

/-- **N4.5(b) in §N's shape** (`(∃ᶠ k, y k ∈ o1cfgEvent … 0) → O1CfgConv y y∞ → y∞ ∈ o1cfgEvent … ϑ`) gives
`O1N47ClosedAt`. -/
theorem o1n47_closed_of (T : O1N47Data p K₀)
    (H : ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d),
      (∃ᶠ k in atTop, y k ∈ T.Ev0 σ β) → O1CfgConv y yinf → yinf ∈ T.EvLim σ β) :
    O1N47ClosedAt T :=
  fun σ hσ β hβ y yinf hconv _ _ hfreq => H σ hσ β hβ y yinf hfreq hconv

/-- **N4.6 in §N's shape** (`o1lim_persist`: `O1CfgConv y y∞ → (∀ᶠ k, y k ∈ RegAS) → y∞ ∈ o1cfgGood … Λ κ true →
∀ᶠ k, y k ∈ o1cfgGood … Λ (κ/2) false`) gives `O1N47PersistAt`. -/
theorem o1n47_persist_of (T : O1N47Data p K₀)
    (H : ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d) (Λ κ : ℝ),
      O1CfgConv y yinf → (∀ᶠ k in atTop, y k ∈ T.RegAS σ β) → yinf ∈ T.GoodS Λ κ →
      ∀ᶠ k in atTop, y k ∈ T.Good Λ (κ / 2)) :
    O1N47PersistAt T :=
  fun σ hσ β hβ y yinf Λ κ hconv hreg _ _ hΛ hκ hcert =>
    ⟨Λ, κ / 2, hΛ, half_pos hκ, H σ hσ β hβ y yinf Λ κ hconv hreg hcert⟩

/-- **N4.1's certified-set placement in §N's per-`(Λ, κ)` shape suffices when the almost-sure set is uniform**: if
one conull set of realizations carries the deterministic placement step for all `Λ, κ` (as O1-Place's
`o1cfg_good_placed_at` does, from Weyl scaling and the length property), `O1N47PlaceGoodAt` holds. -/
theorem o1n47_placeGood_of {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ} (T : O1N47Data p K₀)
    (S : Set (Distribution p.d)) (hS : ∀ᵐ h ∂i11Law p, h ∈ S)
    (H : ∀ σ : ℤ, T.G.σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      ∀ h ∈ S, ∀ Λ κ : ℝ, T.cfg σ j z h ∈ T.Good Λ κ → h ∈ o1slackGood p D E c c₁ K₀ T.G.v σ j z Λ κ) :
    O1N47PlaceGoodAt p D E c c₁ ARev pRev b₂ T :=
  fun σ hσ j hj z => hS.mono fun h hh => H σ hσ j hj z h hh

end PositiveQMetric

#print axioms PositiveQMetric.o1n47_extract
#print axioms PositiveQMetric.o1n47_uniform_of_one_le
#print axioms PositiveQMetric.o1n47_at
#print axioms PositiveQMetric.o1n47_at_exact
#print axioms PositiveQMetric.o1n47_holds_data
#print axioms PositiveQMetric.o1n47_target_data
#print axioms PositiveQMetric.o1n47_closed_of
#print axioms PositiveQMetric.o1n47_persist_of
#print axioms PositiveQMetric.o1n47_placeGood_of
