import PositiveQMetric.S18.T18F4Obligations
import PositiveQMetric.S18.T18O3F4

/-!
# G4-Gate: field 4's gate statement (the obligation list with every prover correction folded in)

`T18F4ObligationsG p` is R8-F4Final's recount (`T18F4Obligations`, `T18F4O16`, `S18SpanClauseNullMeas`;
`S18/T18F4Obligations.lean`, f9383e2bc) with the provers' corrections folded in and the proved
obligations discharged inside the proof, so that its fields are exactly the open obligations:

* **(a) O2** (O2-F4, 2453f3065): the arm environment is O2-F4's weakest correct form
  `T18O2ArmEnvW` (two lower bounds in the collar's internal metric; `T18ArmEnvG`), at `ρc < 1/4`
  (R8's constants), with the environment's constants `Hm αm ℓm` returned for a prescribed collector
  level `ρc` and clock ceiling `ℓp`, for every constant record agreeing with them (`T18F4O2G`). The
  arms' clock ceiling and second modulus come from the path (`T18PathArmClauseG`).
* **(b)/(g) O3** (O3-F4, 838452409): the working predicate is O3-F4's `t18o3_WorkR5W` (the event, the
  corrected environment, the label crossing; `t18WorkG`), local on `ann z (a_f 64^j/128)
  (64(4√d+1)·64^j)`: **proved** (`t18g_o3`, from `t18o3_WorkR5W_locality_canonical`), not a field.
* **(c) O5** (O5-F4, da861dfcf): the harms input `T18HarmsInputG` asks eligibility only at contacts
  whose gap starts beyond the outer level, with the path ending beyond it (`t18c5_harmsR`'s
  hypotheses), from the corrected environment and the path arm clause (`T18F4O5G`).
* **(d) O1** (O1-L1328 F2/F3): Lemma 13.28 at one failure level `η` and one threshold `b₂`, with the
  constants fixed before it (`T18GPreAgree`: all but Prop. 13.19's outputs `b'`, `rG`) (`T18F4O1G`).
* **(e) O9**: R8's density form (`T18F4O9`), unchanged.
* **(f) O14's `hfinae`**: kept in O16's assembly (connectedness of the open cubical shell not proved).

The builder objects of O11–O13 are R8's, with `t18WorkR5` → `t18WorkG` and the path arm clause as a
builder premise. The proved obligations O3 (`t18g_o3`), O6, O7, O8, O10, O14 (R8's `t18F4_o*`) are
filled in by `T18F4ObligationsG.recount`.

**Probe findings recorded here** (§P): `t18g_eligible_mem_K`, `t18g_eligible_band` (every eligible arm
of a C5 datum starts and ends in its collar body `θ.K ⊆` band `⊆ {ρ ≤ b_f r}`, `b_f < 1/2`) and
`t18g_coreContact_not_eligible` (no entrance contact of the survivor core's contact ball
`s18CBall z (gm r)`, `gm ≥ 1/2`, is ever the start of an eligible pair): the landed core's `heligD`
(contact ball of radius `gm·r ≥ 2r`) cannot be fed by C5 certificates — see the report G4-Gate.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section
set_option linter.unusedVariables false

/-! ## §0. Bridges to O2-F4's and O3-F4's constant and contract copies -/

/-- R8's constants as O2-F4's copy (`b_f < 1/2` weakened to `b_f < 1`). -/
def t18gToO2 (K : T18C5Consts) : T18O2C5Consts :=
  ⟨K.a_f, K.b_f, K.ρc, K.Hm, K.αm, K.βm, K.ℓm, K.ℓp, K.a', K.b', K.A', K.rI, K.rG, K.Λ', K.wm,
    K.h_af, ⟨K.h_band.1, K.h_band.2.1, K.h_band.2.2.trans (by norm_num)⟩, K.h_mod, K.h_clk,
    K.h_thr, K.h_span, K.h_wm⟩

/-- R8's constants as O3-F4's copy (`b_f < 1/2` weakened to `b_f < 1`). -/
def t18gToO3 (K : T18C5Consts) : t18o3_C5Consts :=
  ⟨K.a_f, K.b_f, K.ρc, K.Hm, K.αm, K.βm, K.ℓm, K.ℓp, K.a', K.b', K.A', K.rI, K.rG, K.Λ', K.wm,
    K.h_af, ⟨K.h_band.1, K.h_band.2.1, K.h_band.2.2.trans (by norm_num)⟩, K.h_mod, K.h_clk,
    K.h_thr, K.h_span, K.h_wm⟩

/-- The two bridges agree (`rfl`): O3-F4's environment constants are O2-F4's. -/
theorem t18g_toO2_eq (K : T18C5Consts) : t18o3_toO2 (t18gToO3 K) = t18gToO2 K := rfl

/-- **R8's C5 contract gives O3-F4's copy** (forget `hWB`, `hother`, `hbuff`; the code classes agree
by `rfl`). -/
theorem t18g_ctr_toO3 {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts} {θ : T18PDc3bArmData d}
    {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ : ℝ}
    (h : T18C5Ctr ξ c K θ z r fL UL c₁) : t18o3_C5Ctr ξ c (t18gToO3 K) θ z r fL UL c₁ where
  adm := h.adm
  armAdm := h.armAdm
  band := h.band
  hf := h.hf
  hU := h.hU
  hc1 := h.hc1
  hw := h.hw
  hsupp := h.hsupp
  hK := h.hK
  hA0 := h.hA0
  hA1 := h.hA1
  hcollar := h.hcollar
  hdisj := h.hdisj
  hEl := h.hEl
  ha := h.ha
  hb := h.hb
  hA := h.hA
  hrI := h.hrI
  hrG := h.hrG

/-! ## §1. The corrected arm environment and working predicate (corrections (a), (b), (g)) -/

/-- **The label's arm environment, gate form** (correction (a); O2-F4's `T18O2ArmEnvW` at R8's
constants): in the internal metric of the closed collar `{ρc r ≤ ρ(· − z) ≤ 2ρc r}` of the field
recentred on `∂B(z, r)`, (i′) the pairwise lower barrier `D[col](a, b) ≥ ℓp c r (‖a − b‖/(Hm r))^{1/αm}`
and (ii′) the crossing lower bound `D[col] ≥ ℓm c r` from the collector level to the outer level.
Both are lower bounds, so singular points do not break them; both are local. -/
def T18ArmEnvG (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C5Consts) (z : Space p.d)
    (r : ℝ) (h : Distribution p.d) : Prop :=
  T18O2ArmEnvW p D c (t18gToO2 K) z r h

/-- **Field 4's working predicate, gate form** (corrections (b), (g)): O3-F4's `t18o3_WorkR5W` —
R4-a's working event one level up, the corrected environment `T18ArmEnvG`, and the label's lower
crossing in its unit. -/
def t18WorkG (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ) (K : T18C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) : Distribution p.d → Space p.d → ℤ → Prop :=
  t18o3_WorkR5W p D E c aH (t18gToO3 K) Θ

/-- Unfolding of `t18WorkG`. -/
theorem t18WorkG_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ) (K : T18C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    t18WorkG p D E c aH K Θ h z j ↔
      (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k) ∧
        T18ArmEnvG p D c K z ((64 : ℝ) ^ (j + 1)) h) ∧
      MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h) := Iff.rfl

/-- The gate's working predicate refines R4-a's working event one level up. -/
theorem t18WorkG_pdc3bWork (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ)
    (K : T18C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) (hw : t18WorkG p D E c aH K Θ h z j) :
    t18pdc3bWork p D E Θ h z (j + 1) :=
  let ⟨k, hk, _⟩ := hw.1
  ⟨k, hk⟩

/-- The gate's working predicate carries the label's lower crossing. -/
theorem t18WorkG_crossing (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ)
    (K : T18C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) (hw : t18WorkG p D E c aH K Θ h z j) :
    MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
      (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h) := hw.2

/-! ## §2. O3, repaired (O3-F4) — proved -/

/-- **O3, gate form** (corrections (b), (g); O3-F4's repaired locality): the gate's working predicate
is local on `ann z (a_f 64^j / 128) (64(4√d+1) 64^j)` for canonical pre-strong rules and
contract-satisfying label data. -/
def T18F4O3G (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ) (aH : ℝ) (K : T18C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
    (∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) →
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (4 * Real.sqrt p.d + 1)) (t18WorkG p D E c aH K Θ)

/-- **O3 is proved** (O3-F4's `t18o3_WorkR5W_locality_canonical` through the bridges). -/
theorem t18g_o3 (p : Parameters) : T18F4O3G p := by
  intro hQ D E hD hDpre hE hEpre c aH K Θ hΘ
  exact t18o3_WorkR5W_locality_canonical p hQ hD hDpre hE hEpre c aH (t18gToO3 K) Θ
    (fun z J k => t18g_ctr_toO3 (hΘ z J k))

/-- The locality constants meet O4's hypotheses `0 < a < 1 < b`. -/
theorem t18g_o3_consts (p : Parameters) (K : T18C5Consts) :
    0 < K.a_f / 128 ∧ K.a_f / 128 < 1 ∧ 1 < 64 * (4 * Real.sqrt p.d + 1) := by
  have h1 := K.h_af
  have h2 := K.h_band
  have hs : 0 ≤ Real.sqrt p.d := Real.sqrt_nonneg _
  refine ⟨by positivity, by linarith [h2.1, h2.2.1, h2.2.2], by nlinarith⟩

/-! ## §3. O2, corrected (O2-F4) -/

/-- **O2, gate form** (correction (a)): for a collector level `ρc < 1/4` (R8's band) and a clock
ceiling `ℓp > 0` prescribed by the path side, and a failure level `q₃ > 0`, there are environment
constants `Hm αm ℓm` such that every level is good for the corrected environment of **every** constant
record agreeing with `ρc, ℓp, Hm, αm, ℓm` (so the record's single `K`, built later by O1, inherits
the marginal). -/
def T18F4O2G (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
    I11RescalingProfile p D c → ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 4 → ∀ ℓp : ℝ, 0 < ℓp →
    ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ K : T18C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
        ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃ (fun h z J => T18ArmEnvG p D c K z ((64 : ℝ) ^ J) h)

/-! ## §4. O1, corrected (O1-L1328 F2/F3) -/

/-- **The constants fixed before Lemma 13.28** (§I8's order with the corrections): the band and
collector `a_f b_f ρc` (geometry; `a_f` fixes O4's `a`), the environment's `Hm αm ℓm` (O2 at the
failure level from O4's `q₀`), the path's `βm ℓp Λ'`, Prop. 13.19's inputs — the span bound `A'`, the
insertion charge `a'`, the inactive budget `rI` — and the separation `wm`. Lemma 13.28 chooses only
Prop. 13.19's outputs, the threshold `b'` and the general restoration bound `rG` (4164–4166). -/
def T18GPreAgree (K K₀ : T18C5Consts) : Prop :=
  K.a_f = K₀.a_f ∧ K.b_f = K₀.b_f ∧ K.ρc = K₀.ρc ∧ K.Hm = K₀.Hm ∧ K.αm = K₀.αm ∧
    K.βm = K₀.βm ∧ K.ℓm = K₀.ℓm ∧ K.ℓp = K₀.ℓp ∧ K.a' = K₀.a' ∧ K.A' = K₀.A' ∧ K.rI = K₀.rI ∧
    K.Λ' = K₀.Λ' ∧ K.wm = K₀.wm

/-- **Restoration at one failure level and one threshold** (`T18TARestorationOn` at the single `η`
T18-TA uses, `T = {b₂}`, D1-R4's relaxed witness `T18D1R4DistRW` with reserve `ρ'` and the shifted
working events `t18d1r4ShiftWorkG`). -/
def T18GRestorationAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ' b₂ η θa : ℝ)
    (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d) :
    Prop :=
  ∃ σR : ℤ, ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
    ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
    i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
      {h | ¬ t18d1r4ShiftWorkG p D E Θ v σ h z (j + σ)}) ≤ ENNReal.ofReal η

/-- **O1, gate form — Lemma 13.28 at one failure level and one threshold** (correction (d)): for the
record's own threshold `b₂` of the range, constants `K₀` fixed before (`T18GPreAgree`) and one failure
level `η > 0`, there is a contract-satisfying family of label data (profiles in the Euclidean ball of
their middle shell), an admission factor `θa`, an inner shift `v` placing the trial centres strictly
inside the band, and a strict reserve `ρ'`, with restoration at `b₂` and `η`; the profiles carry a
Cameron–Martin bound uniform over placements (the record's `hF`, a datum §I4 dropped). -/
def T18F4O1G (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p},
    Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (c₁ ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ K₀ : T18C5Consts, ∀ η : ℝ, 0 < η →
    ∃ (K : T18C5Consts) (fL : ℤ → Space p.d → ℤ → ℕ → Space p.d → ℝ)
      (UL : ℤ → Space p.d → ℤ → ℕ → Set (Space p.d))
      (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d)
      (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      T18GPreAgree K K₀ ∧ 0 < θa ∧ K.a_f + θa < r₀ ∧ r₀ + θa < K.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      (∀ σ z J k, T18C5Ctr p.ξ.1 c K (Θ σ z J k) z ((64 : ℝ) ^ J) (fL σ z J k) (UL σ z J k) c₁) ∧
      (∀ σ z J k, tsupport (fL σ z J k) ⊆ Metric.ball z ((64 : ℝ) ^ J)) ∧
      -- dropped datum restored (R8 §6, O1-L1328): the record's `hF` needs a Cameron–Martin bound on
      -- the profiles, uniform over the placements (one finite template family per `σ`)
      (∀ σ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL σ z J k) M) ∧
      T18GRestorationAt p D E c ARev pRev ρ' b₂ η θa Θ v

/-! ## §5. O5, corrected (O5-F4) — the harms input -/

/-- **The path arm clause at a label** (correction (a): the arms' clock ceiling and second modulus come
from the path): along the path `P` (unit speed in `D ω`), every piece `[a, b]` inside the label's
closed collar has clock at most `ℓp · u` and the second modulus `t − s ≤ Hm · u · (‖P t − P s‖/r)^βm`,
where `u = i11RawUnit p c r z ω` is the label's unit in `D ω` (the rescaled code of the piece then has
clock `(b − a)/u ≤ ℓp` and (13.16)'s second inequality). -/
def T18PathArmClauseG (p : Parameters) (c : ℝ → ℝ) (K : T18C5Consts) (z : Space p.d) (r : ℝ)
    (ω : Distribution p.d) (P : ℝ → Space p.d) (L : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → (∀ t ∈ Icc a b, P t ∈ t18o2Col K.ρc z r) →
    b - a ≤ K.ℓp * i11RawUnit p c r z ω ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      t - s ≤ K.Hm * i11RawUnit p c r z ω * (‖P t - P s‖ / r) ^ K.βm

/-- **The harms input, gate form** (correction (c); `T18HarmsInputC5` with the corrected environment,
the path arm clause, and O5-F4's `t18c5_harmsR_ball` hypotheses: the path ends beyond the label's
outer level, and the gap before the contact starts beyond it). -/
def T18HarmsInputG (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) : Prop :=
  ∀ ω ∈ s18GoodField p D, ∀ i : T18C4Lab p.d,
    T18ArmEnvG p D c K i.1 (t18c4radR i) ω →
    ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
    ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
    HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    T18PathArmClauseG p c K i.1 (t18c4radR i) ω (fun τ => (Q τ : Space p.d)) L →
    2 * K.ρc * t18c4radR i ≤ cubicalRadius ((Q L : Space p.d) - i.1) →
    ∀ τ ∈ Ioo 0 L, (Q τ : Space p.d) ∈ s18CBall i.1 (K.ρc * t18c4radR i) →
    ∀ σ, 0 ≤ σ → σ < τ → 2 * K.ρc * t18c4radR i ≤ cubicalRadius ((Q σ : Space p.d) - i.1) →
      (∀ s ∈ Ico σ τ, (Q s : Space p.d) ∉ s18CBall i.1 (K.ρc * t18c4radR i)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D (t18c4radR i) i.1 (t18c4Θ Θ i) ∧
        PQ.1.1 0 = (Q τ : Space p.d) ∧
        PQ.2.1 1 = (fun s => (Q s : Space p.d))
          (s18pdLastVisit (fun s => (Q s : Space p.d)) L (s18CBall i.1 (K.ρc * t18c4radR i)))

/-- **O5, gate form** (corrections (a), (c)): the harms input holds for every contract-satisfying
family of label data. Deterministic (L4 on the corrected environment). -/
def T18F4O5G (p : Parameters) : Prop :=
  ∀ (D : Rule p) (c : ℝ → ℝ) (K : T18C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
    (∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) →
    T18HarmsInputG p D c K Θ


/-! ## §6. The builder objects of O11–O13 on the gate predicates (R8's, with `t18WorkG` and the
path arm clause) -/

/-- **The core builder at one realization, gate form** (`T18PDc3cCoreBuilderC4` with R-W's predicate
`t18WorkR4` replaced by `t18WorkG` (label constants `K`), and two more premises on the label set:
O9-F4's span-envelope levels of a nearby chain centre, and §I O11's mesoscopic separation). -/
def T18PDc3cCoreBuilderG (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) {nc J : ℕ}
    (Fb : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ)
    (Bins : Finset (ℕ × Fin nc × Fin J × ℕ))
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  0 ≤ u → u < v → v ≤ L →
  (∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧ cubicalRadius (P τ) ≤ 13 * R / 8) →
  ∀ b ∈ Bins, ∀ S0 : Finset (T18C4Lab p.d), S0 ⊆ grid b →
    v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b →
    2 * k ≤ S0.card →
    2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
      S0.card →
    ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 →
    a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc →
    (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) →
    (∀ i ∈ S0, t18WorkG p D E c aH K Θ ω i.1 i.2.1) →
    (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) →
    (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') →
    (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) →
    (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) →
    -- O9-F4's repair: the labels sit at span-envelope levels of a nearby chain centre
    (∀ i ∈ S0, ∃ x' ∈ t18ChainGridD p ε R, cubicalRadius (i.1 - x') ≤ ε ^ 2 * R / 2 ∧
      t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R N₀) (i.2.1 + 1)) →
    -- §I O11's mesoscopic separation
    (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' → 2 * t18MesoRadius R N₀ ≤ cubicalRadius (i.1 - i'.1)) →
    -- G4-Gate, correction (a): the path arm clause at every label of the bin
    (∀ i ∈ S0, T18PathArmClauseG p c K i.1 (t18c4radR i) ω P L) →
    ∃ Lc' : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f Sel x y (Fb b) c (θb b) U
        (bA b) c₁ κ C δ,
      Lc'.S0 = S0 ∧ (∀ i ∈ S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i) ∧ aD ≤ Lc'.a ∧
        (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep

/-- The gate builder's premises on a label set (`T18CoreBuilderPremC4` retyped as the builder). -/
def T18CoreBuilderPremG (p : Parameters) (D E : Rule p) (ω : Distribution p.d) (R : ℝ) (k : ℕ)
    (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ) {nc J : ℕ} (b : ℕ × Fin nc × Fin J × ℕ)
    (S0 gridb : Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  S0 ⊆ gridb ∧
  v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
  2 * k ≤ S0.card ∧
  2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
    S0.card ∧
  ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
  a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc ∧
  (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
    T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
      aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) ∧
  (∀ i ∈ S0, t18WorkG p D E c aH K Θ ω i.1 i.2.1) ∧
  (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
    wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) ∧
  (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
    i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) ∧
  (∀ i ∈ S0, ∃ x' ∈ t18ChainGridD p ε R, cubicalRadius (i.1 - x') ≤ ε ^ 2 * R / 2 ∧
    t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R N₀) (i.2.1 + 1)) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' → 2 * t18MesoRadius R N₀ ≤ cubicalRadius (i.1 - i'.1)) ∧
  -- G4-Gate, correction (a): the path arm clause at every label of the bin
  (∀ i ∈ S0, T18PathArmClauseG p c K i.1 (t18c4radR i) ω P L)

/-- **The core builder at every realization of `hlabCR`, gate form** (`T18PDc3cCoreBuilderFieldC4` with
`T18PDc3cCoreBuilderG`). -/
def T18PDc3cCoreBuilderFieldG (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ,
    T18PDc3cCoreBuilderG p D E ω R k r f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
      ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun b Z => F ε R e b Z.card Z) c θb bA U c₁ κ C
      (ε ^ (B₀ + 1)) aD Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v
      (assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε) (grid ε R e) profL B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)

/-- **The discounted span input, gate form** (`T18DiscountedSpanInputC4` with the C5 premises): the core's
`hinter`, `hspanS`, `hAΛ` for the heavy bin's labels. -/
def T18DiscountedSpanInputG (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a ρc fb : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    T18CoreBuilderPremG p D E ω R k c Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) →
    T18CoreSpanAtC4 p D ω f (Sel R e) (fun Z => F ε R e b Z.card Z) Θ S0 ((2 + ρc) * (ε * R))
      (Real.exp (p.ξ.1 * fb))

/-- **The survivor's span event, gate form** (O11's conclusion; `hlabCR`'s fifth conjunct): at every
antecedent of `hlabCR` and every label set of a bin satisfying the gate builder's premises, every
output `F_Z`, `Z ⊆ S0`, of the survivor lies in event 4's span event (span, non-interleaving, unit
bin) with the span constant `K.Λ'` and the windows `(t18c4Θ Θ i).base.W`. -/
def T18SurvivorSpanEventG (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    T18CoreBuilderPremG p D E ω R k c Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) →
    ∀ Z ⊆ S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
      (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R
      t18c4zR t18c4radR K.Λ' (assemblyQ b) (fun i => (t18c4Θ Θ i).base.W)

/-! ## The obligations O2–O15 -/

/-- **O11, gate form** (R8's O11 on the gate objects: for a working predicate implying `t18WorkG`, the
C5 contract and a common event containing the density-form chain event, the survivor's outputs lie in
event 4's span event, `T18SurvivorSpanEventG`). -/
def T18F4O11G (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (hWork5 : ∀ ω z j, Work ω z j → t18WorkG p D E c aH K Θ ω z j) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) (hExC : ∀ ε R, t18ExChainD p D c εc AHc N₀ ε R ⊆ Ex ε R),
    T18SurvivorSpanEventG p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a

/-- **O12, gate form** (R8's O12 on the gate objects: from O11's span event at the outputs and the
contract, the core's discounted span input `T18DiscountedSpanInputG`). -/
def T18F4O12G (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a ρc fb : ℝ) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18SurvivorSpanEventG p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a →
    T18DiscountedSpanInputG p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb

/-- **O13, gate form** (R8's O13 with the corrected harms input `T18HarmsInputG` (correction (c):
contacts whose gap starts beyond the outer level, path ending beyond it, corrected environment, path
arm clause), the gate's working predicate `t18WorkG`, and the path arm clause as a builder premise;
the builder field `T18PDc3cCoreBuilderFieldG`). The landed core `S18SurvivorLabelCoreRWSPd` and its
`heligD` are unchanged (they sit inside the record's `hlabCR`); see the probe
`t18g_coreContact_not_eligible` and the report. -/
def T18F4O13G (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4) (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q)) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ) (hεw : ∀ ε ∈ Ioo 0 εMax₀, wm * ε ≤ 1 / 16) (hε48 : ∀ ε ∈ Ioo 0 εMax₀, 48 * ε ≤ 1) (hwin : ∀ ε ∈ Ioo 0 εMax₀, (2 + 2 * ρc) * ε ≤ r₁ / bw ^ N ε) (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (hC : 0 < C) (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b) (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm) (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀) (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16) (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k) (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀))) (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z) (hsupp : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i}) (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i) (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁) (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0) (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i)) (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b) (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b) (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i}) (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W) (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀) (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i))) (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i))) (hharmsIn : T18HarmsInputG p D c K Θ) (hspanIn : T18DiscountedSpanInputG p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J
      θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb) (hWork5 : ∀ ω z j, Work ω z j → t18WorkG p D E c aH K Θ ω z j) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18PDc3cCoreBuilderFieldG p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f
      U F σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a


/-! ## §7. The corrected recount, O16, and the gate -/

/-- **Field 4's corrected recount**: every obligation O1–O15 in its gate form (proved ones
included) and O16's measurability half — the input of O16's assembly. -/
structure T18F4RecountG (p : Parameters) : Prop where
  /-- O1 — Lemma 13.28 at one failure level and one threshold. -/
  o1 : T18F4O1G p
  /-- O2 — the corrected arm-environment marginal. -/
  o2 : T18F4O2G p
  /-- O3 — locality of the gate's working predicate (proved: `t18g_o3`). -/
  o3 : T18F4O3G p
  /-- O4 — the union lemma for an arbitrary local `Work` (R8's statement; used at
  `a = a_f/128`, `b = 64(4√d+1)`). -/
  o4 : T18F4O4 p
  /-- O5 — the corrected harms input. -/
  o5 : T18F4O5G p
  /-- O6 (proved: `t18F4_o6`). -/
  o6 : T18F4O6 p
  /-- O7 (proved: `t18F4_o7`). -/
  o7 : T18F4O7 p
  /-- O8 (proved: `t18F4_o8`). -/
  o8 : T18F4O8 p
  /-- O9 — the chain event's probability, density form. -/
  o9 : T18F4O9 p
  /-- O10 (proved: `t18F4_o10`). -/
  o10 : T18F4O10 p
  /-- O11 — the survivor's outputs in event 4's span event (gate objects). -/
  o11 : T18F4O11G p
  /-- O12 — the core's `hAΛ`, `hspanS`, `hinter` (gate objects). -/
  o12 : T18F4O12G p
  /-- O13 — the core builder (gate objects, corrected harms input). -/
  o13 : T18F4O13G p
  /-- O14 (proved: `t18F4_o14`; `hfinae` remains its premise). -/
  o14 : T18F4O14 p
  /-- O15 — `hEx`'s macro member. -/
  o15 : T18F4O15 p
  /-- O16, first half — null-measurability of event 4's span event. -/
  spanM : S18SpanClauseNullMeas p

/-- **O16, second half — the assembly** (QAUDIT-9 §I10 O16, gate form): from the corrected recount,
the C5 record data at T1's collar menus. The assembly instantiates the record's fields in §I8's order
of constants with the corrections: `a_f b_f ρc` first, O4's `q₀` at `a = a_f/128`,
`b = 64(4√d+1)` (`t18g_o3_consts`), O2 at `q₃ ≤ q₀/3` with the path's `ℓp`, O1 at the record's own
`b₂` and at the single failure level of the (single-η) T18-TA amplification, `Work := t18WorkG …`
(locality `t18g_o3`), `Ex := t18ExR5` (`t18ExR5_hEx` from O9, O10, O15), `hlabCR` from O11–O13 and
F4-Link's chain, `hlabLCV` from O14 with its `hfinae` supplied here (correction (f): connectedness of
the open cubical shell `R/4 < ρ < 4R` (`hptS`) and Corollary 12.12), and the CM bound `hF` the record
needs. -/
def T18F4O16G (p : Parameters) : Prop :=
  0 < Q p → T18F4RecountG p → T12F4RecordDataC5 p

/-- **G4-Gate: field 4's gate** — R8-F4Final's recount with every prover correction folded in
(O2-F4, O3-F4, O5-F4, O1-L1328, O9-F4), the proved obligations O3, O6, O7, O8, O10, O14 discharged
inside the proof (`T18F4ObligationsG.recount`): its fields are exactly the open obligations. -/
structure T18F4ObligationsG (p : Parameters) : Prop where
  /-- O1 — Lemma 13.28 at one failure level and one threshold (`T18F4O1G`). -/
  o1 : T18F4O1G p
  /-- O2 — the corrected arm-environment marginal (`T18F4O2G`). -/
  o2 : T18F4O2G p
  /-- O4 — the union lemma for an arbitrary local `Work` (`T18F4O4`). -/
  o4 : T18F4O4 p
  /-- O5 — the corrected harms input (`T18F4O5G`). -/
  o5 : T18F4O5G p
  /-- O9 — the chain event's probability, density form (`T18F4O9`). -/
  o9 : T18F4O9 p
  /-- O11 — the survivor's outputs in event 4's span event (`T18F4O11G`). -/
  o11 : T18F4O11G p
  /-- O12 — the core's `hAΛ`, `hspanS`, `hinter` (`T18F4O12G`). -/
  o12 : T18F4O12G p
  /-- O13 — the core builder (`T18F4O13G`). -/
  o13 : T18F4O13G p
  /-- O15 — `hEx`'s macro member (`T18F4O15`). -/
  o15 : T18F4O15 p
  /-- O16, first half — null-measurability of event 4's span event. -/
  o16m : S18SpanClauseNullMeas p
  /-- O16, second half — the assembly of the C5 record data (`T18F4O16G`). -/
  o16 : T18F4O16G p

/-- **The corrected recount from the gate**: O3 (`t18g_o3`), O6, O7, O8, O10, O14 are proved. -/
theorem T18F4ObligationsG.recount {p : Parameters} (h : T18F4ObligationsG p) : T18F4RecountG p :=
  ⟨h.o1, h.o2, t18g_o3 p, h.o4, h.o5, t18F4_o6 p, t18F4_o7 p, t18F4_o8 p, h.o9, t18F4_o10 p,
    h.o11, h.o12, h.o13, t18F4_o14 p, h.o15, h.o16m⟩

/-- **G4-Gate: field 4 from its gate.** -/
theorem s18_asm5PairPredecessorField_of_obligationsG (p : Parameters) (hQ : 0 < Q p)
    (h : T18F4ObligationsG p) : S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_recordDataC5 p hQ h.o16m (h.o16 hQ h.recount)

/-! ## §P. Probes recorded in Lean -/

/-- **Constants exist** for every collector level `ρc < 1/4` and every prescribed environment and path
constants (non-vacuity of O2G's `∀ K` and of O1G's `K₀`). -/
def t18gMkConsts (ρc Hm αm βm ℓm ℓp Λ' : ℝ) (hρ : 0 < ρc) (hρ4 : ρc < 1 / 4) (hH : 0 < Hm)
    (hα : 0 < αm) (hα1 : αm ≤ 1) (hβ : 0 < βm) (hℓ : 0 < ℓm) (hℓp : ℓm ≤ ℓp) : T18C5Consts where
  a_f := ρc / 2
  b_f := ρc + 1 / 4
  ρc := ρc
  Hm := Hm
  αm := αm
  βm := βm
  ℓm := ℓm
  ℓp := ℓp
  a' := 1
  b' := 1
  A' := 2 * |Λ'| + 1
  rI := 1
  rG := 1
  Λ' := Λ'
  wm := 2
  h_af := by positivity
  h_band := ⟨by linarith, by linarith, by linarith⟩
  h_mod := ⟨hH, hα, hα1, hβ⟩
  h_clk := ⟨hℓ, hℓp⟩
  h_thr := ⟨one_pos, one_pos, by positivity, one_pos, one_pos⟩
  h_span := by have := le_abs_self Λ'; linarith
  h_wm := le_rfl

/-- The constant record built by `t18gMkConsts` carries the prescribed constants. -/
theorem t18gMkConsts_spec (ρc Hm αm βm ℓm ℓp Λ' : ℝ) (hρ : 0 < ρc) (hρ4 : ρc < 1 / 4)
    (hH : 0 < Hm) (hα : 0 < αm) (hα1 : αm ≤ 1) (hβ : 0 < βm) (hℓ : 0 < ℓm) (hℓp : ℓm ≤ ℓp) :
    let K := t18gMkConsts ρc Hm αm βm ℓm ℓp Λ' hρ hρ4 hH hα hα1 hβ hℓ hℓp
    K.ρc = ρc ∧ K.Hm = Hm ∧ K.αm = αm ∧ K.βm = βm ∧ K.ℓm = ℓm ∧ K.ℓp = ℓp ∧ K.Λ' = Λ' :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `T18GPreAgree` is reflexive: O1G's prescribed constants are attainable. -/
theorem t18g_preAgree_refl (K : T18C5Consts) : T18GPreAgree K K :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **O2G implies O2-F4's corrected marginal** (`T18O2MarginalW`, `S18/T18O2F4.lean`) at every
collector level `ρc < 1/4` and clock ceiling `ℓp > 0`: the gate's O2 is O2-F4's weakest correct form,
with the constants made explicit. -/
theorem t18g_o2G_marginalW (p : Parameters) (h2 : T18F4O2G p) (hQ : 0 < Q p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (c : ℝ → ℝ) (hc : I11RescalingProfile p D c)
    (ρc : ℝ) (hρ : 0 < ρc) (hρ4 : ρc < 1 / 4) (ℓp : ℝ) (hℓp : 0 < ℓp) :
    T18O2MarginalW p D c ρc ℓp := by
  intro q₃ hq₃
  obtain ⟨Hm, αm, ℓm, hH, hα, hα1, hℓ, hℓp', hK⟩ := h2 hQ hD hDpre c hc ρc hρ hρ4 ℓp hℓp q₃ hq₃
  exact ⟨t18gToO2 (t18gMkConsts ρc Hm αm 1 ℓm ℓp 0 hρ hρ4 hH hα hα1 one_pos hℓ hℓp'), rfl, rfl,
    fun J => hK _ rfl rfl rfl rfl rfl J⟩

/-- A weighted internal distance that is not `⊤` has its first point in the constraint set. -/
theorem t18g_mem_of_weightedDistOn_ne_top {α : Type*} (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    {x y : α} (h : D.weightedDistOn w U (x, y) ≠ ⊤) : x ∈ U := by
  by_contra hx
  apply h
  simp only [ExtMetric.weightedDistOn, weylDistOn]
  refine iInf_eq_top.2 fun P => iInf_eq_top.2 fun _ => iInf_eq_top.2 fun h0 =>
    iInf_eq_top.2 fun _ => iInf_eq_top.2 fun hS => ?_
  exfalso
  obtain ⟨u, hu, hpu⟩ := hS (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  rw [h0] at hpu
  have hux : u = x := hpu
  exact hx (hux ▸ hu)

/-- **Every eligible pair lives in the collar body** (probe, dropped-datum/degenerate instance on the
harms input): the incoming code starts in `θ.K` and the outgoing code ends in `θ.K` — the speed bound
(13.17) is in the internal metric `D[K]`, which is `⊤` from any point outside `K`. -/
theorem t18g_eligible_mem_K {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d}
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)}
    (hPQ : (h, PQ) ∈ t18pdc3bEligible D r z θ) : PQ.1.1 0 ∈ θ.K ∧ PQ.2.1 1 ∈ θ.K := by
  obtain ⟨-, h1, h2⟩ := hPQ
  have key : ∀ cd : S17.ArmCode (Space p.d),
      T18PDc3bArm (t18pdc3bArmMetric D r z θ.K h) θ.A0 θ.A1 cd →
      IccExtend zero_le_one cd.1 0 ∈ θ.K := by
    intro cd hcd
    have hs := hcd.2.2 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [dist_self, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hs
    exact t18g_mem_of_weightedDistOn_ne_top _ _ _ (by
      simp only [t18pdc3bArmMetric] at hs
      rw [hs]
      exact ENNReal.zero_ne_top)
  have e0 : ∀ P : C(unitInterval, Space p.d), IccExtend zero_le_one P 0 = P 0 := by
    intro P
    rw [IccExtend_of_mem _ _ (left_mem_Icc.2 zero_le_one)]
    rfl
  refine ⟨?_, ?_⟩
  · have := key _ h1
    rwa [e0] at this
  · have := key _ h2
    rw [e0] at this
    simpa [t18pdc3bRev] using this

/-- **Every eligible pair of a C5 datum is inside its band**: both contact points have cubical
distance at most `b_f r < r/2` from the label's centre. -/
theorem t18g_eligible_band {p : Parameters} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData p.d} {z : Space p.d} {r : ℝ} {fL : Space p.d → ℝ}
    {UL : Set (Space p.d)} {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) (D : Rule p)
    {h : Distribution p.d} {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)}
    (hPQ : (h, PQ) ∈ t18pdc3bEligible D r z θ) :
    cubicalRadius (PQ.1.1 0 - z) ≤ K.b_f * r ∧ cubicalRadius (PQ.2.1 1 - z) ≤ K.b_f * r := by
  have hKb : ∀ w ∈ θ.K, cubicalRadius (w - z) ≤ K.b_f * r := fun w hw =>
    (hctr.band (subset_closure (Or.inl (Or.inl (hctr.hK hw))))).2
  obtain ⟨h1, h2⟩ := t18g_eligible_mem_K D r z θ hPQ
  exact ⟨hKb _ h1, hKb _ h2⟩

/-- An entrance contact of a closed cubical ball after a gap lies on its boundary level. -/
theorem t18g_entrance_on_level {d : ℕ} {P : ℝ → Space d} {σ τ : ℝ} (hστ : σ < τ)
    (hP : ContinuousOn P (Icc σ τ)) {z : Space d} {ρ : ℝ} (hin : P τ ∈ s18CBall z ρ)
    (hgap : ∀ s ∈ Ico σ τ, P s ∉ s18CBall z ρ) : cubicalRadius (P τ - z) = ρ := by
  refine le_antisymm hin ?_
  have hf : ContinuousOn (fun s => cubicalRadius (P s - z)) (Icc σ τ) :=
    continuous_cubicalRadius.comp_continuousOn (hP.sub continuousOn_const)
  have hcw : ContinuousWithinAt (fun s => cubicalRadius (P s - z)) (Ico σ τ) τ :=
    (hf τ ⟨hστ.le, le_rfl⟩).mono Ico_subset_Icc_self
  have : (𝓝[Ico σ τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico hστ.ne]
    exact ⟨hστ.le, le_rfl⟩)
  apply ge_of_tendsto hcw
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact le_of_lt (not_le.mp (hgap s hs))

/-- **Probe finding (the core's contact ball versus the C5 collar).** For a C5 datum at `(z, r)`, no
entrance contact (after a gap) of a closed cubical ball `s18CBall z (gm r)` with `gm ≥ 1/2` is the
start of an eligible pair. The landed survivor core `S18SurvivorLabelCoreRWSPd` (`heligD`,
`PathInsertCoresD.lean:2039`) needs eligibility exactly at such contacts with `gm ≥ 2` (its window
ball must contain the label's crossing shell `[r, 2r]`, `hgm`), while every C5 arm lives in the band
`{ρ ≤ b_f r}`, `b_f < 1/2`: C5 certificates can never supply the core's `heligD` through
`t18pdc3bR4_designated`. -/
theorem t18g_coreContact_not_eligible {p : Parameters} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData p.d} {z : Space p.d} {r : ℝ} {fL : Space p.d → ℝ}
    {UL : Set (Space p.d)} {c₁ : ℝ} (hr : 0 < r) (hctr : T18C5Ctr ξ c K θ z r fL UL c₁)
    (D : Rule p) (h : Distribution p.d) {gm : ℝ} (hgm : 1 / 2 ≤ gm) {P : ℝ → Space p.d}
    {σ τ : ℝ} (hστ : σ < τ) (hP : ContinuousOn P (Icc σ τ)) (hin : P τ ∈ s18CBall z (gm * r))
    (hgap : ∀ s ∈ Ico σ τ, P s ∉ s18CBall z (gm * r)) :
    ¬ ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ := by
  rintro ⟨PQ, hPQ, h0⟩
  have h1 := (t18g_eligible_band hctr D hPQ).1
  rw [h0, t18g_entrance_on_level hστ hP hin hgap] at h1
  have hb := K.h_band
  nlinarith

/-- A continuous path that starts outside a closed cubical ball and later meets it has an entrance
contact: a first time `τ > 0` in the ball, with the gap `[0, τ)` outside. -/
theorem t18g_entrance_exists {d : ℕ} {P : ℝ → Space d} {z : Space d} {ρ τ₀ : ℝ}
    (hP : ContinuousOn P (Icc 0 τ₀)) (h0 : P 0 ∉ s18CBall z ρ) (hτ₀ : 0 ≤ τ₀)
    (hin : P τ₀ ∈ s18CBall z ρ) :
    ∃ τ ∈ Ioc 0 τ₀, P τ ∈ s18CBall z ρ ∧ ∀ s ∈ Ico 0 τ, P s ∉ s18CBall z ρ := by
  set S := {t ∈ Icc 0 τ₀ | P t ∈ s18CBall z ρ} with hS
  have hcl : IsClosed S := by
    have hf : ContinuousOn (fun t => cubicalRadius (P t - z)) (Icc 0 τ₀) :=
      continuous_cubicalRadius.comp_continuousOn (hP.sub continuousOn_const)
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨τ₀, ⟨hτ₀, le_rfl⟩, hin⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf S ∈ S := hcl.csInf_mem hne hbdd
  refine ⟨sInf S, ⟨?_, hmem.1.2⟩, hmem.2, fun s hs hsin => ?_⟩
  · rcases (hmem.1.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hmem.2
      rw [← h] at h2
      exact h0 h2
  · have : sInf S ≤ s := csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hsin⟩
    exact absurd hs.2 (not_lt.mpr this)

/-- **Probe finding, path form.** For a C5 datum at `(z, r)` and `gm ≥ 1/2`: every continuous path that
starts outside `s18CBall z (gm r)` and reaches it has an entrance contact (gap `[0, τ)`) — an instance
of the survivor core's `heligD` antecedent — at which no eligible pair starts. For the core
(`P :=` the common unit path, `P 0 = x`, `hxfar : gm·rad < ρ(x − z)`, `hvisit`, `gm ≥ 2`), `heligD`
asks at such a contact for a pair that no C5 certificate can certify. -/
theorem t18g_core_heligD_unfed {p : Parameters} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData p.d} {z : Space p.d} {r : ℝ} {fL : Space p.d → ℝ}
    {UL : Set (Space p.d)} {c₁ : ℝ} (hr : 0 < r) (hctr : T18C5Ctr ξ c K θ z r fL UL c₁)
    (D : Rule p) (h : Distribution p.d) {gm : ℝ} (hgm : 1 / 2 ≤ gm) {P : ℝ → Space p.d}
    {τ₀ : ℝ} (hP : ContinuousOn P (Icc 0 τ₀)) (h0 : gm * r < cubicalRadius (P 0 - z))
    (hτ₀ : 0 ≤ τ₀) (hin : cubicalRadius (P τ₀ - z) ≤ gm * r) :
    ∃ τ ∈ Ioc 0 τ₀, P τ ∈ s18CBall z (gm * r) ∧ (∀ s ∈ Ico 0 τ, P s ∉ s18CBall z (gm * r)) ∧
      ¬ ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ := by
  obtain ⟨τ, hτ, hin', hgap⟩ :=
    t18g_entrance_exists hP (fun h' => (not_le.mpr h0) h') hτ₀ hin
  exact ⟨τ, hτ, hin', hgap, t18g_coreContact_not_eligible hr hctr D h hgm hτ.1
    (hP.mono (Icc_subset_Icc le_rfl hτ.2)) hin' hgap⟩

end

end PositiveQMetric

end

#print axioms PositiveQMetric.t18gToO2
#print axioms PositiveQMetric.t18gToO3
#print axioms PositiveQMetric.t18g_toO2_eq
#print axioms PositiveQMetric.t18g_ctr_toO3
#print axioms PositiveQMetric.T18ArmEnvG
#print axioms PositiveQMetric.t18WorkG
#print axioms PositiveQMetric.t18WorkG_iff
#print axioms PositiveQMetric.t18WorkG_pdc3bWork
#print axioms PositiveQMetric.t18WorkG_crossing
#print axioms PositiveQMetric.T18F4O3G
#print axioms PositiveQMetric.t18g_o3
#print axioms PositiveQMetric.t18g_o3_consts
#print axioms PositiveQMetric.T18F4O2G
#print axioms PositiveQMetric.T18GPreAgree
#print axioms PositiveQMetric.T18GRestorationAt
#print axioms PositiveQMetric.T18F4O1G
#print axioms PositiveQMetric.T18PathArmClauseG
#print axioms PositiveQMetric.T18HarmsInputG
#print axioms PositiveQMetric.T18F4O5G
#print axioms PositiveQMetric.T18PDc3cCoreBuilderG
#print axioms PositiveQMetric.T18CoreBuilderPremG
#print axioms PositiveQMetric.T18PDc3cCoreBuilderFieldG
#print axioms PositiveQMetric.T18DiscountedSpanInputG
#print axioms PositiveQMetric.T18SurvivorSpanEventG
#print axioms PositiveQMetric.T18F4O11G
#print axioms PositiveQMetric.T18F4O12G
#print axioms PositiveQMetric.T18F4O13G
#print axioms PositiveQMetric.T18F4RecountG
#print axioms PositiveQMetric.T18F4O16G
#print axioms PositiveQMetric.T18F4ObligationsG
#print axioms PositiveQMetric.T18F4ObligationsG.recount
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_obligationsG
#print axioms PositiveQMetric.t18gMkConsts
#print axioms PositiveQMetric.t18gMkConsts_spec
#print axioms PositiveQMetric.t18g_preAgree_refl
#print axioms PositiveQMetric.t18g_o2G_marginalW
#print axioms PositiveQMetric.t18g_mem_of_weightedDistOn_ne_top
#print axioms PositiveQMetric.t18g_eligible_mem_K
#print axioms PositiveQMetric.t18g_eligible_band
#print axioms PositiveQMetric.t18g_entrance_on_level
#print axioms PositiveQMetric.t18g_coreContact_not_eligible
#print axioms PositiveQMetric.t18g_entrance_exists
#print axioms PositiveQMetric.t18g_core_heligD_unfed
