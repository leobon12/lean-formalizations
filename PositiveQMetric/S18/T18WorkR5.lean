import PositiveQMetric.S18.T18WorkR4
import PositiveQMetric.S18.T18SpanDiscountedArm
import PositiveQMetric.S18.T18D1R4Fine
import PositiveQMetric.S15.BridgedUniformChain

/-!
# R8-F4Final: field 4's final designs (QAUDIT-9 §I2, §I3, §I4, §I6; ruling Q50)

* **§I2, the strengthened label-data contract**: the label constants `T18C5Consts`, the rescaling of
  a code to the label's unit template `t18Rescale`, the (13.16) class in the label's unit
  `t18CodeClassR`, and the contract `T18C5Ctr` on one label datum.
* **§I3**: the arm environment about the label's collar `T18ArmEnvC5` (replacing the origin-centred
  `T18ArmEnv` that F4-Arms refuted) and the working predicate `t18WorkR5`.
* **§I4**: the statement of Lemma 13.28 in its final, existential form, `T18Lemma1328` (a `Prop`;
  obligation O1).
* **§I6**: the environment — the local-buffer shell event `t18ExShellL`, the annular chain event
  `t18ExChain` (with `t18ChainGood`, the grid `t18ChainGrid`, the window level `t18MesoLevel` and
  radius `t18MesoRadius`), the record's common event `t18ExR5` (four members) and its budget
  `t18ExR5_real_le`.

Everything is verbatim from §I where §I gives a Lean form. §I names but does not define
`t18ChainGrid`, `t18MesoLevel` and `t18MesoRadius`; their definitions here are the ones §I5/§I6
describe in words (report `planning/reports/R8-F4Final.md`, "Repairs").
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §I2: the label constants and the strengthened contract -/

/-- **Field 4's label constants** (QAUDIT-9 §I2), fixed after `D E c`, before `ε R`: the band of
the regions `[a_f r, b_f r]`, the collector level `ρc r`, the moduli `(Hm, αm, βm)`, the clock
window `[ℓm, ℓp]`, the thresholds `a' b' A' rI rG` (label units), the span constant `Λ'` and the
separation factor `wm`. -/
structure T18C5Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af : 0 < a_f
  -- D4-LedgerC4 finding 4 (addendum (iii)): `b_f < 1/2` (§I2 had `b_f < 1`), so that the bump is
  -- positive only within `r/2` of the centre (the ledger core's `hposf`; strict because `band` is closed)
  h_band : a_f < ρc ∧ 2 * ρc < b_f ∧ b_f < 1 / 2
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_thr : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : 2 * Λ' ≤ A'
  h_wm : 2 ≤ wm

/-- **Rescaling of a code to the label's unit template** (§I2): space by `r⁻¹` about `z`, clock by
the unit factor `u = c r` (the recentred metric is `D_h · e^{−ξ h_r(z)}`, so its distances are
`c r × O(1)`). -/
def t18Rescale {d : ℕ} (z : Space d) (r u : ℝ) (code : S17.ArmCode (Space d)) :
    S17.ArmCode (Space d) :=
  (⟨fun t => r⁻¹ • (code.1 t - z), by fun_prop⟩, code.2 / u)

/-- **(13.16) in the label's unit** (§I2): moduli of the rescaled codes, clocks in `[ℓm, ℓp]` label
units, ranges outside the open collector ball (`F` of Definition 13.20). -/
def t18CodeClassR {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) :
    Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | T18PDc3bModulus H α β (t18Rescale z r u PQ.1) ∧
        T18PDc3bModulus H α β (t18Rescale z r u (t18pdc3bRev PQ.2)) ∧
        PQ.1.2 / u ∈ Icc ℓm ℓp ∧ PQ.2.2 / u ∈ Icc ℓm ℓp ∧
        range PQ.1.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)} ∧
        range PQ.2.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)}}

/-- **The C5 contract** on one label datum at `(z, r)` (QAUDIT-9 §I2): original coordinates,
thresholds in label units. It records the data §H2.3 dropped (`.f`, `.U`, `.c1`), the support of
the profile inside the working region (D1-Restore), the collector and outer levels inside the ends,
the collar inside `K`, the eligible set as the (13.16) class in the label's unit, and every threshold
as a constant times `c r`. -/
structure T18C5Ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (K : T18C5Consts) (θ : T18PDc3bArmData d)
    (z : Space d) (r : ℝ) (fL : Space d → ℝ) (UL : Set (Space d)) (c₁ : ℝ) : Prop where
  adm : θ.base.Admissible
  armAdm : T18D1R4ArmAdm θ
  band : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆
    {w | K.a_f * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ K.b_f * r}
  hf : θ.base.f = fL
  hU : θ.base.U = UL
  hc1 : θ.base.c1 = c₁
  hw : ∀ w, θ.base.w.toContinuousMap w = Real.exp (-ξ * fL w)
  hsupp : tsupport fL ⊆ θ.base.W ∩ θ.base.U
  hK : θ.K ⊆ θ.base.B
  hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0
  hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1
  hcollar : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K
  hdisj : Disjoint θ.A0 θ.A1
  hEl : θ.base.El = t18CodeClassR z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
  ha : θ.base.a = K.a' * c r
  hb : θ.base.b = K.b' * c r
  hA : θ.base.A = K.A' * c r
  hrI : θ.base.rInactive = ENNReal.ofReal (K.rI * c r)
  hrG : θ.base.rGeneral = ENNReal.ofReal (K.rG * c r)
  -- D4-LedgerC4 finding 5 (addendum (iv)): the window lies in the working region (`hWsub`)
  hWB : θ.base.W ⊆ θ.base.B
  -- D4-LedgerC4 finding 5 (addendum (iv)): the other working regions of hybrid insertions contain
  -- the exterior of the label's `wm`-ball (so they contain every `wm`-separated label's `U`: `hUoth`)
  hother : ∀ (n : ℕ) (j : Fin n), {w | K.wm * r < cubicalRadius (w - z)} ⊆ θ.base.other n j
  -- D4-LedgerC4 (details, `hbuff`): the profile is nonpositive on the restoration buffers
  hbuff : ∀ k, ∀ w ∈ θ.base.buffers k, fL w ≤ 0

/-! ## §I3: the arm environment at the label's collar and the working predicate -/

/-- **Definition 13.20's "common environmental event" at the label `(z, r)`** (QAUDIT-9 §I3):
(i) every unit-speed geodesic piece of the recentred metric inside the closed collar has the (13.16)
moduli after rescaling; (ii) the collar costs at least `ℓm c r` to cross; (iii) its
`D[Kc]`-diameter is at most `ℓp c r`. -/
def T18ArmEnvC5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C5Consts) (Kc : Set (Space p.d))
    (z : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  let col := {w : Space p.d | K.ρc * r ≤ cubicalRadius (w - z) ∧
    cubicalRadius (w - z) ≤ 2 * K.ρc * r}
  (∀ (γ : C(unitInterval, Space p.d)) (L : ℝ), (∀ t, γ t ∈ col) →
      T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
      T18PDc3bModulus K.Hm K.αm K.βm (t18Rescale z r (c r) (γ, L))) ∧
  (∀ a b : Space p.d, cubicalRadius (a - z) = K.ρc * r → cubicalRadius (b - z) = 2 * K.ρc * r →
      ENNReal.ofReal (K.ℓm * c r) ≤ (D (t18wlRec r z h)).toExtMetric (a, b)) ∧
  (∀ a ∈ col, ∀ b ∈ col,
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) Kc (a, b) ≤
        ENNReal.ofReal (K.ℓp * c r))

/-- **Field 4's working predicate, final form** (QAUDIT-9 §I3): R4-a's working event one level up
together with the arm environment of the same datum (inside the `∃ k`: its third clause uses the
datum's `K`), and the lower crossing of the label's middle shell in the label's unit. -/
def t18WorkR5 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ) (K : T18C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    Prop :=
  (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k) ∧
        T18ArmEnvC5 p D c K (Θ z (j + 1) k).K z ((64 : ℝ) ^ (j + 1)) h) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)

/-- The working predicate's first clause gives R4-a's working event (`t18pdc3bWork`) one level up:
`t18WorkR5` refines R-W's first clause. -/
theorem t18WorkR5_pdc3bWork (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ)
    (K : T18C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) (hw : t18WorkR5 p D E c aH K Θ h z j) :
    t18pdc3bWork p D E Θ h z (j + 1) :=
  let ⟨k, hk, _⟩ := hw.1
  ⟨k, hk⟩

/-! ## §I4: Lemma 13.28, final statement (obligation O1) -/

/-- **Lemma 13.28 (final form, QAUDIT-9 §I4)**, as a statement: a contract-satisfying family of
label data, one datum per `(σ, z, J, k)`, with profiles supported in the Euclidean ball of their own
middle shell, that restores the relaxed reverse witness at every trial centre (`T18D1R4Restore`).
Existential over the family. -/
def T18Lemma1328 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p},
    Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (c₁ ARev pRev : ℝ), (0 < pRev ∧ pRev ≤ 1) →
    ∀ (ρ : ℝ), (0 < ρ ∧ ρ < 1) →
    ∀ (v : ℤ → Space p.d), (∀ J, cubicalRadius (v J) = (64 : ℝ) ^ J) →
    ∃ (K : T18C5Consts) (fL : ℤ → Space p.d → ℤ → ℕ → Space p.d → ℝ)
      (UL : ℤ → Space p.d → ℤ → ℕ → Set (Space p.d))
      (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d),
      (∀ σ z J k, T18C5Ctr p.ξ.1 c K (Θ σ z J k) z ((64 : ℝ) ^ J) (fL σ z J k) (UL σ z J k) c₁) ∧
      (∀ σ z J k, tsupport (fL σ z J k) ⊆ Metric.ball z ((64 : ℝ) ^ J)) ∧
      T18D1R4Restore p D E c ARev pRev ρ Θ v

/-! ## §I6: the environment -/

/-- **D3a's shells with the local buffer band** (QAUDIT-9 §I6; L3-Span finding A;
`t18sdShellGood`): the failure of `nᵢ` locally good shells among the first `Nᵢ` at some middle
point. -/
def t18ExShellL (p : Parameters) (D : Rule p) (C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ : ℕ) (R : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
    n₁ ≤ ((Finset.range N₁).filter
      (fun k => t18sdShellGood (D h).toExtMetric (cappedConstraint 0 R) C b r₀ lam w k)).card ∧
    n₂ ≤ ((Finset.range N₂).filter
      (fun k => t18sdShellGood (D h).toExtMetric (cappedConstraint 0 R) C b r₀ lam w k)).card}

/-- **The window level** (§I5/§I6, named there, defined here): the 64-adic level `N` steps below
the macroscopic level of `R`, `j₀ = ⌊log₆₄ R⌋ − N`. -/
def t18MesoLevel (R : ℝ) (N : ℕ) : ℤ :=
  ⌊Real.logb 64 R⌋ - N

/-- **The window radius** `ρ₀ = 4 · 64^{j₀}` (§I5: the chain's outermost radius). -/
def t18MesoRadius (R : ℝ) (N : ℕ) : ℝ :=
  4 * (64 : ℝ) ^ t18MesoLevel R N

/-- **The chain centres at level `j`** (§I6: the grid of mesh `64^j` in the middle band
`R ≤ |·|_∞ ≤ 2R`). The argument `ε` is kept for §I6's call shape. -/
def t18ChainGrid (p : Parameters) (_ε R : ℝ) (j : ℤ) : Set (Space p.d) :=
  {x | (∃ k : Fin p.d → ℤ, x = gridPoint ((64 : ℝ) ^ j) k) ∧ R ≤ cubicalRadius x ∧
    cubicalRadius x ≤ 2 * R}

/-- **One annular 64-adic chain is good at `(x', j)`** (QAUDIT-9 §I6): for every shell of the chain
from the window level `j₀` down to level `j`, the annular intrinsic core excess of `D h` is at most
`Ychain` in the unit of the inner sphere, and consecutive units differ by at most `e^{Ychain}`. -/
def t18ChainGood (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc Ychain : ℝ) (R : ℝ)
    (h : Distribution p.d) (x' : Space p.d) (j₀ j : ℤ) : Prop :=
  ∀ k < (j₀ - j).toNat,
    S15.localCoreExcess
        (S15.localRho (D h).toExtMetric
          (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k))))
        (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k)) ∩
          cappedConstraint 0 R)
        (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)))
        (HigherDimLFPP.DGZ.obox x' (4 * (64 : ℝ) ^ (j₀ - k))) εc
        (i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h) ≤ ENNReal.ofReal Ychain ∧
      i11RawUnit p c ((64 : ℝ) ^ (j₀ - k)) x' h ≤
        Real.exp Ychain * i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h

/-- **Failure of the chain at some window level and some grid centre of the middle band**
(QAUDIT-9 §I6). -/
def t18ExChain (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc Ychain : ℝ) (N : ℕ) (ε R : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ j ∈ scaleWin ε R, ∀ x' ∈ t18ChainGrid p ε R j,
    t18ChainGood p D c εc Ychain R h x' (t18MesoLevel R N) j}

/-! ### The chain event in density form (O9-F4's repair, orchestrator addendum 4)

`t18ExChain` above is §I6's form, kept unchanged because O9-F4 (`T18O9F4.lean`) refers to it: O9-F4
proved its budget O9 FALSE (`t18ExChain_real_le_false`), since every unit ratio of every chain must
stay below one constant fixed before `ε`. The paper's Lemma 13.14 is a density statement (text
3424–3427). The record's common event uses the density form below. -/

/-- **The discounted span envelope at `(x', j)`** (O9-F4's repair; the quantity O11 consumes): the
weighted sum of O8's recurrence (`t18_discountedGeodesic_coreSpan_ann`) with the random cores — the
annular core excesses of `D h` on the chain from the window level `j₀` down to level `j`, each in the
unit of its inner sphere, discounted by `(εc/(1+εc))^{n−1−k}` — is at most `AH` times the unit of
level `j`. A core excess `⊤` makes the level bad. -/
def t18ChainEnv (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (R : ℝ)
    (h : Distribution p.d) (x' : Space p.d) (j₀ j : ℤ) : Prop :=
  ∑ k ∈ Finset.range (j₀ - j).toNat,
      ENNReal.ofReal ((εc / (1 + εc)) ^ ((j₀ - j).toNat - 1 - k) *
          i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h) *
        S15.localCoreExcess
          (S15.localRho (D h).toExtMetric
            (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k))))
          (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k)) ∩
            cappedConstraint 0 R)
          (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)))
          (HigherDimLFPP.DGZ.obox x' (4 * (64 : ℝ) ^ (j₀ - k))) εc
          (i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h) ≤
    ENNReal.ofReal (AH * i11RawUnit p c ((64 : ℝ) ^ j) x' h)

/-- **The chain centres, density form**: one grid of mesh `ε²R/2` in the middle band
`R ≤ |·|_∞ ≤ 2R`, the same for every window level (S15's `cappedSpanEvent_of_chains` mesh `δ_g`), so
that "15/16 of the levels per centre" makes sense. -/
def t18ChainGridD (p : Parameters) (ε R : ℝ) : Set (Space p.d) :=
  {x | (∃ k : Fin p.d → ℤ, x = gridPoint (ε ^ 2 * R / 2) k) ∧ R ≤ cubicalRadius x ∧
    cubicalRadius x ≤ 2 * R}

/-- **The chain failure event, density form** (O9-F4's repair): some centre of the grid has more
than a sixteenth of the window levels `scaleWin ε R` without the discounted span envelope (as S15's
`ChainSpanDensityInput`). -/
def t18ExChainD (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (N : ℕ) (ε R : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ x' ∈ t18ChainGridD p ε R,
    16 * {j ∈ scaleWin ε R | ¬ t18ChainEnv p D c εc AH R h x' (t18MesoLevel R N) j}.ncard ≤
      (scaleWin ε R).ncard}

/-- **The record's common event, final form** (QAUDIT-9 §I6 with O9-F4's repair): the macro crossing
failure, the local-buffer shell failure, the chain failure **in density form** and D3c-hlo's lower
unit range failure. -/
def t18ExR5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ : ℕ)
    (εc AH : ℝ) (N : ℕ) (B₀ ε R : ℝ) : Set (Distribution p.d) :=
  t18ExMac p D c ℓ R ∪ t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R ∪
    t18ExChainD p D c εc AH N ε R ∪ t18pdc3cLoEvent p c B₀ ε R

/-- **`t18ExR5`'s budget** (§I7): four events of probability `≤ pUp/192` give the record's `hEx`
bound `pUp/48`. -/
theorem t18ExR5_real_le (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ)
    (n₁ n₂ N₁ N₂ : ℕ) (εc AH : ℝ) (N : ℕ) (B₀ ε R pUp : ℝ)
    (hMac : (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 192)
    (hShell : (i11Law p).real (t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R) ≤ pUp / 192)
    (hChain : (i11Law p).real (t18ExChainD p D c εc AH N ε R) ≤ pUp / 192)
    (hLo : (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) ≤ pUp / 192) :
    (i11Law p).real (t18ExR5 p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AH N B₀ ε R) ≤ pUp / 48 := by
  unfold t18ExR5
  have h1 := measureReal_union_le (μ := i11Law p) (t18ExMac p D c ℓ R ∪
    t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R ∪ t18ExChainD p D c εc AH N ε R)
    (t18pdc3cLoEvent p c B₀ ε R)
  have h2 := measureReal_union_le (μ := i11Law p) (t18ExMac p D c ℓ R ∪
    t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R) (t18ExChainD p D c εc AH N ε R)
  have h3 := measureReal_union_le (μ := i11Law p) (t18ExMac p D c ℓ R)
    (t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R)
  linarith

/-- Probe (monotone in the envelope constant): a larger `AH` gives a smaller chain failure event. -/
theorem t18ExChainD_anti (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc : ℝ) {AH AH' : ℝ}
    (hAH : AH ≤ AH') (hc : ∀ r z h, 0 ≤ i11RawUnit p c r z h) (N : ℕ) {ε R : ℝ}
    (hfin : (scaleWin ε R).Finite) :
    t18ExChainD p D c εc AH' N ε R ⊆ t18ExChainD p D c εc AH N ε R := by
  intro h hh hgood
  apply hh
  intro x' hx'
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_
    (hfin.subset fun j hj => hj.1))) (hgood x' hx')
  intro j ⟨hj, hbad⟩
  refine ⟨hj, fun hgood' => hbad (le_trans hgood' ?_)⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAH (hc _ _ _))

/-- Probe (degenerate instance): with an empty window there is nothing to bound and the chain
failure event is empty (no label lives at a window level). -/
theorem t18ExChainD_empty_of_win (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (N : ℕ)
    {ε R : ℝ} (hW : scaleWin ε R = ∅) : t18ExChainD p D c εc AH N ε R = ∅ := by
  ext h
  simp only [t18ExChainD, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  intro x' _
  simp [hW]

/-- Probe (density, not conjunction): a centre may have bad levels — up to a sixteenth of the window
— and still be good; in particular one bad level in a window of at least 16 levels does not trigger
the event (the defect O9-F4 found in `t18ExChain`). -/
theorem t18ExChainD_tolerates_one (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (N : ℕ)
    {ε R : ℝ} (h : Distribution p.d) (hW : 16 ≤ (scaleWin ε R).ncard)
    (hone : ∀ x' ∈ t18ChainGridD p ε R,
      {j ∈ scaleWin ε R | ¬ t18ChainEnv p D c εc AH R h x' (t18MesoLevel R N) j}.ncard ≤ 1) :
    h ∉ t18ExChainD p D c εc AH N ε R := by
  intro hh
  apply hh
  intro x' hx'
  have := hone x' hx'
  omega

/-! ## Probes on the §I2/§I3 forms (R8-F4Final) -/

/-- §C probe (the contract's levels are genuine): under `T18C5Ctr` at `r > 0` the outer level
`{ρ(· − z) = 2 ρc r}` is nonempty and lies in `A1`, so `A1 ≠ ∅` (D1-Restore's near-trivial datum,
`A1 = ∅`, is excluded). -/
theorem t18c5Ctr_A1_nonempty {d : ℕ} (hd : 0 < d) {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) (hr : 0 < r) : θ.A1.Nonempty := by
  have hρ : 0 < K.ρc := K.h_af.trans K.h_band.1
  set s : ℝ := 2 * K.ρc * r with hs
  have hs0 : 0 ≤ s := by positivity
  -- the point `z + s e₀`
  let e : Space d := WithLp.toLp 2 (fun i => if i = ⟨0, hd⟩ then s else 0)
  refine ⟨z + e, hctr.hA1 ?_⟩
  show cubicalRadius (z + e - z) = 2 * K.ρc * r
  rw [add_sub_cancel_left]
  unfold cubicalRadius
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hs0).mpr fun i => ?_
    simp only [e, Real.norm_eq_abs]
    split_ifs
    · simp [abs_of_nonneg hs0]
    · simpa using hs0
  · have h0 := norm_le_pi_norm (WithLp.ofLp e) ⟨0, hd⟩
    simpa [e, Real.norm_eq_abs, abs_of_nonneg hs0] using h0

/-- §C probe (the eligible class is not empty by construction, but its clocks are bounded below):
every eligible pair of a C5 datum has incoming clock at least `ℓm · c r > 0` (for `c r > 0`), so
the class `El` excludes zero-clock codes. -/
theorem t18c5Ctr_clock_pos {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) (hcr : 0 < c r)
    (PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d)) (hPQ : PQ ∈ θ.base.El) :
    K.ℓm * c r ≤ PQ.1.2 := by
  rw [hctr.hEl] at hPQ
  have h := hPQ.2.2.1.1
  rwa [le_div_iff₀ hcr] at h

/-! ## The repaired contract's ledger-side consequences (D4-LedgerC4's `hposf`, `hWsub`, `hBsub`,
`hUoth`) -/

/-- **`hposf` from the contract** (D4-LedgerC4 finding 4, with `b_f < 1/2`): the profile is positive
only within `r/2` of the centre. -/
theorem t18c5Ctr_hposf {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) (hr : 0 < r) (w : Space d) (hw : 0 < fL w) :
    cubicalRadius (w - z) < r / 2 := by
  have h1 : w ∈ θ.base.W := (hctr.hsupp (subset_tsupport _ hw.ne')).1
  have h2 : w ∈ closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) :=
    subset_closure (Or.inl (Or.inl (hctr.hWB h1)))
  have h3 := (hctr.band h2).2
  have := K.h_band.2.2
  nlinarith

/-- **`hBsub` from the contract**: the working region lies in the label's closed `wm`-ball. -/
theorem t18c5Ctr_hBsub {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) (hr : 0 < r) :
    θ.base.B ⊆ s18CBall z (K.wm * r) := by
  intro w hw
  have h2 : w ∈ closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) := subset_closure (Or.inl (Or.inl hw))
  have h3 := (hctr.band h2).2
  have := K.h_band.2.2
  have := K.h_wm
  show cubicalRadius (w - z) ≤ K.wm * r
  nlinarith

/-- **`hWsub` from the contract** (D4-LedgerC4 finding 5): the window lies in the label's closed
`wm`-ball. -/
theorem t18c5Ctr_hWsub {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) (hr : 0 < r) :
    θ.base.W ⊆ s18CBall z (K.wm * r) :=
  hctr.hWB.trans (t18c5Ctr_hBsub hctr hr)

/-- **`hUoth` from the contract** (D4-LedgerC4 finding 5): the region of a `wm`-separated label
lies in every other working region of this label. -/
theorem t18c5Ctr_hUoth {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) {zj : Space d} {rj : ℝ}
    {Uj : Set (Space d)} (hUj : Uj ⊆ s18CBall zj (K.wm * rj))
    (hsep : K.wm * (r + rj) < cubicalRadius (z - zj)) :
    ∀ (n : ℕ) (j : Fin n), Uj ⊆ θ.base.other n j := by
  intro n j w hw
  apply hctr.hother n j
  show K.wm * r < cubicalRadius (w - z)
  have h1 : cubicalRadius (w - zj) ≤ K.wm * rj := hUj hw
  have h2 := cubicalRadius_sub_le z w zj
  have h3 := cubicalRadius_sub_comm z w
  linarith

end PositiveQMetric

end

#print axioms PositiveQMetric.T18C5Consts
#print axioms PositiveQMetric.t18Rescale
#print axioms PositiveQMetric.t18c5Ctr_hposf
#print axioms PositiveQMetric.t18c5Ctr_hWsub
#print axioms PositiveQMetric.t18c5Ctr_hUoth
#print axioms PositiveQMetric.t18CodeClassR
#print axioms PositiveQMetric.T18C5Ctr
#print axioms PositiveQMetric.T18ArmEnvC5
#print axioms PositiveQMetric.t18WorkR5
#print axioms PositiveQMetric.t18WorkR5_pdc3bWork
#print axioms PositiveQMetric.T18Lemma1328
#print axioms PositiveQMetric.t18ExShellL
#print axioms PositiveQMetric.t18MesoLevel
#print axioms PositiveQMetric.t18MesoRadius
#print axioms PositiveQMetric.t18ChainGrid
#print axioms PositiveQMetric.t18ChainGood
#print axioms PositiveQMetric.t18ExChain
#print axioms PositiveQMetric.t18ExR5
#print axioms PositiveQMetric.t18ExR5_real_le
#print axioms PositiveQMetric.t18ChainEnv
#print axioms PositiveQMetric.t18ChainGridD
#print axioms PositiveQMetric.t18ExChainD
#print axioms PositiveQMetric.t18ExChainD_anti
#print axioms PositiveQMetric.t18ExChainD_empty_of_win
#print axioms PositiveQMetric.t18ExChainD_tolerates_one
#print axioms PositiveQMetric.t18c5Ctr_A1_nonempty
#print axioms PositiveQMetric.t18c5Ctr_clock_pos
