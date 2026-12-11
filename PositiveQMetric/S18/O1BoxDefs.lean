import PositiveQMetric.S18.C7Defs
import PositiveQMetric.S18.O1Placed

/-!
# O1-Box, part 1: the repaired buffer convention as parameters, the generic box statement, and
# its C5 and C7 instances

**What is generic here.** O1-Placed's named hypothesis `O1PlacedBoxInput` (Lemma 13.28's
construction on the event "a protected mark in every prescribed box") is stated for one template
contract (C5's `T18O1TemplateOK`) and one placement (`t18o1Place`). This file states the same box
statement for an arbitrary template type, contract and placement (`O1BoxInputG`), with the discount
set and the buffers as parameters of an explicit convention (`O1BoxConv`), and gives its instances:

* **C5** (`o1box_C5_placedBoxInput`): the box statement for the repaired C5 contract
  (`O1BoxOK5`: `T18O1TemplateOK`, smoothness, and the convention with a named inner body) is
  `O1PlacedBoxInput`;
* **C7** (QAUDIT-9 §K5 item 1, "route: O1-Placed with a C7 template contract"): the C7 unit
  contract `T18O1TemplateOKC7` (C5's clauses with `hann` in place of `hball`, `hWin`, the band at
  C7's constants, and C7's `hbuff`: buffers disjoint from `tsupport f`), the placement
  `o1boxPlaceC7` (eligible set `t18CodeClassC7`), and the proof that every placed C7 template
  satisfies C7's contract `T18C7Ctr` (`o1box_placeC7_ctr`);
* **C7, repaired convention** (`T18O1TemplateOKC7r`, `T18C7CtrR`, `o1box_placeC7r_ctr`): the same with
  the buffer clause weakened to the convention `O1BoxConv` (discount support `{f > 0}` inside the
  inner body `Disc`, buffers off `Disc`; equivalently `f ≤ 0` on the buffers). Why the weakening is
  needed: `S18/O1Box.lean`, `o1box_c7hbuff_unweightedWall` (C7's clause forces unweighted walls in every
  S17 wall certificate).

**The convention** (`O1BoxConv Disc f buffers`): the positive part of the profile lives in the inner
body `Disc` (`0 < f x → x ∈ Disc`), and every buffer (gate neighbourhoods of the leaf stubs, the leaf
holes and the access annuli) avoids `Disc`. So the buffers carry no discount (`O1BoxConv.nonpos`:
`f ≤ 0` there, C5's `hbuff`; `O1BoxConv.safe`: every point of an open buffer is a safe deletion
endpoint), the replacement routes run at weight `≥ 1`, and the walls may carry their weight `B > 1`
(`f < 0`) up to the holes. C7's clause `Disjoint (buffers k) (tsupport f)` is the special case
`Disc = tsupport f` (`o1boxConv_of_disjoint_tsupport`), which also forbids the walls' negative part.

**Measurability of C7's arm class.** C7's modulus is NOT a closed condition (its occupation clause
is an implication whose hypothesis is closed; counterexample `o1box_modulusC7_not_isClosed`), so C7's
eligible set `t18CodeClassC7` has no `IsClosed` proof like C5's. It is Borel: the occupation clause
reduces to rational times and rational thresholds (`o1box_occC7_iff_rat`), each a union of an open and
a closed set (`o1box_measurableSet_codeClassC7`). This is the `adm.hEl` field of every placed C7
datum.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The repaired buffer convention -/

/-- **The repaired buffer convention** (O1-Placed F-hbuff, construction-level repair), with the
discount set as a parameter: the positive part of the profile lies in the inner body `Disc`
(discount only inside the inner body), and every buffer — the gate neighbourhoods of the leaf stubs,
the leaf holes and the access annuli — avoids `Disc` (stubs, holes and buffers carry no discount). -/
structure O1BoxConv {d : ℕ} (Disc : Set (Space d)) (f : Space d → ℝ)
    (buffers : ℕ → Set (Space d)) : Prop where
  pos : ∀ x, 0 < f x → x ∈ Disc
  buf : ∀ k, Disjoint (buffers k) Disc

/-- Under the convention the profile is nonpositive on every buffer (C5/C6's `hbuff`). -/
theorem O1BoxConv.nonpos {d : ℕ} {Disc : Set (Space d)} {f : Space d → ℝ}
    {buffers : ℕ → Set (Space d)} (h : O1BoxConv Disc f buffers) :
    ∀ k, ∀ x ∈ buffers k, f x ≤ 0 := by
  intro k x hx
  by_contra hpos
  exact disjoint_left.mp (h.buf k) hx (h.pos x (lt_of_not_ge hpos))

/-- The convention is equivalent to C5's `hbuff` once the inner body may be chosen
(`Disc := {f > 0}`). -/
theorem o1boxConv_of_nonpos {d : ℕ} {f : Space d → ℝ} {buffers : ℕ → Set (Space d)}
    (h : ∀ k, ∀ x ∈ buffers k, f x ≤ 0) : O1BoxConv {x | 0 < f x} f buffers :=
  ⟨fun _ hx => hx, fun k => disjoint_left.mpr fun x hx hpos => absurd (h k x hx) (not_le.mpr hpos)⟩

/-- **C7's buffer clause is the special case `Disc = tsupport f`.** -/
theorem o1boxConv_of_disjoint_tsupport {d : ℕ} {f : Space d → ℝ} {buffers : ℕ → Set (Space d)}
    (h : ∀ k, Disjoint (buffers k) (tsupport f)) : O1BoxConv (tsupport f) f buffers :=
  ⟨fun _ hx => subset_tsupport f hx.ne', h⟩

/-- A larger inner body keeps the convention as long as the buffers still avoid it. -/
theorem O1BoxConv.mono {d : ℕ} {Disc Disc' : Set (Space d)} {f : Space d → ℝ}
    {buffers : ℕ → Set (Space d)} (h : O1BoxConv Disc f buffers) (hsub : Disc ⊆ Disc')
    (hbuf : ∀ k, Disjoint (buffers k) Disc') : O1BoxConv Disc' f buffers :=
  ⟨fun x hx => hsub (h.pos x hx), hbuf⟩

/-- **Every point of an open buffer is a safe deletion endpoint** under the convention
(`S17.restorationSafe f U = interior (U ∩ {f ≤ 0})`). -/
theorem O1BoxConv.safe {d : ℕ} {Disc : Set (Space d)} {f : Space d → ℝ}
    {buffers : ℕ → Set (Space d)} (h : O1BoxConv Disc f buffers) (k : ℕ)
    (hU : IsOpen (buffers k)) : buffers k ⊆ S17.restorationSafe f (buffers k) := by
  intro x hx
  rw [S17.mem_restorationSafe_iff]
  exact ⟨buffers k, hU, hx, subset_rfl, fun y hy => h.nonpos k y hy⟩

/-! ## §2. The generic box statement -/

/-- **The box statement for any template contract and placement** (O1-Placed's `O1PlacedBoxInput`
with the template type `Tm`, the contract `Ok` and the placement `place` as parameters, and the inner
shift `v` fixed outside). There are a strict reserve `ρ' ∈ (0, 1)`, for every shift `σ` a finite
family `T σ` of templates satisfying `Ok`, a threshold `σR`, and finitely many boxes (centres `u i`,
radius `θb > 0`, label units), such that for `σ ≥ σR`, every capped good level `j` of `b₂` and every
centre `z`: a protected mark in every box without the working event of any placed template of `T σ`
has probability `≤ η`. -/
def O1BoxInputG (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ η : ℝ) {Tm : Type*}
    (Ok : Tm → Prop) (place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d) (v : ℤ → Space p.d) :
    Prop :=
  ∃ (ρ' : ℝ) (T : ℤ → ℕ → Tm) (σR : ℤ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ),
    0 < ρ' ∧ ρ' < 1 ∧ (∀ σ, (range (T σ)).Finite) ∧ (∀ σ k, Ok (T σ k)) ∧ 0 < θb ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
        {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (place (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))}) ≤ ENNReal.ofReal η

/-- The box statement is monotone in the contract. -/
theorem O1BoxInputG.mono {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {ARev pRev b₂ η : ℝ}
    {Tm : Type*} {Ok Ok' : Tm → Prop} {place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d}
    {v : ℤ → Space p.d} (h : O1BoxInputG p D E c ARev pRev b₂ η Ok place v)
    (hOk : ∀ τ, Ok τ → Ok' τ) : O1BoxInputG p D E c ARev pRev b₂ η Ok' place v := by
  obtain ⟨ρ', T, σR, m, u, θb, h0, h1, hfin, hT, hθ, hR⟩ := h
  exact ⟨ρ', T, σR, m, u, θb, h0, h1, hfin, fun σ k => hOk _ (hT σ k), hθ, hR⟩

/-- The box statement transported along a map of template types that preserves the placement. -/
theorem O1BoxInputG.map {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {ARev pRev b₂ η : ℝ}
    {Tm Tm' : Type*} {Ok : Tm → Prop} {Ok' : Tm' → Prop}
    {place : Tm → Space p.d → ℝ → T18PDc3bArmData p.d}
    {place' : Tm' → Space p.d → ℝ → T18PDc3bArmData p.d} {v : ℤ → Space p.d}
    (F : Tm → Tm') (hOk : ∀ τ, Ok τ → Ok' (F τ)) (hpl : ∀ τ, place' (F τ) = place τ)
    (h : O1BoxInputG p D E c ARev pRev b₂ η Ok place v) :
    O1BoxInputG p D E c ARev pRev b₂ η Ok' place' v := by
  obtain ⟨ρ', T, σR, m, u, θb, h0, h1, hfin, hT, hθ, hR⟩ := h
  refine ⟨ρ', fun σ k => F (T σ k), σR, m, u, θb, h0, h1, fun σ => ?_, fun σ k => hOk _ (hT σ k),
    hθ, fun σ hσ j hj z => ?_⟩
  · have : range (fun k => F (T σ k)) = F '' range (T σ) := (range_comp F (T σ))
    rw [this]; exact (hfin σ).image F
  · simpa only [hpl] using hR σ hσ j hj z

/-! ## §3. The C5 instance -/

/-- **The repaired C5 template contract**: C5's unit contract, smoothness, and the convention with
the inner body `Disc` (a parameter of the template). -/
def O1BoxOK5 {d : ℕ} (K : T18O1C5Consts) (τD : T18O1Template d × Set (Space d)) : Prop :=
  T18O1TemplateOK K τD.1 ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τD.1.f ∧
    O1BoxConv τD.2 τD.1.f τD.1.buffers

/-- **C5 instance: the generic box statement for the repaired C5 contract is O1-Placed's
`O1PlacedBoxInput`** (with the static data `K, θa, r₀, v` of O1-Placed). -/
theorem o1box_C5_placedBoxInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev b₂ η : ℝ) (P : O1RealPre) (g : ℝ) (K : T18O1C5Consts) (θa r₀ : ℝ)
    (v : ℤ → Space p.d) (hK : O1RealAgreeL K P g) (hθa : 0 < θa) (hlo : P.a_f + θa < r₀)
    (hhi : r₀ + θa < P.b_f) (hv : ∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J)
    (H : O1BoxInputG p D E c ARev pRev b₂ η (O1BoxOK5 K)
      (fun τD => t18o1Place p.ξ.1 c c₁ K τD.1) v) :
    O1PlacedBoxInput p D E c c₁ ARev pRev b₂ η P g := by
  obtain ⟨ρ', T, σR, m, u, θb, h0, h1, hfin, hT, hθ, hR⟩ := H
  refine ⟨K, θa, r₀, ρ', v, fun σ k => (T σ k).1, σR, m, u, θb, hK, hθa, hlo, hhi, hv, h0, h1,
    fun σ => ?_, fun σ k => (hT σ k).2.1, fun σ k => (hT σ k).1, hθ, hR⟩
  have : range (fun k => (T σ k).1) = Prod.fst '' range (T σ) := range_comp Prod.fst (T σ)
  rw [this]; exact (hfin σ).image _

/-! ## §4. The C7 instance: unit contract, placement, measurability, placed contract -/

/-- **The geometric part of the C7 unit contract** (QAUDIT-9 §K5 item 1: `T18O1TemplateOK` with
`hball` replaced by `hann`, the band at C7's constants, and `hWin` for C7's `hWin`; no buffer
clause). -/
structure O1BoxGeomC7 {d : ℕ} (K : T18C7Consts) (τ : T18O1Template d) : Prop where
  hB : IsOpen τ.B
  hW : IsOpen τ.W
  hU : IsOpen τ.U
  hUB : τ.U ⊆ τ.B
  hBt : IsOpen τ.Bt
  hUi : IsOpen τ.Ui
  hbuf : ∀ k, IsOpen (τ.buffers k)
  hbufB : ∀ k, τ.buffers k ⊆ τ.B
  hbufBt : ∀ k, τ.buffers k ⊆ τ.Bt
  hother : ∀ n i, IsOpen (τ.other n i)
  band : closure (τ.B ∪ τ.Bt ∪ τ.Ui) ⊆ {w | K.a_f ≤ cubicalRadius w ∧ cubicalRadius w ≤ K.b_f}
  hsupp : tsupport τ.f ⊆ τ.W ∩ τ.U
  hann : tsupport τ.f ⊆ {w | 1 < cubicalRadius w ∧ cubicalRadius w < K.ρc}
  hWin : τ.W ⊆ {w | cubicalRadius w < K.ρc}
  hKB : τ.K ⊆ τ.B
  hKc : IsCompact τ.K
  hA0m : MeasurableSet τ.A0
  hA1m : MeasurableSet τ.A1
  hA0 : {w | cubicalRadius w = K.ρc} ⊆ τ.A0
  hA1 : {w | cubicalRadius w = 2 * K.ρc} ⊆ τ.A1
  hcollar : {w | K.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K.ρc} ⊆ τ.K
  hdisj : Disjoint τ.A0 τ.A1
  hWB : τ.W ⊆ τ.B
  hotherExt : ∀ (n : ℕ) (j : Fin n), {w | K.wm < cubicalRadius w} ⊆ τ.other n j

/-- **The C7 unit contract** `T18O1TemplateOKC7` of QAUDIT-9 §K5 item 1: the geometric part and C7's
buffer clause `Disjoint (buffers k) (tsupport f)`. -/
def T18O1TemplateOKC7 {d : ℕ} (K : T18C7Consts) (τ : T18O1Template d) : Prop :=
  O1BoxGeomC7 K τ ∧ ∀ k, Disjoint (τ.buffers k) (tsupport τ.f)

/-- **The C7 unit contract with the repaired convention**: the geometric part, the convention with
the inner body `Disc` as a parameter, and `Disc` inside the support annulus. -/
def T18O1TemplateOKC7r {d : ℕ} (K : T18C7Consts) (Disc : Set (Space d)) (τ : T18O1Template d) :
    Prop :=
  O1BoxGeomC7 K τ ∧ O1BoxConv Disc τ.f τ.buffers ∧
    Disc ⊆ {w | 1 < cubicalRadius w ∧ cubicalRadius w < K.ρc}

/-- C7's clause implies the repaired convention (with `Disc = tsupport f`). -/
theorem T18O1TemplateOKC7.toR {d : ℕ} {K : T18C7Consts} {τ : T18O1Template d}
    (h : T18O1TemplateOKC7 K τ) : T18O1TemplateOKC7r K (tsupport τ.f) τ :=
  ⟨h.1, o1boxConv_of_disjoint_tsupport h.2, h.1.hann⟩

/-- **The C7 placement**: as `t18o1Place` (regions dilated by `r` and translated to `z`, profile
`f(r⁻¹(· − z))`, weight `e^{−ξ f}`, thresholds `const × c r`), with C7's constants and C7's eligible
set `t18CodeClassC7`. -/
def o1boxPlaceC7 {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts) (τ : T18O1Template d)
    (z : Space d) (r : ℝ) : T18PDc3bArmData d where
  base :=
    { w := t18o1PlaceW ξ τ z r
      f := t18o1PlaceF τ z r
      B := t18o1Pt z r '' τ.B
      W := t18o1Pt z r '' τ.W
      U := t18o1Pt z r '' τ.U
      Bt := t18o1Pt z r '' τ.Bt
      Ui := t18o1Pt z r '' τ.Ui
      A := K.A' * c r
      b := K.b' * c r
      c1 := c₁
      a := K.a' * c r
      buffers := fun k => t18o1Pt z r '' τ.buffers k
      rInactive := ENNReal.ofReal (K.rI * c r)
      rGeneral := ENNReal.ofReal (K.rG * c r)
      other := fun n i => t18o1Pt z r '' τ.other n i
      El := t18CodeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp }
  K := t18o1Pt z r '' τ.K
  A0 := t18o1Pt z r '' τ.A0
  A1 := t18o1Pt z r '' τ.A1

/-! ### Measurability of C7's arm class -/

/-- The first (unclocked) modulus of C7's class is a closed condition. -/
theorem o1box_isClosed_mod1 {d : ℕ} (H α : ℝ) :
    IsClosed {c : S17.ArmCode (Space d) |
      ∀ s t : unitInterval, ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} := by
  have : {c : S17.ArmCode (Space d) |
      ∀ s t : unitInterval, ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} =
      ⋂ s : unitInterval, ⋂ t : unitInterval,
        {c : S17.ArmCode (Space d) | ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} := by
    ext c; simp only [mem_ofPred_eq, mem_iInter]
  rw [this]
  refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le ?_ continuous_const
  have ht : Continuous (fun c : S17.ArmCode (Space d) => c.1 t) :=
    (continuous_eval_const t).comp continuous_fst
  have hs : Continuous (fun c : S17.ArmCode (Space d) => c.1 s) :=
    (continuous_eval_const s).comp continuous_fst
  exact (ht.sub hs).norm

/-- The occupation clause of C7's modulus, verbatim (the second conjunct of
`T18PDc3bModulusC7`). -/
def O1BoxOccC7 {d : ℕ} (H β : ℝ) (code : S17.ArmCode (Space d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : unitInterval,
    (∀ s : unitInterval, s ≤ t → ‖code.1 s - code.1 0‖ ≤ δ) → (t : ℝ) * code.2 ≤ H * δ ^ β

/-- The rational times of the unit interval. -/
def o1boxRatTimes : Set unitInterval := {t | ∃ q : ℚ, (t : ℝ) = q}

theorem o1box_ratTimes_countable : o1boxRatTimes.Countable := by
  have h : o1boxRatTimes = Subtype.val ⁻¹' range ((↑) : ℚ → ℝ) := by
    ext t
    simp only [o1boxRatTimes, mem_ofPred_eq, mem_preimage, mem_range]
    exact ⟨fun ⟨q, hq⟩ => ⟨q, hq.symm⟩, fun ⟨q, hq⟩ => ⟨q, hq.symm⟩⟩
  rw [h]
  exact (countable_range _).preimage Subtype.val_injective

/-- **The occupation clause reduces to rational thresholds and rational times.** -/
theorem o1box_occC7_iff_rat {d : ℕ} {H β : ℝ} (code : S17.ArmCode (Space d)) :
    O1BoxOccC7 H β code ↔
      ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≤ 1 → ∀ t ∈ o1boxRatTimes,
        (∀ s : unitInterval, s ≤ t → ‖code.1 s - code.1 0‖ ≤ q) →
          (t : ℝ) * code.2 ≤ H * (q : ℝ) ^ β := by
  constructor
  · intro h q hq0 hq1 t _ hs
    exact h q hq0 hq1 t hs
  · intro h δ hδ0 hδ1 t hs
    set κ := code.2 with hκ
    -- step 1: every rational threshold `q ∈ [δ, 1]` and every rational time `t' ≤ t`
    have step1 : ∀ q : ℚ, δ ≤ (q : ℝ) → (q : ℝ) ≤ 1 → ∀ t' ∈ o1boxRatTimes, t' ≤ t →
        (t' : ℝ) * κ ≤ H * (q : ℝ) ^ β := fun q hq hq1 t' ht' htt =>
      h q (lt_of_lt_of_le hδ0 hq) hq1 t' ht' fun s hst =>
        (hs s (hst.trans htt)).trans hq
    -- step 2: pass to the real time `t`
    have step2 : ∀ q : ℚ, δ ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (t : ℝ) * κ ≤ H * (q : ℝ) ^ β := by
      intro q hq hq1
      by_contra hlt
      rw [not_le] at hlt
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have h0 : (0 : ℝ) ≤ H * (q : ℝ) ^ β := by
        have := step1 q hq hq1 0 ⟨0, by simp⟩ unitInterval.nonneg'
        simpa using this
      have hκ0 : 0 < κ := by
        by_contra h2
        rw [not_lt] at h2
        have : (t : ℝ) * κ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h2
        linarith
      have hlow : H * (q : ℝ) ^ β / κ < t := by rwa [div_lt_iff₀ hκ0]
      obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hlow
      have hq'0 : (0 : ℝ) ≤ q' := (div_nonneg h0 hκ0.le).trans hq'1.le
      have hq'1' : (q' : ℝ) ≤ 1 := hq'2.le.trans t.2.2
      have h3 := step1 q hq hq1 ⟨q', hq'0, hq'1'⟩ ⟨q', rfl⟩ (Subtype.coe_le_coe.mp hq'2.le)
      have hgt : H * (q : ℝ) ^ β < (q' : ℝ) * κ := (div_lt_iff₀ hκ0).mp hq'1
      exact absurd h3 (not_le.mpr hgt)
    -- step 3: pass to the real threshold `δ`
    rcases eq_or_lt_of_le hδ1 with hδe | hδlt
    · have := step2 1 (by rw [hδe]; simp) (by simp)
      simpa [hδe] using this
    · by_contra hlt
      rw [not_le] at hlt
      have hcont : ContinuousAt (fun x : ℝ => H * x ^ β) δ :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hδ0.ne'))
      have hev : ∀ᶠ x in 𝓝 δ, H * x ^ β < (t : ℝ) * κ := hcont.eventually (gt_mem_nhds hlt)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : δ < δ + ε) hδlt)
      have hdist : dist (q : ℝ) δ < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left (δ + ε) 1]
      have h1 := hball hdist
      have h2 := step2 q hq1.le (hq2.le.trans (min_le_right _ _))
      linarith

/-- **The occupation clause is Borel.** -/
theorem o1box_measurableSet_occC7 {d : ℕ} (H β : ℝ) :
    MeasurableSet {code : S17.ArmCode (Space d) | O1BoxOccC7 H β code} := by
  have hset : {code : S17.ArmCode (Space d) | O1BoxOccC7 H β code} =
      ⋂ q ∈ {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1}, ⋂ t ∈ o1boxRatTimes,
        ({code : S17.ArmCode (Space d) |
          ∀ s ∈ Iic t, ‖code.1 s - code.1 0‖ ≤ q}ᶜ ∪
          {code : S17.ArmCode (Space d) | (t : ℝ) * code.2 ≤ H * (q : ℝ) ^ β}) := by
    ext code
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_Iic]
    rw [o1box_occC7_iff_rat]
    constructor
    · intro h q hq t ht
      by_cases hA : ∀ s : unitInterval, s ≤ t → ‖code.1 s - code.1 0‖ ≤ q
      · exact Or.inr (h q hq.1 hq.2 t ht hA)
      · exact Or.inl hA
    · intro h q hq0 hq1 t ht hA
      rcases h q ⟨hq0, hq1⟩ t ht with h' | h'
      · exact absurd hA h'
      · exact h'
  rw [hset]
  refine MeasurableSet.biInter (Set.to_countable _) fun q _ =>
    MeasurableSet.biInter o1box_ratTimes_countable fun t _ => ?_
  have hA : IsClosed {code : S17.ArmCode (Space d) | ∀ s ∈ Iic t, ‖code.1 s - code.1 0‖ ≤ q} := by
    have : {code : S17.ArmCode (Space d) | ∀ s ∈ Iic t, ‖code.1 s - code.1 0‖ ≤ q} =
        ⋂ s ∈ Iic t, {code : S17.ArmCode (Space d) | ‖code.1 s - code.1 0‖ ≤ q} := by
      ext code; simp only [mem_ofPred_eq, mem_iInter]
    rw [this]
    refine isClosed_biInter fun s _ => isClosed_le ?_ continuous_const
    exact (((continuous_eval_const s).comp continuous_fst).sub
      ((continuous_eval_const (0 : unitInterval)).comp continuous_fst)).norm
  have hB : IsClosed {code : S17.ArmCode (Space d) | (t : ℝ) * code.2 ≤ H * (q : ℝ) ^ β} :=
    isClosed_le (continuous_const.mul continuous_snd) continuous_const
  exact hA.isOpen_compl.measurableSet.union hB.measurableSet

/-- C7's modulus is Borel. -/
theorem o1box_measurableSet_modulusC7 {d : ℕ} (H α β : ℝ) :
    MeasurableSet {code : S17.ArmCode (Space d) | T18PDc3bModulusC7 H α β code} := by
  have : {code : S17.ArmCode (Space d) | T18PDc3bModulusC7 H α β code} =
      {c : S17.ArmCode (Space d) |
        ∀ s t : unitInterval, ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} ∩
      {code : S17.ArmCode (Space d) | O1BoxOccC7 H β code} := by
    ext code; rfl
  rw [this]
  exact (o1box_isClosed_mod1 H α).measurableSet.inter (o1box_measurableSet_occC7 H β)

theorem o1box_continuous_t18Rescale {d : ℕ} (z : Space d) (r u : ℝ) :
    Continuous (t18Rescale z r u) := by
  have hg : Continuous (fun w : Space d => r⁻¹ • (w - z)) := by fun_prop
  have h1 : Continuous (fun γ : C(unitInterval, Space d) =>
      (⟨fun w => r⁻¹ • (w - z), hg⟩ : C(Space d, Space d)).comp γ) :=
    ContinuousMap.continuous_postcomp _
  exact (h1.comp continuous_fst).prodMk (continuous_snd.div_const u)

/-- **C7's arm class is Borel** (`adm.hEl` of every placed C7 datum). -/
theorem o1box_measurableSet_codeClassC7 {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) :
    MeasurableSet (t18CodeClassC7 z r u ρc H α β ℓm ℓp) := by
  have hM := o1box_measurableSet_modulusC7 (d := d) H α β
  have hres := o1box_continuous_t18Rescale z r u
  have hF : IsClosed {w : Space d | ρc * r ≤ cubicalRadius (w - z)} :=
    isClosed_le continuous_const (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
  have hr := t18d1r4r_isClosed_range_subset hF
  have e : t18CodeClassC7 z r u ρc H α β ℓm ℓp =
      ((fun PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) => t18Rescale z r u PQ.1) ⁻¹'
          {code | T18PDc3bModulusC7 H α β code}) ∩
      (((fun PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) =>
          t18Rescale z r u (t18pdc3bRev PQ.2)) ⁻¹' {code | T18PDc3bModulusC7 H α β code}) ∩
      ({PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) | PQ.1.2 / u ∈ Icc ℓm ℓp} ∩
      ({PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) | PQ.2.2 / u ∈ Icc ℓm ℓp} ∩
      ({PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
          range PQ.1.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)}} ∩
       {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
          range PQ.2.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)}})))) := by
    ext PQ; rfl
  rw [e]
  refine ((hres.comp continuous_fst).measurable hM).inter
    (((hres.comp (t18d1r4r_continuous_rev.comp continuous_snd)).measurable hM).inter
      ((isClosed_Icc.preimage ((continuous_snd.comp continuous_fst).div_const u)).measurableSet.inter
        ((isClosed_Icc.preimage ((continuous_snd.comp continuous_snd).div_const u)).measurableSet.inter
          ((hr.preimage continuous_fst).measurableSet.inter
            (hr.preimage continuous_snd).measurableSet))))

/-- **Finding F4: C7's modulus is NOT a closed condition** (so C7's class has no `IsClosed` proof like
C5's `t18o1_isClosed_codeClassR`; measurability is `o1box_measurableSet_codeClassC7`). With `H = 3`,
`α = β = 1`, clock `6` and direction `e = e_i`, the codes `a · min(2t, 1) e` satisfy the modulus for
`1 < a < 3/2` (the occupation hypothesis at `δ ≤ 1 < a` forces `2t ≤ δ/a`), but the limit `a = 1`
fails it at `δ = t = 1` (`6 > 3`): the occupation hypothesis is closed in the code, so the
implication is not. -/
theorem o1box_modulusC7_not_isClosed {d : ℕ} (i : Fin d) :
    ¬ IsClosed {code : S17.ArmCode (Space d) | T18PDc3bModulusC7 3 1 1 code} := by
  intro hcl
  set e : Space d := EuclideanSpace.single i (1 : ℝ) with he
  have hne : ‖e‖ = 1 := by simp [he]
  have hγc : Continuous (fun t : unitInterval => min (2 * (t : ℝ)) 1 • e) :=
    ((continuous_const.mul continuous_subtype_val).min continuous_const).smul continuous_const
  set γ : C(unitInterval, Space d) := ⟨fun t => min (2 * (t : ℝ)) 1 • e, hγc⟩ with hγ
  set φ : ℝ → S17.ArmCode (Space d) := fun a => (a • γ, 6) with hφ
  have hφc : Continuous φ := (continuous_id.smul continuous_const).prodMk continuous_const
  have hm0 : ∀ t : unitInterval, 0 ≤ min (2 * (t : ℝ)) 1 := fun t =>
    le_min (by linarith [t.2.1]) zero_le_one
  have happ : ∀ (a : ℝ) (t : unitInterval), (φ a).1 t = (a * min (2 * (t : ℝ)) 1) • e := by
    intro a t
    simp only [hφ, hγ, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_smul]
  have hnorm : ∀ (a x y : ℝ), ‖(a * x) • e - (a * y) • e‖ = |a| * |x - y| := by
    intro a x y
    rw [← sub_smul, norm_smul, hne, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul]
  have h0 : ∀ a : ℝ, (φ a).1 0 = 0 := by
    intro a
    rw [happ]
    simp
  -- for `a ∈ (1, 3/2)` the code is in the class
  have hin : ∀ a ∈ Ioo (1 : ℝ) (3 / 2), φ a ∈ {code : S17.ArmCode (Space d) |
      T18PDc3bModulusC7 3 1 1 code} := by
    intro a ha
    have ha0 : 0 < a := by linarith [ha.1]
    refine ⟨fun s t => ?_, fun δ hδ0 hδ1 t hprem => ?_⟩
    · rw [happ, happ, hnorm, abs_of_pos ha0, Real.rpow_one]
      have hl := abs_min_sub_min_le_max (2 * (t : ℝ)) 1 (2 * (s : ℝ)) 1
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hl
      have := abs_nonneg ((t : ℝ) - s)
      nlinarith [ha.2]
    · have h1 := hprem t le_rfl
      rw [happ, h0, sub_zero, norm_smul, hne, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ha0.le (hm0 t))] at h1
      show (t : ℝ) * 6 ≤ 3 * δ ^ (1 : ℝ)
      rw [Real.rpow_one]
      have hlt : min (2 * (t : ℝ)) 1 < 1 := by
        by_contra hge
        rw [not_lt] at hge
        nlinarith [ha.1]
      have hmin : min (2 * (t : ℝ)) 1 = 2 * t := by
        rcases min_choice (2 * (t : ℝ)) 1 with h | h
        · exact h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl 1)
      rw [hmin] at h1
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      nlinarith [ha.1]
  -- `a = 1` is not
  have hout : φ 1 ∉ {code : S17.ArmCode (Space d) | T18PDc3bModulusC7 3 1 1 code} := by
    rintro ⟨-, hocc⟩
    have := hocc 1 one_pos le_rfl 1 (fun s _ => by
      rw [happ, h0, sub_zero, norm_smul, hne, mul_one, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (hm0 s)]
      exact min_le_right _ _)
    change ((1 : unitInterval) : ℝ) * 6 ≤ 3 * (1 : ℝ) ^ (1 : ℝ) at this
    norm_num at this
  have hpre : IsClosed (φ ⁻¹' {code : S17.ArmCode (Space d) | T18PDc3bModulusC7 3 1 1 code}) :=
    hcl.preimage hφc
  have hsub : closure (Ioo (1 : ℝ) (3 / 2)) ⊆
      φ ⁻¹' {code : S17.ArmCode (Space d) | T18PDc3bModulusC7 3 1 1 code} :=
    closure_minimal hin hpre
  rw [closure_Ioo (by norm_num)] at hsub
  exact hout (hsub ⟨le_rfl, by norm_num⟩)

/-! ### The placed C7 datum satisfies C7's contract -/

/-- **C7's contract with the repaired buffer clause** (`T18C7Ctr` with `hbuff` weakened to `fL ≤ 0`
on the buffers, i.e. the convention `O1BoxConv` with some inner body; every other field verbatim). -/
structure T18C7CtrR {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (K : T18C7Consts) (θ : T18PDc3bArmData d)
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
  hsuppA : tsupport fL ⊆ {w | r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < K.ρc * r}
  hWin : θ.base.W ⊆ {w | cubicalRadius (w - z) < K.ρc * r}
  hK : θ.K ⊆ θ.base.B
  hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0
  hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1
  hcollar : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K
  hdisj : Disjoint θ.A0 θ.A1
  hEl : θ.base.El = t18CodeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
  ha : θ.base.a = K.a' * c r
  hb : θ.base.b = K.b' * c r
  hA : θ.base.A = K.A' * c r
  hrI : θ.base.rInactive = ENNReal.ofReal (K.rI * c r)
  hrG : θ.base.rGeneral = ENNReal.ofReal (K.rG * c r)
  hWB : θ.base.W ⊆ θ.base.B
  hother : ∀ (n : ℕ) (j : Fin n), {w | K.wm * r < cubicalRadius (w - z)} ⊆ θ.base.other n j
  hbuff : ∀ k, ∀ w ∈ θ.base.buffers k, fL w ≤ 0

/-- C7's contract implies the repaired one. -/
theorem T18C7Ctr.toR {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C7Consts} {θ : T18PDc3bArmData d}
    {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ : ℝ}
    (h : T18C7Ctr ξ c K θ z r fL UL c₁) : T18C7CtrR ξ c K θ z r fL UL c₁ :=
  { adm := h.adm, armAdm := h.armAdm, band := h.band, hf := h.hf, hU := h.hU, hc1 := h.hc1,
    hw := h.hw, hsupp := h.hsupp, hsuppA := h.hsuppA, hWin := h.hWin, hK := h.hK, hA0 := h.hA0,
    hA1 := h.hA1, hcollar := h.hcollar, hdisj := h.hdisj, hEl := h.hEl, ha := h.ha, hb := h.hb,
    hA := h.hA, hrI := h.hrI, hrG := h.hrG, hWB := h.hWB, hother := h.hother,
    hbuff := (o1boxConv_of_disjoint_tsupport h.hbuff).nonpos }

/-- **The placed C7 datum satisfies the repaired C7 contract** (every clause is dilation-covariant;
the eligible set and thresholds hold by definition; `El` is Borel by
`o1box_measurableSet_codeClassC7`). The buffer clause needs only `f ≤ 0` on the template buffers. -/
theorem o1box_placeC7r_ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts)
    (τ : T18O1Template d) (hτ : O1BoxGeomC7 K τ) (hbuf0 : ∀ k, ∀ u ∈ τ.buffers k, τ.f u ≤ 0)
    (z : Space d) {r : ℝ} (hr : 0 < r) :
    T18C7CtrR ξ c K (o1boxPlaceC7 ξ c c₁ K τ z r) z r (o1boxPlaceC7 ξ c c₁ K τ z r).base.f
      (o1boxPlaceC7 ξ c c₁ K τ z r).base.U c₁ := by
  have hr0 : r ≠ 0 := hr.ne'
  set h := t18o1Aff z hr0 with hh
  have hcoe : ⇑h = t18o1Pt z r := t18o1Aff_coe z hr0
  have hcl : closure (t18o1Pt z r '' τ.B ∪ t18o1Pt z r '' τ.Bt ∪ t18o1Pt z r '' τ.Ui) =
      t18o1Pt z r '' closure (τ.B ∪ τ.Bt ∪ τ.Ui) := by
    rw [← image_union, ← image_union, ← hcoe, h.image_closure]
  have hboxcpt : IsCompact (closure (τ.B ∪ τ.Bt ∪ τ.Ui)) := by
    refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * K.b_f)).of_isClosed_subset
      isClosed_closure fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius w).trans
      (mul_le_mul_of_nonneg_left (hτ.band hw).2 (Real.sqrt_nonneg _))
  have himgOpen : ∀ S : Set (Space d), IsOpen S → IsOpen (t18o1Pt z r '' S) := fun S hS => by
    rw [← hcoe]; exact h.isOpen_image.2 hS
  have himgMeas : ∀ S : Set (Space d), MeasurableSet S → MeasurableSet (t18o1Pt z r '' S) :=
    fun S hS => by
      rw [← hcoe, ← Homeomorph.toMeasurableEquiv_coe]
      exact (MeasurableEquiv.measurableSet_image _).2 hS
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  refine
    { adm := ?_
      armAdm := ?_
      band := ?_
      hf := rfl
      hU := rfl
      hc1 := rfl
      hw := fun w => rfl
      hsupp := ?_
      hsuppA := ?_
      hWin := ?_
      hK := image_mono hτ.hKB
      hA0 := ?_
      hA1 := ?_
      hcollar := ?_
      hdisj := ?_
      hEl := rfl
      ha := rfl
      hb := rfl
      hA := rfl
      hrI := rfl
      hrG := rfl
      hWB := image_mono hτ.hWB
      hother := ?_
      hbuff := ?_ }
  · exact
      { hf := (t18o1PlaceF τ z r).continuous
        hB := himgOpen _ hτ.hB
        hW := himgOpen _ hτ.hW
        hU := himgOpen _ hτ.hU
        hUB := image_mono hτ.hUB
        hBt := himgOpen _ hτ.hBt
        hUi := himgOpen _ hτ.hUi
        hbuf := fun k => himgOpen _ (hτ.hbuf k)
        hbufB := fun k => image_mono (hτ.hbufB k)
        hbufBt := fun k => image_mono (hτ.hbufBt k)
        hother := fun n i => himgOpen _ (hτ.hother n i)
        hEl := o1box_measurableSet_codeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
        hcpt := by
          show IsCompact (closure (t18o1Pt z r '' τ.B ∪ t18o1Pt z r '' τ.Bt ∪ t18o1Pt z r '' τ.Ui))
          rw [hcl, ← hcoe]
          exact hboxcpt.image h.continuous }
  · refine ⟨?_, himgMeas _ hτ.hA0m, himgMeas _ hτ.hA1m⟩
    show IsCompact (t18o1Pt z r '' τ.K)
    rw [← hcoe]; exact hτ.hKc.image h.continuous
  · show closure (t18o1Pt z r '' τ.B ∪ t18o1Pt z r '' τ.Bt ∪ t18o1Pt z r '' τ.Ui) ⊆ _
    rw [hcl]
    rintro _ ⟨u, hu, rfl⟩
    have hb := hτ.band hu
    simp only [mem_ofPred_eq, t18o1_cr_pt z hr u]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  · show tsupport ⇑(t18o1PlaceF τ z r) ⊆ t18o1Pt z r '' τ.W ∩ t18o1Pt z r '' τ.U
    rw [t18o1_tsupport_placeF τ z hr0]
    exact (image_mono hτ.hsupp).trans (image_inter_subset _ _ _)
  · show tsupport ⇑(t18o1PlaceF τ z r) ⊆ _
    rw [t18o1_tsupport_placeF τ z hr0]
    rintro _ ⟨u, hu, rfl⟩
    have hb := hτ.hann hu
    simp only [mem_ofPred_eq, t18o1_cr_pt z hr u]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hb := hτ.hWin hu
    simp only [mem_ofPred_eq, t18o1_cr_pt z hr u] at hb ⊢
    nlinarith
  · intro w hw
    show w ∈ t18o1Pt z r '' τ.A0
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hA0
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr, hw]; field_simp
  · intro w hw
    show w ∈ t18o1Pt z r '' τ.A1
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hA1
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr, hw]; field_simp
  · intro w hw
    show w ∈ t18o1Pt z r '' τ.K
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hcollar
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr]
    constructor
    · have := mul_le_mul_of_nonneg_left hw.1 hri.le
      rwa [show r⁻¹ * (K.ρc * r) = K.ρc by field_simp] at this
    · have := mul_le_mul_of_nonneg_left hw.2 hri.le
      rwa [show r⁻¹ * (2 * K.ρc * r) = 2 * K.ρc by field_simp] at this
  · show Disjoint (t18o1Pt z r '' τ.A0) (t18o1Pt z r '' τ.A1)
    rw [← hcoe]
    exact (disjoint_image_iff h.injective).2 hτ.hdisj
  · intro n j w hw
    show w ∈ t18o1Pt z r '' τ.other n j
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hotherExt n j
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr]
    have := mul_lt_mul_of_pos_left hw hri
    rwa [show r⁻¹ * (K.wm * r) = K.wm by field_simp] at this
  · intro k w hw
    have hw' : w ∈ t18o1Pt z r '' τ.buffers k := hw
    rw [t18o1_mem_pt_image z hr0] at hw'
    show t18o1PlaceF τ z r w ≤ 0
    simp only [t18o1PlaceF, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact hbuf0 k _ hw'

/-- **The placed C7 datum satisfies C7's contract `T18C7Ctr`** when the template satisfies the C7
unit contract `T18O1TemplateOKC7` (QAUDIT-9 §K5 item 1's route). -/
theorem o1box_placeC7_ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts)
    (τ : T18O1Template d) (hτ : T18O1TemplateOKC7 K τ) (z : Space d) {r : ℝ} (hr : 0 < r) :
    T18C7Ctr ξ c K (o1boxPlaceC7 ξ c c₁ K τ z r) z r (o1boxPlaceC7 ξ c c₁ K τ z r).base.f
      (o1boxPlaceC7 ξ c c₁ K τ z r).base.U c₁ := by
  have hR := o1box_placeC7r_ctr ξ c c₁ K τ hτ.1 (o1boxConv_of_disjoint_tsupport hτ.2).nonpos z hr
  have hr0 : r ≠ 0 := hr.ne'
  refine
    { adm := hR.adm, armAdm := hR.armAdm, band := hR.band, hf := hR.hf, hU := hR.hU,
      hc1 := hR.hc1, hw := hR.hw, hsupp := hR.hsupp, hsuppA := hR.hsuppA, hWin := hR.hWin,
      hK := hR.hK, hA0 := hR.hA0, hA1 := hR.hA1, hcollar := hR.hcollar, hdisj := hR.hdisj,
      hEl := hR.hEl, ha := hR.ha, hb := hR.hb, hA := hR.hA, hrI := hR.hrI, hrG := hR.hrG,
      hWB := hR.hWB, hother := hR.hother, hbuff := fun k => ?_ }
  show Disjoint (t18o1Pt z r '' τ.buffers k) (tsupport ⇑(t18o1PlaceF τ z r))
  rw [t18o1_tsupport_placeF τ z hr0, ← t18o1Aff_coe z hr0]
  exact (disjoint_image_iff (t18o1Aff z hr0).injective).2 (hτ.2 k)

/-- **The placed repaired-C7 datum satisfies the repaired C7 contract**, and its placed profile
satisfies the convention with the placed inner body. -/
theorem o1box_placeC7r_ctr' {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts)
    (Disc : Set (Space d)) (τ : T18O1Template d) (hτ : T18O1TemplateOKC7r K Disc τ)
    (z : Space d) {r : ℝ} (hr : 0 < r) :
    T18C7CtrR ξ c K (o1boxPlaceC7 ξ c c₁ K τ z r) z r (o1boxPlaceC7 ξ c c₁ K τ z r).base.f
        (o1boxPlaceC7 ξ c c₁ K τ z r).base.U c₁ ∧
      O1BoxConv (t18o1Pt z r '' Disc) (o1boxPlaceC7 ξ c c₁ K τ z r).base.f
        (o1boxPlaceC7 ξ c c₁ K τ z r).base.buffers ∧
      t18o1Pt z r '' Disc ⊆ {w | r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < K.ρc * r} := by
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨o1box_placeC7r_ctr ξ c c₁ K τ hτ.1 hτ.2.1.nonpos z hr, ⟨fun x hx => ?_, fun k => ?_⟩, ?_⟩
  · rw [t18o1_mem_pt_image z hr0]
    exact hτ.2.1.pos _ hx
  · show Disjoint (t18o1Pt z r '' τ.buffers k) (t18o1Pt z r '' Disc)
    rw [← t18o1Aff_coe z hr0]
    exact (disjoint_image_iff (t18o1Aff z hr0).injective).2 (hτ.2.1.buf k)
  · rintro _ ⟨u, hu, rfl⟩
    have hb := hτ.2.2 hu
    simp only [mem_ofPred_eq, t18o1_cr_pt z hr u]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

end PositiveQMetric

#print axioms PositiveQMetric.O1BoxConv.nonpos
#print axioms PositiveQMetric.o1boxConv_of_nonpos
#print axioms PositiveQMetric.o1boxConv_of_disjoint_tsupport
#print axioms PositiveQMetric.O1BoxConv.mono
#print axioms PositiveQMetric.O1BoxConv.safe
#print axioms PositiveQMetric.O1BoxInputG.mono
#print axioms PositiveQMetric.O1BoxInputG.map
#print axioms PositiveQMetric.o1box_C5_placedBoxInput
#print axioms PositiveQMetric.T18O1TemplateOKC7.toR
#print axioms PositiveQMetric.o1box_isClosed_mod1
#print axioms PositiveQMetric.o1box_ratTimes_countable
#print axioms PositiveQMetric.o1box_occC7_iff_rat
#print axioms PositiveQMetric.o1box_measurableSet_occC7
#print axioms PositiveQMetric.o1box_measurableSet_modulusC7
#print axioms PositiveQMetric.o1box_continuous_t18Rescale
#print axioms PositiveQMetric.o1box_measurableSet_codeClassC7
#print axioms PositiveQMetric.o1box_modulusC7_not_isClosed
#print axioms PositiveQMetric.T18C7Ctr.toR
#print axioms PositiveQMetric.o1box_placeC7r_ctr
#print axioms PositiveQMetric.o1box_placeC7_ctr
#print axioms PositiveQMetric.o1box_placeC7r_ctr'
