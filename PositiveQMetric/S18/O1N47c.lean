import PositiveQMetric.S18.O1N47cReg
import PositiveQMetric.S18.O1InsPGlue
import PositiveQMetric.S18.O1CfgPers

/-!
# O1-N47c: Lemma 13.28's uniformity on the relaxed menu, with the corrected limit facts (rulings Q74, Q76)

The assembly `o1n47b_holds` (`S18/O1N47b.lean`) restated after AUD-P (`planning/audits/AUD-P.md`, ruling Q76) and
O1-Pers round 2:

* **The construction input of `o1n47b_holds` is discharged** (`o1n47b_holds_P`, by O1-Geo's `o1cfgPers_holds`).
* **The limit regularity is O1-PersP's corrected `O1N47cRegFacts`** (`S18/O1N47cReg.lean`): the original pair's
  approximant bound for `T.SK`, the passage of the retained annuli to the limit on the RELAXED menu (`o1pers3In`,
  `o1pers3Out`, `o1pers3Work`), and the port data at the canonical limit pair with probability `≥ 1 − ηp`. The limit
  lies in `o1n47cRegLim = o1persReg ∩ o1pers3RegC` (relaxed retained annuli), not in `o1n47bRegLim` (cube menu).
* **Persistence of a code runs on the relaxed menu** (`o1n47b_persist` with `o1pers3_band`, `o1pers3_IO`); the
  approximants' relaxed connectors come from their cube-menu connectors (`o1pers3_regAS_sub`).
* **The insertion datum is Lemma 13.23's own form on the relaxed menu**, `o1n47cInsLim T C = o1insPLim (o1pers3In
  T.m) (o1pers3Out T.m) (o1pers3Work T.m) id T.C0 C`, and **insertion persistence is PROVED** for it
  (`o1n47c_ins_gen`; corrected form `o1n47c_ins : O1PersN47InsInputS`, AUD-P (3′)) from O1-InsP's
  `o1insP_holds_gen`. The cube-menu datum (`o1insP_n47b_ins`) does not fit here: its regularity set
  `o1n47bRegLim` asks for the cube-menu retained annuli at the limit, which do not pass (O1-Pers round 2), and the
  construction can only output a datum on a family whose retained annuli the limit has.
* **The construction carries the insertion room**: O1-InsP's `O1PersCoreInputI` (in progress as
  `o1persCoreI_holds`), used on the relaxed family; **the coding fact carries it too** (`O1N47cCodingAt`: its
  hypothesis is `O1PersCoreInputI`'s output, and it outputs the datum for each code's certificate).

## The inputs of `o1n47c_holds`

| input | content |
|---|---|
| `O1PersCoreInputI` | N4.2 with Lemma 13.23's datum in the output (O1-InsP's named input) |
| `O1N47cLimitInputAll` | data `O1N47bData` and a port budget `ηp`, `ηw + ηc + ηp < η`, with `O1N47cFacts`: |
| — `O1N47bWitAt` | Lemma 13.30's witnesses, finite rational menu, unit scale (unchanged) |
| — `O1N47cRegFacts` | O1-PersP's corrected N4.5(a) facts (relaxed retained annuli, ports with budget `ηp`) |
| — `O1N47cCodingAt` | Lemma 13.26 at the limit on the relaxed menu, carrying the insertion datum |
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §0. The construction input of `o1n47b_holds`, discharged -/

/-- **`o1n47b_holds` with the construction PROVED** (O1-Geo's `o1cfgPers_holds`): only the limit input remains. -/
theorem o1n47b_holds_P (p : Parameters) (HL : O1N47bLimitInputAll p) : O1BuildSlackInputAll p :=
  o1n47b_holds p (o1cfgPers_holds p) HL

variable {p : Parameters} {K₀ : T18C7Consts}

/-! ## §1. The insertion datum on the relaxed menu, and its persistence (PROVED) -/

/-- **The limit's insertion datum** for the restated assembly: Lemma 13.23's persistable datum (`o1insPLim`) for the
relaxed menu of the data's cubes, the identity code, the connector constant `T.C0` and the comparison constant `C`.
(The data's own field `T.InsLim` is not used by the restatement.) -/
abbrev o1n47cInsLim (T : O1N47bData p K₀) (C : ℝ) :
    O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop :=
  o1insPLim (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 C

/-- **Insertion persistence for the restated assembly, PROVED** (O1-InsP's `o1insP_holds_gen` on the relaxed menu):
approximants in the cube-menu regularity set `o1n47bRegAS` lie in the relaxed one (`o1pers3_regAS_sub`), and the
limit regularity `o1n47cRegLim` lies in `o1persReg`. -/
theorem o1n47c_ins_gen (c₁ cstar C : ℝ) (T : O1N47bData p K₀) :
    O1PersN47InsInput (o1n47bRegAS T cstar C) (fun _ _ => o1n47cRegLim K₀ c₁ cstar C T) (o1n47cInsLim T C) := by
  have h := o1insP_holds_gen (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 cstar C
    (o1pers3_band T.m) (o1pers3_IO T.m) (fun _ _ => o1n47cRegLim K₀ c₁ cstar C T)
    (fun _ _ => inter_subset_left)
  intro σ β y yinf hconv hreg hR cert θ hI
  exact h σ β y yinf hconv (hreg.mono fun k hk => o1pers3_regAS_sub T.m T.C0 cstar C hk) hR cert θ hI

/-- **The corrected form (AUD-P (3′), ruling Q76), PROVED**: arm data restricted to placed templates. -/
theorem o1n47c_ins (c₁ cstar C : ℝ) (T : O1N47bData p K₀) :
    O1PersN47InsInputS p.ξ.1 c₁ (o1n47bRegAS T cstar C) (fun _ _ => o1n47cRegLim K₀ c₁ cstar C T)
      (o1n47cInsLim T C) :=
  o1persN47InsInputS_of _ _ (o1n47c_ins_gen c₁ cstar C T)

/-! ## §2. The named inputs -/

/-- **Lemma 13.26 at the limit, on the relaxed menu, carrying the insertion room**: the family `T.codes` is good
(`O1N47bCodeOK`), and every persistable unit certificate WITH Lemma 13.23's datum of a regular limit (the output of
`O1PersCoreInputI` on the relaxed family) is approximated by a code: the code's certificate is a persistable
certificate of the limit on the relaxed menu (room `κ' > 0`), its comparison constants contain `(c*, C)`, and the
limit has Lemma 13.23's datum for the code's certificate at the code's unit label. -/
structure O1N47cCodingAt (p : Parameters) (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (T : O1N47bData p K₀) : Prop where
  ok : ∀ n, O1N47bCodeOK p K₀ c₁ (T.codes n)
  complete : ∀ (y : O1Cfg p.d) (Λ κ : ℝ), y ∈ o1n47cRegLim K₀ c₁ cstar C T → 0 < Λ → 0 < κ →
    y ∈ o1persGoodP K₀ p.ξ.1 c₁ (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 cstar C
      (o1n47cInsLim T C) Λ κ →
    ∃ (n : ℕ) (κ' : ℝ), 0 < κ' ∧ 0 < (T.codes n).cert.cstar ∧ (T.codes n).cert.cstar ≤ cstar ∧
      C ≤ (T.codes n).cert.C ∧
      Nonempty (O1PersCert y.A y.B (T.codes n).cert (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m)
        (fun i => y.bit i = true) T.C0 κ') ∧
      o1n47cInsLim T C y (T.codes n).cert (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1)

/-- **The limit facts of the restatement** (original pair's comparison constants `(c*, C)`, port budget `ηp`). -/
structure O1N47cFacts (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ cstar C : ℝ)
    (T : O1N47bData p K₀) (ηp : ℝ) : Prop where
  E0_ne : T.E0.Nonempty
  a_pos : 0 < T.a
  C₀_nn : 0 ≤ T.C₀
  H_nn : 0 ≤ T.H
  ηw_nn : 0 ≤ T.ηw
  witOK : O1N47bWitOK c₁ T.W
  wit : O1N47bWitAt p D E c ARev pRev b₂ T
  reg : O1N47cRegFacts p D E c c₁ ARev pRev b₂ cstar C T ηp
  coding : O1N47cCodingAt p K₀ c₁ cstar C T

/-- **The limit input for every input of field 4's O1 gate** (as `O1N47bLimitInputAll`, with the port budget). -/
def O1N47cLimitInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ cstar C : ℝ, 0 < cstar →
      (∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C) →
    ∀ η : ℝ, 0 < η → η < 1 →
      ∃ (T : O1N47bData p K₀) (ηp : ℝ), T.ηw + T.ηc + ηp < η ∧ O1N47cFacts p D E c c₁ ARev pRev b₂ cstar C T ηp

/-! ## §3. The extraction -/

/-- **N4.7 on code-indexed bad sets, restated.** Along any capped levels and centres, N4.4's coupling has, with
probability `≥ 1 − (ηw + ηc + ηp) > 1 − η`, a limit in `o1n47cRegLim` (marks by the menu witnesses; relaxed
retained annuli by `hS` and their passage; ports at the canonical limit pair; comparability, frame, a.s. part
PROVED), hence certified with Lemma 13.23's datum (`O1PersCoreInputI`, relaxed family), hence by a code carrying the
datum (`O1N47cCodingAt`), whose insertion persists (`o1n47c_ins_gen`, PROVED) and which persists on the relaxed menu
to every late approximant (`o1n47b_persist`) and places to the code event (N4.1). -/
theorem o1n47c_extract (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ η cstar C ηp : ℝ} {K₀ : T18C7Consts}
    (HP : O1PersCoreInputI p)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C)
    (T : O1N47bData p K₀) (hT : O1N47cFacts p D E c c₁ ARev pRev b₂ cstar C T ηp)
    (hη : T.ηw + T.ηc + ηp < η) (hη1 : η < 1) (σ : ℤ) (hσ : T.G.σR ≤ σ) (β : ℝ) (hβ : 0 < β) :
    O1N47bExtractAt p D E c c₁ ARev pRev b₂ η T.G T.codes σ β := by
  intro js zs hjs
  have hann : ∀ i, 0 < (o1persMenuAnn T.m i).2 := fun i => by
    show (0 : ℝ) < ((T.m i).2.1 : ℝ); exact_mod_cast (T.m i).2.2
  obtain ⟨φ, hφ, Dinf, Einf, hDc, hDp, hEc, hEp, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hgm, hgl, hθ, hae⟩ :=
    o1lim_coupling_at p hQ (o1cfgAt p D E c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H) {r | 0 < r}
      (o1annmeas_placementInput p hQ hD hDpre hE hEpre hc (o1persMenuAnn T.m) hann T.E0 T.a T.C₀ T.H
        {r | 0 < r} fun _ hr => hr)
      (fun k => (64 : ℝ) ^ (js k + σ)) (fun k => o1n47b_scale_pos (js k) σ)
      (fun k => zs k + T.G.v (js k + σ))
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, ?_⟩
  -- the coupling in the notation of this file
  have hae' : ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
      O1CfgConv (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) := hae
  -- the approximants' facts at every copy, on one conull set
  have hfacts : ∀ᵐ ω ∂P, ∀ k,
      o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω) ∈ o1n47bRegAS T cstar C ∧
      ∀ n : O1N47bCode p.d, o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω) ∈ o1n47bCodeSet p.ξ.1 c₁ n →
        X k ω ∈ o1n47bCodeEv p D E c c₁ T.G.v σ (js (φ k)) (zs (φ k)) n := by
    refine ae_all_iff.2 fun k => ?_
    have h1 : ∀ᵐ h ∂i11Law p, o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h ∈ o1n47bRegAS T cstar C :=
      o1persN47_regAS p (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H ARev pRev b₂ c₁ T.G T.m (o1persMenuOuter T.m)
        (o1persMenuWork T.m) T.C0 cstar C hQ hD hDpre hE hEpre hc hann hcomp
        (o1persN47_conn T.m T.E0 hT.E0_ne hT.a_pos hT.C₀_nn hT.H_nn) (fun _ _ => univ) (fun _ _ => univ)
        (fun _ _ => univ) 0 σ hσ β hβ (js (φ k)) (hjs (φ k)) (zs (φ k))
    have h2 := o1n47b_codeEv_placed p hDpre hEpre c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H c₁ T.G.v σ
      (js (φ k)) (zs (φ k)) (hc _ (o1n47b_scale_pos _ _)).1
    rw [← hXl k] at h1 h2
    exact ae_of_ae_map (hX k).aemeasurable (h1.and h2)
  -- the limit's almost-sure part (O1-Pers): bounded balls, rational density, frame
  have hlim0 : ∀ᵐ ω ∂P, ∀ y : O1Cfg p.d, y.A = o1limSmul θ (Dinf (g ω)) → y.B = Einf (g ω) →
      y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) :=
    ae_of_ae_map hgm.aemeasurable (by rw [hgl]; exact o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ)
  -- the marks pass to the limit (reverse Fatou, the original pair's witness bound)
  have hmarks : P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ≤ ENNReal.ofReal T.ηw :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl
      (fun k h => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h) Y univ {y | O1N47bMarks T.W y.A y.B}
      {y | O1CfgMarks p c₁ T.N y} (hae'.mono fun ω hω => ⟨hω.2.2, fun _ => mem_univ _⟩)
      (fun _ _ hconv _ hf => o1n47b_marks_relax hT.witOK (o1n47b_marks_closed hT.witOK hconv hf))
      (fun k => hT.wit σ hσ (js (φ k)) (hjs (φ k)) (zs (φ k)))
  -- the relaxed retained annuli pass to the limit (the original pair's bound `hS`, O1-PersP's `closed`)
  set Ret : Set (O1Cfg p.d) := {y | y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) →
    O1CfgAnnRet (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 y} with hRet
  have hret : P {ω | Y ω ∉ Ret} ≤ ENNReal.ofReal T.ηc :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl
      (fun k h => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h) Y (o1n47bRegAS T cstar C) T.SK Ret
      (by filter_upwards [hae', hfacts] with ω hω hF; exact ⟨hω.2.2, fun k => (hF k).1⟩)
      (fun y yinf hconv hRA hf hL0 => hT.reg.closed y yinf hconv hRA hL0 hf)
      (fun k => hT.reg.hard σ hσ (js (φ k)) (hjs (φ k)) (zs (φ k)))
  -- the port data at the canonical limit pair (O1-PersP's `ports`)
  have hports : P {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C T.N} ≤ ENNReal.ofReal ηp :=
    o1n47c_ports_limit P g hgm hgl Y θ c₁ cstar C T.N ηp (hae'.mono fun ω hω => ⟨hω.1, hω.2.1⟩)
      (hT.reg.ports hDc hDp hEc hEp θ hθ)
  -- one conull set for all almost-sure facts
  obtain ⟨V, hV, hVp⟩ := (hae'.and (hfacts.and hlim0)).exists_mem
  have hVnull : P Vᶜ = 0 := mem_ae_iff.1 hV
  -- the key inclusion: a regular limit makes the copies leave the bad sets of some finite prefix
  set S : Set Ω := {ω | ∃ n K : ℕ, ∀ k ≥ K,
    X k ω ∉ o1n47bBad p D E c c₁ ARev b₂ T.G T.codes σ β (zs (φ k)) (js (φ k)) n} with hSdef
  have hkey : Sᶜ ⊆ (({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Ret}) ∪
      {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C T.N}) ∪ Vᶜ := by
    intro ω hω
    by_contra hno
    simp only [mem_union, Set.mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hno
    obtain ⟨⟨⟨hmk, hrt⟩, hpt⟩, hωV⟩ := hno
    obtain ⟨⟨hA, hB, hconv⟩, hF, hL⟩ := hVp ω hωV
    apply hω
    -- the limit's regularity (O1-PersP's placement)
    have hL0 : Y ω ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) := hL (Y ω) hA hB
    have hcompY : MetricComparable (Y ω).A.toExtMetric (Y ω).B.toExtMetric cstar C :=
      o1pers2_comparable_closed hconv (Eventually.of_forall fun k => (hF k).1.2.2.2.1)
    have hRegLim : Y ω ∈ o1n47cRegLim K₀ c₁ cstar C T :=
      o1n47c_regLim_of c₁ cstar C T hL0 hcompY hmk hpt (hrt hL0)
    obtain ⟨⟨hbA, hbB, hdB⟩, -⟩ := hL0
    -- N4.2 with Lemma 13.23's datum, on the relaxed family
    obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
      HP K₀ c₁ cstar C T.N (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 (Y ω)
        hRegLim.2.1 hRegLim.2.2
    -- Lemma 13.26 at the limit: a code carrying the datum
    obtain ⟨n, κ', -, hcs0, hcs, hCs, ⟨pc⟩, hIns⟩ := hT.coding.complete (Y ω) Λ κ hRegLim hΛ hκ hgood
    -- Lemma 13.23: insertion persists (PROVED)
    have hins := o1n47c_ins_gen c₁ cstar C T σ β
      (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) hconv
      (Eventually.of_forall fun k => (hF k).1) hRegLim (T.codes n).cert
      (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1) hIns
    -- N4.6 for the code, on the relaxed menu
    have hpers := o1n47b_persist hconv p.ξ.1 c₁ (T.codes n) (hT.coding.ok n).pin (o1pers3In T.m)
      (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 pc (o1pers3_band T.m) (o1pers3_IO T.m)
      (fun k => o1persN47_comparable_mono (hF k).1.2.2.2.1 hcs0 hcs hCs)
      (fun k => (o1pers3_regAS_sub T.m T.C0 cstar C (hF k).1).2.2.2.2)
      (fun k => (hF k).1.1) (fun k x => o1persN47_balls (hF k).1.2.2.1 x)
      (fun k => t18wl_continuous_val_of_mbb _ (hF k).1.2.1) (o1persN47_balls hbB) (o1persN47_dens hdB) hins
    -- N4.1 for the code: the copies are certified by the code, so they leave the bad sets from `n` on
    obtain ⟨K, hK⟩ := eventually_atTop.1 hpers
    exact ⟨n, K, fun k hk => o1n47bBad_not_of_code ((hF k).2 (T.codes n) (hK k hk))⟩
  -- the probability bound
  have hηc := hT.reg.ηc_nn
  have hηp := hT.reg.ηp_nn
  have hbound : P Sᶜ ≤ ENNReal.ofReal (T.ηw + T.ηc + ηp) := by
    calc P Sᶜ ≤ P ((({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Ret}) ∪
            {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C T.N}) ∪ Vᶜ) := measure_mono hkey
      _ ≤ P (({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Ret}) ∪
            {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C T.N}) + P Vᶜ := measure_union_le _ _
      _ ≤ ((P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} + P {ω | Y ω ∉ Ret}) +
            P {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C T.N}) + 0 := by
          rw [hVnull]
          exact add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl
      _ ≤ ((ENNReal.ofReal T.ηw + ENNReal.ofReal T.ηc) + ENNReal.ofReal ηp) + 0 :=
          add_le_add (add_le_add (add_le_add hmarks hret) hports) le_rfl
      _ = ENNReal.ofReal (T.ηw + T.ηc + ηp) := by
          rw [add_zero, ENNReal.ofReal_add (add_nonneg hT.ηw_nn hηc) hηp, ENNReal.ofReal_add hT.ηw_nn hηc]
  by_contra hle
  have hle' : P S ≤ ENNReal.ofReal (1 - η) := not_lt.1 hle
  have h1 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le _ _
  have h2 : P S + P Sᶜ ≤ ENNReal.ofReal (1 - η + (T.ηw + T.ηc + ηp)) := by
    rw [ENNReal.ofReal_add (by linarith) (by linarith [hT.ηw_nn])]
    exact add_le_add hle' hbound
  have h3 : ENNReal.ofReal (1 - η + (T.ηw + T.ηc + ηp)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  exact absurd (h1.trans h2) (not_le.2 h3)

/-! ## §4. The assembly -/

/-- **O1-N47c: Lemma 13.28's uniformity — `O1BuildSlackInputAll` from the construction with Lemma 13.23's datum
and the corrected limit facts** (relaxed menu; insertion persistence PROVED; regularity facts `O1N47cRegFacts`). -/
theorem o1n47c_holds (p : Parameters) (HP : O1PersCoreInputI p) (HL : O1N47cLimitInputAll p) :
    O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨cstar, C, hcs, hcomp⟩ := o1persN47_comparable_ae p hQ hD hDpre hE hEpre
  rcases lt_or_ge η 1 with hη1 | hη1
  · obtain ⟨T, ηp, hTη, hT⟩ :=
      HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp η hη hη1
    exact o1split3_slack_of_uniform T.G
      (o1n47b_uniform p hDpre hEpre (o17loc_canonical_mbb p hQ hE) T.G (fun _ _ => T.codes)
        (fun _ _ n => hT.coding.ok n)
        fun σ hσ β hβ => o1n47c_extract p hQ hD hDpre hE hEpre hc HP hcomp T hT hTη hη1 σ hσ β hβ)
  · obtain ⟨T, -, -, -⟩ := HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp
      (1 / 2) (by norm_num) (by norm_num)
    exact o1split3_slack_of_uniform T.G (o1n47_uniform_of_one_le T.G hη1)

end PositiveQMetric

#print axioms PositiveQMetric.o1n47b_holds_P
#print axioms PositiveQMetric.o1n47c_ins_gen
#print axioms PositiveQMetric.o1n47c_ins
#print axioms PositiveQMetric.o1n47c_extract
#print axioms PositiveQMetric.o1n47c_holds
