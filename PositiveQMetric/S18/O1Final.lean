import PositiveQMetric.S18.O1Coding
import PositiveQMetric.S18.O1Pers4Reg
import PositiveQMetric.S18.O1WitAmp
import PositiveQMetric.S18.O1CertSSplit2

/-!
# O1-Final: Lemma 13.28's construction input from the three inputs still being proved

`o1final_holds : O1PersCoreInputI p → O1FinalWitInput p → O1FinalDensInput p → O1CertSConstructInputAll p`.

The three inputs:
* `O1PersCoreInputI` — N4.2 with Lemma 13.23's insertion datum (O1-InsP's named input; being proved as
  `o1persCoreI_holds`);
* `O1FinalWitInput` — Lemma 13.30's witnesses in unit finite-menu form, PER SHIFT. This is the for-all form of the
  construction worker's `o1witMenu_holds` conclusion (`O1WitMenuSigAll`, `S18/O1WitMenuSig.lean`), restated here
  with the same body (`o1finalA` is `o1wmA`). The single-datum form `O1N47bWitAt` serves all shifts at once, which
  O1-Geo round 9 shows is too strong (unit magnitudes shrink with the shift), so the data here are chosen per shift
  as in `o1witMenu_build`;
* `O1FinalDensInput` — O1-PersP's `O1Pers4DensInput` (Lemma 2.9's annular density at the relaxed geometry) for every
  input of the gate.

Everything else is discharged by landed theorems:
* the regularity facts: `o1pers4_ports` (ports at the limit), `o1pers3_dens_closed` and `o1pers3_conn_limit`
  (relaxed retained annuli), the density input for `hS` — the pieces of `o1n47cReg_holds_dens`, used here without
  an assembly datum (below);
* the coding fact: `o1n47cCoding_holds_P` (O1-Coding). It needs ONE point of `o1n47cRegLim`. That point comes from
  the coupling itself (`o1final_regLim_nonempty`): when a capped level exists, the limit lands in the regularity set
  with probability `≥ 1 − (ηw + ηc + ηp) > 0`; when none exists, the uniformity is vacuous;
* insertion persistence (`o1n47c_ins_gen`, O1-InsP); persistence of a code (`o1n47b_persist`); N4.1 for codes;
  Lemma 13.27 on code-indexed bad sets (`o1n47b_uniform`); the geometry (`o1wGeom`);
* `O1BuildSlackInputAll → O1BuildProbInputAll → O1CertSConstructInputAll` (`o1robust_holds_all`,
  `o1split2_construct_all`).

**Why the coupling step avoids the assembly datum.** `O1N47bData` contains a code family, so a datum can only be built
once one code is known, and the only source of a code is a point of the regularity set — which the coupling provides.
`o1final_couple` therefore works with the datum's fields (`o1finalCfg`), and the datum is built afterwards.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The inputs -/

/-- The first metric of the unit configuration at scale `r` and centre `w` (O1-Geo's `o1wmA`, same body). -/
def o1finalA (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (r : ℝ) (w : Space p.d) (h : Distribution p.d) :
    LSCMetric (Space p.d) :=
  o1cfgPull (D h) (o1cfgAff w r) (o1cfgPos (i11RawUnit p c r w h)) (o1cfgPos_pos _)

/-- **Named input (Lemma 13.30's witnesses, unit finite-menu form, per shift)**: O1-Geo's `O1WitMenuSigAll`
(the for-all form of `o1witMenu_holds`), same body. -/
def O1FinalWitInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ (N : ℕ) (ηw : ℝ), 0 < ηw →
      ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∃ W : O1N47bWitData p.d N, O1N47bWitOK c₁ W ∧
        ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ w : Space p.d,
          i11Law p {h | ¬ O1N47bMarks W (o1finalA p D c ((64 : ℝ) ^ (j + σ)) w h)
            (o1finalA p E c ((64 : ℝ) ^ (j + σ)) w h)} ≤ ENNReal.ofReal ηw

/-- **Named input (Lemma 2.9's annular density at the relaxed geometry, for every input)**: O1-PersP's
`O1Pers4DensInput` for every canonical PreStrong pair and rescaling profile. -/
def O1FinalDensInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → O1Pers4DensInput p D E c

/-! ## §2. The coupling step without an assembly datum -/

/-- The unit configuration from the datum's fields (`o1n47bCfg` unfolded). -/
abbrev o1finalCfg (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (m : ℕ → RationalCube p.d) (E0 : Finset (Space p.d))
    (a C₀ H : ℝ) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) (h : Distribution p.d) : O1Cfg p.d :=
  o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h

/-- **N4.4 with the corrected facts, no datum.** Along capped levels and centres at a shift `σ ≥ σR`, N4.4's coupling
has, outside probability `ηw + ηc + ηp`: convergence; the approximants' regularity (cube menu, original constants)
and N4.1 for every code; and a limit in the relaxed regularity set `o1persReg ∩ o1pers3RegC`. Marks pass by the
per-shift witness bound; the relaxed retained annuli by the density bound `hS` and their closedness
(`o1pers3_dens_closed`, `o1pers3_conn_limit`); ports by `o1n47c_ports_limit` at the canonical limit pair. -/
theorem o1final_couple (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ cstar C : ℝ} {K₀ : T18C7Consts}
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C)
    (m : ℕ → RationalCube p.d) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (hE0 : E0.Nonempty) (ha : 0 < a)
    (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (G : O1SlackGeom p.d K₀) {N : ℕ} (W : O1N47bWitData p.d N)
    (hW : O1N47bWitOK c₁ W) (hm : O1Pers3LocFin m) (φd : Space p.d → ℕ → ℝ → ℝ)
    (hφd : ∀ x N r, 0 < r → 0 < φd x N r) {ηw ηc ηp : ℝ} (hηw : 0 ≤ ηw) (hηc : 0 ≤ ηc) (hηp : 0 ≤ ηp)
    (σ : ℤ) (hσ : G.σR ≤ σ)
    (hwit : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1N47bMarks W (o1finalCfg p D E c m E0 a C₀ H G.v σ j z h).A
        (o1finalCfg p D E c m E0 a C₀ H G.v σ j z h).B} ≤ ENNReal.ofReal ηw)
    (hden : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1Pers3Dens m φd (o1finalCfg p D E c m E0 a C₀ H G.v σ j z h).bit} ≤ ENNReal.ofReal ηc)
    (hports : ∀ {D' E' : Rule p}, Canonical p D' → PreStrong p D' → Canonical p E' → PreStrong p E' →
      ∀ θ : ℝ, 0 < θ → i11Law p {g | (⟨o1limSmul θ (D' g), E' g, fun _ => false⟩ : O1Cfg p.d) ∉
        o1n47cPortSet p K₀ c₁ cstar C N} ≤ ENNReal.ofReal ηp)
    (β : ℝ) (hβ : 0 < β) (js : ℕ → ℤ) (zs : ℕ → Space p.d)
    (hjs : ∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI := mΩ
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℕ → Ω → Distribution p.d, (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧
          ∃ Y : Ω → O1Cfg p.d, P {ω | ¬ (O1CfgConv
              (fun k => o1finalCfg p D E c m E0 a C₀ H G.v σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) ∧
            (∀ k, o1finalCfg p D E c m E0 a C₀ H G.v σ (js (φ k)) (zs (φ k)) (X k ω) ∈
                o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cstar C ∧
              ∀ n : O1N47bCode p.d,
                o1finalCfg p D E c m E0 a C₀ H G.v σ (js (φ k)) (zs (φ k)) (X k ω) ∈ o1n47bCodeSet p.ξ.1 c₁ n →
                  X k ω ∈ o1n47bCodeEv p D E c c₁ G.v σ (js (φ k)) (zs (φ k)) n) ∧
            Y ω ∈ o1persReg ∩ o1pers3RegC p K₀ c₁ cstar C N m (Real.toNNReal (C₀ + H / a)))} ≤
            ENNReal.ofReal (ηw + ηc + ηp) := by
  have hann : ∀ i, 0 < (o1persMenuAnn m i).2 := fun i => by
    show (0 : ℝ) < ((m i).2.1 : ℝ); exact_mod_cast (m i).2.2
  obtain ⟨φ, hφ, Dinf, Einf, hDc, hDp, hEc, hEp, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hgm, hgl, hθ, hae⟩ :=
    o1lim_coupling_at p hQ (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H) {r | 0 < r}
      (o1annmeas_placementInput p hQ hD hDpre hE hEpre hc (o1persMenuAnn m) hann E0 a C₀ H
        {r | 0 < r} fun _ hr => hr)
      (fun k => (64 : ℝ) ^ (js k + σ)) (fun k => o1n47b_scale_pos (js k) σ)
      (fun k => zs k + G.v (js k + σ))
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, Y, ?_⟩
  set C0 : ℝ≥0 := Real.toNNReal (C₀ + H / a) with hC0
  set cfg : ℕ → Distribution p.d → O1Cfg p.d :=
    fun k h => o1finalCfg p D E c m E0 a C₀ H G.v σ (js (φ k)) (zs (φ k)) h with hcfg
  have hae' : ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
      O1CfgConv (fun k => cfg k (X k ω)) (Y ω) := hae
  -- the approximants' facts at every copy, on one conull set
  have hfacts : ∀ᵐ ω ∂P, ∀ k,
      cfg k (X k ω) ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cstar C ∧
      ∀ n : O1N47bCode p.d, cfg k (X k ω) ∈ o1n47bCodeSet p.ξ.1 c₁ n →
        X k ω ∈ o1n47bCodeEv p D E c c₁ G.v σ (js (φ k)) (zs (φ k)) n := by
    refine ae_all_iff.2 fun k => ?_
    have h1 : ∀ᵐ h ∂i11Law p, cfg k h ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cstar C :=
      o1persN47_regAS p (o1persMenuAnn m) E0 a C₀ H ARev pRev b₂ c₁ G m (o1persMenuOuter m)
        (o1persMenuWork m) C0 cstar C hQ hD hDpre hE hEpre hc hann hcomp
        (o1persN47_conn m E0 hE0 ha hC₀ hH) (fun _ _ => univ) (fun _ _ => univ)
        (fun _ _ => univ) 0 σ hσ β hβ (js (φ k)) (hjs (φ k)) (zs (φ k))
    have h2 := o1n47b_codeEv_placed p hDpre hEpre c (o1persMenuAnn m) E0 a C₀ H c₁ G.v σ
      (js (φ k)) (zs (φ k)) (hc _ (o1n47b_scale_pos _ _)).1
    rw [← hXl k] at h1 h2
    exact ae_of_ae_map (hX k).aemeasurable (h1.and h2)
  -- the limit's almost-sure part (O1-Pers): bounded balls, rational density, frame
  have hlim0 : ∀ᵐ ω ∂P, ∀ y : O1Cfg p.d, y.A = o1limSmul θ (Dinf (g ω)) → y.B = Einf (g ω) →
      y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) :=
    ae_of_ae_map hgm.aemeasurable (by rw [hgl]; exact o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ)
  -- marks (the per-shift witness bound)
  have hmarks : P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ N y}} ≤ ENNReal.ofReal ηw :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl cfg Y univ {y | O1N47bMarks W y.A y.B}
      {y | O1CfgMarks p c₁ N y} (hae'.mono fun ω hω => ⟨hω.2.2, fun _ => mem_univ _⟩)
      (fun _ _ hconv _ hf => o1n47b_marks_relax hW (o1n47b_marks_closed hW hconv hf))
      (fun k => hwit (js (φ k)) (hjs (φ k)) (zs (φ k)))
  -- the relaxed retained annuli (the density bound `hS` and closedness)
  set Ret : Set (O1Cfg p.d) := {y | y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) →
    O1CfgAnnRet (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) C0 y} with hRet
  have hret : P {ω | Y ω ∉ Ret} ≤ ENNReal.ofReal ηc :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl cfg Y
      (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cstar C) {y | O1Pers3Dens m φd y.bit} Ret
      (by filter_upwards [hae', hfacts] with ω hω hF; exact ⟨hω.2.2, fun k => (hF k).1⟩)
      (fun y yinf hconv hRA hf hL0 => by
        obtain ⟨⟨-, hbB, hdB⟩, -⟩ := hL0
        exact ⟨o1pers3_IO m, o1pers3_band m, o1pers3_dens_closed hconv m hm φd hφd hf,
          o1pers3_conn_limit hconv m C0 (fun k => (hRA k).1) (fun k => (hRA k).2.2.1)
            (fun k => (hRA k).2.2.2.2) hbB hdB⟩)
      (fun k => hden (js (φ k)) (hjs (φ k)) (zs (φ k)))
  -- ports at the canonical limit pair
  have hpt : P {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N} ≤ ENNReal.ofReal ηp :=
    o1n47c_ports_limit P g hgm hgl Y θ c₁ cstar C N ηp (hae'.mono fun ω hω => ⟨hω.1, hω.2.1⟩)
      (hports hDc hDp hEc hEp θ hθ)
  -- one conull set
  obtain ⟨V, hV, hVp⟩ := (hae'.and (hfacts.and hlim0)).exists_mem
  have hVnull : P Vᶜ = 0 := mem_ae_iff.1 hV
  have hkey : {ω | ¬ (O1CfgConv (fun k => cfg k (X k ω)) (Y ω) ∧
      (∀ k, cfg k (X k ω) ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cstar C ∧
        ∀ n : O1N47bCode p.d, cfg k (X k ω) ∈ o1n47bCodeSet p.ξ.1 c₁ n →
          X k ω ∈ o1n47bCodeEv p D E c c₁ G.v σ (js (φ k)) (zs (φ k)) n) ∧
      Y ω ∈ o1persReg ∩ o1pers3RegC p K₀ c₁ cstar C N m C0)} ⊆
      (({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ N y}} ∪ {ω | Y ω ∉ Ret}) ∪
        {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N}) ∪ Vᶜ := by
    intro ω hω
    by_contra hno
    simp only [mem_union, Set.mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hno
    obtain ⟨⟨⟨hmk, hrt⟩, hP'⟩, hωV⟩ := hno
    obtain ⟨⟨hA, hB, hconv⟩, hF, hL⟩ := hVp ω hωV
    apply hω
    have hL0 : Y ω ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) := hL (Y ω) hA hB
    have hcompY : MetricComparable (Y ω).A.toExtMetric (Y ω).B.toExtMetric cstar C :=
      o1pers2_comparable_closed hconv (Eventually.of_forall fun k => (hF k).1.2.2.2.1)
    obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := id hL0
    exact ⟨hconv, hF, ⟨hbA, hbB, hdB⟩, ⟨⟨hcompY, t18wl_continuous_val_of_mbb _ hbA,
      t18wl_continuous_val_of_mbb _ hbB⟩, hframe, hmk, hP' hL0 hcompY⟩, hrt hL0⟩
  calc _ ≤ P ((({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ N y}} ∪ {ω | Y ω ∉ Ret}) ∪
          {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N}) ∪ Vᶜ) := measure_mono hkey
    _ ≤ P (({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ N y}} ∪ {ω | Y ω ∉ Ret}) ∪
          {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N}) + P Vᶜ := measure_union_le _ _
    _ ≤ ((P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ N y}} + P {ω | Y ω ∉ Ret}) +
          P {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N}) + 0 := by
        rw [hVnull]
        exact add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl
    _ ≤ ((ENNReal.ofReal ηw + ENNReal.ofReal ηc) + ENNReal.ofReal ηp) + 0 :=
        add_le_add (add_le_add (add_le_add hmarks hret) hpt) le_rfl
    _ = ENNReal.ofReal (ηw + ηc + ηp) := by
        rw [add_zero, ENNReal.ofReal_add (add_nonneg hηw hηc) hηp, ENNReal.ofReal_add hηw hηc]

/-- **One point of the relaxed regularity set** (the coding's only extra input): if a capped level exists and the
budgets sum to less than `1`, the coupling's limit lands in `o1persReg ∩ o1pers3RegC` with positive probability. -/
theorem o1final_regLim_nonempty (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ cstar C : ℝ} {K₀ : T18C7Consts}
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C)
    (m : ℕ → RationalCube p.d) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (hE0 : E0.Nonempty) (ha : 0 < a)
    (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (G : O1SlackGeom p.d K₀) {N : ℕ} (W : O1N47bWitData p.d N)
    (hW : O1N47bWitOK c₁ W) (hm : O1Pers3LocFin m) (φd : Space p.d → ℕ → ℝ → ℝ)
    (hφd : ∀ x N r, 0 < r → 0 < φd x N r) {ηw ηc ηp : ℝ} (hηw : 0 ≤ ηw) (hηc : 0 ≤ ηc) (hηp : 0 ≤ ηp)
    (h1 : ηw + ηc + ηp < 1) (σ : ℤ) (hσ : G.σR ≤ σ)
    (hwit : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1N47bMarks W (o1finalCfg p D E c m E0 a C₀ H G.v σ j z h).A
        (o1finalCfg p D E c m E0 a C₀ H G.v σ j z h).B} ≤ ENNReal.ofReal ηw)
    (hden : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1Pers3Dens m φd (o1finalCfg p D E c m E0 a C₀ H G.v σ j z h).bit} ≤ ENNReal.ofReal ηc)
    (hports : ∀ {D' E' : Rule p}, Canonical p D' → PreStrong p D' → Canonical p E' → PreStrong p E' →
      ∀ θ : ℝ, 0 < θ → i11Law p {g | (⟨o1limSmul θ (D' g), E' g, fun _ => false⟩ : O1Cfg p.d) ∉
        o1n47cPortSet p K₀ c₁ cstar C N} ≤ ENNReal.ofReal ηp)
    {j₀ : ℤ} (hj₀ : j₀ ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    (o1persReg ∩ o1pers3RegC p K₀ c₁ cstar C N m (Real.toNNReal (C₀ + H / a))).Nonempty := by
  obtain ⟨φ, -, Ω, mΩ, P, hP, X, -, -, Y, hbad⟩ :=
    o1final_couple p hQ hD hDpre hE hEpre hc hcomp m E0 a C₀ H hE0 ha hC₀ hH G W hW hm φd hφd hηw hηc hηp
      σ hσ hwit hden hports 1 one_pos (fun _ => j₀) (fun _ => 0) (fun _ => hj₀)
  let _ : MeasurableSpace Ω := mΩ
  by_contra hne
  have hall : {ω | ¬ (O1CfgConv
      (fun k => o1finalCfg p D E c m E0 a C₀ H G.v σ ((fun _ => j₀) (φ k)) ((fun _ => (0 : Space p.d)) (φ k))
        (X k ω)) (Y ω) ∧
      (∀ k, o1finalCfg p D E c m E0 a C₀ H G.v σ ((fun _ => j₀) (φ k)) ((fun _ => (0 : Space p.d)) (φ k))
          (X k ω) ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cstar C ∧
        ∀ n : O1N47bCode p.d,
          o1finalCfg p D E c m E0 a C₀ H G.v σ ((fun _ => j₀) (φ k)) ((fun _ => (0 : Space p.d)) (φ k)) (X k ω) ∈
            o1n47bCodeSet p.ξ.1 c₁ n →
            X k ω ∈ o1n47bCodeEv p D E c c₁ G.v σ ((fun _ => j₀) (φ k)) ((fun _ => (0 : Space p.d)) (φ k)) n) ∧
      Y ω ∈ o1persReg ∩ o1pers3RegC p K₀ c₁ cstar C N m (Real.toNNReal (C₀ + H / a)))} = univ :=
    eq_univ_of_forall fun ω hω => hne ⟨Y ω, hω.2.2⟩
  rw [hall, measure_univ] at hbad
  have : ENNReal.ofReal (ηw + ηc + ηp) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h1
  exact absurd hbad (not_le.2 this)

/-! ## §3. The extraction at one shift -/

/-- **N4.7 on code-indexed bad sets at one shift**, for a datum `T` whose witness datum serves the shift `σ`: the
coupling step (`o1final_couple`), then the construction with the datum (`O1PersCoreInputI`, relaxed family), a code
carrying it (`O1N47cCodingAt`), insertion persistence (`o1n47c_ins_gen`), persistence of the code on the relaxed menu
(`o1n47b_persist`) and N4.1. -/
theorem o1final_extract (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ η cstar C ηw ηc ηp : ℝ} {K₀ : T18C7Consts}
    (HP : O1PersCoreInputI p)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C)
    (T : O1N47bData p K₀) (hE0 : T.E0.Nonempty) (ha : 0 < T.a) (hC₀ : 0 ≤ T.C₀) (hH : 0 ≤ T.H)
    (hW : O1N47bWitOK c₁ T.W) (hm : O1Pers3LocFin T.m) (φd : Space p.d → ℕ → ℝ → ℝ)
    (hφd : ∀ x N r, 0 < r → 0 < φd x N r) (hηw : 0 ≤ ηw) (hηc : 0 ≤ ηc) (hηp : 0 ≤ ηp)
    (hη : ηw + ηc + ηp < η) (hη1 : η < 1) (σ : ℤ) (hσ : T.G.σR ≤ σ)
    (hwit : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1N47bMarks T.W (o1finalCfg p D E c T.m T.E0 T.a T.C₀ T.H T.G.v σ j z h).A
        (o1finalCfg p D E c T.m T.E0 T.a T.C₀ T.H T.G.v σ j z h).B} ≤ ENNReal.ofReal ηw)
    (hden : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1Pers3Dens T.m φd (o1finalCfg p D E c T.m T.E0 T.a T.C₀ T.H T.G.v σ j z h).bit} ≤
        ENNReal.ofReal ηc)
    (hports : ∀ {D' E' : Rule p}, Canonical p D' → PreStrong p D' → Canonical p E' → PreStrong p E' →
      ∀ θ : ℝ, 0 < θ → i11Law p {g | (⟨o1limSmul θ (D' g), E' g, fun _ => false⟩ : O1Cfg p.d) ∉
        o1n47cPortSet p K₀ c₁ cstar C T.N} ≤ ENNReal.ofReal ηp)
    (hcod : O1N47cCodingAt p K₀ c₁ cstar C T) (β : ℝ) (hβ : 0 < β) :
    O1N47bExtractAt p D E c c₁ ARev pRev b₂ η T.G T.codes σ β := by
  intro js zs hjs
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, Y, hbad⟩ :=
    o1final_couple p hQ hD hDpre hE hEpre hc hcomp T.m T.E0 T.a T.C₀ T.H hE0 ha hC₀ hH T.G T.W hW hm φd hφd
      hηw hηc hηp σ hσ hwit hden hports β hβ js zs hjs
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, ?_⟩
  set S : Set Ω := {ω | ∃ n K : ℕ, ∀ k ≥ K,
    X k ω ∉ o1n47bBad p D E c c₁ ARev b₂ T.G T.codes σ β (zs (φ k)) (js (φ k)) n} with hSdef
  have hkey : Sᶜ ⊆ {ω | ¬ (O1CfgConv
      (fun k => o1finalCfg p D E c T.m T.E0 T.a T.C₀ T.H T.G.v σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) ∧
      (∀ k, o1finalCfg p D E c T.m T.E0 T.a T.C₀ T.H T.G.v σ (js (φ k)) (zs (φ k)) (X k ω) ∈
          o1persRegAS T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (Real.toNNReal (T.C₀ + T.H / T.a)) cstar C ∧
        ∀ n : O1N47bCode p.d,
          o1finalCfg p D E c T.m T.E0 T.a T.C₀ T.H T.G.v σ (js (φ k)) (zs (φ k)) (X k ω) ∈
              o1n47bCodeSet p.ξ.1 c₁ n →
            X k ω ∈ o1n47bCodeEv p D E c c₁ T.G.v σ (js (φ k)) (zs (φ k)) n) ∧
      Y ω ∈ o1persReg ∩ o1pers3RegC p K₀ c₁ cstar C T.N T.m (Real.toNNReal (T.C₀ + T.H / T.a)))} := by
    intro ω hω hgood
    obtain ⟨hconv, hF, hRegLim⟩ := hgood
    apply hω
    have hRegLim' : Y ω ∈ o1n47cRegLim K₀ c₁ cstar C T := hRegLim
    obtain ⟨⟨-, hbB, hdB⟩, -⟩ := hRegLim
    -- N4.2 with Lemma 13.23's datum, on the relaxed family
    obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
      HP K₀ c₁ cstar C T.N (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 (Y ω)
        hRegLim'.2.1 hRegLim'.2.2
    -- Lemma 13.26 at the limit: a code carrying the datum
    obtain ⟨n, κ', -, hcs0, hcs, hCs, ⟨pc⟩, hIns⟩ := hcod.complete (Y ω) Λ κ hRegLim' hΛ hκ hgood
    -- Lemma 13.23: insertion persists
    have hins := o1n47c_ins_gen c₁ cstar C T σ β
      (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) hconv
      (Eventually.of_forall fun k => (hF k).1) hRegLim' (T.codes n).cert
      (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1) hIns
    -- N4.6 for the code, on the relaxed menu
    have hpers := o1n47b_persist hconv p.ξ.1 c₁ (T.codes n) (hcod.ok n).pin (o1pers3In T.m)
      (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 pc (o1pers3_band T.m) (o1pers3_IO T.m)
      (fun k => o1persN47_comparable_mono (hF k).1.2.2.2.1 hcs0 hcs hCs)
      (fun k => (o1pers3_regAS_sub T.m T.C0 cstar C (hF k).1).2.2.2.2)
      (fun k => (hF k).1.1) (fun k x => o1persN47_balls (hF k).1.2.2.1 x)
      (fun k => t18wl_continuous_val_of_mbb _ (hF k).1.2.1) (o1persN47_balls hbB) (o1persN47_dens hdB) hins
    obtain ⟨K, hK⟩ := eventually_atTop.1 hpers
    exact ⟨n, K, fun k hk => o1n47bBad_not_of_code ((hF k).2 (T.codes n) (hK k hk))⟩
  have hbound : P Sᶜ ≤ ENNReal.ofReal (ηw + ηc + ηp) := (measure_mono hkey).trans hbad
  by_contra hle
  have hle' : P S ≤ ENNReal.ofReal (1 - η) := not_lt.1 hle
  have h1 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le _ _
  have h2 : P S + P Sᶜ ≤ ENNReal.ofReal (1 - η + (ηw + ηc + ηp)) := by
    rw [ENNReal.ofReal_add (by linarith) (by linarith)]
    exact add_le_add hle' hbound
  have h3 : ENNReal.ofReal (1 - η + (ηw + ηc + ηp)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  exact absurd (h1.trans h2) (not_le.2 h3)

/-! ## §4. The assembly -/

/-- The anchor pattern `{e₀}` (one point of cubical radius `1`). -/
theorem o1final_anchor (p : Parameters) :
    ({o1wE0 p} : Finset (Space p.d)).Nonempty ∧
      ∀ e ∈ ({o1wE0 p} : Finset (Space p.d)), 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3 := by
  refine ⟨Finset.singleton_nonempty _, fun e he => ?_⟩
  rw [Finset.mem_singleton.1 he, o1w_cr_e0 p]
  norm_num

/-- **Lemma 13.28's uniformity (slack form) from the three inputs.** -/
theorem o1final_slack (p : Parameters) (HP : O1PersCoreInputI p) (HW : O1FinalWitInput p)
    (HD : O1FinalDensInput p) : O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  rcases le_or_gt 1 η with hη1 | hη1
  · exact o1split3_slack_of_uniform (o1wGeom p K₀ 0 0) (o1n47_uniform_of_one_le _ hη1)
  -- the original pair's comparison constants (Corollary 13.9)
  obtain ⟨cstar, C, hcs, hcomp⟩ := o1persN47_comparable_ae p hQ hD hDpre hE hEpre
  have hη4 : 0 < η / 4 := by positivity
  -- the anchor pattern, the success constants, the relaxed menu and its floor (`hS`)
  obtain ⟨hE0, hE0r⟩ := o1final_anchor p
  obtain ⟨a, C₀, H, ha, hC₀, hH, Hd⟩ := HD hQ hD hDpre hE hEpre c hc {o1wE0 p} hE0 hE0r
  obtain ⟨m, φd, hm, hφd, hden⟩ := Hd (η / 4) hη4
  -- the menu bound for the ports at the limit
  obtain ⟨N₀, hN₀⟩ := o1pers4_ports p hQ K₀ c₁ cstar C hcs hη4
  -- the per-shift witnesses at that count
  obtain ⟨σ₀, Hw⟩ := HW hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ N₀ (η / 4) hη4
  set G : O1SlackGeom p.d K₀ := o1wGeom p K₀ 0 σ₀ with hG
  have hGσ : G.σR = σ₀ := rfl
  by_cases hcap : (t18pdaCapLevels p D E c ARev pRev b₂).Nonempty
  swap
  · -- no capped level: the uniformity is vacuous
    exact o1split3_slack_of_uniform G fun σ _ β _ =>
      ⟨1, 1, one_pos, one_pos, fun j hj => absurd ⟨j, hj⟩ hcap⟩
  obtain ⟨j₀, hj₀⟩ := hcap
  -- one witness datum per shift (shifts below `σ₀` reuse the one at `σ₀`)
  obtain ⟨W₀, -⟩ := Hw σ₀ le_rfl
  have hWf : ∀ σ : ℤ, ∃ W : O1N47bWitData p.d N₀, σ₀ ≤ σ → O1N47bWitOK c₁ W ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ w : Space p.d,
        i11Law p {h | ¬ O1N47bMarks W (o1finalA p D c ((64 : ℝ) ^ (j + σ)) w h)
          (o1finalA p E c ((64 : ℝ) ^ (j + σ)) w h)} ≤ ENNReal.ofReal (η / 4) := fun σ => by
    by_cases hσ : σ₀ ≤ σ
    · obtain ⟨W, hW⟩ := Hw σ hσ
      exact ⟨W, fun _ => hW⟩
    · exact ⟨W₀, fun h => absurd h hσ⟩
  choose Wf hWf using hWf
  have hwit : ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1N47bMarks (Wf σ) (o1finalCfg p D E c m {o1wE0 p} a C₀ H G.v σ j z h).A
        (o1finalCfg p D E c m {o1wE0 p} a C₀ H G.v σ j z h).B} ≤ ENNReal.ofReal (η / 4) :=
    fun σ hσ j hj z => (hWf σ hσ).2 j hj (z + G.v (j + σ))
  have hden' : ∀ σ : ℤ, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1Pers3Dens m φd (o1finalCfg p D E c m {o1wE0 p} a C₀ H G.v σ j z h).bit} ≤
        ENNReal.ofReal (η / 4) :=
    fun σ j _ z => hden (j + σ) (z + G.v (j + σ))
  have hsum : η / 4 + η / 4 + η / 4 < 1 := by linarith
  -- one point of the regularity set (the coupling at `σ₀`), hence one code
  have hne := o1final_regLim_nonempty p hQ hD hDpre hE hEpre hc hcomp m {o1wE0 p} a C₀ H hE0 ha hC₀ hH G
    (Wf σ₀) (hWf σ₀ le_rfl).1 hm φd hφd hη4.le hη4.le hη4.le hsum σ₀ hGσ.ge (hwit σ₀ le_rfl) (hden' σ₀)
    (hN₀ N₀ le_rfl) hj₀
  obtain ⟨y, hy⟩ := hne
  obtain ⟨Λ, κ, -, -, τ, cert, -⟩ :=
    HP K₀ c₁ cstar C N₀ (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) (Real.toNNReal (C₀ + H / a)) y
      hy.2.1 hy.2.2
  -- the data (codes from O1-Coding)
  let T0 : O1N47bData p K₀ := ⟨m, {o1wE0 p}, a, C₀, H, N₀, G, Wf σ₀, η / 4, η / 4,
    {y | O1Pers3Dens m φd y.bit}, fun _ => ⟨τ, cert, Λ, κ⟩, fun _ _ _ => True⟩
  obtain ⟨codes, hcod⟩ := o1n47cCoding_holds_P HP c₁ cstar C T0 ⟨y, hy⟩
  let Tf : ℤ → O1N47bData p K₀ := fun σ => ⟨m, {o1wE0 p}, a, C₀, H, N₀, G, Wf σ, η / 4, η / 4,
    {y | O1Pers3Dens m φd y.bit}, codes, fun _ _ _ => True⟩
  have hcodf : ∀ σ, O1N47cCodingAt p K₀ c₁ cstar C (Tf σ) := fun σ => ⟨hcod.ok, hcod.complete⟩
  refine o1split3_slack_of_uniform G
    (o1n47b_uniform p hDpre hEpre (o17loc_canonical_mbb p hQ hE) G (fun _ _ => codes)
      (fun _ _ n => hcod.ok n) fun σ hσ β hβ => ?_)
  exact o1final_extract p hQ hD hDpre hE hEpre hc HP hcomp (Tf σ) hE0 ha hC₀ hH (hWf σ hσ).1 hm φd hφd
    hη4.le hη4.le hη4.le (by linarith) hη1 σ hσ (hwit σ hσ) (hden' σ) (hN₀ N₀ le_rfl) (hcodf σ) β hβ

/-- **O1-Final: Lemma 13.28's construction input from exactly the three inputs still being proved.** -/
theorem o1final_holds (p : Parameters) (HP : O1PersCoreInputI p) (HW : O1FinalWitInput p)
    (HD : O1FinalDensInput p) : O1CertSConstructInputAll p :=
  o1split2_construct_all p (o1robust_holds_all p (o1final_slack p HP HW HD))

end PositiveQMetric

#print axioms PositiveQMetric.o1final_couple
#print axioms PositiveQMetric.o1final_regLim_nonempty
#print axioms PositiveQMetric.o1final_extract
#print axioms PositiveQMetric.o1final_anchor
#print axioms PositiveQMetric.o1final_slack
#print axioms PositiveQMetric.o1final_holds
