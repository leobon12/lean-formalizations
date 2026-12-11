import PositiveQMetric.S18.O1N47b
import PositiveQMetric.S18.O1CfgPers

/-!
# O1-Geo, round 9 (part 1): Lemma 13.30's finite-menu witnesses are per shift `σ` — the limit input restated

`O1N47bLimitInputAll` (O1-N47b) asks for ONE witness datum `T.W` (finite rational menu, finitely many patterns of
compact unit regions, finitely many magnitudes) serving EVERY shift `σ ≥ σR`:

* the unit configuration at `(σ, j, z)` lives at scale `64^{j+σ}`, while Lemma 13.30's witnesses live at the capped
  level `j`, i.e. at relative scale `64^{-σ}`; their unit magnitudes carry the factor
  `c(64^j) e^{ξ h_{64^j}} / c(64^{j+σ}) e^{ξ h_{64^{j+σ}}}`, which tends to `0` as `σ → ∞`, so finitely many magnitudes
  cannot serve all `σ`;
* witnesses of fixed unit magnitude at every `σ` would need low-ratio witnesses AT the placement level `j + σ`, i.e.
  capped levels at bounded gaps, which is not among the hypotheses (`t18pdaCapLevels` is any set of levels with
  capped probability `≥ pRev`).

The paper fixes the shift first: "choose a fixed microscopic ratio small enough that the footprints fit" (4142–4143),
and Lemma 13.28's menu hypothesis is "under every law in the family" of ONE such ratio. The uniformity assembly
(`o1n47b_uniform`) also works one `σ` at a time (its code family may depend on `σ`). So the weakest correct form
indexes the data by `σ`, with the geometry `G` common:

* `O1N47bFactsAt T σ`: `O1N47bFacts` with the two per-level bounds (`wit`, `hard`) at the one shift `σ`;
* `O1N47bLimitInputSig p`: one geometry `G`, and for every `σ ≥ G.σR` data `T` with `T.G = G` and the facts at `σ`;
* `o1n47b_limitSig_of_limit`: the landed input implies it (nothing is lost);
* `o1witMenu_extract`: O1-N47b's `o1n47b_extract` with the facts at `σ` only (same proof);
* **`o1witMenu_build`**: `O1CfgPersCoreInput → O1N47bLimitInputSig → O1BuildSlackInputAll` (as `o1n47b_holds`);
* `O1WitMenuSigAll p`: Lemma 13.30's witnesses in unit finite-menu form per shift — for every count `N` and budget
  `ηw > 0` a threshold `σ₀` and, at every `σ ≥ σ₀`, a datum `W` (`O1N47bWitOK`) missing with probability `≤ ηw`
  at every capped level and every centre; `o1n47b_witAt_of_sig` turns it into the `wit` field of
  `O1N47bFactsAt` for any data with that `W`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

variable {p : Parameters} {K₀ : T18C7Consts}

/-! ## §1. The unit configuration's two metrics -/

/-- The unit configuration's first metric at scale `r` and centre `w` (`o1cfgAt`'s `A`; it does not depend on the
menu data). -/
def o1wmA (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (r : ℝ) (w : Space p.d) (h : Distribution p.d) :
    LSCMetric (Space p.d) :=
  o1cfgPull (D h) (o1cfgAff w r) (o1cfgPos (i11RawUnit p c r w h)) (o1cfgPos_pos _)

theorem o1cfgAt_A_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H r : ℝ) (w : Space p.d) (h : Distribution p.d) :
    (o1cfgAt p D E c ann E0 a C₀ H r w h).A = o1wmA p D c r w h := rfl

theorem o1cfgAt_B_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H r : ℝ) (w : Space p.d) (h : Distribution p.d) :
    (o1cfgAt p D E c ann E0 a C₀ H r w h).B = o1wmA p E c r w h := rfl

/-! ## §2. The facts at one shift -/

/-- **The limit facts at one shift `σ`**: `O1N47bFacts` with the per-level witness and closed-clause bounds at `σ`
only (the other fields unchanged). -/
structure O1N47bFactsAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ cstar C : ℝ)
    (T : O1N47bData p K₀) (σ : ℤ) : Prop where
  E0_ne : T.E0.Nonempty
  a_pos : 0 < T.a
  C₀_nn : 0 ≤ T.C₀
  H_nn : 0 ≤ T.H
  ηw_nn : 0 ≤ T.ηw
  ηc_nn : 0 ≤ T.ηc
  witOK : O1N47bWitOK c₁ T.W
  wit : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p {h | ¬ O1N47bMarks T.W (o1n47bCfg p D E c T σ j z h).A (o1n47bCfg p D E c T σ j z h).B} ≤
      ENNReal.ofReal T.ηw
  hard : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p {h | o1n47bCfg p D E c T σ j z h ∉ T.SK} ≤ ENNReal.ofReal T.ηc
  hard_closed : O1N47bHardClosed p K₀ c₁ cstar C T
  coding : O1N47bCodingAt p K₀ c₁ cstar C T
  ins : O1PersN47InsInput (o1n47bRegAS T cstar C) (fun _ _ => o1n47bRegLim K₀ c₁ cstar C T) T.InsLim

/-- The facts at every shift give the facts at each shift `σ ≥ σR`. -/
theorem o1n47b_factsAt_of_facts {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ cstar C : ℝ}
    {T : O1N47bData p K₀} (hT : O1N47bFacts p D E c c₁ ARev pRev b₂ cstar C T) {σ : ℤ} (hσ : T.G.σR ≤ σ) :
    O1N47bFactsAt p D E c c₁ ARev pRev b₂ cstar C T σ :=
  ⟨hT.E0_ne, hT.a_pos, hT.C₀_nn, hT.H_nn, hT.ηw_nn, hT.ηc_nn, hT.witOK, hT.wit σ hσ, hT.hard σ hσ,
    hT.hard_closed, hT.coding, hT.ins⟩

/-- **The limit input, indexed by the shift** (the weakest correct form of `O1N47bLimitInputAll`): one geometry `G`
and, at every shift `σ ≥ G.σR`, data on `G` with `ηw + ηc < η` and the facts at `σ`. -/
def O1N47bLimitInputSig (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ cstar C : ℝ, 0 < cstar →
      (∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C) →
    ∀ η : ℝ, 0 < η → η < 1 →
      ∃ G : O1SlackGeom p.d K₀, ∀ σ : ℤ, G.σR ≤ σ →
        ∃ T : O1N47bData p K₀, T.G = G ∧ T.ηw + T.ηc < η ∧ O1N47bFactsAt p D E c c₁ ARev pRev b₂ cstar C T σ

/-- The landed input implies the shift-indexed one. -/
theorem o1n47b_limitSig_of_limit (p : Parameters) (H : O1N47bLimitInputAll p) : O1N47bLimitInputSig p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp η hη hη1
  obtain ⟨T, hTη, hT⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp η hη hη1
  exact ⟨T.G, fun σ hσ => ⟨T, rfl, hTη, o1n47b_factsAt_of_facts hT hσ⟩⟩

/-! ## §3. The extraction at one shift (O1-N47b's `o1n47b_extract`, facts at `σ` only) -/

/-- **`o1n47b_extract` with the facts at the one shift `σ`** (the proof reads `wit` and `hard` only at `σ`). -/
theorem o1witMenu_extract (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ η cstar C : ℝ} {K₀ : T18C7Consts}
    (HP : O1CfgPersCoreInput p)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cstar C)
    (T : O1N47bData p K₀) (σ : ℤ) (hσ : T.G.σR ≤ σ)
    (hT : O1N47bFactsAt p D E c c₁ ARev pRev b₂ cstar C T σ)
    (hη : T.ηw + T.ηc < η) (hη1 : η < 1) (β : ℝ) (hβ : 0 < β) :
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
  have hae' : ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
      O1CfgConv (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) := hae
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
  have hlim0 : ∀ᵐ ω ∂P, ∀ y : O1Cfg p.d, y.A = o1limSmul θ (Dinf (g ω)) → y.B = Einf (g ω) →
      y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) :=
    ae_of_ae_map hgm.aemeasurable (by rw [hgl]; exact o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ)
  have hmarks : P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ≤ ENNReal.ofReal T.ηw :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl
      (fun k h => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h) Y univ {y | O1N47bMarks T.W y.A y.B}
      {y | O1CfgMarks p c₁ T.N y} (hae'.mono fun ω hω => ⟨hω.2.2, fun _ => mem_univ _⟩)
      (fun _ _ hconv _ hf => o1n47b_marks_relax hT.witOK (o1n47b_marks_closed hT.witOK hconv hf))
      (fun k => hT.wit (js (φ k)) (hjs (φ k)) (zs (φ k)))
  set Hard : Set (O1Cfg p.d) := {y | y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) →
    O1CfgPorts p K₀ c₁ cstar T.N y ∧
      S11.B_AnnularDensityInput T.m (o1persMenuWork T.m) (fun i => y.bit i = true) ∧
      S11.B_ActualConnectorInput y.B.toExtMetric T.m (o1persMenuOuter T.m) (o1persMenuWork T.m)
        (fun i => y.bit i = true) T.C0} with hHard
  have hhard : P {ω | Y ω ∉ Hard} ≤ ENNReal.ofReal T.ηc :=
    o1n47b_passage P (i11Law p) X (fun k => (hX k).aemeasurable) hXl
      (fun k h => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) h) Y (o1n47bRegAS T cstar C) T.SK Hard
      (by filter_upwards [hae', hfacts] with ω hω hF; exact ⟨hω.2.2, fun k => (hF k).1⟩)
      (fun y yinf hconv hRA hf hL0 => hT.hard_closed y yinf hconv hRA hL0 hf)
      (fun k => hT.hard (js (φ k)) (hjs (φ k)) (zs (φ k)))
  obtain ⟨V, hV, hVp⟩ := (hae'.and (hfacts.and hlim0)).exists_mem
  have hVnull : P Vᶜ = 0 := mem_ae_iff.1 hV
  set S : Set Ω := {ω | ∃ n K : ℕ, ∀ k ≥ K,
    X k ω ∉ o1n47bBad p D E c c₁ ARev b₂ T.G T.codes σ β (zs (φ k)) (js (φ k)) n} with hSdef
  have hkey : Sᶜ ⊆ ({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Hard}) ∪ Vᶜ := by
    intro ω hω
    by_contra hno
    simp only [mem_union, Set.mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hno
    obtain ⟨⟨hmk, hhd⟩, hωV⟩ := hno
    obtain ⟨⟨hA, hB, hconv⟩, hF, hL⟩ := hVp ω hωV
    apply hω
    have hL0 : Y ω ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) := hL (Y ω) hA hB
    obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := hL0
    obtain ⟨hports, hdens, hconnY⟩ := hhd ⟨⟨hbA, hbB, hdB⟩, hframe⟩
    have hcompY : MetricComparable (Y ω).A.toExtMetric (Y ω).B.toExtMetric cstar C :=
      o1pers2_comparable_closed hconv (Eventually.of_forall fun k => (hF k).1.2.2.2.1)
    have hRegB : O1CfgRegB p K₀ c₁ cstar C T.N (Y ω) :=
      ⟨⟨hcompY, t18wl_continuous_val_of_mbb _ hbA, t18wl_continuous_val_of_mbb _ hbB⟩, hframe, hmk, hports⟩
    have hret : O1CfgAnnRet T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (fun i => i) T.C0 (Y ω) :=
      ⟨o1persN47_menu_IO T.m, o1persN47_menu_band T.m, hdens, hconnY⟩
    have hRegLim : Y ω ∈ o1n47bRegLim K₀ c₁ cstar C T := ⟨⟨hbA, hbB, hdB⟩, hRegB, hret⟩
    obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
      HP K₀ c₁ cstar C T.N T.m (o1persMenuOuter T.m) (o1persMenuWork T.m) (fun i => i) T.C0 (Y ω) hRegB hret
    obtain ⟨n, κ', -, hcs0, hcs, hCs, ⟨pc⟩, hIns⟩ := hT.coding.complete (Y ω) Λ κ hRegLim hΛ hκ hgood
    have hins := hT.ins σ β (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) hconv
      (Eventually.of_forall fun k => (hF k).1) hRegLim (T.codes n).cert
      (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1) hIns
    have hpers := o1n47b_persist hconv p.ξ.1 c₁ (T.codes n) (hT.coding.ok n).pin T.m (o1persMenuOuter T.m)
      (o1persMenuWork T.m) (fun i => i) T.C0 pc (o1persN47_menu_band T.m) (o1persN47_menu_IO T.m)
      (fun k => o1persN47_comparable_mono (hF k).1.2.2.2.1 hcs0 hcs hCs) (fun k => (hF k).1.2.2.2.2)
      (fun k => (hF k).1.1) (fun k x => o1persN47_balls (hF k).1.2.2.1 x)
      (fun k => t18wl_continuous_val_of_mbb _ (hF k).1.2.1) (o1persN47_balls hbB) (o1persN47_dens hdB) hins
    obtain ⟨K, hK⟩ := eventually_atTop.1 hpers
    exact ⟨n, K, fun k hk => o1n47bBad_not_of_code ((hF k).2 (T.codes n) (hK k hk))⟩
  have hbound : P Sᶜ ≤ ENNReal.ofReal (T.ηw + T.ηc) := by
    calc P Sᶜ ≤ P (({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Hard}) ∪ Vᶜ) :=
          measure_mono hkey
      _ ≤ P ({ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} ∪ {ω | Y ω ∉ Hard}) + P Vᶜ :=
          measure_union_le _ _
      _ ≤ (P {ω | Y ω ∉ {y : O1Cfg p.d | O1CfgMarks p c₁ T.N y}} + P {ω | Y ω ∉ Hard}) + 0 := by
          rw [hVnull]; exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal T.ηw + ENNReal.ofReal T.ηc) + 0 := add_le_add (add_le_add hmarks hhard) le_rfl
      _ = ENNReal.ofReal (T.ηw + T.ηc) := by rw [add_zero, ENNReal.ofReal_add hT.ηw_nn hT.ηc_nn]
  by_contra hle
  have hle' : P S ≤ ENNReal.ofReal (1 - η) := not_lt.1 hle
  have h1 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le _ _
  have h2 : P S + P Sᶜ ≤ ENNReal.ofReal (1 - η + (T.ηw + T.ηc)) := by
    rw [ENNReal.ofReal_add (by linarith) (by linarith [hT.ηw_nn, hT.ηc_nn])]
    exact add_le_add hle' hbound
  have h3 : ENNReal.ofReal (1 - η + (T.ηw + T.ηc)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  exact absurd (h1.trans h2) (not_le.2 h3)

/-! ## §4. The assembly from the shift-indexed input -/

/-- **Lemma 13.28's uniformity from the shift-indexed limit input** (`o1n47b_holds` with the data chosen per shift;
the code family of `o1n47b_uniform` is the shift's own). -/
theorem o1witMenu_build (p : Parameters) (HP : O1CfgPersCoreInput p) (HL : O1N47bLimitInputSig p) :
    O1BuildSlackInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨cstar, C, hcs, hcomp⟩ := o1persN47_comparable_ae p hQ hD hDpre hE hEpre
  rcases lt_or_ge η 1 with hη1 | hη1
  · obtain ⟨G, hG⟩ :=
      HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp η hη hη1
    -- one datum per shift `≥ σR` (shifts below `σR` reuse the datum at `σR`)
    have hTf : ∀ σ : ℤ, ∃ T : O1N47bData p K₀, T.G = G ∧ T.ηw + T.ηc < η ∧
        O1N47bFactsAt p D E c c₁ ARev pRev b₂ cstar C T (max σ G.σR) :=
      fun σ => hG (max σ G.σR) (le_max_right _ _)
    choose Tf hTfG hTfη hTf using hTf
    have hmax : ∀ σ : ℤ, G.σR ≤ σ → max σ G.σR = σ := fun σ hσ => max_eq_left hσ
    refine o1split3_slack_of_uniform G
      (o1n47b_uniform p hDpre hEpre (o17loc_canonical_mbb p hQ hE) G (fun σ _ => (Tf σ).codes)
        (fun σ _ n => (hTf σ).coding.ok n) fun σ hσ β hβ => ?_)
    have hT := hTf σ
    rw [hmax σ hσ] at hT
    have hσ' : (Tf σ).G.σR ≤ σ := by rw [hTfG σ]; exact hσ
    have hext := o1witMenu_extract p hQ hD hDpre hE hEpre hc HP hcomp (Tf σ) σ hσ' hT (hTfη σ) hη1 β hβ
    rw [hTfG σ] at hext
    exact hext
  · obtain ⟨G, -⟩ := HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ cstar C hcs hcomp
      (1 / 2) (by norm_num) (by norm_num)
    exact o1split3_slack_of_uniform G (o1n47_uniform_of_one_le G hη1)

/-- The same from O1-Pers's construction input with the certificate constants (`O1PersCoreInputB`), which is PROVED
(`o1persCoreB_holds`). -/
theorem o1witMenu_build_B (p : Parameters) (HL : O1N47bLimitInputSig p) : O1BuildSlackInputAll p :=
  o1witMenu_build p (o1persCoreInputB_weaken (o1persCoreB_holds p)) HL

/-! ## §5. Lemma 13.30's witnesses in unit finite-menu form, per shift -/

/-- **Lemma 13.30's witnesses in unit finite-menu form, per shift** (the weakest correct form of `O1N47bWitAt`): for
every input of field 4's O1 gate, every witness count `N` and every budget `ηw > 0`, a threshold `σ₀` such that at
every shift `σ ≥ σ₀` one finite unit datum `W` (`O1N47bWitOK`: a fixed finite rational menu, finitely many patterns
of `N` disjoint compact regions in the unit shell, finitely many magnitudes with ratio `c₀ < c₁`) lacks a menu
witness with probability `≤ ηw` at every capped level `j` and every centre `w` of the unit configuration at scale
`64^{j+σ}`. -/
def O1WitMenuSigAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ (N : ℕ) (ηw : ℝ), 0 < ηw →
      ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∃ W : O1N47bWitData p.d N, O1N47bWitOK c₁ W ∧
        ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ w : Space p.d,
          i11Law p {h | ¬ O1N47bMarks W (o1wmA p D c ((64 : ℝ) ^ (j + σ)) w h)
            (o1wmA p E c ((64 : ℝ) ^ (j + σ)) w h)} ≤ ENNReal.ofReal ηw

/-- **The `wit` field at a shift from the per-shift supply**: any data whose witness datum is the supplied `W`
satisfy `O1N47bFactsAt.wit` at `σ` (the configuration's metrics do not depend on the other data, and the centre
`z + v(j+σ)` is one of the centres `w`). -/
theorem o1n47b_witAt_of_sig {D E : Rule p} {c : ℝ → ℝ} {ARev pRev b₂ : ℝ} {N : ℕ} {W : O1N47bWitData p.d N}
    {ηw : ℝ} {σ : ℤ}
    (hW : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ w : Space p.d,
      i11Law p {h | ¬ O1N47bMarks W (o1wmA p D c ((64 : ℝ) ^ (j + σ)) w h)
        (o1wmA p E c ((64 : ℝ) ^ (j + σ)) w h)} ≤ ENNReal.ofReal ηw)
    (T : O1N47bData p K₀) (hN : T.N = N) (hTW : HEq T.W W) (hη : ηw ≤ T.ηw) :
    ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ O1N47bMarks T.W (o1n47bCfg p D E c T σ j z h).A (o1n47bCfg p D E c T σ j z h).B} ≤
        ENNReal.ofReal T.ηw := by
  intro j hj z
  obtain ⟨m, E0, a, C₀, H, N', G, W', ηw', ηc, SK, codes, InsLim⟩ := T
  simp only at hN hTW hη ⊢
  subst hN
  cases hTW
  exact (hW j hj (z + G.v (j + σ))).trans (ENNReal.ofReal_le_ofReal hη)

end PositiveQMetric

#print axioms PositiveQMetric.o1cfgAt_A_eq
#print axioms PositiveQMetric.o1n47b_factsAt_of_facts
#print axioms PositiveQMetric.o1n47b_limitSig_of_limit
#print axioms PositiveQMetric.o1witMenu_extract
#print axioms PositiveQMetric.o1witMenu_build
#print axioms PositiveQMetric.o1witMenu_build_B
#print axioms PositiveQMetric.o1n47b_witAt_of_sig
