import PositiveQMetric.S18.O1Final
import PositiveQMetric.S18.C7Clk

/-!
# O1-FinalClk: Lemma 13.28's construction input for the records with `ℓp ≤ Hm`

`o1final_holds_clk : O1PersCoreInputClk p → O1FinalWitInput p → O1FinalDensInput p → O1CertSConstructInputClk p`.

The construction's insertion room is provable only for records with `K₀.ℓp ≤ K₀.Hm` (`o1persCoreI_holds_clk`,
`S18/O1CoreI.lean`: Lemma 13.21's compactness of C7's unit class needs it). So the wiring `o1final_holds` is restated
for that class:

* `O1PersCoreInputClk p` — `O1PersCoreInputI` for records with `ℓp ≤ Hm`, with exactly the binders of
  `o1persCoreI_holds_clk p` (record, `ℓp ≤ Hm`, then the clause of `O1PersCoreInputI`);
* `O1CertSConstructInputClk p` — the clause of `O1CertSConstructInputAll` for records with `ℓp ≤ Hm` (the hypothesis
  right after the record). It is defined HERE because `S18/C7Clk*.lean` had not landed; the two definitions must be
  merged when it does.

**Nothing else in the chain needs another record.** At one gate input with record `K₀`, the wiring uses: the
construction at `K₀` only (relaxed family, at one point of the regularity set and at each limit of the coupling);
`o1pers4_ports` at `K₀` (proved for every record); the geometry `o1wGeom p K₀`; `o1final_couple` and
`o1final_regLim_nonempty` (no construction, `K₀` as given); the coding through `o1n47cCoding_holds_of_mem` at `K₀`
(O1-Coding's `o1n47cCoding_holds_P` takes the whole `O1PersCoreInputI` but uses it at one record — the `_of_mem`
form avoids that); `o1n47b_uniform`, `o1robust_holds`, `o1split2_construct` at the one instance. The witness and
density inputs do not involve the record.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The restricted inputs and target -/

/-- **The construction with Lemma 13.23's datum at one record** (the clause of `O1PersCoreInputI` for `K₀`). -/
def O1PersCoreInputAt (p : Parameters) (K₀ : T18C7Consts) : Prop :=
  ∀ (c₁ cstar C : ℝ) (N : ℕ) {A : Type} (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d))
    (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg p.d),
    O1CfgRegB p K₀ c₁ cstar C N y → O1CfgAnnRet inner outer work code C0 y →
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      y ∈ o1persGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C (o1insPLim inner outer work code C0 C) Λ κ

/-- **Named input: `O1PersCoreInputI` for the records with `ℓp ≤ Hm`** (what `o1persCoreI_holds_clk p` delivers). -/
def O1PersCoreInputClk (p : Parameters) : Prop :=
  ∀ K₀ : T18C7Consts, K₀.ℓp ≤ K₀.Hm → O1PersCoreInputAt p K₀

/-- The unrestricted construction input gives the restricted one. -/
theorem o1persCoreInputClk_of_I {p : Parameters} (HP : O1PersCoreInputI p) : O1PersCoreInputClk p :=
  fun K₀ _ => HP K₀

/-! The restricted target `O1CertSConstructInputClk` (`O1CertSConstructInputAll` for the records with `ℓp ≤ Hm`) is
defined in `S18/C7Clk.lean` (8721619a6), token-identical to the copy this file first carried (orchestrator merge). -/

/-- The unrestricted target gives the restricted one. -/
theorem o1certSConstructInputClk_of_all {p : Parameters} (H : O1CertSConstructInputAll p) :
    O1CertSConstructInputClk p :=
  fun hQ _ _ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ _ η hη =>
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη

/-! ## §2. The extraction with the construction at one record -/

/-- **`o1final_extract` with the construction at the record `K₀` only.** -/
theorem o1finalClk_extract (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {c₁ ARev pRev b₂ η cstar C ηw ηc ηp : ℝ} {K₀ : T18C7Consts}
    (HPK : O1PersCoreInputAt p K₀)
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
    -- N4.2 with Lemma 13.23's datum, at the record `K₀`, on the relaxed family
    obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
      HPK c₁ cstar C T.N (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 (Y ω)
        hRegLim'.2.1 hRegLim'.2.2
    obtain ⟨n, κ', -, hcs0, hcs, hCs, ⟨pc⟩, hIns⟩ := hcod.complete (Y ω) Λ κ hRegLim' hΛ hκ hgood
    have hins := o1n47c_ins_gen c₁ cstar C T σ β
      (fun k => o1n47bCfg p D E c T σ (js (φ k)) (zs (φ k)) (X k ω)) (Y ω) hconv
      (Eventually.of_forall fun k => (hF k).1) hRegLim' (T.codes n).cert
      (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (T.codes n).τ 0 1) hIns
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

/-! ## §3. The assembly at one record -/

/-- **Lemma 13.28's uniformity (slack form) at one record**, from the construction at that record and the witness
and density inputs (`o1final_slack` with the construction used at `K₀` only). -/
theorem o1finalClk_slackAt (p : Parameters) (HW : O1FinalWitInput p) (HD : O1FinalDensInput p)
    (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (ARev pRev : ℝ) (hp0 : 0 < pRev)
    (hp1 : pRev ≤ 1) (b₂ : ℝ) (hb₂ : T18PDaRange p D E b₂) (c₁ : ℝ) (hc₁ : 1 < c₁ * b₂) (K₀ : T18C7Consts)
    (HPK : O1PersCoreInputAt p K₀) (η : ℝ) (hη : 0 < η) :
    O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ := by
  rcases le_or_gt 1 η with hη1 | hη1
  · exact o1split3_slack_of_uniform (o1wGeom p K₀ 0 0) (o1n47_uniform_of_one_le _ hη1)
  obtain ⟨cstar, C, hcs, hcomp⟩ := o1persN47_comparable_ae p hQ hD hDpre hE hEpre
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨hE0, hE0r⟩ := o1final_anchor p
  obtain ⟨a, C₀, H, ha, hC₀, hH, Hd⟩ := HD hQ hD hDpre hE hEpre c hc {o1wE0 p} hE0 hE0r
  obtain ⟨m, φd, hm, hφd, hden⟩ := Hd (η / 4) hη4
  obtain ⟨N₀, hN₀⟩ := o1pers4_ports p hQ K₀ c₁ cstar C hcs hη4
  obtain ⟨σ₀, Hw⟩ := HW hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ N₀ (η / 4) hη4
  set G : O1SlackGeom p.d K₀ := o1wGeom p K₀ 0 σ₀ with hG
  have hGσ : G.σR = σ₀ := rfl
  by_cases hcap : (t18pdaCapLevels p D E c ARev pRev b₂).Nonempty
  swap
  · exact o1split3_slack_of_uniform G fun σ _ β _ =>
      ⟨1, 1, one_pos, one_pos, fun j hj => absurd ⟨j, hj⟩ hcap⟩
  obtain ⟨j₀, hj₀⟩ := hcap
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
  -- one point of the regularity set (the coupling at `σ₀`), its construction at `K₀`, hence one code
  obtain ⟨y, hy⟩ := o1final_regLim_nonempty p hQ hD hDpre hE hEpre hc hcomp m {o1wE0 p} a C₀ H hE0 ha hC₀ hH G
    (Wf σ₀) (hWf σ₀ le_rfl).1 hm φd hφd hη4.le hη4.le hη4.le hsum σ₀ hGσ.ge (hwit σ₀ le_rfl) (hden' σ₀)
    (hN₀ N₀ le_rfl) hj₀
  obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
    HPK c₁ cstar C N₀ (o1pers3In m) (o1pers3Out m) (o1pers3Work m) (fun i => i) (Real.toNNReal (C₀ + H / a)) y
      hy.2.1 hy.2.2
  have hgood' := hgood
  obtain ⟨τ, cert, -⟩ := hgood'
  let T0 : O1N47bData p K₀ := ⟨m, {o1wE0 p}, a, C₀, H, N₀, G, Wf σ₀, η / 4, η / 4,
    {y | O1Pers3Dens m φd y.bit}, fun _ => ⟨τ, cert, Λ, κ⟩, fun _ _ _ => True⟩
  obtain ⟨codes, hcod⟩ := o1n47cCoding_holds_of_mem c₁ cstar C T0 hy hΛ hκ hgood
  let Tf : ℤ → O1N47bData p K₀ := fun σ => ⟨m, {o1wE0 p}, a, C₀, H, N₀, G, Wf σ, η / 4, η / 4,
    {y | O1Pers3Dens m φd y.bit}, codes, fun _ _ _ => True⟩
  have hcodf : ∀ σ, O1N47cCodingAt p K₀ c₁ cstar C (Tf σ) := fun σ => ⟨hcod.ok, hcod.complete⟩
  refine o1split3_slack_of_uniform G
    (o1n47b_uniform p hDpre hEpre (o17loc_canonical_mbb p hQ hE) G (fun _ _ => codes)
      (fun _ _ n => hcod.ok n) fun σ hσ β hβ => ?_)
  exact o1finalClk_extract p hQ hD hDpre hE hEpre hc HPK hcomp (Tf σ) hE0 ha hC₀ hH (hWf σ hσ).1 hm φd hφd
    hη4.le hη4.le hη4.le (by linarith) hη1 σ hσ (hwit σ hσ) (hden' σ) (hN₀ N₀ le_rfl) (hcodf σ) β hβ

/-- **O1-FinalClk: Lemma 13.28's construction input for the records with `ℓp ≤ Hm`**, from the construction for
those records and the witness and density inputs. -/
theorem o1final_holds_clk (p : Parameters) (HP : O1PersCoreInputClk p) (HW : O1FinalWitInput p)
    (HD : O1FinalDensInput p) : O1CertSConstructInputClk p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ hclk η hη
  exact o1split2_construct (o1robust_holds (o1finalClk_slackAt p HW HD hQ hD hDpre hE hEpre c hc ARev pRev hp0
    hp1 b₂ hb₂ c₁ hc₁ K₀ (HP K₀ hclk) η hη))

end PositiveQMetric

#print axioms PositiveQMetric.o1persCoreInputClk_of_I
#print axioms PositiveQMetric.o1certSConstructInputClk_of_all
#print axioms PositiveQMetric.o1finalClk_extract
#print axioms PositiveQMetric.o1finalClk_slackAt
#print axioms PositiveQMetric.o1final_holds_clk
