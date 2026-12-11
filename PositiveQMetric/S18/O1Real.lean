import PositiveQMetric.S18.T18F4Gate
import PositiveQMetric.S18.T18O1Bridge
import PositiveQMetric.S18.O1Deep
import PositiveQMetric.S17.EventMembership
import HigherDimLQGMetric.LogEnergy.Affine
import HigherDimLQGMetric.LogEnergy.CM

/-!
# O1-Real: Lemma 13.28 with the arm constants fixed first

**Target** (`t18_lemma1328_fixedArms`, the statement `O1RealTarget p`). The constants are fixed
before the failure level `η`, as the paper fixes them (Definition 13.20, text 3703–3720: arm
constants "fixed on a common high-probability environmental event"; Lemma 13.28's proof, 4156–4166:
"fix the desired span bound and restoration budget …"; Prop. 13.31, 4393–4395: "Fix a baseline
insertion gain `g > 0`, an inactive budget `ϵ₀ < Cg/16`, active ratio `c₁ < C`"):

* O2's arm constants and the band (`O1RealPre`): `a_f b_f ρc Hm αm βm ℓm ℓp wm`, under exactly the
  constraints of R8's `T18C5Consts` (which contain the weakest-form environment's constraints,
  `T18O2ArmEnvW`: `ρc < 1/4`, `0 < Hm`, `0 < αm ≤ 1`, `0 < ℓm ≤ ℓp`);
* Prop. 13.19's inputs: the span bound `A'` (with the span constant `Λ'`, `2Λ' ≤ A'`) and the inactive
  budget `rI` (`O1RealPre`), the insertion charge `g` (the label's `a' = g`; the insertion gain of the
  ledger is `g/2`, `s18b2_signed_insertion_drop`), and the active ratio `c₁` with `1 < c₁ b₂` (the
  paper's `c₀ < c₁`: the protected mark's ratio is `1/(ρ' b₂)` for the reserve `ρ' < 1`);
* the band inside the Euclidean unit ball, `√d · b_f < 1` (finding E1: the contract's Euclidean support
  clause otherwise keeps every profile off the corners of the collector sphere, where the class has
  contacts, `o1real_corner_off_support`; under it the clause follows from the band,
  `o1real_hball_of_band`; it is satisfiable in every dimension, `o1real_pre_ball_exists`).

For every such choice and every `η > 0`, Lemma 13.28 delivers only what the paper lets it choose per
`η` (4164–4165): the threshold `b'` and the general restoration bound `rG`, the profiles (a finite
family of smooth unit templates per microscopic shift `σ`, placed at the labels), the admission factor,
the inner shift and the strict reserve — with the gate's single-η, single-threshold restoration
(`T18GRestorationAt`, G4-Gate), and two uniform bounds the record uses: a Cameron–Martin bound
(`IsCMBounded`, the record's `hF`) and a sup bound (the ledger's `hfb`).

**Proved here.**
* `t18_lemma1328_fixedArms` / `o1real_conclusion_of_input`: the target from ONE named hypothesis,
  `O1RealPlacedInput` (the placed-template restoration with the constants pinned: Prop. 13.19 with
  strict reserves, Lemmas 13.21–13.27, at the given constants, for a finite family of smooth
  templates). The contract and the Euclidean support come from placement (`t18o1_place_ctr`,
  `t18o1_place_supp`); the Cameron–Martin bound is **proved** from smoothness and finiteness of the
  family (`exists_isCMBounded`, `IsCMBounded.comp_affine`: the critical bound is placement-invariant);
  the sup bound likewise.
* `o1real_T18F4O1GR`: the gate's O1 (`T18F4O1G`) with the added hypotheses `1 < c₁ b₂` and
  `√d · K₀.b_f < 1` follows from the target (the gate's `T18GPreAgree K K₀` is `O1RealAgree K (o1realPreOf K₀) K₀.a'`).
* Probes (§4): O1-Deep's two degenerate devices are blocked — the constants are pinned
  (`o1real_input_pins`), and for constants with `ρc √d ≤ Hm`, `ℓm ≤ Hm ρc^βm`, `βm ≤ 1` the (13.16) class
  in the label's unit contains collar crossings with **any two** collector contacts
  (`o1real_radialPair_mem_class`; compare `o1deep_eligible_empty`); with the zero profile the working
  event is exactly the unweighted cheap-connection event at the **fixed** charge `g`
  (`o1real_zeroProfile_event_iff`), which is not automatic; with `c₁ ≤ 0` no interval is active
  (`o1real_not_active_of_nonpos`), which is why `1 < c₁ b₂` is a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The constants fixed before `η` -/

/-- **The constants fixed before Lemma 13.28** (the paper's order; G4-Gate's `T18GPreAgree` without
the insertion charge, which is the separate parameter `g`): O2's arm constants and the band
`a_f b_f ρc Hm αm βm ℓm ℓp`, the separation factor `wm`, Prop. 13.19's span bound `A'` with the span
constant `Λ'`, and the inactive restoration budget `rI` — under exactly the constraints of R8's
`T18C5Consts`. -/
structure O1RealPre where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  wm : ℝ
  A' : ℝ
  Λ' : ℝ
  rI : ℝ
  h_af : 0 < a_f
  h_band : a_f < ρc ∧ 2 * ρc < b_f ∧ b_f < 1 / 2
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_A : 0 < A'
  h_rI : 0 < rI
  h_span : 2 * Λ' ≤ A'
  h_wm : 2 ≤ wm

/-- **Agreement of label constants (local copy `T18O1C5Consts`) with the fixed constants** and the
insertion charge `g`: only the threshold `b'` and the general restoration bound `rG` are free. -/
def O1RealAgreeL (K : T18O1C5Consts) (P : O1RealPre) (g : ℝ) : Prop :=
  K.a_f = P.a_f ∧ K.b_f = P.b_f ∧ K.ρc = P.ρc ∧ K.Hm = P.Hm ∧ K.αm = P.αm ∧ K.βm = P.βm ∧
    K.ℓm = P.ℓm ∧ K.ℓp = P.ℓp ∧ K.a' = g ∧ K.A' = P.A' ∧ K.rI = P.rI ∧ K.Λ' = P.Λ' ∧ K.wm = P.wm

/-- **Agreement of R8's label constants `T18C5Consts` with the fixed constants** and `g`. -/
def O1RealAgree (K : T18C5Consts) (P : O1RealPre) (g : ℝ) : Prop :=
  K.a_f = P.a_f ∧ K.b_f = P.b_f ∧ K.ρc = P.ρc ∧ K.Hm = P.Hm ∧ K.αm = P.αm ∧ K.βm = P.βm ∧
    K.ℓm = P.ℓm ∧ K.ℓp = P.ℓp ∧ K.a' = g ∧ K.A' = P.A' ∧ K.rI = P.rI ∧ K.Λ' = P.Λ' ∧ K.wm = P.wm

theorem o1real_agree_toC5 {K : T18O1C5Consts} {P : O1RealPre} {g : ℝ} (h : O1RealAgreeL K P g) :
    O1RealAgree (t18o1ToC5Consts K) P g := h

/-- The constants of a full record that are fixed before Lemma 13.28. -/
def o1realPreOf (K₀ : T18C5Consts) : O1RealPre where
  a_f := K₀.a_f
  b_f := K₀.b_f
  ρc := K₀.ρc
  Hm := K₀.Hm
  αm := K₀.αm
  βm := K₀.βm
  ℓm := K₀.ℓm
  ℓp := K₀.ℓp
  wm := K₀.wm
  A' := K₀.A'
  Λ' := K₀.Λ'
  rI := K₀.rI
  h_af := K₀.h_af
  h_band := K₀.h_band
  h_mod := K₀.h_mod
  h_clk := K₀.h_clk
  h_A := K₀.h_thr.2.2.1
  h_rI := K₀.h_thr.2.2.2.1
  h_span := K₀.h_span
  h_wm := K₀.h_wm

/-- **G4-Gate's `T18GPreAgree K K₀` is agreement with `K₀`'s fixed constants and charge `K₀.a'`.** -/
theorem o1real_agree_iff_preAgree (K K₀ : T18C5Consts) :
    O1RealAgree K (o1realPreOf K₀) K₀.a' ↔ T18GPreAgree K K₀ := Iff.rfl

/-- **The label constants completed by Lemma 13.28's two outputs** `b'`, `rG` (local copy). -/
def o1realK (P : O1RealPre) {g b' rG : ℝ} (hg : 0 < g) (hb : 0 < b') (hr : 0 < rG) :
    T18O1C5Consts where
  a_f := P.a_f
  b_f := P.b_f
  ρc := P.ρc
  Hm := P.Hm
  αm := P.αm
  βm := P.βm
  ℓm := P.ℓm
  ℓp := P.ℓp
  a' := g
  b' := b'
  A' := P.A'
  rI := P.rI
  rG := rG
  Λ' := P.Λ'
  wm := P.wm
  h_af := P.h_af
  h_band := P.h_band
  h_mod := P.h_mod
  h_clk := P.h_clk
  h_thr := ⟨hg, hb, P.h_A, P.h_rI, hr⟩
  h_span := P.h_span
  h_wm := P.h_wm

/-- The completed constants agree with the fixed ones (the agreement clause is satisfiable for every
`P` and every `g > 0`). -/
theorem o1realK_agree (P : O1RealPre) {g b' rG : ℝ} (hg : 0 < g) (hb : 0 < b') (hr : 0 < rG) :
    O1RealAgreeL (o1realK P hg hb hr) P g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §2. The named hypothesis and the target -/

/-- **The one named hypothesis of O1-Real: the placed-template restoration with the constants pinned**
(Lemma 13.28's construction at one failure level `η` and one protected-mark threshold `b₂`). There are
label constants `K` agreeing with the fixed constants `P` and the charge `g` (only `b'`, `rG` free),
an admission factor `θa`, an inner shift `v` (`cubicalRadius (v J) = r₀ 64^J`,
`a_f + θa < r₀ < b_f − θa`: trial centres strictly inside the band), a strict reserve `ρ' ∈ (0, 1)`,
and for every microscopic shift `σ` a **finite** family `T σ` of unit templates with **smooth** profiles
satisfying the unit contract for `K`, and a threshold `σR` such that for `σ ≥ σR`, every reverse capped
good level `j` of `b₂`, centre `z` and trial centre `x` with `‖x − z‖ ≤ θa 64^{j+σ}`: a relaxed reverse
witness at `x` (radius `64^j`, reserve `ρ'`) without the working event of any template of `T σ` placed
at the label `(z + v(j+σ), 64^{j+σ})` has probability `≤ η`.

Paper content: Lemma 13.28's proof (4100–4170) with Proposition 13.19 run with strict reserves at the
protected marks (wall certificate, Definition 13.24, order of choices (13.18)–(13.21)), Lemmas
13.21–13.27 (compact arm classes **of the given constants**, persistence, port access, finite
sufficiency, the countable smooth profile family and measurable working events, the finite-prefix
principle), uniformly over the relatively compact family of laws. -/
def O1RealPlacedInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (P : O1RealPre) (g : ℝ) : Prop :=
  ∃ (K : T18O1C5Consts) (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d)
      (σR : ℤ),
    O1RealAgreeL K P g ∧ 0 < θa ∧ P.a_f + θa < r₀ ∧ r₀ + θa < P.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
    (∀ σ, (range (T σ)).Finite) ∧
    (∀ σ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(T σ k).f) ∧
    (∀ σ k, T18O1TemplateOK K (T σ k)) ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
      ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
      i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
        {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (t18o1Place p.ξ.1 c c₁ K (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))}) ≤
        ENNReal.ofReal η

/-- **The conclusion of Lemma 13.28 with the constants fixed first**, in the gate's form
(`T18F4O1G`'s conclusion with `T18GPreAgree K K₀` replaced by `O1RealAgree K P g`), plus a uniform sup
bound on the profiles. -/
def O1RealConclusion (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (P : O1RealPre) (g : ℝ) : Prop :=
  ∃ (K : T18C5Consts) (fL : ℤ → Space p.d → ℤ → ℕ → Space p.d → ℝ)
      (UL : ℤ → Space p.d → ℤ → ℕ → Set (Space p.d))
      (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d)
      (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      O1RealAgree K P g ∧ 0 < θa ∧ K.a_f + θa < r₀ ∧ r₀ + θa < K.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      (∀ σ z J k, T18C5Ctr p.ξ.1 c K (Θ σ z J k) z ((64 : ℝ) ^ J) (fL σ z J k) (UL σ z J k) c₁) ∧
      (∀ σ z J k, tsupport (fL σ z J k) ⊆ Metric.ball z ((64 : ℝ) ^ J)) ∧
      (∀ σ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL σ z J k) M) ∧
      (∀ σ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z J k w, |fL σ z J k w| ≤ M) ∧
      T18GRestorationAt p D E c ARev pRev ρ' b₂ η θa Θ v

/-- **O1-Real's target as a statement** (`t18_lemma1328_fixedArms`): for canonical pre-strong `D, E`,
an admissible profile, the record's threshold `b₂`, an active ratio `c₁` with `1 < c₁ b₂`, **every**
choice of the fixed constants `P` whose band lies in the Euclidean unit ball (`√d · b_f < 1`; then the
Euclidean support clause is implied by the band, `o1real_hball_of_band`; finding E1), every insertion
charge `g > 0`, and every failure level `η > 0`, the conclusion holds with these constants. -/
def O1RealTarget (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
    ∀ (P : O1RealPre), Real.sqrt p.d * P.b_f < 1 → ∀ (g : ℝ), 0 < g → ∀ η : ℝ, 0 < η →
      O1RealConclusion p D E c c₁ ARev pRev b₂ η P g

/-- The named hypothesis under the target's hypotheses. -/
def O1RealInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
    ∀ (P : O1RealPre), Real.sqrt p.d * P.b_f < 1 → ∀ (g : ℝ), 0 < g → ∀ η : ℝ, 0 < η →
      O1RealPlacedInput p D E c c₁ ARev pRev b₂ η P g

/-! ## §3. Uniform bounds for finite smooth template families, and the reduction -/

/-- **A uniform constant for a finite family** from a constant for each member, for any property
monotone in the constant. -/
theorem o1real_finite_uniform {α : Type*} (T : ℕ → α) (hfin : (range T).Finite)
    (Qp : α → ℝ → Prop) (hmono : ∀ a C C', Qp a C → C ≤ C' → Qp a C')
    (hex : ∀ k, ∃ C, 0 ≤ C ∧ Qp (T k) C) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, Qp (T k) M := by
  classical
  let Cof : α → ℝ := fun a => if h : ∃ C, 0 ≤ C ∧ Qp a C then Classical.choose h else 0
  have hCof0 : ∀ a, 0 ≤ Cof a := fun a => by
    by_cases h : ∃ C, 0 ≤ C ∧ Qp a C
    · simp only [Cof, h, ↓reduceDIte]; exact (Classical.choose_spec h).1
    · simp only [Cof, h, ↓reduceDIte]; exact le_rfl
  have hCofQ : ∀ k, Qp (T k) (Cof (T k)) := fun k => by
    have h := hex k
    simp only [Cof, h, ↓reduceDIte]; exact (Classical.choose_spec h).2
  refine ⟨∑ a ∈ hfin.toFinset, Cof a, Finset.sum_nonneg fun a _ => hCof0 a, fun k => ?_⟩
  refine hmono _ _ _ (hCofQ k) ?_
  exact Finset.single_le_sum (fun a _ => hCof0 a) ((Set.Finite.mem_toFinset hfin).2 ⟨k, rfl⟩)

/-- A template satisfying the unit contract has a compactly supported profile (support in the unit
ball). -/
theorem o1real_hasCompactSupport {d : ℕ} {K : T18O1C5Consts} {τ : T18O1Template d}
    (hτ : T18O1TemplateOK K τ) : HasCompactSupport ⇑τ.f :=
  (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset (isClosed_tsupport _)
    (hτ.hball.trans Metric.ball_subset_closedBall)

/-- **Cameron–Martin bound for placed templates.** A finite family of smooth unit templates has one
critical dual Cameron–Martin bound, valid for every placement (`exists_isCMBounded`: compact smooth
functions are Cameron–Martin bounded; `IsCMBounded.comp_affine`: the bound is invariant under
translation and positive dilation). -/
theorem o1real_cm_placed {d : ℕ} (hd : 1 ≤ d) (K : T18O1C5Consts) (T : ℕ → T18O1Template d)
    (hfin : (range T).Finite) (hsm : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(T k).f)
    (hT : ∀ k, T18O1TemplateOK K (T k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : Space d) (r : ℝ), 0 < r → ∀ k,
      IsCMBounded ⇑(t18o1PlaceF (T k) z r) M := by
  obtain ⟨M, hM0, hM⟩ := o1real_finite_uniform T hfin (fun τ C => IsCMBounded ⇑τ.f C)
    (fun _ _ _ h hle => h.mono hle)
    (fun k => exists_isCMBounded hd (hsm k) (o1real_hasCompactSupport (hT k)))
  refine ⟨M, hM0, fun z r hr k => ?_⟩
  exact (hM k).comp_affine (T k).f.continuous hr z

/-- **Sup bound for placed templates.** A finite family of unit templates (continuous, compactly
supported profiles) has one sup bound, valid for every placement. -/
theorem o1real_sup_placed {d : ℕ} (K : T18O1C5Consts) (T : ℕ → T18O1Template d)
    (hfin : (range T).Finite) (hT : ∀ k, T18O1TemplateOK K (T k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : Space d) (r : ℝ) k w, |t18o1PlaceF (T k) z r w| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := o1real_finite_uniform T hfin (fun τ C => ∀ u, |τ.f u| ≤ C)
    (fun _ _ _ h hle u => (h u).trans hle)
    (fun k => by
      obtain ⟨C, hC⟩ := (T k).f.continuous.bounded_above_of_compact_support
        (o1real_hasCompactSupport (hT k))
      exact ⟨max C 0, le_max_right _ _, fun u => (hC u).trans (le_max_left _ _)⟩)
  exact ⟨M, hM0, fun z r k w => hM k _⟩

/-- **O1-Real, pointwise: the conclusion from the named hypothesis** (same `D E c c₁ ARev pRev b₂ η P g`).
The data are the hypothesis's templates placed at the labels; the contract, the support, the
Cameron–Martin and sup bounds are proved; restoration is the hypothesis's, verbatim. -/
theorem o1real_conclusion_of_input (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev b₂ η : ℝ) (P : O1RealPre) (g : ℝ)
    (H : O1RealPlacedInput p D E c c₁ ARev pRev b₂ η P g) :
    O1RealConclusion p D E c c₁ ARev pRev b₂ η P g := by
  obtain ⟨K, θa, r₀, ρ', v, T, σR, hK, hθa, hlo, hhi, hv, hρ0, hρ1, hfin, hsm, hT, hR⟩ := H
  have hr : ∀ J : ℤ, (0 : ℝ) < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  have hd : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  let Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d :=
    fun σ z J k => t18o1Place p.ξ.1 c c₁ K (T σ k) z ((64 : ℝ) ^ J)
  refine ⟨t18o1ToC5Consts K, fun σ z J k => (Θ σ z J k).base.f, fun σ z J k => (Θ σ z J k).base.U,
    Θ, θa, r₀, ρ', v, o1real_agree_toC5 hK, hθa, ?_, ?_, hv, hρ0, hρ1, ?_, ?_, ?_, ?_, ?_⟩
  · show K.a_f + θa < r₀
    rw [hK.1]; exact hlo
  · show r₀ + θa < K.b_f
    rw [hK.2.1]; exact hhi
  · intro σ z J k
    exact t18o1_ctr_toC5 (t18o1_place_ctr p.ξ.1 c c₁ K (T σ k) (hT σ k) z (hr J))
  · intro σ z J k
    exact t18o1_place_supp p.ξ.1 c c₁ K (T σ k) (hT σ k) z (hr J)
  · intro σ
    obtain ⟨M, hM0, hM⟩ := o1real_cm_placed hd K (T σ) (hfin σ) (hsm σ) (hT σ)
    exact ⟨M, hM0, fun z J k => hM z _ (hr J) k⟩
  · intro σ
    obtain ⟨M, hM0, hM⟩ := o1real_sup_placed K (T σ) (hfin σ) (hT σ)
    exact ⟨M, hM0, fun z J k w => hM z _ k w⟩
  · exact ⟨σR, fun σ hσ j hj z x hx => hR σ hσ j hj z x hx⟩

/-- **O1-Real: Lemma 13.28 with the arm constants fixed first** (the target), CONDITIONAL on the one
named hypothesis `O1RealPlacedInput` under the target's hypotheses. -/
theorem t18_lemma1328_fixedArms (p : Parameters) (H : O1RealInputAll p) : O1RealTarget p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg η hη
  exact o1real_conclusion_of_input p D E c c₁ ARev pRev b₂ η P g
    (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg η hη)

/-- **The gate's O1 with the paper's `c₀ < c₁` and the band inside the Euclidean unit ball**
(`T18F4O1G` with the hypotheses `1 < c₁ b₂` and `√d · b_f < 1` added; finding E1: without the second,
the Euclidean support clause keeps every profile away from the corners of the collector sphere). -/
def T18F4O1GR (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p},
    Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (c₁ ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → 1 < c₁ * b₂ → ∀ K₀ : T18C5Consts,
    Real.sqrt p.d * K₀.b_f < 1 → ∀ η : ℝ, 0 < η →
    ∃ (K : T18C5Consts) (fL : ℤ → Space p.d → ℤ → ℕ → Space p.d → ℝ)
      (UL : ℤ → Space p.d → ℤ → ℕ → Set (Space p.d))
      (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d)
      (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      T18GPreAgree K K₀ ∧ 0 < θa ∧ K.a_f + θa < r₀ ∧ r₀ + θa < K.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      (∀ σ z J k, T18C5Ctr p.ξ.1 c K (Θ σ z J k) z ((64 : ℝ) ^ J) (fL σ z J k) (UL σ z J k) c₁) ∧
      (∀ σ z J k, tsupport (fL σ z J k) ⊆ Metric.ball z ((64 : ℝ) ^ J)) ∧
      (∀ σ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL σ z J k) M) ∧
      T18GRestorationAt p D E c ARev pRev ρ' b₂ η θa Θ v

/-- **The target gives the gate's O1 under `1 < c₁ b₂` and `√d · b_f < 1`** (`K₀`'s fixed constants
and charge). -/
theorem o1real_T18F4O1GR (p : Parameters) (H : O1RealTarget p) : T18F4O1GR p := by
  intro hQ D E hD hDpre hE hEpre c hc c₁ ARev pRev hp0 hp1 b₂ hb₂ hc₁ K₀ hK₀ η hη
  obtain ⟨K, fL, UL, Θ, θa, r₀, ρ', v, hK, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ (o1realPreOf K₀) hK₀ K₀.a'
      K₀.h_thr.1 η hη
  exact ⟨K, fL, UL, Θ, θa, r₀, ρ', v, (o1real_agree_iff_preAgree K K₀).1 hK, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10⟩

/-! ## §4. Vacuity probes

O1-Deep made the old O1 hold through two degenerate devices: label constants with `Hm < ρc` (the
(13.16) class then misses every collar crossing, so the insertion clause is empty) and the zero
profile (the restoration clauses are then automatic). Here the constants are an input; the probes show
what is left for the prover. -/

/-- **Probe 1 (the small-modulus device is blocked).** The hypothesis's constants are pinned to the
input: whenever the input has `ρc ≤ Hm`, no admissible `K` has `Hm < ρc` (the hypothesis of
`o1deep_eligible_empty`). -/
theorem o1real_input_pins {K : T18O1C5Consts} {P : O1RealPre} {g : ℝ} (hK : O1RealAgreeL K P g)
    (hP : P.ρc ≤ P.Hm) : ¬ K.Hm < K.ρc := by
  rw [hK.2.2.2.1, hK.2.2.1]; exact not_lt.2 hP

/-- **A radial collar crossing** from the collector level to the outer level in direction `e`
(`cubicalRadius e = 1`), with clock `ℓ`. -/
def o1realRadial {d : ℕ} (z e : Space d) (r ρc ℓ : ℝ) : S17.ArmCode (Space d) :=
  (⟨fun t => z + (r * ρc * (1 + (t : ℝ))) • e,
    continuous_const.add ((continuous_const.mul (continuous_const.add continuous_subtype_val)).smul
      continuous_const)⟩, ℓ)

theorem o1real_rev_rev {d : ℕ} (c : S17.ArmCode (Space d)) : t18pdc3bRev (t18pdc3bRev c) = c := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) rfl
  simp [t18pdc3bRev, unitInterval.symm_symm]

theorem o1real_rescale_radial {d : ℕ} (z e : Space d) {r : ℝ} (hr : r ≠ 0) (ρc ℓ u : ℝ)
    (t : unitInterval) :
    (t18Rescale z r u (o1realRadial z e r ρc ℓ)).1 t = (ρc * (1 + (t : ℝ))) • e := by
  simp only [t18Rescale, o1realRadial, ContinuousMap.coe_mk, add_sub_cancel_left, smul_smul]
  congr 1
  field_simp

theorem o1real_abs_sub_le_one (s t : unitInterval) : |(t : ℝ) - s| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [unitInterval.le_one t, unitInterval.nonneg s],
    by linarith [unitInterval.le_one s, unitInterval.nonneg t]⟩

/-- The radial crossing satisfies (13.16) in the label's unit, for constants with `ρc √d ≤ H`,
`0 < α ≤ 1`, `0 < β ≤ 1`, `ℓm ≤ H ρc^β`, clock `ℓm` label units. -/
theorem o1real_radial_modulus {d : ℕ} (z e : Space d) {r u ρc H α β ℓm : ℝ} (hr : 0 < r)
    (hu : 0 < u) (hρc : 0 < ρc) (he : cubicalRadius e = 1) (hα : 0 < α ∧ α ≤ 1)
    (hβ : 0 < β ∧ β ≤ 1) (hH : ρc * Real.sqrt d ≤ H) (hℓH : ℓm ≤ H * ρc ^ β) :
    T18PDc3bModulus H α β (t18Rescale z r u (o1realRadial z e r ρc (ℓm * u))) := by
  intro s t
  rw [o1real_rescale_radial z e hr.ne' ρc (ℓm * u) u t,
    o1real_rescale_radial z e hr.ne' ρc (ℓm * u) u s]
  have hdiff : (ρc * (1 + (t : ℝ))) • e - (ρc * (1 + (s : ℝ))) • e = (ρc * ((t : ℝ) - s)) • e := by
    rw [← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρc]
  have hx0 : 0 ≤ |(t : ℝ) - s| := abs_nonneg _
  have hx1 : |(t : ℝ) - s| ≤ 1 := o1real_abs_sub_le_one s t
  have hen1 : 1 ≤ ‖e‖ := he ▸ cubicalRadius_le_norm e
  have hend : ‖e‖ ≤ Real.sqrt d := by
    have := norm_le_sqrt_mul_cubicalRadius e
    rwa [he, mul_one] at this
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hρc.le (Real.sqrt_nonneg _)) hH
  constructor
  · have hxα : |(t : ℝ) - s| ≤ |(t : ℝ) - s| ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hα.1.le hα.2
      rwa [Real.rpow_one] at this
    calc ρc * |(t : ℝ) - s| * ‖e‖ = (ρc * ‖e‖) * |(t : ℝ) - s| := by ring
      _ ≤ H * |(t : ℝ) - s| :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hend hρc.le).trans hH) hx0
      _ ≤ H * |(t : ℝ) - s| ^ α := mul_le_mul_of_nonneg_left hxα hH0
  · show ℓm * u / u * |(t : ℝ) - s| ≤ H * (ρc * |(t : ℝ) - s| * ‖e‖) ^ β
    rw [mul_div_cancel_right₀ _ hu.ne']
    have hxβ : |(t : ℝ) - s| ≤ |(t : ℝ) - s| ^ β := by
      have := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hβ.1.le hβ.2
      rwa [Real.rpow_one] at this
    have h1 : (ρc * |(t : ℝ) - s|) ^ β ≤ (ρc * |(t : ℝ) - s| * ‖e‖) ^ β :=
      Real.rpow_le_rpow (mul_nonneg hρc.le hx0)
        (le_mul_of_one_le_right (mul_nonneg hρc.le hx0) hen1) hβ.1.le
    have h2 : (ρc * |(t : ℝ) - s|) ^ β = ρc ^ β * |(t : ℝ) - s| ^ β := Real.mul_rpow hρc.le hx0
    have hρβ : 0 ≤ ρc ^ β := Real.rpow_nonneg hρc.le _
    calc ℓm * |(t : ℝ) - s| ≤ (H * ρc ^ β) * |(t : ℝ) - s| := mul_le_mul_of_nonneg_right hℓH hx0
      _ ≤ (H * ρc ^ β) * |(t : ℝ) - s| ^ β :=
          mul_le_mul_of_nonneg_left hxβ (mul_nonneg hH0 hρβ)
      _ = H * (ρc * |(t : ℝ) - s|) ^ β := by rw [h2]; ring
      _ ≤ H * (ρc * |(t : ℝ) - s| * ‖e‖) ^ β := mul_le_mul_of_nonneg_left h1 hH0

theorem o1real_radial_range {d : ℕ} (z e : Space d) {r ρc ℓ : ℝ} (hr : 0 < r) (hρc : 0 < ρc)
    (he : cubicalRadius e = 1) (t : unitInterval) :
    ρc * r ≤ cubicalRadius ((o1realRadial z e r ρc ℓ).1 t - z) := by
  show ρc * r ≤ cubicalRadius (z + (r * ρc * (1 + (t : ℝ))) • e - z)
  rw [add_sub_cancel_left, t18o1_cr_smul, he, mul_one]
  have ht := unitInterval.nonneg t
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_pos hr hρc]

/-- **Probe 2 (the class has collar crossings with any two collector contacts).** For constants with
`ρc √d ≤ H`, `0 < α ≤ 1`, `0 < β ≤ 1`, `0 < ℓm ≤ ℓp`, `ℓm ≤ H ρc^β`, the (13.16) class in the label's
unit contains the pair (radial crossing in direction `e`, reversed radial crossing in direction `e'`),
whose contacts are the collector points `z + r ρc e` and `z + r ρc e'` (`o1real_radial_contacts`).
Compare `o1deep_eligible_empty`: with such input constants the insertion clause concerns
contacts all around the collector sphere, and the prover cannot change the constants. -/
theorem o1real_radialPair_mem_class {d : ℕ} (z e e' : Space d) {r u ρc H α β ℓm ℓp : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hρc : 0 < ρc) (he : cubicalRadius e = 1)
    (he' : cubicalRadius e' = 1) (hα : 0 < α ∧ α ≤ 1) (hβ : 0 < β ∧ β ≤ 1)
    (hH : ρc * Real.sqrt d ≤ H) (hℓ : 0 < ℓm ∧ ℓm ≤ ℓp) (hℓH : ℓm ≤ H * ρc ^ β) :
    (o1realRadial z e r ρc (ℓm * u), t18pdc3bRev (o1realRadial z e' r ρc (ℓm * u))) ∈
      t18CodeClassR z r u ρc H α β ℓm ℓp := by
  refine ⟨o1real_radial_modulus z e hr hu hρc he hα hβ hH hℓH, ?_, ?_, ?_, ?_, ?_⟩
  · show T18PDc3bModulus H α β
      (t18Rescale z r u (t18pdc3bRev (t18pdc3bRev (o1realRadial z e' r ρc (ℓm * u)))))
    rw [o1real_rev_rev]
    exact o1real_radial_modulus z e' hr hu hρc he' hα hβ hH hℓH
  · show ℓm * u / u ∈ Icc ℓm ℓp
    rw [mul_div_cancel_right₀ _ hu.ne']; exact ⟨le_rfl, hℓ.2⟩
  · show ℓm * u / u ∈ Icc ℓm ℓp
    rw [mul_div_cancel_right₀ _ hu.ne']; exact ⟨le_rfl, hℓ.2⟩
  · rintro _ ⟨t, rfl⟩
    exact o1real_radial_range z e hr hρc he t
  · rintro _ ⟨t, rfl⟩
    exact o1real_radial_range z e' (ℓ := ℓm * u) hr hρc he' (unitInterval.symm t)

/-- The contacts of the radial pair: the collector points in directions `e` and `e'`. -/
theorem o1real_radial_contacts {d : ℕ} (z e e' : Space d) (r ρc ℓ : ℝ) :
    (o1realRadial z e r ρc ℓ).1 0 = z + (r * ρc) • e ∧
      (t18pdc3bRev (o1realRadial z e' r ρc ℓ)).1 1 = z + (r * ρc) • e' := by
  constructor
  · simp [o1realRadial]
  · simp [t18pdc3bRev, o1realRadial]

/-- **Probe 3 (the zero profile no longer trivializes the event).** For a template with the zero
profile, the placed working event is **exactly** the insertion event: every eligible pair's contacts
are joined inside the insertion region at unweighted cost `< g c r / 2` with the **fixed** charge
`g = K.a'` (the restoration clauses are automatic, `o1deep_strictRestoration_of_nonpos`). Since `g` is
an input, this is a lower-tail statement about the metric, not a tautology: for small `g` it fails on
an event of probability bounded below as soon as eligible pairs with distinct contacts exist. -/
theorem o1real_zeroProfile_event_iff {p : Parameters} (D E : Rule p) (ξ : ℝ) (c : ℝ → ℝ)
    (c₁ : ℝ) (K : T18O1C5Consts) (τ : T18O1Template p.d) (hf0 : ∀ u, τ.f u = 0) (z : Space p.d)
    {r : ℝ} (hcr : 0 < c r) (h : Distribution p.d) :
    h ∈ t18pdc3bEvent D E r z (t18o1Place ξ c c₁ K τ z r) ↔
      ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D r z (t18o1Place ξ c c₁ K τ z r) →
        (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o1Pt z r '' τ.Ui)
          (PQ.1.1 0, PQ.2.1 1) < ENNReal.ofReal (K.a' * c r / 2) := by
  have hw : (⇑(t18o1Place ξ c c₁ K τ z r).base.w.toContinuousMap) = fun _ => (1 : ℝ) := by
    funext x
    show Real.exp (-ξ * t18o1PlaceF τ z r x) = 1
    simp [t18o1PlaceF, hf0]
  have hf : ∀ x, (t18o1Place ξ c c₁ K τ z r).base.f x ≤ 0 := fun x => by
    show t18o1PlaceF τ z r x ≤ 0
    simp [t18o1PlaceF, hf0]
  have hI : 0 < (t18o1Place ξ c c₁ K τ z r).base.rInactive :=
    ENNReal.ofReal_pos.2 (mul_pos K.h_thr.2.2.2.1 hcr)
  have hG : 0 < (t18o1Place ξ c c₁ K τ z r).base.rGeneral :=
    ENNReal.ofReal_pos.2 (mul_pos K.h_thr.2.2.2.2 hcr)
  constructor
  · intro hev PQ hPQ
    have hins := hev.2.2 PQ hPQ
    simp only [S17.localInsertionObligation, mem_ofPred_eq] at hins
    rw [hw] at hins
    exact hins
  · intro hins
    refine ⟨fun P _ => ⟨Or.inr (o1deep_strictRestoration_of_nonpos _ _ hf _ hI P),
        o1deep_strictRestoration_of_nonpos _ _ hf _ hG P⟩,
      fun n c _ => ⟨Or.inr (o1deep_strictRestoration_of_nonpos _ _ hf _ hI _),
        o1deep_strictRestoration_of_nonpos _ _ hf _ hG _⟩, fun PQ hPQ => ?_⟩
    simp only [S17.localInsertionObligation, mem_ofPred_eq]
    rw [hw]
    exact hins PQ hPQ

/-- **Probe 4 (why `1 < c₁ b₂` is a hypothesis).** With `c₁ ≤ 0` no interval is active, so the path
clause of every working event demands a strict inactive restoration of every admissible path —
including paths through the inserted discount, which then must be undone at total original cost
`< rI c r`; the paper never asks this (it fixes `c₀ < c₁`, 3604–3612, 4389–4390). -/
theorem o1real_not_active_of_nonpos {d : ℕ} (D E : ExtMetric (Space d)) (w : Space d → ℝ)
    (U : Set (Space d)) (b c1 : ℝ) (P : ℝ → Space d) (hc : c1 ≤ 0) :
    ¬ S17.ActiveInterval D E w U b c1 P := by
  rintro ⟨s, t, -, -, -, -, -, h⟩
  rw [ENNReal.ofReal_of_nonpos hc, zero_mul] at h
  exact ENNReal.not_lt_zero h

/-- **Probe 5 (the static clauses of the hypothesis are satisfiable for every input).** Every clause
of `O1RealPlacedInput` except the probability bound holds for every fixed constants `P` and charge
`g > 0` (the zero template family, `o1deep_templateOK`): the hypothesis is not false for structural
reasons; its content is the probability bound alone. -/
theorem o1real_static_inhabited (p : Parameters) (P : O1RealPre) {g : ℝ} (hg : 0 < g) :
    ∃ (K : T18O1C5Consts) (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d),
      O1RealAgreeL K P g ∧ 0 < θa ∧ P.a_f + θa < r₀ ∧ r₀ + θa < P.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      (∀ σ, (range (T σ)).Finite) ∧
      (∀ σ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(T σ k).f) ∧
      (∀ σ k, T18O1TemplateOK K (T σ k)) := by
  obtain ⟨e, he⟩ := S15.exists_cubicalRadius_eq_one p
  have hband := P.h_band
  have haf := P.h_af
  set K := o1realK P hg one_pos one_pos
  refine ⟨K, (P.b_f - P.a_f) / 4, (P.a_f + P.b_f) / 2, 1 / 2,
    fun J => ((P.a_f + P.b_f) / 2 * (64 : ℝ) ^ J) • e, fun _ _ => o1deepTemplate p.d K,
    o1realK_agree P hg one_pos one_pos, by linarith, by linarith, by linarith, fun J => ?_,
    by norm_num, by norm_num, fun σ => ?_, fun σ k => ?_, fun σ k => o1deep_templateOK p.d K⟩
  · rw [t18o1_cr_smul, he, mul_one, abs_of_pos]
    exact mul_pos (by linarith) (zpow_pos (by norm_num) J)
  · exact (Set.finite_singleton (o1deepTemplate p.d K)).subset (Set.range_const_subset)
  · show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Space p.d => (0 : ℝ))
    exact contDiff_const

/-- The corner direction `(1, …, 1)`. -/
def o1realCorner (d : ℕ) : Space d := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ))

theorem o1real_corner_cr {d : ℕ} (hd : 0 < d) : cubicalRadius (o1realCorner d) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  show ‖fun _ : Fin d => (1 : ℝ)‖ = 1
  rw [pi_norm_const, norm_one]

theorem o1real_corner_norm (d : ℕ) : ‖o1realCorner d‖ = Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [o1realCorner]

/-- **Probe 6 (finding E1: the Euclidean support clause misses the corners).** If `√d · ρc > 1`
(possible for `d ≥ 17` under `ρc < 1/4`), the corner point `z + r ρc (1, …, 1)` of the collector sphere
lies outside the Euclidean ball `B(z, r)`, so every placed template's profile vanishes near it; by
`o1real_radialPair_mem_class` (direction `(1, …, 1)`, needing only `ρc √d ≤ Hm`) the class contains
collar crossings with that contact, whose insertion route then starts with an undiscounted stretch of
fixed Euclidean length — impossible at a small fixed charge `g`. Hence the target assumes
`√d · b_f < 1`. -/
theorem o1real_corner_off_support {d : ℕ} (hd : 0 < d) (K : T18O1C5Consts) (τ : T18O1Template d)
    (hτ : T18O1TemplateOK K τ) (z : Space d) {r : ℝ} (hr : 0 < r) (hρ : 1 < Real.sqrt d * K.ρc) :
    cubicalRadius (z + (r * K.ρc) • o1realCorner d - z) = K.ρc * r ∧
      z + (r * K.ρc) • o1realCorner d ∉ tsupport (t18o1PlaceF τ z r) := by
  have hρc : 0 < K.ρc := lt_trans K.h_af K.h_band.1
  refine ⟨?_, fun hmem => ?_⟩
  · rw [add_sub_cancel_left, t18o1_cr_smul, o1real_corner_cr hd, mul_one,
      abs_of_pos (mul_pos hr hρc), mul_comm]
  · rw [t18o1_tsupport_placeF τ z hr.ne'] at hmem
    obtain ⟨u, hu, hu'⟩ := hmem
    have hu1 := hτ.hball hu
    rw [Metric.mem_ball, dist_zero_right] at hu1
    have hueq : u = (r * K.ρc / r) • o1realCorner d := by
      have h1 : r • u = (r * K.ρc) • o1realCorner d := by
        have := hu'
        simp only [t18o1Pt] at this
        exact add_left_cancel this
      have h2 : u = r⁻¹ • ((r * K.ρc) • o1realCorner d) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [h2, smul_smul, div_eq_inv_mul]
    rw [hueq, norm_smul, o1real_corner_norm, Real.norm_eq_abs,
      mul_div_cancel_left₀ _ hr.ne', abs_of_pos hρc, mul_comm] at hu1
    linarith

/-- **With `√d · b_f < 1` the Euclidean support clause is implied by the band**: the profile's support
lies in `W ∩ U ⊆ B`, inside the band `ρ ≤ b_f`, hence in the Euclidean ball of radius `√d b_f < 1`. -/
theorem o1real_hball_of_band {d : ℕ} {K : T18O1C5Consts} {τ : T18O1Template d}
    (hK : Real.sqrt d * K.b_f < 1)
    (hband : closure (τ.B ∪ τ.Bt ∪ τ.Ui) ⊆ {w | K.a_f ≤ cubicalRadius w ∧ cubicalRadius w ≤ K.b_f})
    (hsupp : tsupport τ.f ⊆ τ.W ∩ τ.U) (hWB : τ.W ⊆ τ.B) : tsupport τ.f ⊆ Metric.ball 0 1 := by
  intro w hw
  have hwB : w ∈ τ.B := hWB (hsupp hw).1
  have hb := (hband (subset_closure (Or.inl (Or.inl hwB)))).2
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((norm_le_sqrt_mul_cubicalRadius w).trans
    (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))) hK

/-- **The restriction `√d · b_f < 1` is satisfiable in every dimension** (band `b_f = 1/(4(√d+1))`,
`ρc = b_f/4`, `a_f = b_f/8`), so the target's quantifier over `P` is never empty. -/
theorem o1real_pre_ball_exists (d : ℕ) : ∃ P : O1RealPre, Real.sqrt d * P.b_f < 1 := by
  have hs := Real.sqrt_nonneg (d : ℝ)
  set b : ℝ := 1 / (4 * (Real.sqrt d + 1)) with hb
  have hb0 : 0 < b := by positivity
  have hb2 : b < 1 / 2 := by
    rw [hb, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsb : Real.sqrt d * b < 1 := by
    rw [hb, mul_one_div, div_lt_one (by positivity)]; nlinarith
  exact ⟨O1RealPre.mk (b / 8) b (b / 4) 1 1 1 1 1 2 2 1 1 (by positivity)
    ⟨by linarith, by linarith, hb2⟩ ⟨one_pos, one_pos, le_rfl, one_pos⟩ ⟨one_pos, le_rfl⟩ two_pos
    one_pos (by norm_num) le_rfl, hsb⟩

/-! ## §5. Lemma 13.25's sufficiency at a placed label (a tool for the hypothesis's prover)

S17 proves Lemma 13.25's finite sufficiency for any eligible set
(`S17.WallCertificate.mem_localWorkingEvent`). Here it is attached to a label datum: a Definition 13.24
certificate whose event-relevant fields are the datum's, valid for the recentred metrics, with an
eligible-contact set covering the contacts of every eligible arm pair, puts the field in the datum's
R4-a working event. So a prover of `O1RealPlacedInput` needs only certificates (Prop. 13.19's
construction, `S17.exists_valid_wallCertificate_of_frame`, with Lemma 13.23's ports covering the class
of the **given** constants) on a measurable event — the hypothesis itself stays in event form (ruling
Q7 C2: no event is defined through "there exists a certificate"). -/

/-- **A Definition 13.24 certificate for the label datum `θ` at the field `h`** (recentred at
`(z, r)`): its weight, profile, regions, thresholds and buffers are the datum's, its walls and gates lie
in the datum's buffer `B`, the other working regions avoid `W` and `U`, it is valid for the recentred
metrics, and its eligible-contact set contains the contacts `(P 0, Q 1)` of every eligible arm pair. -/
def O1RealCertAt {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) (θ : T18PDc3bArmData p.d)
    (h : Distribution p.d) : Prop :=
  ∃ (cert : S17.WallCertificate (Space p.d)) (eligibleX : Set (Space p.d × Space p.d)),
    cert.weight = ⇑θ.base.w.toContinuousMap ∧ cert.profile = θ.base.f ∧ cert.W = θ.base.W ∧
    cert.U = θ.base.U ∧ cert.Ui = θ.base.Ui ∧ cert.A = θ.base.A ∧ cert.b = θ.base.b ∧
    cert.c1 = θ.base.c1 ∧ cert.a = θ.base.a ∧ cert.buffers = θ.base.buffers ∧
    ENNReal.ofReal cert.ε₀ = θ.base.rInactive ∧ ENNReal.ofReal cert.rRest = θ.base.rGeneral ∧
    cert.outerWall.constraint ⊆ θ.base.B ∧ (∀ i, closure (cert.leafOuter i) ⊆ θ.base.B) ∧
    (∀ R s, closure (cert.cutOuter R s) ⊆ θ.base.B) ∧ cert.body ⊆ θ.base.B ∧ cert.L ⊆ θ.base.B ∧
    (∀ n i, Disjoint (θ.base.other n i) cert.W) ∧ (∀ n i, Disjoint (θ.base.other n i) cert.U) ∧
    0 ≤ cert.b ∧
    cert.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eligibleX ∧
    Continuous (cert.weight ∘ (D (t18wlRec r z h)).toExtMetric.val) ∧
    ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ → (PQ.1.1 0, PQ.2.1 1) ∈ eligibleX

/-- **Lemma 13.25 at a label: a certificate for the datum gives its working event**
(`S17.WallCertificate.mem_localWorkingEvent`, all three code sorts). -/
theorem o1real_event_of_cert {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) (h : Distribution p.d) (hc : O1RealCertAt D E r z θ h) :
    h ∈ t18pdc3bEvent D E r z θ := by
  obtain ⟨cert, eX, hw, hf, hW, hU, hUi, hA, hb, hc1, ha, hbuf, hI, hG, hcon, hleaf, hcut, hbody,
    hL, hoW, hoU, hb0, hv, hwD, helig⟩ := hc
  have hmem := cert.mem_localWorkingEvent (fun g => D (t18wlRec r z g))
    (fun g => E (t18wlRec r z g)) h eX hv hwD (B := θ.base.B) (Bt := θ.base.Bt) hcon hleaf hcut
    hbody hL θ.base.other hoW hoU hb0 (t18pdc3bEligible D r z θ) helig
  rw [hw, hf, hW, hU, hUi, hA, hb, hc1, ha, hbuf, hI, hG] at hmem
  exact hmem

/-- **The bad set shrinks under certificates**: the witness without any template's working event is
contained in the witness without any template's certificate (outer measure, so no measurability of the
certificate set is claimed). -/
theorem o1real_badSet_le_cert {p : Parameters} (D E : Rule p) (S : Set (Distribution p.d)) (r : ℝ)
    (z : Space p.d) (Θk : ℕ → T18PDc3bArmData p.d) :
    i11Law p (S ∩ {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E r z (Θk k)}) ≤
      i11Law p (S ∩ {h | ¬ ∃ k, O1RealCertAt D E r z (Θk k) h}) := by
  refine measure_mono fun h ⟨hS, hn⟩ => ⟨hS, fun ⟨k, hk⟩ => hn ⟨k, o1real_event_of_cert D E r z _ h hk⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1real_agree_iff_preAgree
#print axioms PositiveQMetric.o1realK_agree
#print axioms PositiveQMetric.o1real_finite_uniform
#print axioms PositiveQMetric.o1real_cm_placed
#print axioms PositiveQMetric.o1real_sup_placed
#print axioms PositiveQMetric.o1real_conclusion_of_input
#print axioms PositiveQMetric.t18_lemma1328_fixedArms
#print axioms PositiveQMetric.o1real_T18F4O1GR
#print axioms PositiveQMetric.o1real_input_pins
#print axioms PositiveQMetric.o1real_radialPair_mem_class
#print axioms PositiveQMetric.o1real_radial_contacts
#print axioms PositiveQMetric.o1real_zeroProfile_event_iff
#print axioms PositiveQMetric.o1real_not_active_of_nonpos
#print axioms PositiveQMetric.o1real_static_inhabited
#print axioms PositiveQMetric.o1real_corner_off_support
#print axioms PositiveQMetric.o1real_hball_of_band
#print axioms PositiveQMetric.o1real_pre_ball_exists
#print axioms PositiveQMetric.o1real_event_of_cert
#print axioms PositiveQMetric.o1real_badSet_le_cert
